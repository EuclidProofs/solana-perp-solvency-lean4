/-
  SolanaPerpSolvency/Model.lean

  Formal fixed-point integer state machine for a Perpetual DEX Clearinghouse
  (modeled after Solana on-chain perpetuals clearinghouses).

  Pure Lean 4 (v4.36.0), zero external dependencies, zero `sorry`.
-/

namespace SolanaPerpSolvency

/-- Finite sum over `Fin n` into `Int`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Per-trader margin account state (exact fixed-point integer units). -/
structure Account where
  collateral : Int
  position : Int
  entryNotional : Int
  lastFundingIdx : Int
  deriving Repr, DecidableEq

/-- Empty genesis account. -/
def Account.zero : Account :=
  { collateral := 0, position := 0, entryNotional := 0, lastFundingIdx := 0 }

/-- Clearinghouse global state over `n` accounts.
    `fundingPool` tracks the exact net unsettled funding across the book
    (`fundingPool = ∑ u, pendingFunding s u`). -/
structure Clearinghouse (n : Nat) where
  accounts : Fin n → Account
  vault : Int
  fundingPool : Int
  insuranceFund : Int
  feeTreasury : Int
  cumFundingIdx : Int
  oraclePrice : Int

/-- Genesis clearinghouse state with positive initial oracle price `p0 > 0`. -/
def Clearinghouse.genesis (n : Nat) (p0 : Int) : Clearinghouse n :=
  { accounts := fun _ => Account.zero
    vault := 0
    fundingPool := 0
    insuranceFund := 0
    feeTreasury := 0
    cumFundingIdx := 0
    oraclePrice := p0 }

/-- Update a single account in `accounts`. -/
def updateAccount {n : Nat} (accs : Fin n → Account) (u : Fin n) (a : Account) : Fin n → Account :=
  fun i => if i = u then a else accs i

/-- Unrealized mark-to-market PnL of account `u` at current `oraclePrice`. -/
def unrealizedPnL {n : Nat} (s : Clearinghouse n) (u : Fin n) : Int :=
  (s.accounts u).position * s.oraclePrice - (s.accounts u).entryNotional

/-- Unsettled cumulative funding owed to (positive) or by (negative) account `u`.
    Longs (`position > 0`) pay when `cumFundingIdx` increases; shorts receive. -/
def pendingFunding {n : Nat} (s : Clearinghouse n) (u : Fin n) : Int :=
  - (s.accounts u).position * (s.cumFundingIdx - (s.accounts u).lastFundingIdx)

/-- Total mark-to-market equity of account `u`. -/
def accountEquity {n : Nat} (s : Clearinghouse n) (u : Fin n) : Int :=
  (s.accounts u).collateral + unrealizedPnL s u + pendingFunding s u

/-- Clearinghouse instructions. -/
inductive Instruction (n : Nat) where
  | deposit (u : Fin n) (amount : Nat)
  | withdraw (u : Fin n) (amount : Nat)
  | trade (buyer seller : Fin n) (qty : Nat) (execPrice : Int) (fee : Nat)
  | updateFunding (deltaIdx : Int)
  | settleFunding (u : Fin n)
  | liquidate (victim liquidator : Fin n) (closeQty : Nat) (execPrice : Int) (liqBonus : Nat)
  | updateOracle (newPrice : Int)
  deriving Repr, DecidableEq

/-- Single-step state transition function. Returns `none` on guard violation. -/
def step {n : Nat} (s : Clearinghouse n) : Instruction n → Option (Clearinghouse n)
  | .deposit u amount =>
    let a := s.accounts u
    let a' := { a with collateral := a.collateral + (amount : Int) }
    some { s with
      accounts := updateAccount s.accounts u a'
      vault := s.vault + (amount : Int) }

  | .withdraw u amount =>
    let amt : Int := (amount : Int)
    if amt ≤ accountEquity s u ∧ amt ≤ s.vault then
      let a := s.accounts u
      let a' := { a with collateral := a.collateral - amt }
      some { s with
        accounts := updateAccount s.accounts u a'
        vault := s.vault - amt }
    else
      none

  | .trade buyer seller qty execPrice fee =>
    if buyer ≠ seller ∧ 0 < qty ∧ 0 < execPrice then
      let q : Int := (qty : Int)
      let f : Int := (fee : Int)
      let pfB := pendingFunding s buyer
      let pfS := pendingFunding s seller
      let ab := s.accounts buyer
      let as_ := s.accounts seller
      let ab' : Account := {
        collateral := ab.collateral + pfB - f
        position := ab.position + q
        entryNotional := ab.entryNotional + q * execPrice
        lastFundingIdx := s.cumFundingIdx }
      let as' : Account := {
        collateral := as_.collateral + pfS - f
        position := as_.position - q
        entryNotional := as_.entryNotional - q * execPrice
        lastFundingIdx := s.cumFundingIdx }
      some { s with
        accounts := updateAccount (updateAccount s.accounts buyer ab') seller as'
        fundingPool := s.fundingPool - (pfB + pfS)
        feeTreasury := s.feeTreasury + 2 * f }
    else
      none

  | .updateFunding deltaIdx =>
    some { s with cumFundingIdx := s.cumFundingIdx + deltaIdx }

  | .settleFunding u =>
    let pf := pendingFunding s u
    let a := s.accounts u
    let a' := { a with
      collateral := a.collateral + pf
      lastFundingIdx := s.cumFundingIdx }
    some { s with
      accounts := updateAccount s.accounts u a'
      fundingPool := s.fundingPool - pf }

  | .liquidate victim liquidator closeQty execPrice liqBonus =>
    let av := s.accounts victim
    let q : Int := (closeQty : Int)
    if victim ≠ liquidator ∧ 0 < closeQty ∧ 0 < execPrice ∧ q ≤ Int.natAbs av.position then
      let pfV := pendingFunding s victim
      let pfL := pendingFunding s liquidator
      let al := s.accounts liquidator
      let signedDelta : Int := if 0 < av.position then -q else q
      let rawColV : Int := av.collateral + pfV - (liqBonus : Int)
      let badDebt : Int := if rawColV < 0 then -rawColV else 0
      if badDebt ≤ s.insuranceFund then
        let av' : Account := {
          collateral := rawColV + badDebt
          position := av.position + signedDelta
          entryNotional := av.entryNotional + signedDelta * execPrice
          lastFundingIdx := s.cumFundingIdx }
        let al' : Account := {
          collateral := al.collateral + pfL + (liqBonus : Int)
          position := al.position - signedDelta
          entryNotional := al.entryNotional - signedDelta * execPrice
          lastFundingIdx := s.cumFundingIdx }
        some { s with
          accounts := updateAccount (updateAccount s.accounts victim av') liquidator al'
          fundingPool := s.fundingPool - (pfV + pfL)
          insuranceFund := s.insuranceFund - badDebt }
      else
        none
    else
      none

  | .updateOracle newPrice =>
    if 0 < newPrice then
      some { s with oraclePrice := newPrice }
    else
      none

/-- Multi-step trace execution. -/
def runTrace {n : Nat} (s : Clearinghouse n) : List (Instruction n) → Option (Clearinghouse n)
  | [] => some s
  | instr :: rest =>
    match step s instr with
    | none => none
    | some s' => runTrace s' rest

end SolanaPerpSolvency
