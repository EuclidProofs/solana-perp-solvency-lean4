/-
  SolanaPerpSolvency/Invariants.lean

  Formal verification of all clearinghouse solvency and accounting invariants:
    1. Vault Conservation (`vault_conservation`)
    2. Funding Pool Balance (`funding_pool_balance`)
    3. Zero-Sum Open Interest (`zero_sum_oi`)
    4. Zero-Sum Entry Notional (`zero_sum_entry_notional`)
    5. Zero-Sum Mark-to-Market Equity (`total_equity_eq_vault_minus_reserves`)
    6. Reserve & Vault Non-Negativity (`insurance_nonneg`, `fees_nonneg`, `vault_nonneg`)
    7. Liquidation Open-Interest Reduction (`liquidation_reduces_oi`)
    8. Master Multi-Step Reachability (`trace_preserves_invariants`)

  Pure Lean 4 (v4.36.0), zero external dependencies, zero `sorry`.
-/
import SolanaPerpSolvency.Model

namespace SolanaPerpSolvency

/-! ### Finite Sum Algebra over `Fin n → Int` -/

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_neg {n : Nat} (f : Fin n → Int) :
    sumFin (fun i => - f i) = - sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    omega

theorem sumFin_mul_const {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem sumFin_update {n : Nat} (f : Fin n → Int) (u : Fin n) (v : Int) :
    sumFin (fun i => if i = u then v else f i) = sumFin f - f u + v := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    simp only [sumFin]
    cases u using Fin.lastCases with
    | last =>
      have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i h => by
        have := congrArg Fin.val h; simp at this; omega
      have hleft : sumFin (fun i : Fin n => if i.castSucc = Fin.last n then v else f i.castSucc) =
          sumFin (fun i : Fin n => f i.castSucc) := by
        congr 1; funext i; simp [hne i]
      rw [hleft]
      simp
    | cast j =>
      have hne : Fin.last n ≠ j.castSucc := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hcast : ∀ i : Fin n, (i.castSucc = j.castSucc) ↔ (i = j) := fun i =>
        ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩
      have hleft : sumFin (fun i : Fin n => if i.castSucc = j.castSucc then v else f i.castSucc) =
          sumFin (fun i : Fin n => if i = j then v else f i.castSucc) := by
        congr 1; funext i; simp [hcast i]
      rw [hleft, ih (fun i => f i.castSucc) j]
      simp [hne]; omega

/-! ### Core Clearinghouse Invariants -/

/-- Master invariant bundle for a `Clearinghouse n`. -/
structure ValidState {n : Nat} (s : Clearinghouse n) : Prop where
  /-- Exact vault conservation: vault equals total settled collateral + funding pool + reserves. -/
  vault_conservation :
    s.vault = sumFin (fun u => (s.accounts u).collateral) + s.fundingPool + s.insuranceFund + s.feeTreasury
  /-- The funding pool equals the exact sum of all accounts' unsettled pending funding. -/
  funding_pool_balance :
    s.fundingPool = sumFin (fun u => pendingFunding s u)
  /-- Zero-sum open interest across all accounts. -/
  zero_sum_oi :
    sumFin (fun u => (s.accounts u).position) = 0
  /-- Zero-sum entry notional across all accounts. -/
  zero_sum_entry_notional :
    sumFin (fun u => (s.accounts u).entryNotional) = 0
  /-- Reserves and vault remain non-negative, and oracle price remains strictly positive. -/
  insurance_nonneg : 0 ≤ s.insuranceFund
  fees_nonneg : 0 ≤ s.feeTreasury
  vault_nonneg : 0 ≤ s.vault
  oracle_pos : 0 < s.oraclePrice

/-- Genesis state satisfies all invariants for any positive initial oracle price `0 < p0`. -/
theorem genesis_valid (n : Nat) {p0 : Int} (hp0 : 0 < p0) :
    ValidState (Clearinghouse.genesis n p0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Clearinghouse.genesis, Account.zero, sumFin_zero]
  · simp [Clearinghouse.genesis, Account.zero, pendingFunding, sumFin_zero]
  · simp [Clearinghouse.genesis, Account.zero, sumFin_zero]
  · simp [Clearinghouse.genesis, Account.zero, sumFin_zero]
  · simp [Clearinghouse.genesis]
  · simp [Clearinghouse.genesis]
  · simp [Clearinghouse.genesis]
  · simpa [Clearinghouse.genesis] using hp0

/-! ### Derived Solvency & Mark-to-Market Conservation Theorems -/

/-- **Zero-Sum Unrealized PnL:** For any valid state and ANY oracle price,
    total unrealized PnL across all accounts is identically zero. -/
theorem total_unrealized_pnl_zero {n : Nat} {s : Clearinghouse n} (hs : ValidState s) :
    sumFin (fun u => unrealizedPnL s u) = 0 := by
  unfold unrealizedPnL
  rw [sumFin_sub, sumFin_mul_const, hs.zero_sum_oi, hs.zero_sum_entry_notional]
  simp

/-- **Zero-Sum Mark-to-Market Equity:** For any valid state and ANY oracle price,
    total mark-to-market equity across all accounts equals `vault - insuranceFund - feeTreasury`
    (equivalently, `totalEquity + insuranceFund + feeTreasury = vault`). -/
theorem total_equity_eq_vault_minus_reserves {n : Nat} {s : Clearinghouse n} (hs : ValidState s) :
    sumFin (fun u => accountEquity s u) = s.vault - s.insuranceFund - s.feeTreasury := by
  unfold accountEquity
  rw [sumFin_add, sumFin_add, total_unrealized_pnl_zero hs, ← hs.funding_pool_balance]
  have hv := hs.vault_conservation
  omega

/-- When all accounts have settled funding (`fundingPool = 0`), total mark-to-market equity
    equals total settled collateral identically regardless of `oraclePrice`. -/
theorem total_equity_eq_total_collateral_when_settled {n : Nat} {s : Clearinghouse n}
    (hs : ValidState s) (hsettled : s.fundingPool = 0) :
    sumFin (fun u => accountEquity s u) = sumFin (fun u => (s.accounts u).collateral) := by
  rw [total_equity_eq_vault_minus_reserves hs, hs.vault_conservation, hsettled]
  omega

/-- If every account is solvent (`0 ≤ accountEquity s u`), then the vault covers
    all protocol reserves (`insuranceFund + feeTreasury ≤ vault`). -/
theorem solvent_implies_vault_covers_reserves {n : Nat} {s : Clearinghouse n}
    (hs : ValidState s) (hsolv : ∀ u, 0 ≤ accountEquity s u) :
    s.insuranceFund + s.feeTreasury ≤ s.vault := by
  have h0 : 0 ≤ sumFin (fun u => accountEquity s u) := sumFin_nonneg hsolv
  rw [total_equity_eq_vault_minus_reserves hs] at h0
  omega

/-! ### Step-by-Step Invariant Preservation -/

private theorem sumFin_updateAccount_field {n : Nat} (accs : Fin n → Account)
    (u : Fin n) (a : Account) (proj : Account → Int) :
    sumFin (fun i => proj (updateAccount accs u a i)) =
      sumFin (fun i => proj (accs i)) - proj (accs u) + proj a := by
  have hfun : (fun i => proj (updateAccount accs u a i)) =
      (fun i => if i = u then proj a else proj (accs i)) := by
    funext i; unfold updateAccount; split <;> rfl
  rw [hfun]
  exact sumFin_update (fun i => proj (accs i)) u (proj a)

private theorem sumFin_updateAccount_pending {n : Nat} (accs : Fin n → Account)
    (u : Fin n) (a : Account) (idx : Int) :
    sumFin (fun i => - (updateAccount accs u a i).position * (idx - (updateAccount accs u a i).lastFundingIdx)) =
      sumFin (fun i => - (accs i).position * (idx - (accs i).lastFundingIdx))
      - (- (accs u).position * (idx - (accs u).lastFundingIdx))
      + (- a.position * (idx - a.lastFundingIdx)) := by
  have hfun : (fun i => - (updateAccount accs u a i).position * (idx - (updateAccount accs u a i).lastFundingIdx)) =
      (fun i => if i = u then - a.position * (idx - a.lastFundingIdx)
                else - (accs i).position * (idx - (accs i).lastFundingIdx)) := by
    funext i; unfold updateAccount; split <;> rfl
  rw [hfun]
  exact sumFin_update (fun i => - (accs i).position * (idx - (accs i).lastFundingIdx)) u _

/-- **Single-Step Invariant Preservation Theorem:**
    Every valid instruction transition `step s instr = some s'` preserves all 8 invariants. -/
theorem step_preserves_invariants {n : Nat} {s s' : Clearinghouse n} {instr : Instruction n}
    (hs : ValidState s) (hstep : step s instr = some s') :
    ValidState s' := by
  cases instr with
  | deposit u amount =>
    dsimp only [step] at hstep
    injection hstep with hstep
    subst hstep
    refine ⟨?_, ?_, ?_, ?_, hs.insurance_nonneg, hs.fees_nonneg, ?_, hs.oracle_pos⟩
    · dsimp only
      rw [sumFin_updateAccount_field s.accounts u _ Account.collateral]
      dsimp only
      have hv := hs.vault_conservation
      omega
    · dsimp only [pendingFunding]
      rw [sumFin_updateAccount_pending s.accounts u _ s.cumFundingIdx]
      dsimp only
      have hfp := hs.funding_pool_balance
      unfold pendingFunding at hfp
      omega
    · dsimp only
      rw [sumFin_updateAccount_field s.accounts u _ Account.position]
      dsimp only
      have hoi := hs.zero_sum_oi
      omega
    · dsimp only
      rw [sumFin_updateAccount_field s.accounts u _ Account.entryNotional]
      dsimp only
      have hen := hs.zero_sum_entry_notional
      omega
    · dsimp only; have hv := hs.vault_nonneg; omega

  | withdraw u amount =>
    dsimp only [step] at hstep
    by_cases hguard : (amount : Int) ≤ accountEquity s u ∧ (amount : Int) ≤ s.vault
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hguard)] at hstep
      injection hstep with hstep
      subst hstep
      refine ⟨?_, ?_, ?_, ?_, hs.insurance_nonneg, hs.fees_nonneg, ?_, hs.oracle_pos⟩
      · dsimp only
        rw [sumFin_updateAccount_field s.accounts u _ Account.collateral]
        dsimp only
        have hv := hs.vault_conservation
        omega
      · dsimp only [pendingFunding]
        rw [sumFin_updateAccount_pending s.accounts u _ s.cumFundingIdx]
        dsimp only
        have hfp := hs.funding_pool_balance
        unfold pendingFunding at hfp
        omega
      · dsimp only
        rw [sumFin_updateAccount_field s.accounts u _ Account.position]
        dsimp only
        have hoi := hs.zero_sum_oi
        omega
      · dsimp only
        rw [sumFin_updateAccount_field s.accounts u _ Account.entryNotional]
        dsimp only
        have hen := hs.zero_sum_entry_notional
        omega
      · dsimp only; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hguard)] at hstep
      cases hstep

  | trade buyer seller qty execPrice fee =>
    dsimp only [step] at hstep
    by_cases hguard : buyer ≠ seller ∧ 0 < qty ∧ 0 < execPrice
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hguard)] at hstep
      injection hstep with hstep
      subst hstep
      have hne' : seller ≠ buyer := hguard.1.symm
      refine ⟨?_, ?_, ?_, ?_, hs.insurance_nonneg, ?_, hs.vault_nonneg, hs.oracle_pos⟩
      · dsimp only
        rw [sumFin_updateAccount_field _ seller _ Account.collateral,
            sumFin_updateAccount_field s.accounts buyer _ Account.collateral]
        dsimp only [updateAccount]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
        have hv := hs.vault_conservation
        omega
      · dsimp only [pendingFunding]
        rw [sumFin_updateAccount_pending _ seller _ s.cumFundingIdx,
            sumFin_updateAccount_pending s.accounts buyer _ s.cumFundingIdx]
        dsimp only [updateAccount]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
        have hfp := hs.funding_pool_balance
        unfold pendingFunding at hfp
        grind
      · dsimp only
        rw [sumFin_updateAccount_field _ seller _ Account.position,
            sumFin_updateAccount_field s.accounts buyer _ Account.position]
        dsimp only [updateAccount]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
        have hoi := hs.zero_sum_oi
        omega
      · dsimp only
        rw [sumFin_updateAccount_field _ seller _ Account.entryNotional,
            sumFin_updateAccount_field s.accounts buyer _ Account.entryNotional]
        dsimp only [updateAccount]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
        have hen := hs.zero_sum_entry_notional
        omega
      · dsimp only; have hf := hs.fees_nonneg; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hguard)] at hstep
      cases hstep

  | updateFunding deltaIdx =>
    dsimp only [step] at hstep
    injection hstep with hstep
    subst hstep
    refine ⟨hs.vault_conservation, ?_, hs.zero_sum_oi, hs.zero_sum_entry_notional,
            hs.insurance_nonneg, hs.fees_nonneg, hs.vault_nonneg, hs.oracle_pos⟩
    dsimp only [pendingFunding]
    have hsplit : (fun u => - (s.accounts u).position * (s.cumFundingIdx + deltaIdx - (s.accounts u).lastFundingIdx)) =
        (fun u => pendingFunding s u - (s.accounts u).position * deltaIdx) := by
      funext u; unfold pendingFunding; grind
    rw [hsplit, sumFin_sub, sumFin_mul_const, hs.zero_sum_oi, ← hs.funding_pool_balance]
    omega

  | settleFunding u =>
    dsimp only [step] at hstep
    injection hstep with hstep
    subst hstep
    refine ⟨?_, ?_, ?_, ?_, hs.insurance_nonneg, hs.fees_nonneg, hs.vault_nonneg, hs.oracle_pos⟩
    · dsimp only
      rw [sumFin_updateAccount_field s.accounts u _ Account.collateral]
      dsimp only
      have hv := hs.vault_conservation
      omega
    · dsimp only [pendingFunding]
      rw [sumFin_updateAccount_pending s.accounts u _ s.cumFundingIdx]
      dsimp only
      have hfp := hs.funding_pool_balance
      unfold pendingFunding at hfp
      grind
    · dsimp only
      rw [sumFin_updateAccount_field s.accounts u _ Account.position]
      dsimp only
      have hoi := hs.zero_sum_oi
      omega
    · dsimp only
      rw [sumFin_updateAccount_field s.accounts u _ Account.entryNotional]
      dsimp only
      have hen := hs.zero_sum_entry_notional
      omega

  | liquidate victim liquidator closeQty execPrice liqBonus =>
    dsimp only [step] at hstep
    by_cases hguard1 : victim ≠ liquidator ∧ 0 < closeQty ∧ 0 < execPrice ∧
        (closeQty : Int) ≤ Int.natAbs (s.accounts victim).position
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hguard1)] at hstep
      let rawColV : Int := (s.accounts victim).collateral + pendingFunding s victim - (liqBonus : Int)
      let badDebt : Int := if rawColV < 0 then -rawColV else 0
      by_cases hguard2 : badDebt ≤ s.insuranceFund
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hguard2)] at hstep
        injection hstep with hstep
        subst hstep
        have hne' : liquidator ≠ victim := hguard1.1.symm
        refine ⟨?_, ?_, ?_, ?_, ?_, hs.fees_nonneg, hs.vault_nonneg, hs.oracle_pos⟩
        · dsimp only
          rw [sumFin_updateAccount_field _ liquidator _ Account.collateral,
              sumFin_updateAccount_field s.accounts victim _ Account.collateral]
          dsimp only [updateAccount]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
          have hv := hs.vault_conservation
          omega
        · dsimp only [pendingFunding]
          rw [sumFin_updateAccount_pending _ liquidator _ s.cumFundingIdx,
              sumFin_updateAccount_pending s.accounts victim _ s.cumFundingIdx]
          dsimp only [updateAccount]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
          have hfp := hs.funding_pool_balance
          unfold pendingFunding at hfp
          grind
        · dsimp only
          rw [sumFin_updateAccount_field _ liquidator _ Account.position,
              sumFin_updateAccount_field s.accounts victim _ Account.position]
          dsimp only [updateAccount]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
          have hoi := hs.zero_sum_oi
          omega
        · dsimp only
          rw [sumFin_updateAccount_field _ liquidator _ Account.entryNotional,
              sumFin_updateAccount_field s.accounts victim _ Account.entryNotional]
          dsimp only [updateAccount]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne')]
          have hen := hs.zero_sum_entry_notional
          omega
        · dsimp only; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hguard2)] at hstep
        cases hstep
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hguard1)] at hstep
      cases hstep

  | updateOracle newPrice =>
    dsimp only [step] at hstep
    by_cases hp : 0 < newPrice
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hstep
      injection hstep with hstep
      subst hstep
      exact ⟨hs.vault_conservation, hs.funding_pool_balance, hs.zero_sum_oi,
             hs.zero_sum_entry_notional, hs.insurance_nonneg, hs.fees_nonneg,
             hs.vault_nonneg, hp⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at hstep
      cases hstep

/-- **Liquidation Open-Interest Reduction Theorem:**
    Every successful liquidation strictly decreases `|victim.position|`. -/
theorem liquidation_reduces_oi {n : Nat} {s s' : Clearinghouse n}
    {victim liquidator : Fin n} {closeQty : Nat} {execPrice : Int} {liqBonus : Nat}
    (hstep : step s (.liquidate victim liquidator closeQty execPrice liqBonus) = some s') :
    Int.natAbs (s'.accounts victim).position < Int.natAbs (s.accounts victim).position := by
  dsimp only [step] at hstep
  by_cases hguard1 : victim ≠ liquidator ∧ 0 < closeQty ∧ 0 < execPrice ∧
      (closeQty : Int) ≤ Int.natAbs (s.accounts victim).position
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hguard1)] at hstep
    let rawColV : Int := (s.accounts victim).collateral + pendingFunding s victim - (liqBonus : Int)
    let badDebt : Int := if rawColV < 0 then -rawColV else 0
    by_cases hguard2 : badDebt ≤ s.insuranceFund
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hguard2)] at hstep
      injection hstep with hstep
      subst hstep
      dsimp only [updateAccount]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hguard1.1)]
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      dsimp only
      rcases hguard1 with ⟨_, hq, _, hqle⟩
      by_cases hpos : 0 < (s.accounts victim).position
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hguard2)] at hstep
      cases hstep
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hguard1)] at hstep
    cases hstep

/-- **Master Multi-Step Reachability Theorem:**
    Any arbitrarily long trace `List (Instruction n)` executed from a valid state
    (in particular, from `Clearinghouse.genesis`) preserves all solvency invariants. -/
theorem trace_preserves_invariants {n : Nat} {s s' : Clearinghouse n}
    (trace : List (Instruction n))
    (hs : ValidState s) (hrun : runTrace s trace = some s') :
    ValidState s' := by
  induction trace generalizing s with
  | nil =>
    simp only [runTrace, Option.some.injEq] at hrun
    subst hrun
    exact hs
  | cons instr rest ih =>
    simp only [runTrace] at hrun
    cases hstep : step s instr with
    | none => rw [hstep] at hrun; cases hrun
    | some s1 =>
      rw [hstep] at hrun
      exact ih (step_preserves_invariants hs hstep) hrun

/-- Reachability from `Clearinghouse.genesis`: any valid trace from genesis preserves
    vault conservation, zero-sum OI, zero-sum mark-to-market equity, and non-negative reserves. -/
theorem genesis_trace_valid {n : Nat} {p0 : Int} (hp0 : 0 < p0)
    (trace : List (Instruction n)) {s' : Clearinghouse n}
    (hrun : runTrace (Clearinghouse.genesis n p0) trace = some s') :
    ValidState s' :=
  trace_preserves_invariants trace (genesis_valid n hp0) hrun

end SolanaPerpSolvency
