/-
  SolanaPerpSolvency/Adversarial.lean

  1. Non-Vacuity Witness: an explicit 9-step realistic trading lifecycle
     (deposits → trade → oracle move → funding update → funding settlement →
     liquidation → withdrawal) that executes cleanly (`runTrace ≠ none`) and
     satisfies every clearinghouse invariant.
  2. Bug-Detection Counterexample: an `unsafeWithdraw` omitting the margin guard
     admits an explicit 3-step adversarial exploit that drains the clearinghouse
     vault and creates unbacked insolvency — proving the verified guard is essential.

  Pure Lean 4 (v4.36.0), zero external dependencies, zero `sorry`.
-/
import SolanaPerpSolvency.Invariants

namespace SolanaPerpSolvency

/-! ### Part 1: Non-Vacuity Witness (Realistic 9-Step Trading Lifecycle) -/

/-- A 3-trader lifecycle trace on `Fin 3` (`0` = Alice, `1` = Bob, `2` = Liquidator):
    1. Alice deposits 1000
    2. Bob deposits 1000
    3. Liquidator deposits 2000
    4. Alice buys 10 units from Bob at price 100 (fee 5 each → feeTreasury = 10)
    5. Oracle drops from 100 to 85 (Alice loses 150 unrealized, Bob gains 150)
    6. Funding index updates by +2 (Alice owes 20 pending, Bob owed +20)
    7. Bob settles funding (+20 realized into Bob's collateral)
    8. Liquidator partially liquidates 4 units of Alice's long at price 85 (liqBonus = 10)
    9. Bob withdraws 500 (guarded by free-margin & vault checks) -/
def realisticTrace : List (Instruction 3) :=
  [ .deposit 0 1000
  , .deposit 1 1000
  , .deposit 2 2000
  , .trade 0 1 10 100 5
  , .updateOracle 85
  , .updateFunding 2
  , .settleFunding 1
  , .liquidate 0 2 4 85 10
  , .withdraw 1 500 ]

/-- **Non-Vacuity Witness Theorem:** The 9-step `realisticTrace` succeeds from genesis
    (`p0 = 100`), reaches a concrete state `sFinal`, preserves all invariants,
    reduces Alice's position from `10` to `6`, and leaves exact vault = 3500. -/
theorem realistic_trace_succeeds :
    ∃ sFinal : Clearinghouse 3,
      runTrace (Clearinghouse.genesis 3 100) realisticTrace = some sFinal ∧
      ValidState sFinal ∧
      sFinal.vault = 3500 ∧
      sFinal.feeTreasury = 10 ∧
      (sFinal.accounts 0).position = 6 ∧
      (sFinal.accounts 1).position = -10 ∧
      (sFinal.accounts 2).position = 4 := by
  cases hrun : runTrace (Clearinghouse.genesis 3 100) realisticTrace with
  | none =>
    exfalso
    have hne : (runTrace (Clearinghouse.genesis 3 100) realisticTrace).isSome = true := by
      decide
    rw [hrun] at hne
    cases hne
  | some sFinal =>
    refine ⟨sFinal, rfl, genesis_trace_valid (by omega) realisticTrace hrun, ?_, ?_, ?_, ?_, ?_⟩
    · have h : (runTrace (Clearinghouse.genesis 3 100) realisticTrace).map Clearinghouse.vault = some 3500 := by
        decide
      rw [hrun] at h; simpa using h
    · have h : (runTrace (Clearinghouse.genesis 3 100) realisticTrace).map Clearinghouse.feeTreasury = some 10 := by
        decide
      rw [hrun] at h; simpa using h
    · have h : (runTrace (Clearinghouse.genesis 3 100) realisticTrace).map (fun s => (s.accounts 0).position) = some 6 := by
        decide
      rw [hrun] at h; simpa using h
    · have h : (runTrace (Clearinghouse.genesis 3 100) realisticTrace).map (fun s => (s.accounts 1).position) = some (-10) := by
        decide
      rw [hrun] at h; simpa using h
    · have h : (runTrace (Clearinghouse.genesis 3 100) realisticTrace).map (fun s => (s.accounts 2).position) = some 4 := by
        decide
      rw [hrun] at h; simpa using h

/-! ### Part 2: Bug-Detection Counterexample (`unsafeWithdraw` Exploit) -/

/-- A buggy withdrawal instruction that omits the free-margin & vault guard
    (modeling an unchecked SPL token vault transfer bug). -/
def unsafeWithdraw {n : Nat} (s : Clearinghouse n) (u : Fin n) (amount : Nat) : Clearinghouse n :=
  let amt : Int := (amount : Int)
  let a := s.accounts u
  let a' := { a with collateral := a.collateral - amt }
  { s with
    accounts := updateAccount s.accounts u a'
    vault := s.vault - amt }

/-- **Adversarial Exploit Theorem (Why the Margin Guard Is Essential):**
    In 3 steps from genesis (`deposit 0 100`, `deposit 1 500`, `unsafeWithdraw 0 700`),
    an attacker (trader 0) with only 100 collateral drains the entire 600 vault and
    creates unbacked insolvency: `vault = -100 < 0` and `accountEquity 0 = -600 < 0`,
    violating `ValidState` (`vault_nonneg`). By contrast, the verified `step (.withdraw 0 700)`
    rejects the exploit (`none`). -/
theorem unsafeWithdraw_exploit :
    ∃ s1 s2 : Clearinghouse 2,
      runTrace (Clearinghouse.genesis 2 100) [.deposit 0 100, .deposit 1 500] = some s1 ∧
      s2 = unsafeWithdraw s1 0 700 ∧
      step s1 (.withdraw 0 700) = none ∧
      s2.vault < 0 ∧
      accountEquity s2 0 < 0 ∧
      ¬ ValidState s2 := by
  cases hrun : runTrace (Clearinghouse.genesis 2 100) [.deposit 0 100, .deposit 1 500] with
  | none =>
    exfalso
    have hne : (runTrace (Clearinghouse.genesis 2 100) [.deposit 0 100, .deposit 1 500]).isSome = true := by
      decide
    rw [hrun] at hne; cases hne
  | some s1 =>
    refine ⟨s1, unsafeWithdraw s1 0 700, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · have h : (runTrace (Clearinghouse.genesis 2 100) [.deposit 0 100, .deposit 1 500]).bind
          (fun s => step s (.withdraw 0 700)) = none := by
        decide
      rw [hrun] at h; simpa using h
    · have h : (runTrace (Clearinghouse.genesis 2 100) [.deposit 0 100, .deposit 1 500]).map
          (fun s => (unsafeWithdraw s 0 700).vault) = some (-100) := by
        decide
      rw [hrun] at h
      have hv : (unsafeWithdraw s1 0 700).vault = -100 := by simpa using h
      omega
    · have h : (runTrace (Clearinghouse.genesis 2 100) [.deposit 0 100, .deposit 1 500]).map
          (fun s => accountEquity (unsafeWithdraw s 0 700) 0) = some (-600) := by
        decide
      rw [hrun] at h
      have heq : accountEquity (unsafeWithdraw s1 0 700) 0 = -600 := by simpa using h
      omega
    · intro hvalid
      have h : (runTrace (Clearinghouse.genesis 2 100) [.deposit 0 100, .deposit 1 500]).map
          (fun s => (unsafeWithdraw s 0 700).vault) = some (-100) := by
        decide
      rw [hrun] at h
      have hv : (unsafeWithdraw s1 0 700).vault = -100 := by simpa using h
      have hnn := hvalid.vault_nonneg
      omega

end SolanaPerpSolvency
