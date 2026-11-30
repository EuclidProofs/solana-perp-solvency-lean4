<div align="center">

# Formal Verification of a Perpetual DEX Clearinghouse & Solvency Engine in Pure Lean 4

**Euclids Formal Assurance · Euclids Math Research**  
[`github.com/EuclidProofs`](https://github.com/EuclidProofs) · `@Euclids`

| Toolchain | Formalization | Verification Status | Axioms |
| :--- | :--- | :--- | :--- |
| Lean `4.36.0` (Pure Core, no Mathlib) | `SolanaPerpSolvency/` (780 lines, 4 files) | **18 / 18 Theorems Proved** (Zero `sorry`) | Standard Lean 4 only |

</div>

---

## Abstract

We present a self-contained, dependency-free Lean 4 formalization of a fixed-point integer Perpetual DEX Clearinghouse modeled after Solana on-chain perpetual futures clearinghouses. The specification models $n$ trader margin accounts, an SPL-style global collateral vault, an exact unsettled funding pool, an insurance fund, a protocol fee treasury, a cumulative funding index, and an external oracle price across seven executable instructions: `deposit`, `withdraw`, `trade`, `updateFunding`, `settleFunding`, `liquidate`, and `updateOracle`.

We formally prove **18 kernel-checked theorems** establishing that an 8-part master invariant bundle (`ValidState`) — including exact vault conservation, exact funding-pool balance, zero-sum open interest, zero-sum entry notional, and reserve/vault non-negativity — is preserved across **arbitrary-length instruction traces from genesis** (`genesis_trace_valid`). As immediate consequences, we prove that total unrealized PnL is identically zero regardless of oracle price, total mark-to-market trader equity equals $\mathrm{vault} - \mathrm{insuranceFund} - \mathrm{feeTreasury}$ (`total_equity_eq_vault_minus_reserves`), and every valid liquidation strictly reduces the victim's open interest (`liquidation_reduces_oi`). Finally, we prove non-vacuity via an executable **9-step multi-trader lifecycle witness** (`realistic_trace_succeeds`) and demonstrate bug detection via an explicit **3-step adversarial exploit** (`unsafeWithdraw_exploit`) showing that omitting the withdrawal margin/vault guard enables unbacked vault drainage (`vault = -100`), whereas the verified clearinghouse rejects it.

---

## 1. Formal Clearinghouse Model & Instructions

### 1.1 Global State (`SolanaPerpSolvency/Model.lean`)

Over $n$ accounts indexed by $u \in \mathrm{Fin}\,n$, each account $a_u = (c_u, q_u, e_u, \iota_u) \in \mathbb{Z}^4$ records settled collateral $c_u$, signed position $q_u$ (long $> 0$, short $< 0$), signed entry notional $e_u$, and last-settled funding index $\iota_u$. A global clearinghouse state $s$ tracks:

$$
s = \bigl(\{a_u\}_{u \in \mathrm{Fin}\,n},\; V,\; F,\; I,\; T,\; \mathcal{I},\; P\bigr),
$$

where $V$ is the global `vault`, $F$ is `fundingPool`, $I$ is `insuranceFund`, $T$ is `feeTreasury`, $\mathcal{I}$ is `cumFundingIdx`, and $P$ is `oraclePrice`. Per-account unrealized PnL, pending funding, and mark-to-market equity are defined in exact integer arithmetic by:

$$
\mathrm{uPnL}(s, u) = q_u \cdot P - e_u, \qquad
\mathrm{pFund}(s, u) = -q_u \cdot (\mathcal{I} - \iota_u), \qquad
\mathrm{Eq}(s, u) = c_u + \mathrm{uPnL}(s, u) + \mathrm{pFund}(s, u).
$$

### 1.2 Executable Instruction Set

The transition function `step : Clearinghouse n → Instruction n → Option (Clearinghouse n)` returns `none` on any guard violation across seven instructions:

| Instruction | Guards Enforced | State Effect |
| :--- | :--- | :--- |
| `deposit u amount` | `amount : Nat` | Credits `collateral` and `vault` by $+\mathrm{amount}$ |
| `withdraw u amount` | $\mathrm{amount} \le \mathrm{Eq}(s, u) \land \mathrm{amount} \le V$ | Debits `collateral` and `vault` by $-\mathrm{amount}$ |
| `trade buyer seller qty execPrice fee` | $\mathrm{buyer} \ne \mathrm{seller} \land \mathrm{qty} > 0 \land \mathrm{execPrice} > 0$ | Auto-settles pending funding for both legs; transfers $\pm\mathrm{qty}$ and $\pm\mathrm{qty}\cdot\mathrm{execPrice}$; routes $2\cdot\mathrm{fee}$ to `feeTreasury` |
| `updateFunding deltaIdx` | Unconditional | Advances `cumFundingIdx` by $+\mathrm{deltaIdx}$ (zero-sum across book) |
| `settleFunding u` | Unconditional | Realizes $\mathrm{pFund}(s, u)$ into $c_u$, updates $\iota_u \leftarrow \mathcal{I}$, adjusts `fundingPool` |
| `liquidate victim liquidator closeQty execPrice liqBonus` | $\mathrm{victim} \ne \mathrm{liquidator} \land 0 < \mathrm{closeQty} \le |q_{\mathrm{victim}}| \land \mathrm{execPrice} > 0 \land \mathrm{badDebt} \le I$ | Auto-settles both legs; reduces victim position toward $0$; transfers `liqBonus` to liquidator; covers any negative post-bonus collateral from `insuranceFund` |
| `updateOracle newPrice` | $\mathrm{newPrice} > 0$ | Updates mark price $P \leftarrow \mathrm{newPrice}$ |

---

## 2. Main Solvency & Conservation Theorems

### 2.1 The 8-Part Master Invariant Bundle (`ValidState`)

Formalized in [`SolanaPerpSolvency/Invariants.lean`](SolanaPerpSolvency/Invariants.lean), `ValidState s` asserts:

$$
\begin{aligned}
\text{(1) Vault Conservation:} &\quad V = \sum_{u} c_u + F + I + T, \\
\text{(2) Funding Pool Balance:} &\quad F = \sum_{u} \mathrm{pFund}(s, u), \\
\text{(3) Zero-Sum Open Interest:} &\quad \sum_{u} q_u = 0, \\
\text{(4) Zero-Sum Entry Notional:} &\quad \sum_{u} e_u = 0, \\
\text{(5)–(8) Non-Negativity \& Oracle Positivity:} &\quad I \ge 0,\quad T \ge 0,\quad V \ge 0,\quad P > 0.
\end{aligned}
$$

```lean
structure ValidState {n : Nat} (s : Clearinghouse n) : Prop where
  vault_conservation :
    s.vault = sumFin (fun u => (s.accounts u).collateral) + s.fundingPool + s.insuranceFund + s.feeTreasury
  funding_pool_balance :
    s.fundingPool = sumFin (fun u => pendingFunding s u)
  zero_sum_oi :
    sumFin (fun u => (s.accounts u).position) = 0
  zero_sum_entry_notional :
    sumFin (fun u => (s.accounts u).entryNotional) = 0
  insurance_nonneg : 0 ≤ s.insuranceFund
  fees_nonneg : 0 ≤ s.feeTreasury
  vault_nonneg : 0 ≤ s.vault
  oracle_pos : 0 < s.oraclePrice
```

### 2.2 Exported Theorems (18 Kernel-Checked)

**Theorem 2.1 (Genesis Validity — `genesis_valid`).**  
For every $n \in \mathbb{N}$ and $p_0 > 0$, `ValidState (Clearinghouse.genesis n p0)` holds.

**Theorem 2.2 (Oracle-Independent Zero-Sum Unrealized PnL — `total_unrealized_pnl_zero`).**  
For any `ValidState s`, regardless of oracle price $P$:

$$
\sum_{u \in \mathrm{Fin}\,n} \mathrm{uPnL}(s, u) = \left(\sum_u q_u\right) P - \sum_u e_u = 0.
$$

**Theorem 2.3 (Global Mark-to-Market Solvency — `total_equity_eq_vault_minus_reserves`, `total_equity_eq_total_collateral_when_settled`, `solvent_implies_vault_covers_reserves`).**  
For any `ValidState s`:

$$
\sum_{u \in \mathrm{Fin}\,n} \mathrm{Eq}(s, u) = V - I - T.
$$

When all funding is settled ($F = 0$), $\sum_u \mathrm{Eq}(s, u) = \sum_u c_u$. Moreover, if every trader has non-negative equity ($\forall u,\, \mathrm{Eq}(s, u) \ge 0$), then the vault strictly covers all protocol reserves: $I + T \le V$.

**Theorem 2.4 (Single-Step & Arbitrary-Trace Inductive Preservation — `step_preserves_invariants`, `trace_preserves_invariants`, `genesis_trace_valid`).**  
For every instruction $i$ and every finite instruction trace $\vec{t} \in \mathrm{List}(\mathrm{Instruction}\,n)$:

$$
\mathrm{ValidState}(s) \land \mathrm{step}(s, i) = \mathrm{some}\,s' \implies \mathrm{ValidState}(s'),
$$

$$
p_0 > 0 \land \mathrm{runTrace}(\mathrm{genesis}(n, p_0), \vec{t}) = \mathrm{some}\,s' \implies \mathrm{ValidState}(s').
$$

**Theorem 2.5 (Liquidation Open-Interest Reduction — `liquidation_reduces_oi`).**  
Whenever a liquidation step succeeds, the victim's absolute position strictly decreases:

$$
\mathrm{natAbs}(q'_{\mathrm{victim}}) < \mathrm{natAbs}(q_{\mathrm{victim}}).
$$

**Auxiliary Finite-Sum Algebra (7 Exported Lemmas):**  
`sumFin_zero`, `sumFin_add`, `sumFin_sub`, `sumFin_neg`, `sumFin_mul_const`, `sumFin_nonneg`, `sumFin_update` — self-contained exact integer summation algebra over `Fin n → Int`.

**Executable Witnesses (2 Exported Theorems in `SolanaPerpSolvency/Adversarial.lean`):**  
`realistic_trace_succeeds` and `unsafeWithdraw_exploit` (detailed below).

---

## 3. Proof Architecture & Adversarial Exploit Counterexample

1. **Exact Funding-Pool Accounting:** Rather than approximating funding conservation, `fundingPool` explicitly tracks $\sum_u \mathrm{pFund}(s, u)$. Under `updateFunding deltaIdx`, the sum of pending funding changes by $-\bigl(\sum_u q_u\bigr)\cdot\mathrm{deltaIdx} = 0$ via `zero_sum_oi`, keeping `funding_pool_balance` and `vault_conservation` invariant without touching individual accounts ($O(1)$ global update).
2. **Non-Vacuity Witness (`realistic_trace_succeeds`):** Executes a concrete 9-step 3-trader trace from genesis ($P_0 = 100$): Alice deposits `1000`, Bob deposits `1000`, Liquidator deposits `2000`, Alice buys `10` from Bob at `100` (fee `5` each), oracle drops to `85`, funding index increments by `+2`, Bob settles funding, Liquidator partially liquidates `4` of Alice's long at `85` (`liqBonus = 10`), and Bob withdraws `500`. Kernel evaluation proves the trace succeeds (`runTrace = some sFinal`), preserves `ValidState sFinal`, and terminates at `vault = 3500`, `feeTreasury = 10`, and positions `(6, -10, 4)`.
3. **Adversarial Exploit Counterexample (`unsafeWithdraw_exploit`):** Defines `unsafeWithdraw`, modeling an unchecked SPL vault transfer bug that omits the guard `amt ≤ accountEquity s u ∧ amt ≤ s.vault`. In just 3 steps from genesis (`deposit 0 100`, `deposit 1 500`, `unsafeWithdraw 0 700`), an attacker with `100` collateral drains the entire `600` vault and creates unbacked insolvency:
   - `s2.vault = -100 < 0`
   - `accountEquity s2 0 = -600 < 0`
   - `¬ ValidState s2`
   
   Simultaneously, the theorem proves `step s1 (.withdraw 0 700) = none`, certifying that the verified clearinghouse rejects the exact exploit.

---

## 4. Kernel Verification & `#print axioms` Audit

All 18 exported theorems across `SolanaPerpSolvency.Invariants` (16) and `SolanaPerpSolvency.Adversarial` (2) were independently audited via `lake clean && lake build`, source scan, and `#print axioms`:

| Metric | Result |
| :--- | :--- |
| Clean Build (`lake clean && lake build`) | **Passed** (10/10 jobs, exit code `0`, zero warnings) |
| Lines of Pure Lean 4 | **780 lines** across 4 `.lean` files (zero Mathlib / external dependencies) |
| `sorry` / `admit` / `axiom` / `unsafe` / `native_decide` | **0 occurrences** |
| `[propext]` (1 theorem) | `sumFin_zero` |
| `[propext, Quot.sound]` (6 theorems) | `sumFin_add`, `sumFin_sub`, `sumFin_neg`, `sumFin_update`, `liquidation_reduces_oi`, `unsafeWithdraw_exploit` |
| `[propext, Classical.choice, Quot.sound]` (11 theorems) | `sumFin_mul_const`, `sumFin_nonneg`, `genesis_valid`, `total_unrealized_pnl_zero`, `total_equity_eq_vault_minus_reserves`, `total_equity_eq_total_collateral_when_settled`, `solvent_implies_vault_covers_reserves`, `step_preserves_invariants`, `trace_preserves_invariants`, `genesis_trace_valid`, `realistic_trace_succeeds` |

---

## 5. Rust $\leftrightarrow$ Lean 4 Executable Differential Fuzzer

To bridge the formally proved Lean 4 specification (`SolanaPerpSolvency.step`) directly to an executable Rust clearinghouse implementation, this repository includes:

1. **Compiled Lean 4 Reference Oracle (`perp-oracle`):** [`SolanaPerpSolvency/OracleCLI.lean`](SolanaPerpSolvency/OracleCLI.lean) exposes the exact proved `SolanaPerpSolvency.step` transition function over `Fin 4` accounts via a fast, line-flushed `stdin`/`stdout` protocol (built automatically by `lake build` at `.lake/build/bin/perp-oracle`).
2. **Zero-Dependency Rust Engine & Differential Fuzzer (`rust-engine/`):** [`rust-engine/src/lib.rs`](rust-engine/src/lib.rs) implements an idiomatic fixed-point `i128` Solana-style `Clearinghouse` over all 7 instructions, and [`rust-engine/tests/differential_fuzz.rs`](rust-engine/tests/differential_fuzz.rs) streams randomized instruction traces against `perp-oracle`:

| Differential Test | Result | Summary |
| :--- | :---: | :--- |
| `diff_fuzz_100k_steps_matches_lean_oracle` | **PASS** | **100,000 randomized steps** (200 episodes $\times$ 500 steps; `81,470 OK` + `18,530 ERR`) — **0 divergences** in `~0.55s` ($\sim 180{,}000$ steps/sec) |
| `diff_fuzz_catches_omitted_margin_guard` | **PASS** | Injects `BugMode::OmitWithdrawMarginGuard` — Lean oracle catches the exact first diverging unsafe withdrawal at **step 8** (`ERR` vs. buggy `OK`) |
| `diff_fuzz_catches_1_lamport_fee_leak` | **PASS** | Injects `BugMode::FeeRoundingLeak1Lamport` — Lean oracle catches the 1-lamport fee treasury discrepancy at **step 3** (`feeTreasury = 36` vs. `35`) |

---

## 6. Reproducibility

Requires [elan / Lean 4](https://lean-lang.org/) (`leanprover/lean4:v4.36.0`) and Rust (`cargo`):

```bash
# 1. Build all 18 Lean 4 proofs and the `perp-oracle` reference binary
lake clean && lake build

# 2. Run the 100,000-step Rust ↔ Lean 4 differential fuzzer + bug-detection tests
cd rust-engine && cargo test --release -- --nocapture
```

To audit axioms directly in Lean:

```bash
lake env lean --stdin <<'EOF'
import SolanaPerpSolvency
#print axioms SolanaPerpSolvency.genesis_trace_valid
#print axioms SolanaPerpSolvency.total_equity_eq_vault_minus_reserves
#print axioms SolanaPerpSolvency.liquidation_reduces_oi
#print axioms SolanaPerpSolvency.realistic_trace_succeeds
#print axioms SolanaPerpSolvency.unsafeWithdraw_exploit
EOF
```

---

## 7. Scope & Formal Assurance Notes

- **Verified Scope:** Exact fixed-point integer accounting, vault conservation, zero-sum open interest and entry notional, funding-pool conservation, bad-debt absorption by the insurance fund, strict liquidation open-interest reduction, and arbitrary-length trace reachability for the abstract clearinghouse state machine.
- **Out of Scope (Implementation-Level Boundary):** Rust/Anchor Solana runtime account-deserialization constraints, compute-unit limits, cross-program invocation (CPI) signer checks, and fixed-point rounding dust in division-based pro-rata ADL socialization (the model uses exact integer arithmetic without truncation). Bridging this verified state machine to an on-chain Anchor/Rust implementation requires refining each Rust instruction handler against `SolanaPerpSolvency.step`.
