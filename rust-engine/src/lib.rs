//! Idiomatic fixed-point `i128` Solana-style Perpetual DEX Clearinghouse.
//!
//! Mirrors the formally verified Lean 4 specification in `SolanaPerpSolvency/Model.lean`
//! with zero external dependencies, plus an injectable `BugMode` enum to demonstrate
//! automated bug detection against the proved Lean 4 differential oracle (`perp-oracle`).

pub const NUM_TRADERS: usize = 4;

/// Optional fault-injection mode for demonstrating differential-oracle bug detection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BugMode {
    /// Faithful implementation matching the proved Lean 4 specification.
    None,
    /// Omits the withdrawal free-margin & vault guard (`amt <= equity && amt <= vault`).
    OmitWithdrawMarginGuard,
    /// Introduces a 1-lamport fee-accounting leak on every trade with `fee > 0`.
    FeeRoundingLeak1Lamport,
}

/// Per-trader margin account state (exact fixed-point integer units).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Account {
    pub collateral: i128,
    pub position: i128,
    pub entry_notional: i128,
    pub last_funding_idx: i128,
}

/// Global perpetuals clearinghouse state over `NUM_TRADERS` accounts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Clearinghouse {
    pub accounts: [Account; NUM_TRADERS],
    pub vault: i128,
    pub funding_pool: i128,
    pub insurance_fund: i128,
    pub fee_treasury: i128,
    pub cum_funding_idx: i128,
    pub oracle_price: i128,
}

/// Executable clearinghouse instructions matching `SolanaPerpSolvency.Instruction`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Instruction {
    Deposit {
        u: usize,
        amount: u64,
    },
    Withdraw {
        u: usize,
        amount: u64,
    },
    Trade {
        buyer: usize,
        seller: usize,
        qty: u64,
        exec_price: i128,
        fee: u64,
    },
    UpdateFunding {
        delta_idx: i128,
    },
    SettleFunding {
        u: usize,
    },
    Liquidate {
        victim: usize,
        liquidator: usize,
        close_qty: u64,
        exec_price: i128,
        liq_bonus: u64,
    },
    UpdateOracle {
        new_price: i128,
    },
}

impl Instruction {
    /// Serialize into the line-based wire command accepted by `perp-oracle`.
    pub fn to_wire_command(&self) -> String {
        match *self {
            Instruction::Deposit { u, amount } => format!("DEPOSIT {u} {amount}"),
            Instruction::Withdraw { u, amount } => format!("WITHDRAW {u} {amount}"),
            Instruction::Trade {
                buyer,
                seller,
                qty,
                exec_price,
                fee,
            } => format!("TRADE {buyer} {seller} {qty} {exec_price} {fee}"),
            Instruction::UpdateFunding { delta_idx } => format!("UPDATE_FUNDING {delta_idx}"),
            Instruction::SettleFunding { u } => format!("SETTLE_FUNDING {u}"),
            Instruction::Liquidate {
                victim,
                liquidator,
                close_qty,
                exec_price,
                liq_bonus,
            } => format!("LIQUIDATE {victim} {liquidator} {close_qty} {exec_price} {liq_bonus}"),
            Instruction::UpdateOracle { new_price } => format!("UPDATE_ORACLE {new_price}"),
        }
    }
}

impl Clearinghouse {
    /// Construct a fresh genesis clearinghouse with positive initial oracle price.
    pub fn genesis(oracle_price: i128) -> Option<Self> {
        if oracle_price <= 0 {
            return None;
        }
        Some(Self {
            accounts: [Account::default(); NUM_TRADERS],
            vault: 0,
            funding_pool: 0,
            insurance_fund: 0,
            fee_treasury: 0,
            cum_funding_idx: 0,
            oracle_price,
        })
    }

    #[inline]
    pub fn unrealized_pnl(&self, u: usize) -> i128 {
        let a = self.accounts[u];
        a.position * self.oracle_price - a.entry_notional
    }

    #[inline]
    pub fn pending_funding(&self, u: usize) -> i128 {
        let a = self.accounts[u];
        -a.position * (self.cum_funding_idx - a.last_funding_idx)
    }

    #[inline]
    pub fn account_equity(&self, u: usize) -> i128 {
        self.accounts[u].collateral + self.unrealized_pnl(u) + self.pending_funding(u)
    }

    /// Execute one instruction under the specified `BugMode`.
    /// Returns `Some(next_state)` on success or `None` on guard rejection.
    pub fn step(&self, instr: Instruction, bug_mode: BugMode) -> Option<Self> {
        match instr {
            Instruction::Deposit { u, amount } => {
                if u >= NUM_TRADERS {
                    return None;
                }
                let mut next = self.clone();
                let amt = amount as i128;
                next.accounts[u].collateral += amt;
                next.vault += amt;
                Some(next)
            }

            Instruction::Withdraw { u, amount } => {
                if u >= NUM_TRADERS {
                    return None;
                }
                let amt = amount as i128;
                let guard_ok = match bug_mode {
                    BugMode::OmitWithdrawMarginGuard => true,
                    _ => amt <= self.account_equity(u) && amt <= self.vault,
                };
                if !guard_ok {
                    return None;
                }
                let mut next = self.clone();
                next.accounts[u].collateral -= amt;
                next.vault -= amt;
                Some(next)
            }

            Instruction::Trade {
                buyer,
                seller,
                qty,
                exec_price,
                fee,
            } => {
                if buyer >= NUM_TRADERS
                    || seller >= NUM_TRADERS
                    || buyer == seller
                    || qty == 0
                    || exec_price <= 0
                {
                    return None;
                }
                let q = qty as i128;
                let f = fee as i128;
                let pf_b = self.pending_funding(buyer);
                let pf_s = self.pending_funding(seller);
                let mut next = self.clone();

                next.accounts[buyer].collateral += pf_b - f;
                next.accounts[buyer].position += q;
                next.accounts[buyer].entry_notional += q * exec_price;
                next.accounts[buyer].last_funding_idx = self.cum_funding_idx;

                next.accounts[seller].collateral += pf_s - f;
                next.accounts[seller].position -= q;
                next.accounts[seller].entry_notional -= q * exec_price;
                next.accounts[seller].last_funding_idx = self.cum_funding_idx;

                next.funding_pool -= pf_b + pf_s;
                let fee_credit = match bug_mode {
                    BugMode::FeeRoundingLeak1Lamport if fee > 0 => 2 * f - 1,
                    _ => 2 * f,
                };
                next.fee_treasury += fee_credit;
                Some(next)
            }

            Instruction::UpdateFunding { delta_idx } => {
                let mut next = self.clone();
                next.cum_funding_idx += delta_idx;
                Some(next)
            }

            Instruction::SettleFunding { u } => {
                if u >= NUM_TRADERS {
                    return None;
                }
                let pf = self.pending_funding(u);
                let mut next = self.clone();
                next.accounts[u].collateral += pf;
                next.accounts[u].last_funding_idx = self.cum_funding_idx;
                next.funding_pool -= pf;
                Some(next)
            }

            Instruction::Liquidate {
                victim,
                liquidator,
                close_qty,
                exec_price,
                liq_bonus,
            } => {
                if victim >= NUM_TRADERS
                    || liquidator >= NUM_TRADERS
                    || victim == liquidator
                    || close_qty == 0
                    || exec_price <= 0
                {
                    return None;
                }
                let av = self.accounts[victim];
                let q = close_qty as i128;
                if q > av.position.abs() {
                    return None;
                }
                let pf_v = self.pending_funding(victim);
                let pf_l = self.pending_funding(liquidator);
                let signed_delta = if av.position > 0 { -q } else { q };
                let bonus = liq_bonus as i128;
                let raw_col_v = av.collateral + pf_v - bonus;
                let bad_debt = if raw_col_v < 0 { -raw_col_v } else { 0 };
                if bad_debt > self.insurance_fund {
                    return None;
                }
                let mut next = self.clone();
                next.accounts[victim].collateral = raw_col_v + bad_debt;
                next.accounts[victim].position += signed_delta;
                next.accounts[victim].entry_notional += signed_delta * exec_price;
                next.accounts[victim].last_funding_idx = self.cum_funding_idx;

                next.accounts[liquidator].collateral += pf_l + bonus;
                next.accounts[liquidator].position -= signed_delta;
                next.accounts[liquidator].entry_notional -= signed_delta * exec_price;
                next.accounts[liquidator].last_funding_idx = self.cum_funding_idx;

                next.funding_pool -= pf_v + pf_l;
                next.insurance_fund -= bad_debt;
                Some(next)
            }

            Instruction::UpdateOracle { new_price } => {
                if new_price <= 0 {
                    return None;
                }
                let mut next = self.clone();
                next.oracle_price = new_price;
                Some(next)
            }
        }
    }

    /// Format in the exact canonical wire representation returned by `perp-oracle`.
    pub fn to_wire_ok(&self) -> String {
        let a = &self.accounts;
        format!(
            "OK {} {} {} {} {} {} | {},{},{},{};{},{},{},{};{},{},{},{};{},{},{},{}",
            self.vault,
            self.funding_pool,
            self.insurance_fund,
            self.fee_treasury,
            self.cum_funding_idx,
            self.oracle_price,
            a[0].collateral,
            a[0].position,
            a[0].entry_notional,
            a[0].last_funding_idx,
            a[1].collateral,
            a[1].position,
            a[1].entry_notional,
            a[1].last_funding_idx,
            a[2].collateral,
            a[2].position,
            a[2].entry_notional,
            a[2].last_funding_idx,
            a[3].collateral,
            a[3].position,
            a[3].entry_notional,
            a[3].last_funding_idx,
        )
    }
}

/// Deterministic zero-dependency xorshift64 PRNG for reproducible fuzz campaigns.
#[derive(Debug, Clone)]
pub struct XorShift64 {
    state: u64,
}

impl XorShift64 {
    pub fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed },
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    #[inline]
    pub fn range_u64(&mut self, lo: u64, hi_inclusive: u64) -> u64 {
        lo + (self.next_u64() % (hi_inclusive - lo + 1))
    }

    #[inline]
    pub fn range_i128(&mut self, lo: i128, hi_inclusive: i128) -> i128 {
        let span = (hi_inclusive - lo + 1) as u64;
        lo + (self.next_u64() % span) as i128
    }

    /// Sample a randomized instruction covering valid flows, edge cases,
    /// oracle shocks, funding spikes, partial/full liquidations, and invalid guards.
    pub fn next_instruction(&mut self) -> Instruction {
        let kind = self.next_u64() % 100;
        let u = (self.next_u64() % NUM_TRADERS as u64) as usize;
        let v = (self.next_u64() % NUM_TRADERS as u64) as usize;
        match kind {
            0..=17 => Instruction::Deposit {
                u,
                amount: self.range_u64(0, 5_000),
            },
            18..=35 => Instruction::Withdraw {
                u,
                amount: self.range_u64(0, 6_000),
            },
            36..=57 => Instruction::Trade {
                buyer: u,
                seller: v, // intentionally allows buyer == seller to test guard rejection
                qty: self.range_u64(0, 25), // intentionally allows qty == 0
                exec_price: self.range_i128(-5, 250), // intentionally allows <= 0
                fee: self.range_u64(0, 20),
            },
            58..=69 => Instruction::UpdateFunding {
                delta_idx: self.range_i128(-15, 15),
            },
            70..=79 => Instruction::SettleFunding { u },
            80..=91 => Instruction::Liquidate {
                victim: u,
                liquidator: v,
                close_qty: self.range_u64(0, 15),
                exec_price: self.range_i128(-2, 250),
                liq_bonus: self.range_u64(0, 50),
            },
            _ => Instruction::UpdateOracle {
                new_price: self.range_i128(-10, 300), // intentionally tests <= 0 guard
            },
        }
    }
}
