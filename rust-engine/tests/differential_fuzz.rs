use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::Instant;

use solana_perp_rust_engine::{BugMode, Clearinghouse, Instruction, XorShift64};

struct LeanOracle {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    buf: String,
}

impl LeanOracle {
    fn spawn() -> Self {
        let oracle_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join(".lake")
            .join("build")
            .join("bin")
            .join("perp-oracle");
        assert!(
            oracle_path.exists(),
            "Lean oracle binary not found at {:?}. Run `lake build` in the repo root first.",
            oracle_path
        );

        let mut child = Command::new(&oracle_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("failed to spawn perp-oracle");

        let stdin = BufWriter::new(child.stdin.take().expect("failed to capture oracle stdin"));
        let stdout = BufReader::new(child.stdout.take().expect("failed to capture oracle stdout"));

        Self {
            child,
            stdin,
            stdout,
            buf: String::new(),
        }
    }

    fn send(&mut self, cmd: &str) -> &str {
        writeln!(self.stdin, "{cmd}").expect("failed to write command to perp-oracle");
        self.stdin.flush().expect("failed to flush perp-oracle stdin");
        self.buf.clear();
        let n = self
            .stdout
            .read_line(&mut self.buf)
            .expect("failed to read response from perp-oracle");
        assert!(n > 0, "perp-oracle closed stdout unexpectedly on command: {cmd}");
        self.buf.trim_end_matches(&['\r', '\n'][..])
    }
}

impl Drop for LeanOracle {
    fn drop(&mut self) {
        let _ = writeln!(self.stdin, "QUIT");
        let _ = self.stdin.flush();
        let _ = self.child.wait();
    }
}

#[test]
fn diff_fuzz_100k_steps_matches_lean_oracle() {
    const EPISODES: usize = 200;
    const STEPS_PER_EPISODE: usize = 500;
    const TOTAL_STEPS: usize = EPISODES * STEPS_PER_EPISODE;

    let mut oracle = LeanOracle::spawn();
    let mut rng = XorShift64::new(0xE0C1_1D50_4F00_BA5E);
    let mut ok_count: usize = 0;
    let mut err_count: usize = 0;

    let t0 = Instant::now();

    for ep in 0..EPISODES {
        let init_price = rng.range_i128(50, 200);
        let mut rust_state =
            Clearinghouse::genesis(init_price).expect("positive init_price must succeed");
        let reset_resp = oracle.send(&format!("RESET {init_price}"));
        assert_eq!(
            reset_resp,
            rust_state.to_wire_ok(),
            "RESET mismatch on episode {ep} (init_price={init_price})"
        );

        for step_idx in 0..STEPS_PER_EPISODE {
            let instr = rng.next_instruction();
            let wire_cmd = instr.to_wire_command();
            let lean_resp = oracle.send(&wire_cmd);

            match rust_state.step(instr, BugMode::None) {
                Some(next) => {
                    let expected = next.to_wire_ok();
                    assert_eq!(
                        lean_resp, expected,
                        "Divergence at episode={ep}, step={step_idx}, cmd='{wire_cmd}'\n  Lean: {lean_resp}\n  Rust: {expected}"
                    );
                    rust_state = next;
                    ok_count += 1;
                }
                None => {
                    assert_eq!(
                        lean_resp, "ERR",
                        "Guard divergence at episode={ep}, step={step_idx}, cmd='{wire_cmd}'\n  Lean: {lean_resp}\n  Rust: ERR"
                    );
                    err_count += 1;
                }
            }
        }
    }

    let elapsed = t0.elapsed();
    let steps_per_sec = (TOTAL_STEPS as f64) / elapsed.as_secs_f64();
    println!(
        "[Euclids Differential Oracle] {TOTAL_STEPS} steps ({EPISODES} episodes x {STEPS_PER_EPISODE}): \
         0 divergences | {ok_count} OK, {err_count} ERR | elapsed={elapsed:.3?} ({steps_per_sec:.0} steps/s)"
    );
}

#[test]
fn diff_fuzz_catches_omitted_margin_guard() {
    let mut oracle = LeanOracle::spawn();
    let mut rng = XorShift64::new(0xBAD0_0001);
    let init_price = 100;
    let mut rust_state = Clearinghouse::genesis(init_price).unwrap();
    assert_eq!(oracle.send(&format!("RESET {init_price}")), rust_state.to_wire_ok());

    let mut caught: Option<(usize, Instruction, String, String)> = None;
    for step_idx in 0..10_000 {
        let instr = rng.next_instruction();
        let wire_cmd = instr.to_wire_command();
        let lean_resp = oracle.send(&wire_cmd).to_string();
        let rust_resp = match rust_state.step(instr, BugMode::OmitWithdrawMarginGuard) {
            Some(next) => {
                let s = next.to_wire_ok();
                rust_state = next;
                s
            }
            None => "ERR".to_string(),
        };
        if lean_resp != rust_resp {
            caught = Some((step_idx, instr, lean_resp, rust_resp));
            break;
        }
    }

    let (step_idx, instr, lean_resp, rust_resp) =
        caught.expect("Lean oracle MUST catch OmitWithdrawMarginGuard bug");
    println!(
        "[Bug Caught: OmitWithdrawMarginGuard] step={step_idx} instr={instr:?}\n  Lean (proved): {lean_resp}\n  Rust (buggy) : {rust_resp}"
    );
    assert_eq!(lean_resp, "ERR", "Proved Lean oracle must reject the unsafe withdrawal");
    assert!(rust_resp.starts_with("OK "), "Buggy Rust engine erroneously accepted the withdrawal");
}

#[test]
fn diff_fuzz_catches_1_lamport_fee_leak() {
    let mut oracle = LeanOracle::spawn();
    let mut rng = XorShift64::new(0xBAD0_0002);
    let init_price = 100;
    let mut rust_state = Clearinghouse::genesis(init_price).unwrap();
    assert_eq!(oracle.send(&format!("RESET {init_price}")), rust_state.to_wire_ok());

    let mut caught: Option<(usize, Instruction, String, String)> = None;
    for step_idx in 0..10_000 {
        let instr = rng.next_instruction();
        let wire_cmd = instr.to_wire_command();
        let lean_resp = oracle.send(&wire_cmd).to_string();
        let rust_resp = match rust_state.step(instr, BugMode::FeeRoundingLeak1Lamport) {
            Some(next) => {
                let s = next.to_wire_ok();
                rust_state = next;
                s
            }
            None => "ERR".to_string(),
        };
        if lean_resp != rust_resp {
            caught = Some((step_idx, instr, lean_resp, rust_resp));
            break;
        }
    }

    let (step_idx, instr, lean_resp, rust_resp) =
        caught.expect("Lean oracle MUST catch FeeRoundingLeak1Lamport bug");
    println!(
        "[Bug Caught: FeeRoundingLeak1Lamport] step={step_idx} instr={instr:?}\n  Lean (proved): {lean_resp}\n  Rust (buggy) : {rust_resp}"
    );
    assert!(lean_resp.starts_with("OK ") && rust_resp.starts_with("OK "));
    assert_ne!(lean_resp, rust_resp, "1-lamport fee leak must cause exact state divergence");
}
