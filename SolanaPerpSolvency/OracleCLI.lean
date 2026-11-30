/-
  SolanaPerpSolvency/OracleCLI.lean

  Executable Lean 4 reference oracle (`perp-oracle`) wrapping the formally
  verified `SolanaPerpSolvency.step` transition function over `Fin 4` accounts.
  Used as the bit-for-bit ground-truth oracle for differential fuzzing against
  production Rust/Anchor implementations.

  Line-based stdin/stdout protocol (flushed per line):
    RESET <oraclePrice>
    DEPOSIT <u> <amt>
    WITHDRAW <u> <amt>
    TRADE <buyer> <seller> <qty> <execPrice> <fee>
    UPDATE_FUNDING <deltaIdx>
    SETTLE_FUNDING <u>
    LIQUIDATE <victim> <liquidator> <closeQty> <execPrice> <liqBonus>
    UPDATE_ORACLE <newPrice>
    QUIT
-/
import SolanaPerpSolvency.Model

open SolanaPerpSolvency

namespace SolanaPerpSolvency.OracleCLI

private def parseFin4 (s : String) : Option (Fin 4) :=
  match s.toNat? with
  | some k => if h : k < 4 then some ⟨k, h⟩ else none
  | none => none

private def formatAccount (a : Account) : String :=
  s!"{a.collateral},{a.position},{a.entryNotional},{a.lastFundingIdx}"

private def formatState (s : Clearinghouse 4) : String :=
  let a0 := formatAccount (s.accounts ⟨0, by decide⟩)
  let a1 := formatAccount (s.accounts ⟨1, by decide⟩)
  let a2 := formatAccount (s.accounts ⟨2, by decide⟩)
  let a3 := formatAccount (s.accounts ⟨3, by decide⟩)
  s!"OK {s.vault} {s.fundingPool} {s.insuranceFund} {s.feeTreasury} {s.cumFundingIdx} {s.oraclePrice} | {a0};{a1};{a2};{a3}"

private def parseInstruction (tokens : List String) : Option (Instruction 4) :=
  match tokens with
  | ["DEPOSIT", su, samt] => do
    let u ← parseFin4 su
    let amt ← samt.toNat?
    pure (.deposit u amt)
  | ["WITHDRAW", su, samt] => do
    let u ← parseFin4 su
    let amt ← samt.toNat?
    pure (.withdraw u amt)
  | ["TRADE", sb, ss, sq, sp, sf] => do
    let buyer ← parseFin4 sb
    let seller ← parseFin4 ss
    let qty ← sq.toNat?
    let execPrice ← sp.toInt?
    let fee ← sf.toNat?
    pure (.trade buyer seller qty execPrice fee)
  | ["UPDATE_FUNDING", sd] => do
    let deltaIdx ← sd.toInt?
    pure (.updateFunding deltaIdx)
  | ["SETTLE_FUNDING", su] => do
    let u ← parseFin4 su
    pure (.settleFunding u)
  | ["LIQUIDATE", sv, sl, sq, sp, sb] => do
    let victim ← parseFin4 sv
    let liquidator ← parseFin4 sl
    let closeQty ← sq.toNat?
    let execPrice ← sp.toInt?
    let liqBonus ← sb.toNat?
    pure (.liquidate victim liquidator closeQty execPrice liqBonus)
  | ["UPDATE_ORACLE", sp] => do
    let newPrice ← sp.toInt?
    pure (.updateOracle newPrice)
  | _ => none

private partial def loop (stdin stdout : IO.FS.Stream) (state : Clearinghouse 4) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    loop stdin stdout state
  else
    let tokens := trimmed.splitOn " " |>.filter (fun t => !t.isEmpty)
    match tokens with
    | ["QUIT"] =>
      return ()
    | ["RESET", sp] =>
      match sp.toInt? with
      | some p =>
        if 0 < p then
          let s' := Clearinghouse.genesis 4 p
          stdout.putStrLn (formatState s')
          stdout.flush
          loop stdin stdout s'
        else
          stdout.putStrLn "ERR"
          stdout.flush
          loop stdin stdout state
      | none =>
        stdout.putStrLn "ERR"
        stdout.flush
        loop stdin stdout state
    | _ =>
      match parseInstruction tokens with
      | some instr =>
        match step state instr with
        | some s' =>
          stdout.putStrLn (formatState s')
          stdout.flush
          loop stdin stdout s'
        | none =>
          stdout.putStrLn "ERR"
          stdout.flush
          loop stdin stdout state
      | none =>
        stdout.putStrLn "ERR"
        stdout.flush
        loop stdin stdout state

end SolanaPerpSolvency.OracleCLI

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  SolanaPerpSolvency.OracleCLI.loop stdin stdout (Clearinghouse.genesis 4 100)
