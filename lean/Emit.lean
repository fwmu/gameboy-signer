import Reader

/-! Writes the reader's bytes: `emit asm` for the ROM, and `emit bytes` for the proofs. -/

def hex (digits n : Nat) : String :=
  let d := String.join ((Nat.toDigits 16 n).map fun c => c.toUpper.toString)
  String.join (List.replicate (digits - d.length) "0") ++ d

partial def rows (sep : String) (f : Byte → String) (b : List Byte) : List String :=
  if b.isEmpty then [] else sep.intercalate ((b.take 16).map f) :: rows sep f (b.drop 16)

def main (args : List String) : IO UInt32 := do
  match assemble base Reader.program with
  | .error e =>
    IO.eprintln e
    return 1
  | .ok b =>
    let tops := (labels base Reader.program).filter fun x => !x.1.contains '.'
    if args == ["bytes"] then
      IO.println "/-! Written by Lean: `lake exe emit bytes`. These are the reader's bytes, which are in the ROM and which the proofs run. -/\n"
      IO.println s!"/-- Where the reader is in the ROM. -/\ndef base : Nat := 0x{hex 4 base}"
      IO.println ("def romBytes : List (BitVec 8) := [\n  " ++ String.intercalate ",\n  " (rows ", " (fun x => "0x" ++ hex 2 x.toNat) b) ++ "]\n")
      for x in tops do IO.println s!"abbrev {x.1}At : BitVec 16 := 0x{hex 4 x.2}"
    else
      IO.println "; Written by Lean, from lean/Reader.lean: `lake exe emit asm`. Don't change it here."
      for x in tops do IO.println s!"{x.1} = ${hex 4 x.2}"
      IO.println s!"org ${hex 4 base}"
      for r in rows "," (fun x => toString x.toNat) b do IO.println s!"db {r}"
    return 0
