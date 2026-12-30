import Sm83

/-! A small assembler: a program is a list of instructions and labels, and `assemble` makes its bytes. -/

inductive Line
  | label (name : String)
  | i (x : Instr)
  | jr (k : Option Cond) (to : String)
  | jp (k : Option Cond) (to : String)
  | call (to : String)

def Line.length : Line → Nat
  | .label _ => 0
  | .i x => (encode x).length
  | .jr .. => 2
  | .jp .. | .call _ => 3

/-- Every label and its address. -/
def labels : Nat → List Line → List (String × Nat)
  | _, [] => []
  | p, .label n :: rest => (n, p) :: labels p rest
  | p, l :: rest => labels (p + l.length) rest

def find (names : List (String × Nat)) (n : String) : Except String Nat :=
  match names.lookup n with
  | some p => .ok p
  | none => .error s!"there is no label {n}"

/-- The instruction that a line at p stands for. A label that isn't there, or is too far away for `jr`, is an error. -/
def Line.instr (names : List (String × Nat)) (p : Nat) : Line → Except String (List Instr)
  | .label _ => .ok []
  | .i x => .ok [x]
  | .call n => do
    let t ← find names n
    return [.call (BitVec.ofNat 16 t)]
  | .jp k n => do
    let t ← find names n
    match k with
    | none => return [.jp (BitVec.ofNat 16 t)]
    | some k => return [.jpIf k (BitVec.ofNat 16 t)]
  | .jr k n => do
    let t ← find names n
    let d : Int := (t : Int) - ((p + 2 : Nat) : Int)
    if d < -128 ∨ 127 < d then throw s!"{n} is too far away for jr"
    match k with
    | none => return [.jr (BitVec.ofInt 8 d)]
    | some k => return [.jrIf k (BitVec.ofInt 8 d)]

def link (names : List (String × Nat)) : Nat → List Line → Except String (List Instr)
  | _, [] => .ok []
  | p, l :: rest => do
    let here ← l.instr names p
    let more ← link names (p + l.length) rest
    return here ++ more

def assemble (p : Nat) (program : List Line) : Except String (List Byte) := do
  let is ← link (labels p program) p program
  return is.flatMap encode
