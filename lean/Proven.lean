import Skips
import Reader

/-! The bytes that the proofs run are the ones that the program in Reader.lean comes to. -/

theorem bytes_are_the_reader : (assemble base Reader.program).toOption = some romBytes := by native_decide

theorem places : ["fail", "getb", "skip", "compact"].map (fun n => (labels base Reader.program).lookup n)
    = [some failAt.toNat, some getbAt.toNat, some skipAt.toNat, some compactAt.toNat] := by native_decide
