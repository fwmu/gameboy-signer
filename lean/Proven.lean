import Counts
import Fits
import Wipe
import Reader

/-! The bytes that the proofs run are the ones that the program in Reader.lean comes to. -/

theorem bytes_are_the_reader : (assemble base Reader.program).toOption = some romBytes := by native_decide

theorem places : ["fail", "getb", "skip", "compact", "times32", "count", "wipe", "fits", "sendform"].map (fun n => (labels base Reader.program).lookup n)
    = [some failAt.toNat, some getbAt.toNat, some skipAt.toNat, some compactAt.toNat, some times32At.toNat, some countAt.toNat, some wipeAt.toNat, some fitsAt.toNat, some sendformAt.toNat] := by native_decide
