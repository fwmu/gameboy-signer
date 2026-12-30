"""The bytes that Lean wrote and proved must be the ones in the ROM. Its argument is what lean/Emit.lean printed."""
import sys
from harness import names, rom

want = bytes.fromhex(sys.argv[1])
at = names["skip"]
assert len(want) == names["skip.short"] - at and rom[at:at + len(want)] == want, (want.hex(), rom[at:names["skip.short"]].hex())
assert names["END"] == 0xFF80
print(f"skip: the {len(want)} bytes at ${at:04x} are the proven ones")
