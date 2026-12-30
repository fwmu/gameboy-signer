"""The reader in the ROM is the bytes that the proofs run, and the program has its fields where the screens look for them."""
import re
from harness import build

rom, names, _ = build.build()
lean = lambda f: (build.root / "lean" / f).read_text()
at = int(re.search(r"def base : Nat := (\w+)", lean("Bytes.lean"))[1], 16)
want = bytes(int(x, 16) for x in re.findall(r"0x(\w\w)\b", lean("Bytes.lean")))
assert len(want) > 500 and rom[at:at + len(want)] == want
assert names["parse"] == int(re.search(r"parseAt .* (\w+)", lean("Bytes.lean"))[1], 16)
for name, value in re.findall(r"^abbrev (\w+) : Word := (\w+)", lean("Reader.lean"), re.M):
    assert names[name] == int(value, 16), name
assert names["END"] == 0xFF80
print(f"the {len(want)} bytes at ${at:04x} are Lean's")
