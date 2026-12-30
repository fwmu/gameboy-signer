"""Writes lean/Rom.lean: the routines that lean/ proves, as the bytes and addresses that they have in the ROM.
python3 tools/lean.py writes it. With --check it only says whether the file still fits the ROM."""
import sys
from pathlib import Path

from build import build, root

rom, names, _ = build()
start, end = names["fail"], names["times32"]
labels = {"failAt": "fail", "getbAt": "getb", "skipAt": "skip", "compactAt": "compact"}
image = rom[start:end]
rows = ",\n  ".join(", ".join(f"0x{b:02X}" for b in image[i:i + 16]) for i in range(0, len(image), 16))
text = f"""/-! Written by tools/lean.py. These are bytes of build/signer.gb, and CI checks that they still are. -/

def romStart : Nat := 0x{start:04X}
def romBytes : List (BitVec 8) := [
  {rows}]

""" + "\n".join(f"abbrev {k} : BitVec 16 := 0x{names[v]:04X}#16" for k, v in labels.items()) + f"\nabbrev endAt : BitVec 16 := 0x{names['END']:04X}#16\n"
file = root / "lean" / "Rom.lean"
if "--check" in sys.argv:
    assert file.read_text() == text, "lean/Rom.lean is out of date: python3 tools/lean.py"
    print(f"lean/Rom.lean has the ROM's own {len(image)} bytes from ${start:04x} on")
else:
    file.write_text(text)
