"""Builds the ROM with entry points for the tests, and runs it in tools/gb."""
import os, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "tools"))
import build

GB = os.path.join(os.path.dirname(__file__), "..", "tools", "gb")
rom, names, _ = build.build("""
TPARSE: ld sp, $D000
  call parse
  ld b, a
  ld a, 0
  rla
  ld [WHY], a
  ld a, b
  ld [CHOICE], a
.end: jr .end
TSIGN: ld sp, $D000
  ld a, 1
  ldh [$4D], a
  stop
  call sign
.end: jr .end
TSHA: ld sp, $D000
  call shastart
  call themessage
  ld de, WIDE
  call shaend
.end: jr .end
TKEY: ld sp, $D000
  ld hl, MSG
  ld de, ONE58
  call key58
.end: jr .end
TNUMBER: ld sp, $D000
  call plain
  ld a, [MLEN]
  ld b, a
  ld hl, MSG
  ld c, 8
  call number
.end: jr .end
TPAGE: ld sp, $D000
  call parse
  call names
  call plain
  ld a, [CHOICE]
  ld [TOP], a
  ld a, [WHY]
  ld [IXNOW], a
  call begin
  call instruction
.end: jr .end
TREDUCE: ld sp, $D000
  ld de, KSCAL
  call reduce
.end: jr .end
""")
FILE = os.path.join(tempfile.mkdtemp(), "test.gb")
open(FILE, "wb").write(rom)


def run(entry, writes, reads, cycles=200_000_000):
    a = [GB, FILE, "-p", f"{names[entry]:x}", "-u", f"{names[entry + '.end']:x}", "-c", str(cycles)]
    for at, b in writes:
        a += ["-w", f"{at:x}={b.hex()}"]
    for at, n in reads:
        a += ["-r", f"{at:x}:{n}"]
    r = subprocess.run(a, capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"{entry} never ended: {r.stderr}")
    return [bytes.fromhex(x) for x in r.stdout.split("\n")[:len(reads)]], int(r.stderr.split()[1])


def message(m):
    return [(0xC000, len(m).to_bytes(2, "little"))] + ([(0xD000, m)] if m else [])
