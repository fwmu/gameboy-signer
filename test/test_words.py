"""The ROM that asks for its key: types 12 words with the buttons, signs, and looks through all memory for what is left."""
import random, subprocess, sys, tempfile
from pathlib import Path
import ed25519  # puts tools on the path
import build
from words import LIST, presses

root = Path(__file__).parent.parent
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
tmp = Path(tempfile.mkdtemp())
SIG = 16384 + 0xEC0


def play(rom, names, words, until, start=()):
    """Presses START on the first transaction, then types the words. Gives all memory at `until`, and the numbers from stderr."""
    (tmp / "a.gb").write_bytes(rom)
    plan, at = [], 30
    for k in [16, 128, *start, *[k for w in words for k in presses(w)]]:
        plan += [f"{at}:{k:x}", f"{at + 3}:0"]
        at += 14 if k not in (16, 128) or at > 150 else 60
    r = subprocess.run([root / "tools/gb", tmp / "a.gb", "-k", " ".join(plan), "-u", f"{names[until]:x}", "-c", "400000000", "-d", tmp / "dump",
                        "-s", f"{at - 20}:{tmp / 'typed.ppm'}"], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    return (tmp / "dump").read_bytes(), r.stderr.split()


def clean(m):
    """Is all of it 0, but for the signature and the registers?"""
    left = [i for i in range(len(m) - 7) if m[i] and not SIG <= i < SIG + 64]
    assert not left, [hex(i) for i in left[:20]]
    assert not any(m[-7:]), m[-7:]


for n in range(2):
    words = build.WORDS if n == 0 else [rng.choice(LIST) for _ in range(12)]
    seed = build.seed(words)
    public = ed25519.public(seed)
    rom, names, _ = build.build(own=public)
    a, prefix = ed25519.scalar(seed)
    secrets = {"seed": seed, "scalar": a.to_bytes(32, "little"), "prefix": prefix, "scalar mod L": (a % ed25519.L).to_bytes(32, "little")}
    for name, s in secrets.items():
        assert not any(s[i:i + 6] in rom for i in range(27)), f"the ROM has the {name}"
    # the same key is in memory just before it is cleared, or this test would show nothing
    before, _ = play(rom, names, words, "clear")
    assert seed in before
    m, said = play(rom, names, words, "wiped")
    message = build.demos(public)[0][1]
    assert m[SIG:SIG + 64] == ed25519.sign(seed, message), m[SIG:SIG + 64].hex()
    clean(m)
    print(" ".join(words) if n == 0 else "12 random words", f"- signed, and all {len(m) - 71:,} other bytes are 0. {int(said[1]) / 2**21:.0f} s, {said[-1]} writes to the save memory")
    assert said[-1] == "0" and said[-4] == "0", said

# another word: no signature
wrong = build.WORDS[:11] + ["zoo"]
rom, names, _ = build.build(own=build.WORDS_PUBLIC)
m, said = play(rom, names, wrong, "wiped")
assert m[SIG:SIG + 64] == b"\1" + bytes(63) and said[-1] == "0"
clean(m)
# stopping halfway: four words, then back out of them all
m, said = play(rom, names, build.WORDS[:0], "wiped", [k for w in build.WORDS[:4] for k in presses(w)] + [32] * 5)
assert m[SIG:SIG + 64] == bytes(64)
clean(m)
print("other words, and stopping halfway: no signature, and nothing left")

# `wipe` by itself, from memory and registers full of noise
(tmp / "a.gb").write_bytes(rom)
for z in range(1, 6):
    subprocess.run([root / "tools/gb", tmp / "a.gb", "-f", str(z), "-w", "ff40=00", "-p", f"{names['wipe']:x}", "-u", f"{names['wiped']:x}", "-d", tmp / "dump"], check=True, capture_output=True)
    m = (tmp / "dump").read_bytes()
    assert any(m[SIG:SIG + 64])
    clean(m)
print("from noise: the same")
