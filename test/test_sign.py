"""Signs messages with the ROM and compares all 64 bytes with the reference. Also counts the cycles."""
import random, sys
import ed25519

from harness import message, names, run
from build import PUBLIC, SEED, demos

n = int(sys.argv[1]) if len(sys.argv) > 1 else 6
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
assert ed25519.public(SEED) == PUBLIC
todo = [b""] + [m for _, m in demos()] + [rng.randbytes(k) for k in (47, 48, 63, 64, 79, 80, 111, 112, 1167)]
todo = (todo + [rng.randbytes(rng.randrange(1168)) for _ in range(n)])[:n]
took = set()
for m in todo:
    (sig, left), cycles = run("TSIGN", message(m), [(names["SIG"], 64), (names["SECRET"], 32)])
    want = ed25519.sign(SEED, m)
    print(len(m), "bytes", f"{cycles / 2**21:.1f} s", "ok" if sig == want else f"WRONG\n {sig.hex()}\n {want.hex()}")
    assert sig == want and left == bytes(32)
