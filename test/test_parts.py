"""SHA-512 at every length up to three blocks, and the reduction modulo L at its edges."""
import hashlib, random
from harness import message, names, run
from tables import L

rng = random.Random(2)
for n in list(range(0, 390, 1)) + [1167]:
    m = rng.randbytes(n)
    (got,), _ = run("TSHA", message(m), [(names["WIDE"], 64)])
    assert got == hashlib.sha512(m).digest(), f"SHA-512 of {n} bytes"
edges = [0, 1, L - 1, L, L + 1, 2 * L - 1, 2 * L, 2**252, 2**512 - 1, (2**512 // L) * L, (2**512 // L) * L - 1]
for v in edges + [rng.getrandbits(512) for _ in range(300)]:
    (got,), _ = run("TREDUCE", [(names["WIDE"], v.to_bytes(64, "little"))], [(names["KSCAL"], 32)])
    assert int.from_bytes(got, "little") == v % L, f"{v:x} modulo L"
print("SHA-512: 391 lengths ok. Modulo L: 311 numbers ok.")
