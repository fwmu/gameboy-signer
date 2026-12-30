"""The ROM must take and refuse exactly the messages that tools/solana.py takes and refuses, and find the same things in them."""
import random, sys
from concurrent.futures import ThreadPoolExecutor
from harness import message as writes, names, run
from build import demos
from solana import Refused, message, read, short

n = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 7)


def make():
    """A message that is nearly always good."""
    k = rng.choice([1, 2, 3, 5, 9, rng.randrange(1, 30)])
    signers = rng.randrange(1, min(k, 4) + 1)
    ro = rng.randrange(signers)
    looks = None
    extra = 0
    if rng.random() < .4:
        looks = []
        for _ in range(rng.choice([0, 1, 1, 2, 4])):
            w, r = [rng.randrange(256) for _ in range(rng.randrange(9))], [rng.randrange(256) for _ in range(rng.randrange(1, 9))]
            looks.append((rng.randbytes(32), w, r))
            extra += len(w) + len(r)
    ixs = [(rng.randrange(1, max(k, 2)), [rng.randrange(k + extra) for _ in range(rng.choice([0, 1, 3, 12, rng.randrange(200)]) if rng.random() < .3 else 2)],
            rng.randbytes(rng.choice([0, 1, 12, 127, 128, 200]) if rng.random() < .4 else 9)) for _ in range(rng.choice([0, 1, 2, 3, 8]))]
    return message([signers, ro, rng.randrange(k - signers + 1)], [rng.randbytes(32) for _ in range(k)], rng.randbytes(32), ixs, looks)


def spoil(m):
    m = bytearray(m)
    for _ in range(rng.choice([1, 1, 1, 2, 5])):
        at = rng.randrange(len(m)) if m else 0
        if rng.random() < .5:
            at = min(at, 4)
        what = rng.randrange(5)
        if what == 0 and m:
            m[at] = rng.choice([0, 1, 2, 127, 128, 129, 255, rng.randrange(256)])
        elif what == 1 and m:
            del m[at:]
        elif what == 2:
            m[at:at] = rng.choice([b"\0", b"\x80\0", b"\x81\x01", b"\x80\x80\x01", b"\x80\x80\x04", rng.randbytes(3)])
        elif what == 3:
            m += rng.randbytes(rng.randrange(1, 4))
        elif m:
            del m[at]
    return bytes(m[:4000])


FIELDS = ["VERSION", "NSIGN", "ROSIGN", "ROREST", "NKEYS", "NIX", "NLOOK", "LOADW", "LOADR"]


def check(m):
    (c, why, f, keys, hash_, ixt), _ = run("TPARSE", writes(m), [(names["WHY"], 1), (names["CHOICE"], 1), (names["VERSION"], 15), (names["KEYS"], 2), (names["HASHP"], 2), (names["IXT"], 128)], 3_000_000)
    try:
        want = read(m)
    except Refused as e:
        assert c[0] == 1 and why[0] == e.args[0], (m.hex(), "refused with", e.args[0], "but the ROM says", c[0], why[0])
        return e.args[0]
    assert c[0] == 0, (m.hex(), "is good, but the ROM says", why[0])
    got = [f[names[x] - names["VERSION"]] for x in FIELDS]
    assert got == [want[x] if not isinstance(want[x], list) else len(want[x]) for x in ["version", "signers", "rosign", "rorest", "n", "ixs", "looks", "w", "r"]], m.hex()
    at = lambda b: int.from_bytes(b, "little") - 0xD000
    assert (at(keys), at(hash_)) == (want["keysat"], want["hashat"]), m.hex()
    assert [at(ixt[2 * i:2 * i + 2]) for i in range(len(want["ixs"]))] == [x[0] for x in want["ixs"]], m.hex()
    return 0


todo = [m for _, m in demos()]
for _, m in demos():
    todo += [m[:i] for i in range(len(m))]
while len(todo) < n:
    m = make()
    todo.append(m if rng.random() < .3 else spoil(m))
with ThreadPoolExecutor(6) as pool:
    found = list(pool.map(check, todo))
print(f"{len(todo)} messages, all the same: {found.count(0)} taken, and refused by reason:", {i: found.count(i) for i in range(1, 10)})
