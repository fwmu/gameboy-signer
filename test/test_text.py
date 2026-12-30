"""What the screen says: addresses, amounts, and that every address and every byte of an instruction can be read on its page."""
import random
from concurrent.futures import ThreadPoolExecutor
from harness import message, names, run
from build import demos
from solana import b58, read

rng = random.Random(3)
keys = [bytes(32), b"\xff" * 32, bytes(31) + b"\1", b"\0" * 5 + b"\x39" * 27, b"\1" + bytes(31)] + [rng.randbytes(32) for _ in range(400)]
for k in keys:
    (got,), _ = run("TKEY", message(k), [(names["ONE58"], 46)])
    assert got.split(b"\0")[0].decode() == b58(k), k.hex()


def text(b, rows=16):
    return "".join(chr(c + 32) for c in b)


def amount(n, places):
    s = str(n).rjust(places + 1, "0")
    whole, part = s[:len(s) - places], s[len(s) - places:].rstrip("0")
    return whole + ("." + part if part else "")


numbers = [0, 1, 9, 10, 10**9, 10**9 - 1, 10**9 + 1, 2**63, 2**64 - 1, 1_500_000_000] + [rng.getrandbits(rng.randrange(1, 65)) for _ in range(200)]
for n in numbers:
    for places in (0, 6, 9, 19):
        (got,), _ = run("TNUMBER", [(0xC000, bytes([places, 0])), (0xD000, n.to_bytes(8, "little"))], [(names["SHADOW"] + 20, 40)])
        assert text(got).rstrip() == amount(n, places), (n, places, text(got))


def page(m, i):
    """All rows of instruction i's page, sixteen at a time."""
    out = ""
    for top in range(0, 240, 16):
        (got,), _ = run("TPAGE", message(m) + [(names["CHOICE"], bytes([top])), (names["WHY"], bytes([i]))], [(names["SHADOW"] + 20, 320)])
        out += text(got)
    return out


pages = 0
for _, m in demos():
    want = read(m)
    ks = [m[want["keysat"] + 32 * j:][:32] for j in range(want["n"])]
    for i, (_, prog, accs, data) in enumerate(want["ixs"]):
        whole = page(m, i)
        whole = whole[whole.index("-- all of it --"):].replace(" ", "")
        parts = [b58(ks[prog])] + [b58(ks[a]) if a < len(ks) else f"#{a}" for a in accs] + ([data.hex()] if data else [])
        at = 0
        for p in parts:
            assert p in whole[at:], (i, p, whole)
            at = whole.index(p, at) + len(p)
        pages += 1
print(f"{len(keys)} addresses, {len(numbers) * 4} amounts, and all of {pages} pages ok")
