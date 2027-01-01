"""Makes and reads Solana messages, for the demo and as the reference that the tests compare the ROM with."""
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58(b):
    n, out = int.from_bytes(b, "big"), ""
    while n:
        n, r = divmod(n, 58)
        out = B58[r] + out
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + out


def key(text):
    n = 0
    for c in text:
        n = n * 58 + B58.index(c)
    return n.to_bytes(32, "big")


SYSTEM = bytes(32)
KNOWN = [
    (SYSTEM, "System program"), (key("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), "Token program"),
    (key("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"), "Token-2022"), (key("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"), "Token accounts"),
    (key("ComputeBudget111111111111111111111111111111"), "Compute budget"), (key("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr"), "Memo"),
    (key("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v"), "USDC"),
    (key("SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf"), "Squads multisig"), (key("A6zkTwVGEXBqKLJujrPyKfkMkrjnuNSTEPzuQxAJwBqv"), "Seen check"),
]


def short(n):
    out = bytearray()
    while n > 127:
        out.append(n & 127 | 128)
        n >>= 7
    return bytes(out + bytes([n]))


def message(header, keys, hash_, ixs, looks=None):
    out = (b"\x80" if looks is not None else b"") + bytes(header) + short(len(keys)) + b"".join(keys) + hash_ + short(len(ixs))
    for prog, accs, data in ixs:
        out += bytes([prog]) + short(len(accs)) + bytes(accs) + short(len(data)) + data
    if looks is not None:
        out += short(len(looks))
        for k, w, r in looks:
            out += k + short(len(w)) + bytes(w) + short(len(r)) + bytes(r)
    return out


class Refused(Exception):
    pass


def read(m):
    """What the ROM must find in message m, or Refused(why) with the ROM's number for it."""
    at = 0
    if len(m) > 1167:
        raise Refused(7)

    def take(n):
        nonlocal at
        if at + n > len(m):
            raise Refused(1)
        at += n
        return m[at - n:at]

    def length():
        a = take(1)[0]
        if a < 128:
            return a
        b = take(1)[0]
        if b == 0:
            raise Refused(2)
        if b < 128:
            return a & 127 | b << 7
        c = take(1)[0]
        if not 0 < c < 4:
            raise Refused(2)
        return a & 127 | (b & 127) << 7 | c << 14

    version, first = 0, take(1)[0]
    if first & 128:
        if first != 128:
            raise Refused(3)
        version, first = 1, take(1)[0]
        if first & 128:
            raise Refused(4)
    signers, rosign, rorest = first, take(1)[0], take(1)[0]
    n = length()
    if n > 255:
        raise Refused(7)
    if rosign >= signers or signers + rorest > n:
        raise Refused(4)
    keysat = at
    take(32 * n)
    hashat = at
    take(32)
    count = length()
    if count > 64:
        raise Refused(7)
    ixs = []
    for _ in range(count):
        start = at
        prog = take(1)[0]
        accs = take(length())
        ixs.append((start, prog, accs, take(length())))
    w = r = looks = 0
    if version:
        looks = length()
        if looks > 255:
            raise Refused(7)
        for _ in range(looks):
            take(32)
            a = length()
            w += a
            if w > 255:
                raise Refused(7)
            take(a)
            b = length()
            if a & 255 == 0 and b & 255 == 0 and a + b == 0:
                raise Refused(9)
            r += b
            if r > 255:
                raise Refused(7)
            take(b)
    if at != len(m):
        raise Refused(8)
    if n + w + r > 256:
        raise Refused(7)
    for _, prog, accs, _ in ixs:
        if prog == 0 or prog >= n:
            raise Refused(6)
        if any(a >= n + w + r for a in accs):
            raise Refused(5)
    return dict(version=version, signers=signers, rosign=rosign, rorest=rorest, keysat=keysat, n=n, hashat=hashat, ixs=ixs, looks=looks, w=w, r=r)
