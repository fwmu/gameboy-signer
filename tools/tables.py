"""The constants that signing needs, worked out from their definitions."""
P = 2**255 - 19
L = 2**252 + 27742317777372353535851937790883648493
D = -121665 * pow(121666, P - 2, P) % P
W, M = 0xFF90, 0xFFB0


def primes(n):
    out, x = [], 2
    while len(out) < n:
        if all(x % p for p in out):
            out.append(x)
        x += 1
    return out


def root(n, k):
    """The whole part of the k-th root of n."""
    lo, hi = 0, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lo, hi = (mid, hi) if mid**k <= n else (lo, mid - 1)
    return lo


def add(p, q):
    (x1, y1), (x2, y2) = p, q
    t = D * x1 * x2 * y1 * y2
    return (x1 * y2 + x2 * y1) * pow(1 + t, P - 2, P) % P, (y1 * y2 + x1 * x2) * pow(1 - t, P - 2, P) % P


def base():
    y = 4 * pow(5, P - 2, P) % P
    xx = (y * y - 1) * pow(D * y * y + 1, P - 2, P) % P
    x = pow(xx, (P + 3) // 8, P)
    if (x * x - xx) % P:
        x = x * pow(2, (P - 1) // 4, P) % P
    return (x if x % 2 == 0 else P - x), y


def points():
    """For each i below 32: 0 to 8 times 256^i times the base point, as y + x, y - x and 2dxy."""
    out, power = bytearray(), base()
    for i in range(32):
        now = (0, 1)
        for _ in range(9):
            x, y = now
            for n in ((y + x) % P, (y - x) % P, 2 * D * x * y % P):
                out += n.to_bytes(32, "little")
            now = add(now, power)
        for _ in range(8):
            power = add(power, power)
        if i % 16 == 15:
            out += bytes(-len(out) % 0x4000)
    return bytes(out)


def source():
    row = lambda b: "\n".join("db " + ",".join(map(str, b[i:i + 32])) for i in range(0, len(b), 32))
    le = lambda n: n.to_bytes(8, "little")
    frac = lambda k: lambda p: root(p << 64 * k, k) & 2**64 - 1
    out = [f"W = {W}\nM = {M}\nLOWS = $CCC0"]
    # One row of a multiplication. a * b is f(a + b) - f(a - b), where f(n) is n * n / 4 without its fraction.
    code = ["mulrow:", "ld d, 0"]
    for j in range(32):
        code += [f"ldh a, [{W + j}]", "add a, d", "ld e, a", "ld a, 0", "adc a, 0", "ld d, a",
                 f"ldh a, [{M + j}]", "ld c, a", "add a, b", "ld l, a", "ld a, hi(SUMS)", "adc a, 0", "ld h, a",
                 "ld a, e", "add a, [hl]", "ld e, a", "inc h", "inc h", "ld a, d", "adc a, [hl]", "ld d, a",
                 "ld a, b", "sub c", "ld l, a", "ld a, hi(DIFFS)", "adc a, 0", "ld h, a",
                 "ld a, e", "sub [hl]", f"ldh [{W + j - 1}], a" if j else "push af", "inc h", "inc h"]
        code += ["ld a, d", "sbc a, [hl]", "ld d, a"]
    out.append("\n".join(code + [f"ldh [{W + 31}], a", "pop af", "ret"]))
    f = lambda n: n * n // 4
    sums = [f(n) for n in range(512)]
    diffs = [f(n) for n in range(256)] + [f(256 - n) for n in range(256)]
    low, high = lambda t: bytes(v & 255 for v in t), lambda t: bytes(v >> 8 for v in t)
    t38 = [38 * n for n in range(256)]
    out.append("SUMS = $7000\nDIFFS = $7400\nTIMES38 = $7800\norg $7000\n" + row(low(sums) + high(sums) + low(diffs) + high(diffs) + low(t38) + high(t38)))
    out.append("SHAINIT:\n" + row(b"".join(le(frac(2)(p)) for p in primes(8))))
    out.append("SHAK:\n" + row(b"".join(le(frac(3)(p)) for p in primes(80))))
    out.append("ORDER:\n" + row(L.to_bytes(32, "little")))
    # Z^(2^255 - 21): square slot 20 so many times, then some steps up to a 0. Slot 30 is 0, so adding it copies.
    out.append("""INVERT:
db 1, 2, 21, 20, 30, 0
db 2, 1, 24, 20, 2, 1, 21, 24, 21, 2, 20, 21, 30, 0
db 1, 1, 20, 20, 24, 2, 25, 20, 30, 0
db 5, 1, 20, 20, 25, 2, 25, 20, 30, 0
db 10, 1, 20, 20, 25, 2, 26, 20, 30, 0
db 20, 1, 20, 20, 26, 0
db 10, 1, 20, 20, 25, 2, 25, 20, 30, 0
db 50, 1, 20, 20, 25, 2, 26, 20, 30, 0
db 100, 1, 20, 20, 26, 0
db 50, 1, 20, 20, 25, 0
db 5, 1, 20, 20, 21, 0
db 0""")
    return "\n".join(out)
