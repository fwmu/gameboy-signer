"""Ed25519 as RFC 8032 writes it, slow and plain. The reference for the ROM."""
import hashlib, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "tools"))
from tables import L, P, add, base

h = lambda *b: int.from_bytes(hashlib.sha512(b"".join(b)).digest(), "little")
pack = lambda p: (p[1] | (p[0] & 1) << 255).to_bytes(32, "little")


def times(n, p):
    out = (0, 1)
    while n:
        if n & 1:
            out = add(out, p)
        p, n = add(p, p), n >> 1
    return out


def scalar(seed):
    d = hashlib.sha512(seed).digest()
    return int.from_bytes(d[:32], "little") & (1 << 254) - 8 | 1 << 254, d[32:]


def public(seed):
    return pack(times(scalar(seed)[0], base()))


def sign(seed, m):
    a, prefix = scalar(seed)
    r = h(prefix, m) % L
    rp = pack(times(r, base()))
    return rp + ((r + h(rp, public(seed), m) * a) % L).to_bytes(32, "little")


# RFC 8032's own examples 1 to 3
for seed, m, sig in [
    ("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60", "", "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"),
    ("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb", "72", "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"),
    ("c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7", "af82", "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a")]:
    assert sign(bytes.fromhex(seed), bytes.fromhex(m)).hex() == sig, "the reference itself is wrong"
