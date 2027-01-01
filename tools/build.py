"""Builds build/signer.gb: python3 tools/build.py"""
import hashlib
import json
from pathlib import Path

from asm import assemble
from font import tiles
import tables
from solana import KNOWN, SYSTEM, key, message

root = Path(__file__).parent.parent
# The first key of RFC 8032's examples. Everyone knows it, so it must never hold anything.
SEED = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
PUBLIC = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
# The same for the ROM that asks for its words. Everyone knows these too.
WORDS = "game boy never keep any secret inside clean memory when you sign".split()
WORDS_PUBLIC = bytes.fromhex("ae4b1de7461fcea2284d14e561f43072d5371cc682f86aca72460917a56766bd")
fake = lambda name: hashlib.sha256(name.encode()).digest()
u64 = lambda n: n.to_bytes(8, "little")
TOKEN, ATA, BUDGET, MEMO, USDC = KNOWN[1][0], KNOWN[3][0], KNOWN[4][0], KNOWN[5][0], KNOWN[6][0]


u32 = lambda n: n.to_bytes(4, "little")
SQUADS, SEEN = KNOWN[7][0], KNOWN[8][0]
APPROVE = hashlib.sha256(b"global:proposal_approve").digest()[:8] + b"\0"


def proposal(squad, number, source, to, lamports):
    """What Squads keeps on chain for a proposal that sends SOL."""
    return (hashlib.sha256(b"account:VaultTransaction").digest()[:8] + squad + fake("maker") + u64(number) + bytes([255, 0, 254]) + u32(0) + bytes([1, 1, 1]) + u32(3)
            + source + to + SYSTEM + u32(1) + bytes([2]) + u32(2) + bytes([0, 1]) + u32(12) + u32(2) + u64(lamports) + u32(0))


def demos(me=PUBLIC):
    friend, mine, theirs, thief, dex, pool = map(fake, ["friend", "my usdc", "their usdc", "thief", "dex", "pool"])
    voters = [me, *map(fake, ["proposal", "squad", "content"]), SQUADS, SEEN]
    return [
        ("Send 1.5 SOL", message([1, 0, 1], [me, friend, SYSTEM], fake("a"), [(2, [0, 1], (2).to_bytes(4, "little") + u64(1_500_000_000))])),
        ("Pay 25 USDC", message([1, 0, 4], [me, mine, theirs, USDC, TOKEN, BUDGET, MEMO], fake("b"), [
            (5, [], b"\x02" + (60_000).to_bytes(4, "little")), (5, [], b"\x03" + u64(5_000)),
            (4, [1, 3, 2, 0], b"\x0c" + u64(25_000_000) + b"\x06"), (6, [0], b"pizza, thanks!")])),
        ("Claim FREE airdrop!", message([1, 0, 3], [me, mine, thief, TOKEN, MEMO, SYSTEM], fake("c"), [
            (4, [], b"Claim 5000 USDC now"), (3, [1, 0], b"\x06\x02\x01" + thief), (5, [0, 2], (2).to_bytes(4, "little") + u64(2_000_000))])),
        ("Swap on some DEX", message([1, 0, 2], [me, mine, pool, dex, TOKEN], fake("d"), [
            (3, [0, 1, 2, 5, 6, 7, 4], bytes.fromhex("e517cb977ae3ad2a") + u64(1_000_000) + u64(0))], [(fake("table"), [4, 9], [1])])),
        ("Multisig vote", message([1, 0, 4], voters, fake("e"), [(5, [1, 3], proposal(voters[2], 42, fake("vault"), friend, 5_000_000_000)), (4, [2, 0, 1], APPROVE)])),
        ("Blind vote", message([1, 0, 4], voters, fake("f"), [(4, [2, 0, 1], APPROVE)])),
    ]


def source(own):
    out = [(root / "src" / f).read_text() for f in ["main.asm", "sign.asm", "text.asm", "show.asm"]]
    row = lambda b: "\n".join("db " + ",".join(map(str, b[i:i + 32])) for i in range(0, len(b), 32))
    out.append(f"KNOWNS = {len(KNOWN)}\nKNOWN:\n" + "\n".join(row(k) for k, _ in KNOWN))
    out.append("KNOWNAME: dw " + ", ".join(f"KN{i}" for i in range(len(KNOWN))))
    out += [f'KN{i}: db "{n}", 0' for i, (_, n) in enumerate(KNOWN)]
    all_ = demos(own or PUBLIC)
    out.append(f"NDEMOS = {len(all_) + 2}\nDEMOS: dw " + ", ".join(f"DN{i}, DM{i}" for i in range(len(all_))) + ", OWN, OWN + 18, DNC, 0")
    late = [(root / "src" / f).read_text() for f in ["multisig.asm", "cable.asm"]] + ['DNC: db "From the link cable", 0']   # there is no room for these before the reader
    for i, (name, m) in enumerate(all_):
        (out if i < 4 else late).append(f'DN{i}: db "{name}", 0\nDM{i}: dw {len(m)}\n' + row(m))
    out.append("FONT:\n" + row(tiles()) + "\nPUBKEY:\n" + row(own or PUBLIC))
    if not own:
        out.append("SEED:\n" + row(SEED) + "\nsignnow:\n  call signscreen\n  call sign\n  jp clear")
    # A slot for a transaction of your own: 18 bytes for its name, then its length and the message. The web page fills it in,
    # and FIRST is the line of the menu to start on.
    out.append(tables.source() + '\norg $67FF\nFIRST: db 0\nOWN: db "Your own (empty)", 0, 0\ndw 0\nds 1167')
    out.append("org $33F0\n  jp wiped\n")
    out.append((root / "src" / "reader.asm").read_text())   # what Lean wrote: see lean/Reader.lean
    asm = lambda f: (root / "src" / f).read_text()
    out.append(asm("wiped.asm") + (asm("words_text.asm") if own else "notyours = menu\n"))
    out += late
    return "\n".join(out)


def build(extra="", own=None):
    """`extra` is code that only the tests add. `own` is a public key: then the ROM asks for the 12 words of that key, and has no secret in it."""
    text = source(own)
    if own:
        extra = (root / "src/words.asm").read_text() + extra
    code, rest = text.split("\norg $7000\n")
    rom, names, used = assemble(code + "\n" + extra + "\norg $7000\n" + rest)
    table = tables.points()
    assert names["copy"] < 0x3F00 and names["addstep"] < 0x3F00   # they run while another bank is in
    rom += table
    used += len(table)
    assert len(rom) == 0x10000
    if own:
        list_ = (root / "tools/words.txt").read_text().split()
        assert len(list_) == 2048 and list_ == sorted(list_) and max(map(len, list_)) == 8
        assert names["makeseed"] < 0x3F00 and names["askwords"] < 0x3F00
        rom += b"".join(w.encode().ljust(8, b"\0") for w in list_)
        rom += bytes(0x20000 - len(rom))
        used += 0x4000
        rom[0x148] = 2                  # 128 KB
    x = 0
    for b in rom[0x134:0x14D]:
        x = x - b - 1 & 255
    rom[0x14D] = x
    s = sum(rom) & 0xFFFF
    rom[0x14E:0x150] = s.to_bytes(2, "big")
    return bytes(rom), names, used


def seed(words):
    """The key that 12 words make. Not BIP39: see src/words.asm."""
    return hashlib.sha512(b"gameboy-signer/1 " + " ".join(words).encode()).digest()[:32]


if __name__ == "__main__":
    (root / "build").mkdir(exist_ok=True)
    rom, names, used = build(own=WORDS_PUBLIC)
    (root / "build/never-stored.gb").write_bytes(rom)
    print(f"build/never-stored.gb: {used:,} of {len(rom):,} bytes used")
    rom, names, used = build()
    (root / "build/signer.gb").write_bytes(rom)
    # Where the web page finds things in the file and in memory
    places = {k.lower(): names[k] for k in ("SEED", "PUBKEY", "OWN", "FIRST", "SIG", "MLEN", "MSG", "SHADOW")}
    places["line"] = len(demos())   # of your own transaction, in the menu
    (root / "build/signer.json").write_text(json.dumps(places) + "\n")
    print(f"build/signer.gb: {used:,} of {len(rom):,} bytes used")
