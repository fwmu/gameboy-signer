"""The screens for a vote in Squads: what the proposal does, and whether anything in the transaction checks it."""
import random
from harness import message, names, run
from build import APPROVE, SEEN, SQUADS, demos, fake, proposal
from solana import b58, message as tx

rng = random.Random(8)
ME, FRIEND = demos()[0][1][4:36], fake("friend")


def page(m, i, rows=32):
    out = ""
    for top in range(0, rows, 16):
        (got,), _ = run("TPAGE", message(m) + [(names["CHOICE"], bytes([top])), (names["WHY"], bytes([i]))], [(names["SHADOW"] + 20, 320)])
        out += "".join(chr(c + 32) for c in got)
    return out


good = proposal(fake("squad"), 42, fake("vault"), FRIEND, 5_000_000_000)
keys = [ME, fake("proposal"), fake("squad"), fake("content"), SQUADS, SEEN, fake("other")]
check, vote = lambda data=good, accs=(1, 3): (5, list(accs), data), (4, [2, 0, 1], APPROVE)
make = lambda *ixs: tx([1, 0, 5], keys, fake("h"), list(ixs))

p = page(make(check(), vote), 0).replace(" ", "")
assert p.startswith("GOONONLYIFPROPOSAL42DOESTHIS:SEND5SOL") and b58(fake("vault")) in p and b58(FRIEND) in p, p
# The fixed bytes of a payment: change any one, and the screen no longer says what it does. The others may be anything.
free = {*range(8, 83), *range(94, 158), *range(209, 217)}
spots = [i for i in range(221) if i not in free]
for i in spots + rng.sample(sorted(free), 12):
    bad = bytearray(good)
    bad[i] ^= 1 << rng.randrange(8)
    said = page(make(check(bytes(bad)), vote), 0, 16)
    assert said.startswith("GO ON ONLY IF" if i in free else "A proposal, but I"), (i, said)
for data in (good[:-1], good + b"\0", b"", good + bytes(256)):
    assert page(make(check(data), vote), 0, 16).startswith("A proposal, but I"), len(data)

blind, seen = "nothing here", "Checked by step "
at = lambda i, *ixs: page(make(*ixs), i, 16)
assert seen + "1" in at(1, check(), vote) and seen + "2" in at(0, vote, check()) and seen + "3" in at(1, check(accs=(6, 3)), vote, check())
for ixs in [(vote,), (check(accs=(6, 3)), vote), (check(accs=(3, 1)), vote), (check(accs=(1,)), vote), (check(accs=(1, 3, 2)), vote)]:
    assert blind in at(len(ixs) - 1, *ixs), ixs
for data in (APPROVE[:-1], APPROVE[:-1] + b"\1", bytes(9)):
    assert at(0, (4, [2, 0, 1], data)).startswith("I can't read this"), data
print(f"{len(spots)} fixed bytes, and every kind of vote ok")
