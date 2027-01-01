"""Runs pico/main.py here, with a Game Boy's shift register on its pins."""
import random, sys, types
from pathlib import Path


class GameBoy:
    """The link port: on a falling clock it puts out its next bit, and on a rising one it takes one in."""
    def __init__(self):
        self.sb, self.pins, self.bits, self.now, self.edges, self.before = 0xA5, {2: 1, 3: 1, 4: 1}, 0, 0, [], []

    def clock(self, v):
        if v == self.pins[2]:
            return
        self.pins[2] = v
        self.edges.append(self.now)
        if v == 0:
            self.pins[4] = self.sb >> 7
        else:
            self.sb = self.sb << 1 & 255 | self.pins[3]
            self.bits += 1


gb = GameBoy()


class Pin:
    OUT, IN, PULL_UP = range(3)

    def __init__(self, n, mode, pull=None, value=None):
        self.n, self.mode = n, mode

    def value(self, v=None):
        if v is None:
            return gb.pins[self.n]
        assert self.mode == Pin.OUT
        gb.clock(v) if self.n == 2 else gb.pins.__setitem__(self.n, v)


sys.modules["machine"] = types.SimpleNamespace(Pin=Pin)
fake = types.SimpleNamespace(sleep_us=lambda n: setattr(gb, "now", gb.now + n))
sys.modules["time"] = fake
space = {"__name__": "pico"}
exec((Path(__file__).parent.parent / "pico/main.py").read_text(), space)
answer = space["answer"]

assert answer("?") == "pocket-signer 1"
for bad in ["", "x1", "xzz", "y00", "x0g", "hello"]:
    assert answer(bad) == "!", bad
was = 0xA5
for _ in range(300):
    todo = random.randbytes(random.randrange(1, 40))
    got = bytes.fromhex(answer("x" + todo.hex()).removeprefix("="))
    assert got == bytes([was]) + todo[:-1]   # a Game Boy that leaves SB alone sends each byte back with the next one
    was = todo[-1]
assert gb.bits % 8 == 0 and gb.pins[2] == 1
gaps = [b - a for a, b in zip(gb.edges, gb.edges[1:])]
assert min(gaps) >= 60 and min(gaps[15::16]) >= 1500
print("every byte goes both ways, highest bit first, with time in between")
