"""The link cable's other side, for a Raspberry Pi Pico with MicroPython. Copy this file to the Pico as main.py.

It only moves bytes. Over USB it takes lines: "x", then bytes in hex. It sends them to the Game Boy one by one, and answers with
"=" and the bytes that came back meanwhile. "?" answers with "pocket-signer 1".

  GP2 -> clock          GP3 -> the Game Boy's input          GP4 <- the Game Boy's output          GND - GND

A Game Boy Color works with 5 V and a Pico with 3.3 V, so put a level shifter in between. Don't connect the cable's 5 V wire.
This hasn't been tried with a real console yet.
"""
import sys
import time
from machine import Pin

HALF = 60       # microseconds: about 8 kHz, as fast as two Game Boys
BETWEEN = 1500  # and this long between bytes, since the Game Boy needs up to a millisecond for each

clock, out, back = Pin(2, Pin.OUT, value=1), Pin(3, Pin.OUT, value=1), Pin(4, Pin.IN, Pin.PULL_UP)


def swap(byte):
    """Highest bit first. Both sides change their bit when the clock falls, and read when it rises."""
    got = 0
    for i in range(7, -1, -1):
        clock.value(0)
        out.value(byte >> i & 1)
        time.sleep_us(HALF)
        clock.value(1)
        got = got << 1 | back.value()
        time.sleep_us(HALF)
    return got


def answer(line):
    if line == "?":
        return "pocket-signer 1"
    if line[:1] != "x" or len(line) % 2 != 1:
        return "!"
    try:
        todo = bytes.fromhex(line[1:])
    except ValueError:
        return "!"
    got = bytearray()
    for b in todo:
        got.append(swap(b))
        time.sleep_us(BETWEEN)
    return "=" + got.hex()


if __name__ == "__main__":
    while True:
        line = sys.stdin.readline().strip()
        if line:
            print(answer(line))
