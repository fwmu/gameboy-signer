"""Runs the finished ROM in PyBoy, an emulator that we didn't write: press the buttons, sign, and check the result."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "tools"))
import build, ed25519
from pyboy import PyBoy

rom, names, _ = build.build()
gb = PyBoy(os.path.join(os.path.dirname(__file__), "..", "build", "signer.gb"), window="null", cgb=True)
gb.set_emulation_speed(0)


def text():
    at = names["SHADOW"]
    return "\n".join("".join(chr(gb.memory[at + 20 * y + x] + 32) for x in range(20)) for y in range(18))


def press(*buttons, wait=60):
    for b in buttons:
        gb.button_press(b)
    gb.tick(4)
    for b in buttons:
        gb.button_release(b)
    gb.tick(wait)


gb.tick(400)
assert "Send 1.5 SOL" in text(), text()
gb.screen.image.convert("RGB").save("build/menu.png")
press("a")
assert "You send" in text() and "1.5 SOL" in text(), text()
gb.screen.image.convert("RGB").save("build/send.png")
press("right")
assert "The whole thing" in text(), text()
for _ in range(20):
    if "Press START" in text():
        break
    press("a")
gb.button_press("a")
gb.button_press("b")
gb.tick(6)
gb.button_release("a")
gb.button_release("b")
for frames in range(0, 4000, 20):
    if "SIGNED" in text():
        break
    gb.tick(20)
sig = bytes(gb.memory[names["SIG"] + i] for i in range(64))
gb.screen.image.convert("RGB").save("build/signed.png")
assert sig == ed25519.sign(build.SEED, build.demos()[0][1]), (sig.hex(), text())
print(f"signed in PyBoy after about {frames / 59.7:.0f} s, and the signature is right")
gb.stop(save=False)
