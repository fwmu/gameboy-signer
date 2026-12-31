"""Which buttons pick a word in the ROM that asks for them."""
from pathlib import Path

LIST = (Path(__file__).parent.parent / "tools/words.txt").read_text().split()


def presses(word):
    """For each letter the shorter way round the letters that can come there, then A."""
    out, spot = [], 0
    while True:
        fit = [w for w in LIST if w[:spot] == word[:spot]]
        letters = sorted({w[spot:spot + 1] for w in fit})
        n = letters.index(word[spot:spot + 1])
        out += [8] * n if n <= len(letters) - n else [4] * (len(letters) - n)
        out.append(16)
        if len([w for w in fit if w[spot:spot + 1] == word[spot:spot + 1]]) == 1:
            return out
        spot += 1
