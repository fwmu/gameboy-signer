"""A small SM83 (Game Boy CPU) assembler. One instruction per line, `name:` for a label, `.name` for one that
belongs to the label before it. `;` starts a comment. Also: db, dw, ds, org, and `NAME = value`."""
import re

R8 = ["b", "c", "d", "e", "h", "l", "[hl]", "a"]
R16 = ["bc", "de", "hl", "sp"]
STACK = ["bc", "de", "hl", "af"]
CC = ["nz", "z", "nc", "c"]
ALU = ["add", "adc", "sub", "sbc", "and", "xor", "or", "cp"]
ROT = ["rlc", "rrc", "rl", "rr", "sla", "sra", "swap", "srl"]
PLAIN = {"nop": [0], "rlca": [7], "rrca": [15], "stop": [16, 0], "rla": [23], "rra": [31], "daa": [39], "cpl": [47], "scf": [55], "ccf": [63],
         "halt": [118, 0], "ret": [201], "reti": [217], "di": [243], "ei": [251]}


class Bad(Exception):
    pass


def split(text):
    out, depth, quote, now = [], 0, False, ""
    for c in text:
        if c == '"':
            quote = not quote
        if not quote:
            depth += (c in "([") - (c in ")]")
            if c == "," and depth == 0:
                out.append(now.strip())
                now = ""
                continue
        now += c
    return out + [now.strip()] if now.strip() else out


def assemble(source, size=0x8000):
    lines, scope, names = [], "", {}
    for n, line in enumerate(source.split("\n"), 1):
        line = re.match(r"""(?:"[^"]*"|'.'|[^;"])*""", line)[0].strip()
        while (m := re.match(r"(\.?\w+):\s*", line)):
            name = m[1]
            if name[0] == ".":
                name = scope + name
            else:
                scope = name
            lines.append((n, scope, "label", name))
            line = line[m.end():]
        if line:
            lines.append((n, scope, "code", line))
    rom, used = bytearray(size), {}
    for last in (False, True):
        pc = 0

        def value(text, scope):
            text = re.sub(r"'(.)'", lambda m: str(ord(m[1])), text)
            text = re.sub(r"(?<![\w.])\.(\w+)", lambda m: scope + "." + m[1], text)
            text = re.sub(r"\$([0-9a-fA-F]+)", r"0x\1", text).replace("//", "/").replace("/", "//")

            def name(m):
                if m[0] in ("lo", "hi"):
                    return m[0]
                if m[0] in names:
                    return str(names[m[0]])
                if last:
                    raise Bad(f"no such name: {m[0]}")
                return "0x100"
            text = re.sub(r"(?<![\w.])[A-Za-z_][\w.]*", name, text)
            return eval(text, {"lo": lambda v: v & 255, "hi": lambda v: v >> 8 & 255, "__builtins__": {}})

        for n, scope, kind, text in lines:
            try:
                if kind == "label":
                    if not last and text in names:
                        raise Bad(f"{text} is there twice")
                    if last and names[text] != pc:
                        raise Bad(f"{text} moved")
                    names[text] = pc
                    continue
                m = re.match(r"(\w+)\s*=\s*(.+)$", text)
                if m:
                    names[m[1]] = value(m[2], scope)
                    continue
                op, _, rest = text.partition(" ")
                op, a = op.lower(), split(rest)
                if op == "org":
                    pc = value(a[0], scope)
                    continue
                code = encode(op, a, pc, lambda t: value(t, scope), last)
                if last:
                    for i, b in enumerate(code):
                        if pc + i in used:
                            raise Bad(f"${pc + i:04x} is already used by line {used[pc + i]}")
                        used[pc + i] = n
                        rom[pc + i] = b
                pc += len(code)
            except (Bad, SyntaxError, NameError, TypeError, IndexError, ValueError) as e:
                raise SystemExit(f"line {n}: {text}\n  {type(e).__name__}: {e}")
    return rom, names, len(used)


def encode(op, a, pc, value, last):
    low = [x.lower() for x in a]

    def byte(t, signed=False):
        v = value(t)
        if last and not -128 <= v <= 255:
            raise Bad(f"{v} is not a byte")
        return v & 255

    def word(t):
        v = value(t)
        if last and not -32768 <= v <= 65535:
            raise Bad(f"{v} is not a word")
        return [v & 255, v >> 8 & 255]

    def inside(t):
        return t[1:-1] if t[0] == "[" and t[-1] == "]" else None

    if op == "db":
        out = []
        for t in a:
            out += list(t[1:-1].encode()) if t[0] == '"' else [byte(t)]
        return out
    if op == "dw":
        return [b for t in a for b in word(t)]
    if op == "ds":
        return [byte(a[1]) if len(a) > 1 else 0] * value(a[0])
    if op in PLAIN and not a:
        return PLAIN[op]
    if op in ALU:
        if op == "add" and low[0] == "hl":
            return [9 + 16 * R16.index(low[1])]
        if op == "add" and low[0] == "sp":
            return [0xE8, byte(a[1])]
        t = a[-1]
        if len(a) == 2 and low[0] != "a":
            raise Bad("only a")
        i = ALU.index(op)
        return [0x80 + 8 * i + R8.index(t.lower())] if t.lower() in R8 else [0xC6 + 8 * i, byte(t)]
    if op in ("inc", "dec"):
        d = op == "dec"
        return [3 + 16 * R16.index(low[0]) + 8 * d] if low[0] in R16 else [4 + 8 * R8.index(low[0]) + d]
    if op in ROT:
        return [0xCB, 8 * ROT.index(op) + R8.index(low[0])]
    if op in ("bit", "res", "set"):
        return [0xCB, 0x40 * (1 + ["bit", "res", "set"].index(op)) + 8 * value(a[0]) + R8.index(low[1])]
    if op in ("push", "pop"):
        return [(0xC5 if op == "push" else 0xC1) + 16 * STACK.index(low[0])]
    if op == "rst":
        return [0xC7 + value(a[0])]
    if op == "ret":
        return [0xC0 + 8 * CC.index(low[0])]
    if op == "jp" and low[0] == "hl":
        return [0xE9]
    if op in ("jp", "call"):
        base = ([0xC2 if op == "jp" else 0xC4][0] + 8 * CC.index(low[0])) if len(a) == 2 else (0xC3 if op == "jp" else 0xCD)
        return [base] + word(a[-1])
    if op == "jr":
        d = value(a[-1]) - pc - 2
        if last and not -128 <= d <= 127:
            raise Bad(f"{d} is too far for jr")
        return [0x20 + 8 * CC.index(low[0]) if len(a) == 2 else 0x18, d & 255]
    if op == "ldh":
        if low == ["[c]", "a"]:
            return [0xE2]
        if low == ["a", "[c]"]:
            return [0xF2]
        return [0xE0, value(inside(a[0])) & 255] if low[1] == "a" else [0xF0, value(inside(a[1])) & 255]
    if op == "ld":
        d, s = low
        special = {("[bc]", "a"): 0x02, ("[de]", "a"): 0x12, ("[hl+]", "a"): 0x22, ("[hl-]", "a"): 0x32,
                   ("a", "[bc]"): 0x0A, ("a", "[de]"): 0x1A, ("a", "[hl+]"): 0x2A, ("a", "[hl-]"): 0x3A, ("sp", "hl"): 0xF9}
        if (d, s) in special:
            return [special[d, s]]
        if d in R16:
            if d == "hl" and s.startswith("sp"):
                return [0xF8, byte(a[1][2:].strip().lstrip("+") or "0")]
            return [1 + 16 * R16.index(d)] + word(a[1])
        if d in R8 and s in R8:
            if d == s == "[hl]":
                raise Bad("that is halt")
            return [0x40 + 8 * R8.index(d) + R8.index(s)]
        if d == "a" and inside(a[1]):
            return [0xFA] + word(inside(a[1]))
        if s == "a" and inside(a[0]):
            return [0xEA] + word(inside(a[0]))
        if s == "sp" and inside(a[0]):
            return [0x08] + word(inside(a[0]))
        if d in R8:
            return [6 + 8 * R8.index(d), byte(a[1])]
    raise Bad("no such instruction")
