"""Small literal reader reused from the M4 prep pack's schedule_census.py.
Discovery only. Rejects unsupported syntax; never treated as a Lean proof.
"""
import json
import re

def uncomment(s):
    """Preserve byte positions and newlines, including nested block comments."""
    chars = list(s)
    i = 0
    while i < len(s):
        if s[i] == '"':
            i += 1
            while i < len(s):
                if s[i] == "\\":
                    i += 2
                elif s[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        elif s.startswith("--", i):
            end = s.find("\n", i)
            end = len(s) if end < 0 else end
            chars[i:end] = " " * (end - i)
            i = end
        elif s.startswith("/-", i):
            start, depth = i, 1
            i += 2
            while depth and i < len(s):
                if s.startswith("/-", i):
                    depth += 1
                    i += 2
                elif s.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError("Unclosed comment")
            for j in range(start, i):
                if chars[j] != "\n":
                    chars[j] = " "
        else:
            i += 1
    return "".join(chars)


class Literal:
    def __init__(self, s, pos=0):
        self.s, self.pos = s, pos

    def ws(self):
        while self.pos < len(self.s) and self.s[self.pos].isspace():
            self.pos += 1

    def value(self):
        self.ws()
        start = self.pos
        c = self.s[self.pos]
        if c in "[(⟨":
            close = {"[": "]", "(": ")", "⟨": "⟩"}[c]
            self.pos += 1
            xs = []
            self.ws()
            while self.s[self.pos] != close:
                xs.append(self.value())
                self.ws()
                if self.s[self.pos] == close:
                    break
                if self.s[self.pos] != ",":
                    raise ValueError(f"Expected comma at {self.pos}")
                self.pos += 1
                self.ws()
            self.pos += 1
            return xs if c == "[" else tuple(xs)
        if c == '"':
            obj, n = json.JSONDecoder().raw_decode(self.s[self.pos:])
            self.pos += n
            return obj
        m = re.match(r"(?:[0-9]+|\.(?:K[0-9]+|frame)|none\b|some\b|true\b|false\b)", self.s[self.pos:])
        if not m:
            raise ValueError(f"Unsupported literal at {start}: {self.s[start:start+40]!r}")
        word = m[0]
        self.pos += len(word)
        if word == "some":
            x = self.value()
            if type(x) is not int:
                raise ValueError("Expected Nat after some")
            return x
        if word == "none":
            return None
        if word in ("true", "false"):
            return word == "true"
        return word[1:] if word.startswith(".") else int(word)


def at_def(s, name):
    m = re.search(r"\bdef " + re.escape(name) + r"\b", s)
    if not m:
        raise ValueError(f"Missing definition {name}")
    return Literal(s, s.index(":=", m.end()) + 2)
