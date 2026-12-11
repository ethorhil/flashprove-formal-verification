#!/usr/bin/env python3
"""Split Lean 4 source into code and comments, and compare code text between two trees.

Used to show that the Lean files in this package differ from the working repository only in
comments (see README.md, "What was checked").

  lean_code_text.py strip FILE            print FILE with every comment removed
  lean_code_text.py compare DIR_A DIR_B   compare all *.lean files below the two directories;
                                          exit 0 if the file sets are equal and every file has
                                          the same code text, else list the differences, exit 1

A comment is a line comment (`--` to the end of the line) or a block comment (`/- ... -/`,
nested; this includes doc comments `/-- ... -/` and module docs `/-! ... -/`). String literals
(plain, interpolated and raw) and character literals are code and are never touched.
"""
import os
import sys


def segments(src):
    """Yield (kind, text) with kind in {'code', 'comment'}; the texts concatenate to src."""
    out = []
    i, n, start = 0, len(src), 0

    def flush(kind, end):
        nonlocal start
        if end > start:
            out.append((kind, src[start:end]))
        start = end

    def ident_char(c):
        return c.isalnum() or c in "_'!?." or ord(c) > 127

    while i < n:
        c = src[i]
        two = src[i:i + 2]
        if two == "--":
            flush("code", i)
            j = src.find("\n", i)
            j = n if j < 0 else j
            i = j
            flush("comment", i)
        elif two == "/-":
            flush("code", i)
            depth, i = 1, i + 2
            while i < n and depth:
                t = src[i:i + 2]
                if t == "/-":
                    depth, i = depth + 1, i + 2
                elif t == "-/":
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            flush("comment", i)
        elif c == '"':
            # raw string r"..." or r#"..."# (the r and #s were already consumed as code)
            k = i - 1
            hashes = 0
            while k >= 0 and src[k] == "#":
                hashes, k = hashes + 1, k - 1
            is_raw = k >= 0 and src[k] == "r" and (k == 0 or not ident_char(src[k - 1]))
            i += 1
            if is_raw:
                close = '"' + "#" * hashes
                j = src.find(close, i)
                i = n if j < 0 else j + len(close)
            else:
                while i < n and src[i] != '"':
                    i += 2 if src[i] == "\\" else 1
                i += 1
        elif c == "'" and (i == 0 or not ident_char(src[i - 1])):
            # character literal: 'x', '\n', '\'', '\x41', '\u{1F600}'
            if src[i + 1:i + 2] == "\\":
                j = src.find("'", i + 3)
                i = i + 1 if j < 0 or j - i > 12 else j + 1
            elif src[i + 2:i + 3] == "'":
                i += 3
            else:
                i += 1
        elif c == "«":
            j = src.find("»", i)
            i = n if j < 0 else j + 1
        else:
            i += 1
    flush("code", n)
    return out


def code_text(src):
    return "".join(t for k, t in segments(src) if k == "code")


def normal(code):
    """Code text with trailing blanks and empty lines dropped (comment removal leaves both)."""
    return [ln.rstrip() for ln in code.split("\n") if ln.strip()]


def lean_files(root):
    res = {}
    for d, _, fs in os.walk(root):
        if "/.lake" in d or "/.git" in d:
            continue
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(d, f)
                res[os.path.relpath(p, root)] = p
    return res


def main(argv):
    if len(argv) == 3 and argv[1] == "strip":
        sys.stdout.write(code_text(open(argv[2], encoding="utf-8").read()))
        return 0
    if len(argv) == 4 and argv[1] == "compare":
        a, b = lean_files(argv[2]), lean_files(argv[3])
        bad = 0
        for rel in sorted(set(a) - set(b)):
            print(f"only in A: {rel}")
            bad += 1
        for rel in sorted(set(b) - set(a)):
            print(f"only in B: {rel}")
            bad += 1
        same_bytes = comment_only = 0
        for rel in sorted(set(a) & set(b)):
            sa = open(a[rel], encoding="utf-8").read()
            sb = open(b[rel], encoding="utf-8").read()
            if sa == sb:
                same_bytes += 1
            elif normal(code_text(sa)) == normal(code_text(sb)):
                comment_only += 1
                print(f"comments differ: {rel}")
            else:
                bad += 1
                print(f"CODE DIFFERS: {rel}")
        print(f"files compared: {len(set(a) & set(b))}; identical: {same_bytes}; "
              f"comment-only differences: {comment_only}; code differences or missing: {bad}")
        return 1 if bad else 0
    sys.stderr.write(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
