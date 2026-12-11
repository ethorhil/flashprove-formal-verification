#!/usr/bin/env python3
"""K3-C: the plan string of a K3 place (one letter per round: 'a' + shape index into
K3ChunkKey.shapes0), from a fixtures/key/*/payload.json. Checks each round's entry name, message
words, kind, verifier blocks and drawn count against the shape. Test data only.
usage: python3 -I tools/k3_chunk_plan.py fixtures/key/key_c1_l0_p2/payload.json"""
import json, sys
# (upstream name, message words, kind, K, drawE) in shapes0 order
SHAPES = [("PSC round", 6, "elems", 5, 1), ("PSC round", 3, "elems", 5, 1),
          ("PSC epsilon", 3, "join", 5, 1), ("PSC Y", 6, "elems", 9, 1), ("PSC Y", 9, "elems", 9, 1),
          ("PSC values", 6, "nothing", 0, 0), ("PSC values", 3, "nothing", 0, 0),
          ("PSC values", 9, "nothing", 0, 0), ("LINE", 0, "elems", 5, 1), ("LKP", 0, "elems", 5, 1),
          ("JOIN", 0, "elems", 27, 6), ("ZERO", 0, "elems", 63, 14)]
d = json.load(open(sys.argv[1]))
out = []
for r in d["rounds"]:
    key = (r["entry"], len(r["msg_words"]), r["kind"], r["K_blocks"], len(r["drawn_elems"]))
    if key not in SHAPES:
        sys.exit(f"round r={r['r']}: shape {key} not in shapes0")
    assert r["work"] == 0
    out.append(chr(97 + SHAPES.index(key)))
print("".join(out))
