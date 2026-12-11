# Vertex hash test vectors (number 166)

`vertices.json` holds 103 real Merkle vertex hashes from FlashProve's full-size example. Each tuple
is `{cfg, l, r, d}` with `d = H(166, 0, 0, cfg; l ++ r)` (`Fmt.vertexW`, upstream `lean/Fmt/Rules7.lean:209`).

Where they come from: `example.proof` opens the stored leaf table (copy 0, depth 32) at 64
positions (shared chain, round 4, `LOC`). The script hashes those 64 leaves itself, walks the tree
with the given digests from the file (FORMAT.md R7.9), and keeps the full leaf-to-root paths of the
first 4 positions: 4 x 32 vertices, 103 after removing the ones near the root that the paths share.
`cfg` is the configuration digest of `config/policy.txt`, `layout.txt` and `KL.bin` (R4.9).
The root is bytes 8..40 of `ivk/leaf/0.bin`. `provenance` lists file offsets, positions and where
each `l` and `r` comes from (a given digest, a leaf, or a computed vertex).

Re-run (from the repository's top, with `../upstream/FlashProve` present):

    python3 -I tools/extract_vertices.py    # rewrites vertices.json, same bytes each time
    python3 -I tools/check_vertices.py      # one line, PASS or FAIL

What was checked: the walk over all 64 leaves and 1610 given digests ends in the root of
`ivk/leaf/0.bin`. The checker recomputes every `d`, follows each path to that root, and compares cfg,
the root, the leaf digests and the given digests with the upstream files. The offsets and positions
also agree with the upstream parser's output (`tools/parser/parse_files.py --lines`; pass it to
`extract_vertices.py --lines FILE`).
