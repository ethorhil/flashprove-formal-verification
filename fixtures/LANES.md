> **In this package:** only the fixtures that a Lean module, a tool or a harness in this package
> reads are included (`vertex/`, `cnt/`, `k1/`–`k5/`, `k7/`, `k8/`, `key/key_c1_l0_p2/`). The reference payloads for the
> other kinds and for the key and link arms (`k6/`, `k9/`–`k15/`, the rest of `key/`, `link/`, about 22 MB) are
> described below but not included; `lanes-index.json` still lists their hashes.

<!-- Imported from Codex 4.6 prep job 4 (build server codex/4-6-lanes @ 9a6362d, out/job4/fixtures/README.md). Extraction tools (Extract.lean, K8Words.lean) and validation stay on the build server under out/job4/. -->
# Stored full-size reference payloads

`k<N>/payload.json` holds the first proof-arm instance of each requested kind except K15,
which exists only in the link arm. `key/<instance>/` and `link/<instance>/` cover every census
instance, including frames. The selection generator can add `*-first-round-bearing/` examples when needed;
all requested first proof-kind instances in this census already have rounds. `lanes-index.json` is the inventory (payload hashes).

Schema follows `fixtures/k7/reply-round.json`: label (`lab`), counter before the round (`r`),
one-based hashed index, kind, work, K_blocks, rho_hex, msg_hex, little-endian msg_words, nonce,
next_hex. Each payload wraps the instance's complete `rounds` array and adds decoded draws,
opening positions, columns, salts, given sibling digests and root. `given_hex` is the compressed
walk's stored sibling list, **not** one full path per leaf. `root_hex` is the strict reader's
computed walk result. No synthetic state or cut digest is supplied.

`msg_hex`, `msg_words`, nonce, columns, salts and given siblings come from original file bytes
through upstream `Proof.readProof`, `Key.readKey`, `Entry.read`. Public inputs come from the
stored request/reply and ID. Draws, chain values, run values and opening roots are **derived by
upstream** from those bytes, as in the K7 tool. They are not independently recomputed expected
arithmetic outputs. K8 has no stored message words: its trits are Fiat-Shamir draws. All signed
trits of its first instance are retained (JSON integers -1, 0, 1).

The proof/key replay uses upstream written dry descriptors and checks round count and final rho
against the original-file strict reader. Link descriptors come from the actual entry block.
The census-to-instance assignment is tested indexing, not a new proof of the live schedule.
A roundless payload has `rounds: []`; this does not certify its state transition or omit its work
from the eventual lane. These are decoded input/reference fixtures, not CLean prover/public cell
layouts: those layouts and each kind's compact state have not yet been implemented.

`public-claim.json` uses the current contract shape 24 prompt / 1001 output tokens. The last output
is the separately stored `example.y` token; the older K7 fixture's 1000 output tokens exclude it.
Each payload's `public_claim` path is relative to that payload's directory.

Reproduce from the workspace root:

```
python3 out/job4/prepare.py
bash out/job4/run.sh
bash out/job4/post.sh
python3 out/job4/finalize.py
```

The run is offline, under `logs/lean.lock`, using original immutable upstream files.
Scripts load the copied source-matched K7 native library in `../evidence/libk7.so`
(the source match and binary hash are recorded in `native-library.json`). Full source
hashes, strict-reader/replay checks and process measurements are in `../evidence/`.

`K8/draw-words.json` adds the packed words returned by upstream queryW.
`K8Words.lean` checks their complete signed-trit decoding against the strict reader
and their next rho against the payload. They are derived output, not stored message bytes.
