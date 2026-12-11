# Narrow layout for the proved vertex circuit (draft, 6 Nov 2026)

Today one vertex is one 14,113-column row with 9,505 lookups: proof 36 MB, and the generated Rust
only builds at opt-level 0. This layout moves each G call to its own narrow row, as the cost test
did, but keeps every proof against FlashProve's definitions. Status words: proved / drafted / not done.

## Layout
- **Channel `blake2b_g`** (20 field elements). Words travel as two 32-bit limbs `(lo, hi)`.
  Message `(s0, s1, a, b, c, d, a', b', c', d')`. **Guarantee `GOK`:** all 20 limbs are `< 2^32`,
  and `a' = (Run.Blake2b.G s0 s1 a b c d).a`, same for `b'`, `c'`, `d'`, each word read as the
  `UInt64` `lo + 2^32·hi`. So it is stated against FlashProve's own `G`, not ours.
- **`blake2b_g` chip** (demand mode, one row per distinct G fact). Row: the six input words as
  bytes (48 cells), range-checked through `bytes`; the proved `G.circuit` (144 cells); the
  multiplicity. It pushes the message with limbs packed from bytes (no extra cells).
  **193 columns, 145 lookups.** Proved (below).
- **`vertex` row** (demand mode, one per vertex tuple, as now). Holds `cfg, l, r` (96 bytes,
  range-checked), the 4 salt XORs (32 cells), the outputs of all 96 G calls as limbs (768 cells,
  96 pulls from `blake2b_g`), and the feed-forward of the 4 digest words: 8 words split back into
  bytes (64 cells, 64 range checks) and 8 `Xor64` (64 cells; the last 4 are `d`). Message words
  and constants (`t = 80`, `f0 = ones`) are linear forms, not cells. It pushes `(cfg, l, r, d)` on
  `vertex` with today's guarantee `VertexOK`. **About 1,025 columns, 353 lookups.**
- **Tables** `bytes` (256) and `byte_xor` (65,536), unchanged. Table order for
  `tableSoundness_of_soundChannels`: `[vertex, blake2b_g, bytes, byte_xor]` (each puller before
  its pusher). No cycle: the G chip pulls only `bytes`.
- **Rows per compression:** 1 vertex row + 96 G rows (fewer when G facts repeat: with one `cfg`,
  the first-round G calls on constant lanes are shared by all vertices).

## What carries over unchanged
`G.soundness`/`completeness`, `GBridge` (`refG_eq`, `spec_eq_G`), `Round.chain` and
`Compress.chain` (both take sub-specs as hypotheses about values, so they accept "virtual" words
`U64.fromUInt64 w.toU` built from limbs), `Bytes` and `Vertex.spec_vertexW`, the `VertexOK` channel,
`Slice.verifier`/`pullAll` and the shape of `Slice.soundness`.

## New lemmas (estimate about 1,500 Lean lines; about 500 proved)
All proved pieces are in `FlashVerify/Narrow/GChip.lean` (checked with `lake env lean`, no
`sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`; not yet in `lake build`, not committed).
1. G chip with its channel: `Narrow.gok_of`, `Narrow.row`, `Narrow.gComponent`. **Proved.**
2. `GPull.circuit`: a `FormalCircuit` on limbs that witnesses `G` in u64 witness IR (14 shared
   `letU` steps) and pulls one fact. Soundness is the guarantee; completeness uses
   `GPull.prog_eval` (the IR computes `Run.Blake2b.G`), `splitV_ok`, `wU_eq`. **Proved.**
3. Virtual-word bridge: `gspec_virt` (`GOK` ⇒ `G.Assumptions` and `G.Spec` on virtual words),
   `toU_virt`. **Proved.** Still to do: moving `Xor64.Spec` from byte words to virtual words.
4. Narrow round (8 `GPull`, wired like `Round.main`), soundness via `Round.chain` (about 150).
5. Narrow vertex row: generated like `Compress.lean` (12 rounds + salt + feed-forward), soundness
   via `Compress.chain` with Lean-computed values for the 4 unused output words (about 500).
6. Ensemble and `soundness` like `Slice.soundness`, with one more channel and table (about 300).
Ensemble completeness stays unproved, as today (CLean has no theorem for it).

## Expected sizes (rough, from the two measured proofs)
Fit: proof bytes ≈ 1.1 KB × (opened row width + 2 × lookups per row), summed over tables. It
matches 36 MB today (14,113 + 2 × 9,505) and 1.7 MB in the cost test (about 1,080 + 2 × 247).
- This layout: (1,025 + 193) + 2 × (353 + 145) ≈ 2,200 → **about 2.4 MB** (15× smaller).
- Byte-limb variant (messages of 80 bytes, no range checks in the chip, simplest proofs): vertex
  row about 3,360 columns / 385 lookups → **about 4.9 MB**. A fallback if the limb lemmas stall.
- Cells per vertex go *up*: 1,025 + 96 × 193 ≈ 19.6k (today 14.1k), and lookups about 14.3k
  (today 9.5k). Prove time per vertex may rise by up to ~1.4×; the gain is proof size and Rust.
- G rows pad to a power of two (+33% at full size; 103 vertices give 9,888 rows → 16,384).
- **Generated Rust:** the vertex row becomes about the cost test's `compress` row (96 pulls of 20
  elements, 96 IR G witnesses) plus ~300 byte lookups. The cost test's whole file was 0.4 MB and
  built in 29 s. So per-function size should drop 10–30× (from 1.3–3.4 MB), which probably fixes
  the opt-level problem. **Not measured**; check with the exporter before building the rest.

## Risks and open questions
- Witness-IR proofs: `simp` on a `Witgen.M` program blows up (each step copies the locals).
  What worked: write the steps out (`GPull.steps`), prove `evalSteps … = gLocals …` by `rfl`
  (about 20 s), then struct-eval lemmas. 96 pulls per row will call this lemma 96 times (cheap).
- Needs `Fact (p > 2^32)` next to today's `Fact (p > 2^16 + 2^8)` (Goldilocks: fine).
- Easy saving: send `s0, s1` as bytes (the vertex row already holds them) to drop 16 range checks
  per G row (145 → 129 lookups). Not in the first version.
- Compress-level reuse: a separate `blake2b_f` chip would serve the transcript later, but the
  vertex needs only one compression, so it is left out here.
- The fit above has two data points; a quick export plus one proof at 103 vertices will check it.

## Measured, 7 Nov
Built layout (differs from the plan above): the `vertex` row pulls **one** `blake2b_f` fact
(`FPull`) instead of 96 G facts; the `blake2b_f` chip (`fRow`, 865 columns) pulls 96 G facts and
20 `xor64` facts. Ensemble `Narrow.NVertex.ensemble` = `[vertex, blake2b_f, blake2b_g, xor64,
bytes, byte_xor]`, same public input as the slice (103 tuples of 128 bytes). Soundness proved
(`NVertex.ensemble_soundness`, commit b0429a2). Harness: `slice-narrow/rust` (copy of
`slice/rust`, same config: Goldilocks, blowup 4, 64 queries, 16-bit PoW, degree-5 extension,
single-threaded). Results and `/usr/bin/time -l` logs: `slice-narrow/results/`.
- **Export** (`lake exe export_narrow N`, ~3–5 s): `slice-narrow/out/narrow.rs` (N = 103) 769 KB,
  sha256 `6c25106c…32be1`; `narrow_4.rs` (N = 4) 515 KB, sha256 `03531728…07cd` (slice: 6.5 MB).
  Largest functions (N = 103): `verifier::interactions` 264 KB (grows with N; 4 tuples: small),
  `blake2b_f::complete` 230 KB, `vertex::complete` 93 KB, `blake2b_f::interactions` 51 KB,
  `blake2b_g::complete` 34 KB (slice: 1.3–3.4 MB each).
- **Rust build at opt-level 3 works** (slice needed opt-level 0): 13 min 45 s wall from a cold
  target dir (Plonky3 deps ≈ 3 min, the generated crate ≈ 10 min on one core), max RSS 1.19 GB.
  rustc 1.93.1.
- **103 real tuples, honest: accepted.** Witness 0.66 s, **prove 4.5 s, verify 0.057 s**,
  **proof 2,237,366 bytes (2.24 MB; estimate 2.4 MB; slice 36.2 MB, 44 s / 14.7 s)**, peak RSS
  1.39 GB. Heights `[128, 256, 32768, 4096, 256, 65536]`, main widths `[153, 865, 193, 25, 1, 1]`
  (vertex, f, g, xor64, bytes, byte_xor), 6.7 M main cells. Heights of f and g are one power of
  two above 103 and 103·96 = 9,888: padding rows also pull (pulls are unconditional), and the
  generator balances them too. Not investigated further.
- **Negative tests (all rejected by the verifier after a proof was produced):**
  `--tamper` (vertex row 0, column 76) → LogUp sum non-zero; `--tamper=1,0,432` (blake2b_f) →
  LogUp sum non-zero; `--tamper=2,0,96` (blake2b_g) → OOD mismatch; `--tamper=3,0,12` (xor64) →
  LogUp sum non-zero; `--prove-wrong-d` (proof made and checked for a d with one byte changed) →
  LogUp sum non-zero (circuit evidence). `--wrong-d` (honest proof, checked against the wrong d) →
  rejected at the query PoW check: that shows binding of the public input, not a constraint check.
  `--gen-wrong-d` not run (a generator refusal is not evidence).
- **Why f and g are one power of two too high (checked 7 Nov).** `vertex-narrow --stats` (rows
  per table, distinct rows, count of the most frequent row = the padding row;
  `slice-narrow/results/narrow-103-stats.json`): vertex 128 rows = 103 real + 25 padding;
  blake2b_f 256 = 103 real + **1** (the all-zero vertex's compression) + 152 padding; blake2b_g
  32768 = 9,978 real + 22,790 padding; xor64 4096 = 1,690 real + 2,406 padding. So only a few
  rows are extra, but they land after the table was already padded. Cause, in the backend's
  `pad_and_balance` (vendor/clean/backends/plonky3/src/witness_generation.rs): it pads *every*
  demand table to a power of two in one pass, then balances the padding rows' interactions. Our
  pulls are unconditional (multiplicity 1 even on a padding row), so the 25 vertex padding rows
  demand one new f fact (f: 128 → 129 → 256), and the f padding rows demand the 96 G facts of the
  all-zero compression (g: 16,384 → 16,384 + new → 32,768); xor64 likewise. Fixes: pad tables in
  puller-before-pusher order (a backend change), or choose `padding` inputs whose pulls hit facts
  that already exist. Halving g would save about half of the main cells (g is 6.3 M of 6.7 M).
- Not done: the N = 4 Rust build/run (only exported), multi-threaded prover.
