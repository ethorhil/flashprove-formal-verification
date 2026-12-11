# BLAKE2b circuit layout for the cost test (draft, 6 Nov 2026)

BLAKE2b is about 90% of the verifier's work (794k compressions at full size), so
its layout decides most of the cost.

## What the earlier attempt did, and why we change it

The earlier CLean export put **one whole compression in one row**: 18,785 columns.
That layout is cheap in cells (18.8k per compression, versus 91.6k for the
hand-written circuit), but it has three problems:

1. **The generated Rust didn't compile.** CLean prints each component's
   constraints as one generic Rust function. At 18k columns the compiler blew
   up, which led to the hand-written "tape adapter" — the trust gap we must
   avoid.
2. **Huge proofs.** Every FRI query opens a full row, so proof size grows with
   row width: 65 MB at 8 compressions. That makes the SP1 wrapper expensive.
3. **The fixed tables dominated at N=8.** A 65,536-row byte-XOR table is
   negligible at 794k compressions, so this is not a real problem at scale.

## Proposed layout: one G call per row, plus one "compress" row per compression

Two components, linked by a CLean channel (LogUp) and the existing byte tables:

- **`G` chip** (demand mode). Each row is one call of the BLAKE2b mixing function G:
  - inputs `a b c d x y`, outputs `a' b' c' d'`, all 64-bit words;
  - it reuses the earlier proved `G` circuit (6 × Add64, 4 × Xor64, rotations
    32/24/16/63);
  - it pushes the fact `(a,b,c,d,x,y → a',b',c',d')` on channel `blake2b_g`, with
    words as two u32 limbs each (20 field elements).
  - About 200 columns, 96 rows per compression.
- **`Compress` component** (demand mode). One row per compression:
  - it holds `h[8]`, `m[16]`, `t`, `last`, the 16-word state after every G step,
    and `out[8]`;
  - it pulls 96 G facts, wired exactly by BLAKE2b's schedule (SIGMA, lanes);
  - it pushes the compression fact `(h, m, t, last → out)` on channel
    `blake2b_f`, which the verifier (and later the transcript logic) pulls.
  - About 900 columns.
- **Tables:** CLean's existing `Bytes` (256 rows) and `ByteXor` (65,536 rows).

**Expected size:** about 96 × 200 + 900 ≈ 20k main cells per compression. That is
close to the one-row layout, but with rows 20–100× narrower, so the generated
Rust should compile and proofs should stay small. The LogUp lookup columns
(roughly 130 byte lookups per G row) may cost as much as the main trace. That is
the main unknown, and the cost test measures it.

**Proofs needed later (not for the cost test):**
- `G` soundness: already proved by the earlier team (`GFormal.lean`, ported).
- `Compress` soundness: it composes 96 G specs plus SIGMA wiring. New, but
  similar to CLean's verified BLAKE3 `Compress`.
- Channel specs: `blake2b_g` guarantees "this is G(a,b,c,d,x,y)", and
  `blake2b_f` guarantees "this is BLAKE2b-F(h,m,t,last)". These use CLean's
  ordered-channel soundness (`Air/OrderedChannel`): G chips push before
  `Compress` pulls.

## Cost test plan
1. Export the ensemble with CLean's own Plonky3 printer, using the Goldilocks
   config of the earlier study (SHA-256 Merkle trees, blowup 4, 64 queries,
   16-bit query PoW). No adapter.
2. Prove at 1,024 and 16,384 compressions, using the W0 and known-answer inputs
   from the earlier study.
3. Record per stage: compile time, witness time, prove time, peak RAM, proof
   size, and main vs lookup columns.
4. Check against the native BLAKE2b outputs, and run a few tampered-witness
   controls.
5. Extrapolate to 794k compressions, and compare with SP1.
6. If LogUp columns dominate, try a fallback layout: XOR via bit decomposition
   in the G chip instead of the byte-XOR lookup.
