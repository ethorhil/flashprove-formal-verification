# BLAKE2b cost test: results (6 Nov 2026)

**Verdict: passed.** The full path works with CLean's own tools and no hand-written
adapter: CLean BLAKE2b ensemble → CLean exporter → generated Rust compiles in 29 s →
Plonky3 proof verifies. Cost scales linearly to 16,384 compressions. Per
compression it is about as fast as the earlier hand-written circuit, and proofs
are 1.8 MB instead of 65 MB. **But by extrapolation the full-size BLAKE2b work alone is
no cheaper to prove than the SP1 track yet.** The case for
this track is still trust, not cost.

## What ran
- **Circuit:** `costtest/Blake2bCost/Ensemble.lean` (the `costtest/` experiment is not part
  of this package), the layout in [blake2b-layout.md](blake2b-layout.md).
  - One preallocated `compress` row per compression (858 columns); its 69-limb
    record comes from a prover hint.
  - One `blake2b_g` chip row per G call (193 columns, byte and byte-XOR lookups
    through channels), plus an `xor64` chip (25 columns).
  - Static `bytes` and `byte_xor` tables.
  - **Proofs are `sorry` and channel specs are `True`: this is a cost test.**
- **Export:** `Backends.lower` + `Backends.Plonky3.Print.programToRustFile`. The
  generated file is 0.4 MB at every N.
- **Prover:** CLean's `clean_backend` `prove_ensemble`, with the earlier study's
  Goldilocks / SHA-256 settings (blowup 4, 64 queries, 16-bit query PoW, degree-5
  extension).
- **Inputs:** the earlier study's 8 known-answer records (the native BLAKE2b
  matched all 8), plus deterministic pseudo-random records.
- **Machine:** a rented machine (Xeon Platinum 8358, 30 vCPU, 222 GiB). N=1024 was
  also run on an M2 laptop (8 cores).

## Numbers

| N | Proved on | Witness | Prove | Verify | Proof | Peak RAM | Verified |
|---:|---|---:|---:|---:|---:|---:|---|
| 1,024 | M2 Mac | 3.1 s | 17.6 s | 0.05 s | 1.65 MB | 3.3 GB | yes |
| 1,024 | Xeon, 30 vCPU | 4.6 s | 23.5 s | 0.07 s | 1.65 MB | 4.0 GB | yes |
| 4,096 | Xeon, 30 vCPU | 20.2 s | 96.8 s | 0.06 s | 1.72 MB | 15.6 GB | yes |
| 8,192 | Xeon, 30 vCPU | 41.4 s | 196.8 s | 0.06 s | 1.76 MB | 30.9 GB | yes |
| 16,384 | Xeon, 30 vCPU | 87.4 s | 401.7 s | 0.06 s | 1.78 MB | 61.9 GB | yes |
| 16,384, tampered | Xeon, 30 vCPU | | | | | | **rejected** |

- **Tamper controls:** at both N=1024 and N=16,384, one G-chip trace cell was
  changed after honest generation. The prover still made a proof, and the
  verifier rejected it (`OodEvaluationMismatch` in component 1, the G chip).
- **Cells:** about 26,400 main cells per compression including padding, and
  19,800 without. The G chip has 96 rows per compression, which always pads up
  to the next power of two (+33%).
- **Scaling:** prove time is linear, at about 24.5 ms per compression on 30
  Xeon vCPUs. The laptop's 8 M2 cores were faster per compression (17 ms).
  Memory is about 3.8 GB per 1,024 compressions.

## Compared with the earlier study
- **Prove time:** the earlier hand-written ("direct") circuit took 0.182 s for 8
  compressions, about 23 ms each on the same machine type. That figure is noisy
  at N=8 and was built at opt-level 1. **The properly laid-out CLean circuit
  matches it, at about 24.5 ms**, where the earlier CLean attempt was 50× slower.
- **Proof size:** 1.8 MB, against 65 MB for the earlier CLean attempt and 3.4 MB
  for the direct circuit.
- **Generated Rust:** compiles in 29 s. The earlier attempt didn't compile at
  all, which is why it needed the adapter.

## Extrapolation to the full-size proof (794,273 compressions; rough)
- **BLAKE2b proving:** 794k × 24.5 ms ≈ 5.4 h, plus about 1.2 h of witness
  generation, on one 30-vCPU machine.
- **Memory:** about 3 TB in one piece, so the work must be split into chunks, for
  example 49 chunks of 16,384 (62 GB each).
- **Wrapping the chunks:** 49 proofs of about 1.8 MB each, verified in one SP1
  request. By the SP1 test, roughly 25B instructions. Not yet measured
  with our AIR.
- **Still missing:** the E3 arithmetic (about 10% of cells by the earlier count),
  the verifier logic and the linking between parts.
- **Rough total:** about the same proving cost as the (also rough) SP1 estimate.

## Easy improvements found
1. **G-chip padding (+33%):** split the 96 G calls per compression into a 64-row
   and a 32-row table, so both have power-of-two heights. About 25% cheaper.
2. **Range checks:** check message words once per compression in a byte form,
   instead of in every G row. That saves 16 of 120 lookups per G row.
3. **Hardware:** the laptop's M2 beat the 30-vCPU Xeon per compression. A
   high-clock or many-core CPU machine (or spot instances) may be 2–3× cheaper.
4. **FRI settings:** blowup and query count trade proving time against proof
   size. Proofs are now small, so there is room.

Together these could plausibly cut cost 2–4×. That's not measured.

## Important CLean finding
CLean's export path (`Backends.lower`) rejects old-style table lookups
(`LoweringError.legacyLookup`). But CLean's verified gadget library — Xor64,
Addition8/32, Rotation64, ByteDecomposition, BLAKE3, Keccak — still uses them. So
**none of CLean's verified hash gadgets can be exported today.** This test wrote
its byte gadgets directly with channel lookups (`Air.Flat.Lookup`). The proper fix
is a proved theorem turning legacy lookups into channel pulls, or porting the
gadgets. This is a good upstream contribution, and it is now on our critical
path.

