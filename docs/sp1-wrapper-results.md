# Ethereum wrapper feasibility test: results (6 Nov 2026)

**Verdict: passed, for this proof size.** The stock Plonky3 batch-STARK verifier
runs inside an SP1 6.8.1 guest (RV64IM). It accepts a real proof and rejects
tampered ones. This was measured with
SP1's executor only: nothing was proved, and there were no
on-chain calls.

Code and receipts: `wrapper-test/` in the working repository, not part of this package (`README.md` has the exact
commands; `results/*.json` holds one receipt per run).

## Setup
- The input proof is the earlier study's real `paired-direct-1`: 3.4 MB, 8
  BLAKE2b compressions, Goldilocks, SHA-256 Merkle trees, Plonky3 rev `0571a85`.
- The verifier code is the harness's own, copied verbatim. A native reference
  run accepts it in 0.03 s.
- SHA-256 is accelerated by SP1's precompile. `p3-sha256` uses `sha2` 0.11, so
  this needs SP1's `patch-sha2-0.11.0-sp1-6.2.0` tag; it gave 52,455 compress
  and 52,455 extend precompile calls.
- The guest commits `sha256(public inputs)` and an AIR/config identifier.

## Numbers (executor)

| Run | Result | Instructions | Prover gas |
|---|---|---:|---:|
| Honest proof, SHA precompile | accept | 474.8M | 441.8M |
| Honest proof, software SHA | accept | 654.2M | 599.5M |
| 1 byte flipped mid-proof | reject (CapMismatch) | 364.4M | |
| 1 byte flipped early | reject (InvalidPowWitness) | 311.1M | |

**Where the instructions go:** 42M decoding the proof, about 268M (56%)
recomputing the AIR's symbolic constraints, and about 164M for FRI queries and
the out-of-domain check.

## Cost
- Proving cost was not measured: the executor gives 475M instructions, and a real SP1
  proof was not made (dollar estimates removed from this copy).
- On-chain Groth16 check: about 265k gas, as measured by an earlier project.

## What it means for the full circuit
- If cost grows with proof bytes, a 20–70 MB inner proof costs about
  1.5–4.5B instructions.
- **Risk:** cost depends on AIR complexity, not only on bytes. The earlier
  65 MB "taped" proof took 182× longer to verify natively. Our narrow layout
  should behave much more like this direct proof, but it has to be measured on
  our real proof.
- The 56% spent on symbolic AIR recomputation is fixed per AIR. A Plonky3 fork
  could precompute it.

## Not verified
- Real SP1 proving, and its memory limits for large inputs.
- Whether the network bills exactly the executor's gas figure. The
  gas/instruction ratio matches an earlier project's runs.
- Our own BLAKE2b proof inside SP1 (next, once the cost test produces one).
