# Step 0 report: target pinned (6 Nov 2026)

Source: `github.com/anthropics/FlashProve` at `9e2bdd8f` (public, Apache-2.0),
cloned read-only next to this repo (`../upstream-src/FlashProve`). Read-only
static analysis. Nothing was built or run. Each finding says whether it is documented upstream,
measured by us, or inferred.

## 1. What we prove, and what it rests on

- **Target function.** `executableVerifier files commitment prompt output parsedProof`
  (`lean/AtFullSide/Face/ExecutableVerifierIsLeanVerifier.lean`). It is computable
  and proved equal to `leanVerifier` at every public setup.
- **Upstream theorem.** `sound`: a cheating prover gets a false output accepted
  with probability at most about q/2^124 + 2^-101 after q hash queries
  (`lean/THEOREM.md`). It is a random-oracle-model result, checked by Lean's kernel
  and by a second, independent kernel (nanoda).
- **Our theorem.** If our circuit accepts (public: commitment, prompt, output,
  pinned public files), then some parsed proof exists that `executableVerifier`
  accepts. Chained with upstream, that is FlashProve soundness.
- **The parser needs no trust.** Upstream says the claim comes from the user, not
  the parser, and the parser's hash queries count as the prover's (`lean/LIMITS.md`
  V0). Upstream establishes this by reading the code, not by a proof. So the
  parsed proof can be a **private witness** of our circuit, and we never parse
  bytes in the circuit.
- **Limits we inherit** (documented):
  - **Exact-match policy only.** Under the "clipped-gap" policy that serving uses,
    no soundness theorem exists. Our statement fixes exact match.
  - Public files must be a "public setup". The stored full-size files have one
    (`filesInUse_stored`). We pin them by hash.
  - A provider that picks its public files after seeing the hash function is not
    covered (L28). One commitment and one proof at a time (L4).
  - The model is FlashProve's integer model, not the float model (L7).

## 2. How big the verifier is

| | Small example | Full size (Maverick shape, 1,001 tokens) |
|---|---:|---:|
| Proof file | 4.1 MB | 18.8 MB |
| Key + leaf files | 1.6 MB | 6.2 MB |
| C++ verify time | < 2 s | 21 s on 1 thread, 3.5 GB RAM |
| Lean `executableVerifier` run | — | about 24 min, 14 GB |
| BLAKE2b compressions | — | 794,273 counted (839,115 planned) |
| E3 multiplications | — | ~786M (plausible; not documented) |

- **The verifier does a lot of work.** Per proof byte it hashes ~1/30 of a
  compression but does ~40 field multiplications. The multiplications come from
  dense equality tables, per-claim linear sums over activation widths, the output
  head over the 202,048-token vocabulary, and RoPE. (Inferred from the code.)
- **The order of ~80 billion cells stands.**
- **Two big reductions**:
  - The key and leaf stages depend only on the model commitment. They can be
    proved once per model and reused for every request (inferred).
  - Replacing the dense tables would mean redesigning the verifier. Out of scope.
- **Fixed schedule.** Rounds and sizes come only from the public files, never from
  the proof (documented). Data-dependent parts are bounded: rejection sampling with
  caps, proof-of-work checks, sorted Merkle positions, and token-indexed reads.
  **So a fixed circuit layout fits. No VM is needed.**
- **Primitives:**
  - Goldilocks field, with a degree-3 extension E = F[X]/(X³−2).
  - BLAKE2b only (sequential, salted). There is no SHA-256 or Keccak inside the
    verifier.
  - The SiLU, sigmoid, RoPE and exp tables are pinned by digests in `policy.txt`.
    The circuit takes them as data and checks the digests.

## 3. Lean version bridge (measured)

**Update, same day:** tested on a rented machine; the backport works. See
[lean-probe-results.md](lean-probe-results.md). The hardware worry below was too
pessimistic: the closure built in 20 min with a 20 GB peak.


- **FlashProve's Lean is huge.**
  - About 29,600 files and 6.0M lines.
  - It uses Lean `v4.29.1` with Mathlib `5e932f97`.
  - A full check takes 4h26m on 84 cores with 960 GiB RAM; one module peaks at
    48.6 GiB.
  - The smallest set of files holding the `executableVerifier` definition is still
    4,171 files and 860k lines, and it needs Mathlib.
- **CLean is small but newer.**
  - 211 files, 53k lines.
  - Lean `v4.35.0`, using the module system throughout, plus `grind`.
  - Its `Utils/Primes.lean` uses `native_decide`. That adds an axiom
    (`Lean.ofReduceBool`) which FlashProve's audit does not allow.
- **Options:**
  - Port FlashProve forward: weeks to months, and it breaks the link to the
    upstream proofs.
  - Two projects linked by "same text": a weak link.
  - **Backport the CLean parts we need to FlashProve's Lean and Mathlib, inside
    FlashProve's own Lake project.** Then our theorem and upstream's soundness are
    checked by one kernel, with no gap. **Recommended.** Estimated 1–4 weeks:
    remove module syntax, replace `grind` where needed, avoid `native_decide` and
    CompPoly.
- **Hardware.** Development needs a machine that can build the 860k-line closure.
  The final end-to-end check needs FlashProve's full build: a large machine
  for a few hours. A 16 GB laptop will not do either comfortably.

## 4. Getting to Ethereum (web survey, sources in the survey notes)

- **Nothing off the shelf turns a foreign Plonky3 proof into a BN254 SNARK.** No
  gnark, Halo2 or Solidity verifier exists for arbitrary Plonky3 AIRs.
- **Halo2 as the outer layer is not viable.** No maintained Goldilocks-in-Halo2
  verifier exists, and the 80B-cell inner work could never be Halo2 itself.
- **Plonky3-recursion** exists. It supports Goldilocks, but its hashes are
  Poseidon2 only. It is unaudited, "not ready for production", and has no EVM end.
  It could later shrink our proof before the final wrap.
- **Best reuse route: run the stock Plonky3 verifier as an SP1 Hypercube guest.**
  - SP1's 64-bit ISA suits Goldilocks.
  - It has SHA-256 and Keccak precompiles, and it is audited.
  - Its Groth16 output costs about 250–300k gas.
  - The fallback is RISC Zero.
  - Unknown: the in-guest cycle cost for a multi-MB proof. That is what the
    feasibility test measures.
- **Config choice now:** keep SHA-256 (or Keccak) Merkle hashing in our inner
  Plonky3 proof, not Poseidon2. Keep the hash a config parameter.
- **Trust added:** the SP1 verifier and its Groth16 setup ceremony. These are the
  same parts the SP1 track already relies on.

## 5. Cost compared with the SP1 track (rough, low confidence)

- **SP1 track.** The earlier estimate for W1 was ~111B "events" for a Rust port of
  the verifier. Its cost per proof was only extrapolated from another project's proving
  bills. It is not measured.
- **Our track.** A custom circuit can save at most that. **So cost is not the
  reason for this track.**
- **The reason is trust.**
  - The SP1 track trusts an unverified Rust port of the verifier.
  - This track replaces it with a Lean theorem linked to FlashProve's own
    soundness proof.
  - What remains trusted: Plonky3, CLean's exporter, the SP1 wrapper and the Lean
    kernel.

## 6. Changes to the plan

1. Statement: exact-match only. The parsed proof is a private witness. Public
   files are pinned by hash.
2. Shape: a fixed layout, not a VM.
3. Spec: FlashProve's `executableVerifier`. We write no spec of our own.
4. Lean: work inside FlashProve's Lean `v4.29.1` and backport CLean. No
   `native_decide`.
5. Wrapper: Plonky3 proof verified inside SP1, then Groth16. Inner Merkle hash
   SHA-256.
6. Prove the key and leaf stages once per model, and the request stage per proof.
7. New first feasibility test: the Lean toolchain (CLean backport plus building
   the FlashProve closure).
