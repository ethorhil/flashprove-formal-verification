# Map of FlashProve's `executableVerifier`, and the architecture decision (6 Nov 2026)

Source: `upstream/FlashProve` at `9e2bdd8f`, `lean/`, read statically by three
parallel read-only investigations. Nothing was built or run. Paths are relative
to `lean/`. Details marked "inferred" are judgments, not things read in code.

## 1. What the verifier is

`executableVerifier Z commitment prompt output B`
(`AtFullSide/Face/ExecutableVerifierIsLeanVerifier.lean:40`) is computable. It is
**proved equal to `leanVerifier`** with no hypotheses (`:47–56`), and `leanVerifier`
carries FlashProve's soundness theorem. It is the **only concrete layer with a
fully proved tie to soundness**. The alternatives are weaker:
- `verify-on-bytes` (a hand port of the C++) is tied only under open
  hypotheses that may be false (`TieHoles`, `KeyProofPart`).
- The `Ask/` runs and `Compile.Batch` forms have no theorem linking them to
  `verify` at all (LIMITS L21, GAPS 40).
- `front_sound` leaves all of its linking fields open.

**So our main theorem targets `executableVerifier` directly.** There is no flatter
proved layer, such as an opcode list with an interpreter, to target instead.

Layers, top to bottom:

| Layer | Name, file | What it does |
|---|---|---|
| L0 | `executableVerifier` | `verdictThe Z Fmt.oracle B (rideThe …)` |
| L1 | `verdictThe` / `verdictFrom` (`Johnson/PVR/RideThe.lean:102`, `RideAll.lean:106`) | Maps the outcome to `Option Bool`; out of scope or refused gives `some false` |
| L2 | `rideOf` (`RideAll.lean:64`) | Front tests `tiePremB` (scope, `live`, 8 public digests of 32 bytes, decoding works), then `decodeD`, then `stepsFullAllAt` |
| L3 | `stepsFAt` (`Johnson/Top/Fire/Code/Vals/FastFull.lean:270`) | Builds the prepared hash family and about 30 public constants, then `fastSteps` |
| L4 | `fastSteps` (`VerifyVFastStepsD.lean:115`) | **12 yes/no results** (below) |
| L5 | the three arms | `armT` (key file), `armB` (proof file): `verifyBSX` = Fiat-Shamir chain replay → read positions → shape checks → Merkle forests → `accept`. `armL` (entry/link file): `stagesWL`, "fourteen tests" |
| L6 | the three gates | `FileDescription.run` (`Johnson/Desc/Block.lean:771`): a generic **block interpreter**. `runCore` folds over 3 chains of `Block`s; each block's `decide` closure gets its round views and opened columns |
| L7 | public data | `DK`, `DP`, `thePlan`, `theItem`, `protocolDataWellFormed`: functions of the public files only |

The 12 results of `fastSteps`:
- `buildOk`: build the instance from prompt, output and aux tokens.
- `encOk`, `idOk`: the key root's code hashes to the commitment.
- `laidT`, `laidL`, `laidB`: assemble typed proofs.
- `num`: the copy number check.
- `seed0`, `seedJ`: seed checks.
- `armT`, `armL`, `armB`.

## 2. Control flow and sizes

- **Fixed schedule:** blocks, rounds per block, tree shapes and opening counts are
  all derived from the public files. The proof affects only values, Merkle
  positions (derived from challenges) and early exits (`Option`/`Except`).
- **Full-size counts:**
  - the proof file has 358 + 12 + 4 places (block positions); the key file 35;
    the entry file 41 rounds;
  - table depth 32, 62 columns drawn, records of 2^11 rows × 29 coordinates;
  - 48 layers, 25 segments.
- **Block kinds K1–K15:**
  - out-of-domain-sampled encoding;
  - code switch;
  - lookup (a product-tree argument, not LogUp);
  - layer sumchecks, attention, output head, next token;
  - range proof;
  - batching;
  - link closing;
  - merge;
  - proximity test (FRI-like);
  - claim combining;
  - linear constraints.
- **Size of the definitions involved:** the import closure is 4,171 files /
  860k lines; the definitional cone is about 14,000 non-theorem constants;
  `verify` unfolds to about 8,000 definitions (GAPS 56). Single kinds are huge in
  files: about 92k lines for K12 and 94k for K14, mostly proofs.
- **Cost of running it in Lean:** an accept takes about 24 min on one core,
  9–15 GB. Reported reject times: wrong ID 4.5–11 min, a reject in the proof arm
  as long as an accept. No document says what dominates.

### The small stored example cannot test an accept
`InScope` admits only the full-size public files, so `executableVerifier` returns
`some false` on the small example by design (GAPS 45(f), `Desc/Key/Slot.lean`
head). **The accept path can only be exercised at full size**
(`examples/full-size`, 18.8 MB proof). This changes the plan's step 5.

## 3. Primitives, and how hard each is to mirror with a proof

| Primitive | FlashProve definition | Circuit equivalence |
|---|---|---|
| Field F and E = F[X]/(X³−2) | UInt64 words (`Fmt/FieldE.lean`, `OnBytes.E`); math types `Cb.Gl.F`, `Cb.Gl.E`; ring-homomorphism lemmas `toF_*`, `toE_*` exist (`OnBytes/Slice/Field.lean`) | **Easy.** The bridge lemmas already exist |
| eq table, MLE, Horner | `OnBytes/Field/Mle.lean`; closed forms `readE_eqEval`, `readE_polyEval` | **Easy** |
| Challenge draws, proof of work | `Fmt/Rules6.lean` (`drawF` 6 tries, `drawNZ` 2 tries, `drawPos`); `Fmt/Rules5.lean` (`passesA`) | **Easy to medium:** small, total, fixed try counts |
| BLAKE2b compression | `Run/Blake2b/Compress.lean`: UInt64, 12 rounds unrolled | **Medium:** clean, but many constraints. We prove equality to *their* `compress`, so no RFC spec theorem is needed |
| Hash oracle `Fmt.oracle` | `Fmt/Rules23.lean:208`: parses its input, salted BLAKE2b (`@[irreducible] Fmt.blake2b`), variable-length framing and padding, bits↔bytes; laws in `Rules23Laws.lean` | **Hard:** byte-level. Needs one fixed-length lemma per call site |
| Second hash function / tree hash | `OnBytes/Hash/SecondHashFunction.lean`: `Nat.fold`, an `Option` tree with fuel, no spec theorem | **Hard** |
| Merkle multi-openings | `Fmt/Rules7.lean`: list-heavy walk, insertion sort with dedup, a list of seen vertices | **Hard:** specialise to fixed depth and counts, with a sortedness witness |
| Parsers | `Carrier.read`, `rdLeaf`, `readSeeds`: `Except` readers | **Avoid in the circuit.** The circuit works on decoded values; prove once in Lean that our encoder's output decodes back to them |
| Monad | `DeterministicAlgorithm`: a free monad over hash queries (`VerifiableInference/RandomOracleModel.lean:119`) | **Medium:** one lemma per query site, from `evaluate (hashOf O)` to `O` on concrete bytes (`gOf_oracle`, `HO_oracle` help) |

There is no `partial def` on the path. `noncomputable` appears only in types and
proofs.

## 4. Architecture decision

- **Target:** `executableVerifier` at the **pinned full-size public files**, with
  exact-match policy. The private input is the decoded proof. In Lean we prove
  `decodeD (encode d) = ok d`, so the theorem can still quantify over a real
  `FormBytes`.
- **Shape: a fixed layout specialised to those public files, not a VM.** The
  whole schedule is constant. The "instructions" are about 15 kinds of typed Lean
  closures, so a generic VM would have to embed them all anyway. Only Merkle
  positions need dynamic indexing (lookups).
- **How the proof is built:** follow FlashProve's own decomposition:
  1. the front tests;
  2. decoding;
  3. the 12 results;
  4. inside each arm: chain replay, Merkle forests, then the block fold, with
     **one gadget per block kind** and a per-block lemma "the gadget's
     constraints ⇒ that block's `decide` returns `.ok`";
  5. close with unfolding.
  The public constants (block lists, shapes) are pinned by kernel evaluation, as
  FlashProve does in `theLive_zFull`.
- **Intermediate milestone:** `stepsFullAllAt … = some s ∧ s.yes` plus the front
  tests. It lifts to `verify` by `tie_tenth` at no extra trust.
- **Testing:** acceptance only at full size. Below that, check each component
  against FlashProve's Lean functions evaluated on the stored full-size proof's
  data: one block, one Merkle forest, one chain.

## 5. Re-estimate (honest, low confidence)

The step 4 estimate of 6–12 weeks was **too low**:
- The circuit must reproduce the full verifier logic, including 15 block kinds
  (sumchecks, attention, output head, lookups, range proofs, FRI-like proximity
  tests).
- Each piece needs a refinement proof against definitions drawn from a cone of
  about 14,000 constants, with dependent types and closures.

The step 4 estimate is now **roughly 6–18 months of agent-heavy work**. The
vertical slice is meant to put a number on this. It should measure lines of
circuit plus proof per line of FlashProve definition, on a real piece.

What stays the same:
- The tests passed: cost, toolchain and wrapper.
- The trust argument holds; the target is the right one.

What changes:
- The size of the job.
- There is no cheap small end-to-end case.

## 6. The thin vertical slice (next)

**Slice: one Merkle vertex hash exactly as FlashProve computes it**: `vertexW cfg
l r` (`Fmt/Rules7.lean:209`), that is `Fmt.oracle` on a fixed-length query under
number 166. It covers the hardest primitive layer end to end:
- byte framing;
- salted multi-block BLAKE2b;
- digest bits ↔ bytes.

Deliverables:
1. A CLean circuit (inputs: `cfg`, `l`, `r`; output: the 32-byte digest) whose
   lookups go through channels, so it is exportable.
2. A Lean theorem: circuit accepts ⇒ output = FlashProve's `vertexW` evaluated
   with `Fmt.oracle`. It is built in **one Lean 4.29.1 environment** importing
   FlashProve's definitions and backported CLean (this closes the joint-import
   test).
3. Export, proof on Plonky3, and a differential check against values taken from
   the stored full-size proof.
4. A measured ratio, to re-estimate step 4: lines of circuit + proof per line of
   FlashProve definition covered, and the time it took.
