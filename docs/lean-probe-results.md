# Lean feasibility test: results (6 Nov 2026)

**Verdict: passed.** FlashProve's verifier definitions build on a mid-size machine.
CLean, including its AIR soundness layer and its Plonky3 printer, compiles on
FlashProve's older Lean and Mathlib after small, mechanical changes. The Lean
version gap is no longer the biggest risk.

## The run
- **Machine:** one rented machine (30 CPUs, 222 GiB RAM).
- **Duration:** 28.5 min from launch to shutdown.
- **Receipts:** the run logs are not part of this package.

## 1. FlashProve's `executableVerifier` closure (measured)
- Followed upstream's own steps: `scripts/check.py --only tree` passed, then
  Lean 4.29.1 via elan, then `lake exe cache get`. Setup took 3 m 48 s.
- `lake build Johnson.PVR.RideThe` **succeeded: 4,171 modules, 7,800 jobs, 20 min
  wall time.** The largest single process used 9.9 GB; the whole machine peaked
  at 20 GB.
- **Axioms:** all 3,635 `#print axioms` lines in the closure show only Lean's
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no
  `native_decide` or `ofReduceBool`.
- **What it means:** day-to-day development does not need a big machine. The build server
  (about 64 GB) is enough; a 16 GB laptop may be too, but slowly. Only FlashProve's
  *full* check (the `sound` proof and the rest, 4.5 h on 84 cores / 960 GiB)
  needs a large rented machine, and only at the end.

## 2. CLean on Lean 4.29.1 + FlashProve's Mathlib (measured)
CLean at `f3abad7c` normally targets Lean 4.35. The changes, in the order they
were applied:

1. **Removed module-system syntax.** Lake 4.29 doesn't understand CLean's
   `module` / `public import` headers. A sed script converts them to plain
   `import` and `section`. It touches almost every file but is purely
   mechanical.
2. **Mathlib rename:** `Mathlib.Basic.Logic.Basic` became `Mathlib.Logic.Basic`.
3. **New `Clean/Utils/Compat.lean`** with 5 lemmas that newer Lean has but 4.29
   lacks, copied from Lean 4.35's own source: `dite_eq_left/right`,
   `ite_eq_left/right`, `Vector.foldlM_toList`.
4. **`@[simps! (attr := …)]`** isn't supported by the older Mathlib. Replaced it by
   `@[simps!]` plus an explicit `attribute [circuit_norm] …` line in
   `Gadgets/Equality.lean`.
5. **Two tactic tweaks:** `exact lt.le` became `first | exact lt | exact lt.le`
   (`Utils/Field.lean`), and one redundant `rfl` became `try rfl`
   (`Air/FlatComponent.lean`).

Result: **185 of 208 files compile.** That includes:
- the circuit core and `FormalCircuit`;
- the gadgets: Addition8/32, Xor64, ByteXorTable, Rotation64, ByteDecomposition,
  Keccak, and the **verified BLAKE3 compression**;
- the **AIR layer**: `FlatEnsemble`, `OrderedChannel`, `Vm`, `WitnessGeneration`;
- the **Plonky3 printer** (`Backends/Plonky3/Print`);
- the end-to-end example `Examples/FibonacciVm/Ensemble`.

Still failing (6 files, none needed): two need CompPoly (`Specs/Poseidon`,
`Utils/BinaryField`); one Circomlib lemma; an experiment; and two examples
(`OpcodeVm`, `Tables/Fibonacci8`).

The patch is in [backport/clean-to-lean-4.29.1.patch](../backport/clean-to-lean-4.29.1.patch)
(203 files touched, about 34 hand-written lines; the rest is the mechanical
syntax strip). The probe's Lake config is in
[backport/lakefile.toml](../backport/lakefile.toml).

## Still to do on the Lean side
- `Clean/Utils/Primes.lean` compiles, but it uses `native_decide` (the axiom
  `Lean.ofReduceBool`), which FlashProve's audit forbids. Replace the Goldilocks
  primality proof with a kernel-checked one (for example a Pratt certificate).
- Not yet tested: one Lean file that imports **both** FlashProve's closure and
  backported CLean. Expected to work, since they share the toolchain and
  Mathlib, but it needs one run.
- Turn the sed strip and the fixes into a reproducible script (a vendored fork,
  or a branch of CLean pinned to Lean 4.29.1), so updates can be re-applied.

## Problems found and fixed in our tooling
- The first two CLean attempts failed because of my probe config, not CLean: a
  stale CLean example file, and Lake's `roots` setting not building imports.
