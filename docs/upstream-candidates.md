# Upstream candidates (CLean, Verified-zkEVM/clean)

Things found while building this circuit that could help CLean upstream. Nothing has been sent
(PLAN.md: upstream contributions come later). Add new items as they come up.

| # | Kind | Item | Where here |
|---|---|---|---|
| 1 | Bug/perf | Plonky3 printer emits single functions of 1.3–3.4 MB; rustc runs past 16 GB unless opt-level 0. Split large `constraints`/`interactions`/`complete` functions. | `slice/results/vertex-103.json`, `slice/rust/Cargo.toml` |
| 2 | Bug | Witness generator spins (fuel 4e9) on unbalanced demand instead of failing with an error. | `slice/results/vertex-103-gen-wrong-d.*` |
| 3 | Perf/docs | Callers re-run a sub-circuit's body for `localLength`, `output`, `channelsWithGuarantees`; big sub-circuits time out. Pinning in `elaborate_circuit_with` fixes it; document or do by default. | `FlashVerify/Blake2b/Compress.lean`, docs/lean-pitfalls.md |
| 4 | Perf | Default `requirementsChannelsLawful` tactic times out on big circuits and stalls on `(List.ofFn … ++ …).flatten ⊆ []` in loops. Add simp lemmas. | `FlashVerify/Field/EqEval.lean` |
| 5 | Feature | Verified gadgets (Xor64, Rotation64, Add64, BLAKE3 …) use legacy lookups that `Backends.lower` rejects. Offer our channel-lookup ports, or a proved converter. | `FlashVerify/Gadgets/` |
| 6 | Trust | `Clean/Utils/Primes.lean` uses `native_decide`. Kernel-checked primality via Lucas test (as FlashProve's `Code.pGold_prime`). | `FlashVerify/Slice/Export.lean` |
| 7 | Library | Proved BLAKE2b (G, round, compression), E3 over Goldilocks, Horner and eq-polynomial folds, "word < p" draw check, narrow G chip. | `FlashVerify/Blake2b/`, `Field/`, `Transcript/`, `Narrow/` |
| 8 | API | `Circuit.foldl` needs `Inhabited` of the element type (awkward for `Fin k`); witnessing one field cell needs a `field (Witgen.FExpr F)` annotation. | docs/lean-pitfalls.md |
| 9 | Feature | No ensemble completeness theorem; `SoundEnsemble` requires an empty verifier (public data then needs a hand-built ensemble). | `FlashVerify/Slice/Ensemble.lean` |
| 10 | Perf | `circuit_proof_start` on a row with ~30 sub-circuits produces a huge context (~85 s) that is slow to destructure (one `obtain` > 8M heartbeats). A stage-by-stage mode (one sub-circuit at a time) would help. | `FlashVerify/Narrow/FChip.lean` |
| 11 | Bug | `deriving ProvableStruct` fails on a field `Vector F (2 ^ k)` ("HPow Type Type"). Workaround: size as a structure parameter. | `FlashVerify/Tables/TokenClaim.lean` |
| 12 | Library | `BitEq`: an eq-product Π_b (1 − X_b + bit_b (2X_b − 1)) over bit cells at degree 2. | `FlashVerify/Tables/TokenClaim.lean` |
| 13 | Library | `soundChannels_of_rank` / `orderedChannel_of_rank`: an ensemble's channel order from a rank on tables (replaces a tables × channels case analysis). | `FlashVerify/Merkle/Proto2.lean` |
| 14 | API | simp lemmas for `component.circuit.channelsWithGuarantees` through the Component instance; an `eval` lemma for entries of `ProvableVector (fields m) n`. | `FlashVerify/Merkle/Proto2.lean`, `GridRow.lean` |
| 15 | Library | Witness IR: `witgen_eval_vector` (eval of a ProvableVector is `map`), `evalSteps_append`, and the `Has`/`Ext` step-lemma pattern that checks an 804-step program in seconds. | `FlashVerify/Narrow/FPull.lean` |
| 16 | API | `Circuit.foldl` over `k + 1` elements with per-element constants avoids the `NeZero` / `if 0 < n` split. | `FlashVerify/Transcript/Call.lean` |
| 17 | API | `circuit_proof_start` leaves offsets as `i₀ + 2 + 2 + …` while pinned outputs use closed forms (normalise them); a `circuit_norm` lemma `eval env (v.get k) = (eval env v)[k]`; a tactic for the channels of a circuit with derived `channelsWithGuarantees`. | `FlashVerify/Narrow/FChip.lean`, `Narrow/Vertex.lean` |
| 18 | Library | Injectivity of `Nat.repr`/`toString` (`Merkle.toString_inj`): generic ensembles need it for unique channel/table names. | `FlashVerify/Merkle/ForestEns.lean` |
| 19 | API | `eval` of `Vector.mapFinRange` getElem lemmas; a ConstantLength helper for `mapFinRange` over a sub-circuit whose parameters change only constants; advice: keep `Spec` irreducible so `circuit_proof_start` goals stay folded. | `FlashVerify/Transcript/Query.lean` |
| 20 | Perf | Plonky3 backend `pad_and_balance` pads all demand tables to a power of two in one pass, then balances padding rows' pulls: padding rows force an extra doubling (narrow g table 16k → 32k rows, ~half of all main cells). Pad in dependency order (pullers first). | `slice-narrow/results/narrow-103-stats.json`, docs/layout-narrow.md |
| 21 | Library | A generic "hash a word list" circuit (`Narrow.WHash`) instead of per-use copies. | `FlashVerify/Narrow/WHash.lean` |
| 22 | Upstream FlashProve (note only) | `hDom` for `leafBytes` (`leafOK` fill/size check) next to `Fmt.hDom_leaf`, e.g. `leafOK_leafBytes`. | `FlashVerify/Leaf/Oracle.lean` |
| 23 | Upstream FlashProve (note only) | `--tstack` (moreLeanArgs) on FlashProve's main `lean_lib`, so dependents can build `Slice.EntryRunAny`; a `NodeIs` lemma for the executable family itself (`famFQ … (prepF …)`). | docs/merkle-design.md section 8 |
| 24 | Docs/Perf | A documented hand-written `ElaboratedCircuit` pattern for circuits that take a circuit parameter; an `elaborate_circuit` option proving `localLength_eq` by `simp` instead of `rfl` (avoids kernel re-unfolding). | `FlashVerify/Transcript/Rounds.lean` |
| 25 | API | `ToBits.toBits` could carry `ProverSpec := bits = fieldToBits n x`, so callers' completeness can use the bit values. | `FlashVerify/Transcript/DrawKinds.lean` |
| 26 | Upstream FlashProve (note only) | A note that `executableVerifier` uses the `TypedOracleCompiler` copy of the compiler, with the chain `chainBX_eq` → `chainT_eq` → `chainT_det` → `chainP_eq` and its own `pi_chain`. | docs/transcript-design.md |
| 27 | Upstream FlashProve (note only) | A named leaf law for the executable family (`LeafRow (famFQ … (prepF …)) Fmt.oracle …`), next to the per-file `leafRow_proof_oBits` / `leafRow_key_oBits`. | `FlashVerify/Merkle/LeafLawExec.lean` |
| 28 | Perf (applied locally) | Plonky3 printer: long interaction messages as `vec![row[i].clone(), …]` make x86-64 builds take 17.5 min (1,120-cell message) vs 58 s with `extend_from_slice` runs (`messageToRust`); arm64 unaffected. Also a valid-padding note for demand tables that pull (padding rows run constraints and pull). | `vendor/clean/Clean/Backends/Plonky3/Print.lean`, `FlashVerify/Pilot/K7Ensemble.lean` |

## CLean Rust printer: quadratic rustc lint cost on big single files (Layers, 9 Nov 2026)
Exporting a large ensemble (K5 group step, 24.9 MB in one `k5g.rs`) makes rustc spend ~37+ min single-threaded in the early lint pass (`UnusedParens` → `span_to_prev_source`, cost quadratic in one file's size). Measured on synthetic code: 8.4 MB in one file 56 s vs the same split into 6 files 17 s; `--cap-lints allow` does not help. Suggestion: have the printer write one file per component (path modules), and/or drop redundant parentheses. Not sent upstream.

## `List.all` of a conjunction splits (Prox, 14 Nov 2026)

`FlashVerify/Lane/Prox/RecordWordBridges.lean`, `all_and_iff`:

```
theorem all_and_iff {α : Type} (l : List α) (f g : α → Bool) :
    (l.all fun x => f x && g x) = true ↔ (l.all f = true) ∧ (l.all g = true)
```

Nothing lane-specific, nothing FlashProve-specific — a general `List`/`Bool` fact. **Searched first
and it is absent:** core's `Init/Data/List/Lemmas.lean` has `all_eq_true`, `all_eq_false`, `all_map`,
`all_filter`, `all_congr` and friends but no distribution over `&&`; Batteries and Mathlib have
nothing matching either (only `forall_and` / `imp_and` at the logic level). Proved here in one
`simp only [List.all_eq_true, Bool.and_eq_true, imp_and, forall_and]`.

Worth offering to CLean/core. Not sent.
