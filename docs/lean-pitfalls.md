# Lean, CLean and export pitfalls (symptom → fix)

Short list of the traps that bite most. When you hit an error, grep this file for the error text or the topic.

# Part A: general rules

## K8-7 validation repair (9 Nov 2026)

- **`unexpected identifier; expected '}'` in a structure literal inside `do`**
  (`K8TiesTest`): with `{theta := t, x := 3,` on the `let` line, a field on the
  next line must not start left of the first field's column. Open the brace,
  then put every field on its own indented lines.
- **`expected ']'` plus a failed `assumption` in a one-line `have … := by simpa
  only [f a,` whose list continues on the next line** (`K8Geometric`): the
  continuation sits left of the tactic's column, so `f` is read without its
  argument. Start the tactic block on a new line, or use `rw … at h`.
- **`simp only [and_assoc, and_left_comm, and_comm]` times out (`whnf`) on two
  long conjunctions of the same Bool guards in different orders**
  (`K8SecondAll.second_rows_iff`): split instead, and match atoms syntactically:
  `constructor <;> intro h <;> casesm* _ ∧ _ <;> and_intros <;> with_reducible assumption`.

- **`rw [← getElem_eval_vector env xs j.val j.isLt]` finds no `(eval env xs)[↑j]`**
  when the goal indexes a vector by `j : Fin n` (`xs[j]`): first `simp only
  [Fin.getElem_fin]` (`K8Quad.expr_eval`).

## K8-7h loop and bounded-array bridges (9 Nov 2026)

- Lean's `do` elaborator packs mutable loop variables into **`MProd`**, not
  `Prod`. A hand-written fold using ordinary pairs can print almost the same
  goal but cannot close by `rfl`. Match the generated state with `MProd`
  (`K8Read.readWeightsWord_upstream`), then normalize pure yielded loops with
  `List.forIn_pure_yield_eq_foldl` / `Array.forIn_pure_yield_eq_foldl`.
- `List.foldl_hom` states `fold g₂ (f init) = f (fold g₁ init)`. Both its
  step equality and result point the other way from a usual symbolic
  evaluation theorem; use `.symm` explicitly rather than leaving metavariables.
- A local rewrite `∀ i, i < n → value i = expected i` is not automatically
  used by `simp only` beneath `∀ i, i < n → ...`. Apply the rewrite directly
  with that binder's bound before a propositional tactic. Otherwise `tauto`
  can spend minutes comparing different array expressions.

## K8-7g validation repair (9 Nov 2026)

- **`cannot lift (<- ...) over a binder` in an IO `Array.mapM` callback**:
  a callback that itself uses a monadic bind needs `fun key => do`, even when
  the surrounding definition already has `:= do` (`K8WeightsTest.stored`).
- **`tauto` hits maximum recursion depth on two large, apparently identical
  word-level conjunctions** (`K8Pieces.pieceRules_iff`): first normalize the
  concrete zero word with `have hz : E.ofTriple (Slice.ofE (0 : Cb.Gl.E)) =
  zeroE := rfl`, then use `simp only [hz, and_assoc]`. This avoids searching
  through the field definitions to compare the propositional atoms.

## Environment
- `lake: command not found` → `export PATH=$HOME/.elan/bin:$PATH`.
- `stack_space_exception` in `lake env lean` (also big ensemble files) → `lake env lean --tstack=262144 F.lean` (the lakefile flag is for `lake build` only).
- Tactics on terms with `storedPublicFiles` / `Fmt.oracle` hang 10+ min → prove generically over any files/oracle, instantiate with `exact`.
- Two full-closure Lean checks at once thrash the 16 GB Mac (the upstream closure costs ~14 s, 3.9 GB per `lake env lean`) → one at a time; `pgrep -fl "bin/lak[e]|bin/lean"` first; `pkill -f` only your own file path.
- A wait loop on `pgrep -f X` matches its own command line (never ends) → `pgrep -f "bin/lak[e] build"` or `while kill -0 PID`; Bash `until … sleep` is backgrounded after 180 s, use one `run_in_background` waiter.
- `timeout N check.sh | head` printing nothing = timeout; `lake env lean` with no output can be success → append a false `example` + `#print axioms` lines in a scratch copy to prove the check ran.
- zsh: `echo ======` fails (`echo "-----"`); `for n in $names` doesn't split (`${=names}`); `"$C:refs/x"` mangles (`"${C}:refs/x"`). Unquoted `<<EOF` runs backticks (`<<'EOF'`). macOS `sed` has no `\b` (`perl -pi -e`). Python `open(p,'w').write(f(open(p).read()))` truncates first; `s.replace` hits every occurrence (assert count 1).
- **Scope of search vs scope of claim** (the general form of six errors on 14 Nov): the check is not "was my grep right" but "does what I searched cover what I am about to assert" — and a count must name its own boundary inspectably. Write whole output to a file with counts at every filter step; control each filter against a known-present case AND against the question you are asking; prefer a lemma to an enumeration, since a lemma does not go stale when someone recounts.
- `object file … .olean does not exist` for an upstream module no file imports yet → `lake build <Module>`, or avoid the import.
- `lake build` builds only what `FlashVerify.lean` imports → add every new top file to `FlashVerify.Axioms`.
- Two `lake build`s race on `.lake/build` → subagents check with `lake env lean --tstack=262144 F.lean`, never `lake build`.
- File imports a new unbuilt file → concatenate into one scratch file, or compile the dependency (`--root=<dir> -o X.olean`) under a non-`FlashVerify` name, dir added to `LEAN_PATH`.
- A scratch olean dir first on `LEAN_PATH` hides the rest of that root (`OnBytes`, `Clean`) → mirror the real `lib/lean/<Root>` tree with symlinks under real dirs; a scratch olean under the `FlashVerify` root can't be imported.
- Copying another machine's build: copy `lib/lean` AND `ir`, same layout; verify `lake build --no-build <targets>` exits 0.
- FlashProve's full closure needs ~150–200 GiB → build it on a large remote machine and copy `lib`+`ir`; one upstream module beyond the cache → build it on a remote machine, copy only new files.
- `cache get` logs use `\r` → `tr '\r' '\n'`. First `lake exe export_vertex` takes ~8.5 min; `../upstream/FlashProve` must be writable for build output.
- `trace_state` on a huge goal and `exact?` with all of Mathlib take minutes → don't.
- `import Johnson.AtFull.Public.Join` breaks older `simp` proofs, costs ~4 min per check → put facts needing it in a separate file.
- Keywords: `meta` (→ `md`), `prefix` (→ `prefix_inj`). Deprecated: `push_neg` (→ `push Not`), `List.Chain'` (→ `List.IsChain`), `List.map_coe_finRange`, `Array.mem_toArray`.
- After `obtain ⟨…, h⟩ := bind_some.mp h` chains, `subst` can resurrect an older shadowed `h` → name each stage, `clear` before `subst`.
- `… | tail` or `| head` of a check/build log loses the first errors → write the whole output to a file, `grep -v '\[apply\]'`, and grep **BOTH** `'^error:'` **and** `': error'` — **the two tools print the two orders, and a pattern for one finds nothing in the other's log.** `lake build` prints `error: <path>.lean:L:C: <msg>` (**prefix FIRST**); `lake env lean` prints `<path>.lean:L:C: error: <msg>` (**prefix LAST**, the order the message reads in). Grepping only one form reports a failing build as clean. That exact mistake cost two lanes hours on 13 Nov (0 of 4 real errors found in one lane, 0 of 155 in another) — and then the first fix for it, "always `^error:`", was itself wrong for `lake env lean` logs. **The reliable check is not a pattern at all: compare the EXIT CODE with what your grep found.** Non-zero exit with "no errors" means the grep is wrong, not the build; that signal caught both mistakes. A bare `error|fail` over-reports instead (axiom lines and upstream `OnBytes.Model` trace lines like `STUCK … [induction: error: …]` match). Always cross-check the exit code: `exit=1` with "zero errors" means the grep is wrong, not the build.
- Discovery export: serialize `Src.own`/`Src.given` explicitly; an elaboration error makes `#eval` report `sorry`; never `#eval!`.

## Syntax
- **`Unknown identifier X` for a lemma you can SEE in the file → suspect an EARLIER statement, not the name.** A declaration whose own statement fails to elaborate never enters the environment, so every later use reports "unknown". Fix the first error and the rest usually vanish: on 13 Nov one untyped binder produced a 4-error cascade in `ValueSwitchInv` and 37 of 40 errors in `K2CloseSemB`, two of them bogus `Unknown identifier`s. Related: a failed proof becomes `sorryAx`, and its USERS inherit it — so a `sorryAx` list is a SYMPTOM of compile errors, not independent evidence of unproved lemmas. Fix the errors, rebuild, and see which `sorryAx` disappear.
- A structure field named `seal` (a keyword) → "unexpected token ':'; expected identifier" → rename it.
- A structure field named `mk` ("Invalid field name `mk`") kills the whole structure: ~40 cascading `Unknown identifier`s → rename the field.
- `split_ifs` on a 15-branch `if` chain times out → `unfold f; rw [if_neg (show ¬ … by omega), …, if_pos …]`. `rw [h]` leaving `(Option.map f (some x)).getD d = y` → add `; rfl` (rw's rfl is reducible).
- `∃ i first m (Q : RF K), …` fails → `∃ (i first m : Nat) (Q : RF K), …` (bare and typed binders don't mix).
- `lake env lean <file>` ignores `leanOptions` → `set_option autoImplicit false` and `relaxedAutoImplicit false` at the top of each new lane file.
- `unexpected token 'set_option'/'omit'; expected 'lemma'` → order: `omit … in`, `set_option … in`, `/-- doc -/`, `def`.
- `cannot omit referenced section variable` → omit only unused ones. A section `variable (h : …)` used only in a proof/`by` is not a parameter → `include h in`, or state the lemma before the variable line.
- A structure literal / `{ x with a := …, b := … }` split over lines fails to parse → one line or `⟨…⟩`; or break after `with` and align fields.
- Multi-line `first | … | (tac; tac)` fails → `all_goals first` with alternatives on own lines; a progressing `simp` counts as success in `first` → end alternatives with `done`.
- Recursive theorem by match: name implicit (and sometimes explicit) binders in the recursive call (`f (S := S) j us`); one pattern per binder.
- `unfold F` unfolds every occurrence, also inside lambdas → `have hq : … := rfl; rw [hq]` or `show`.
- `l.foldl f (.ok x) = .ok y`: ascribe the init `(Except.ok x : Except String _)`. After `cases h : e with`, the goal's `e` is already the constructor.
- Upstream head forms with explicit `@…` instance args fail → bind `g : Given`, `b : Behind`, `x : Places` and write the plain name.
- `interval_cases` unknown → `have : i = 0 ∨ … := by omega; rcases … with rfl | …`. Files importing only `Run.*`: no `ℕ`/`ring` → `Nat`, `omega`.
- `rw` blocked by `have n := …` in an unfolded def or by a beta-redex → `dsimp only` first.
- `toBA` unknown under `open FlashVerify.Contract` → `digestOf`. `Cubic.ext` → `Code.Cubic.ext`.
- Precedence: `x :: L ++ R` = `(x :: L) ++ R`; `w + 1 :: l` = `w + (1 :: l)`; `L / 2 ^ w >>> 8` = `L / (2^w >>> 8)`; `|>` binds looser than `=` → parenthesise.
- Batch edits before one check, and check axioms in the same run (scratch copy with `#print axioms` + false `example`).
- **Before grepping a log for a line, establish that the line is written to THAT file** (15 Nov). A wrapper script may redirect a tool's stdout and stderr to its own internal file and print that path only at the end, so a grep of the log you are tailing returns 0 **whether or not the event happened**. An absence test needs the output's destination checked first, or it measures nothing.

## CLean circuits
- **`section AxCheck` + `open … in` → `Missing name after 'end': Expected the current scope name 'AxCheck'`.** `open X in section Y` makes the macro wrap the next command in an UNNAMED section, so `end AxCheck` cannot close it. → write `section AxCheck` FIRST and put the `open` inside it. Bit twice on 13 Nov (`K2RecordCore:427`, `K2RecordStage:532`); it also makes the file emit spurious `sorryAx` for everything in the scope.
- **A BARE INDEX BINDER (`∀ o', …`, `∀ n a c, …`) with no type — FOUR instances on 13 Nov, the single most common first-compile root.** Lean cannot pick the index type, so `GetElem?`/`getElem?` is unresolved, the bound value's type is unknown, and **every `.field` on it reports `Invalid field notation`** — pointing at the indexing, not at the real binder. It cascades hugely: in `K2CloseSemB` one such root caused **37 of 40 errors**, including `Unknown identifier` for lemmas that existed and only failed because their own statements had not elaborated. Also seen in `ValueSwitchInv:234`, `ValueSwitch:310`, `K2ChunkSeqC:107`. → **type every index binder (`∀ o' : ℕ, …`) before you build.** If you see `Invalid field notation` in repeating pairs, look for an untyped binder above it rather than at the projection.
- `deriving ProvableStruct` fails on ~35 fields (→ nested structs ≤ 15), on **any arithmetic in a field's size** — `Vector F (2 ^ k)` / `(3 * k)` / **`(n + 1)`** (→ size as a plain structure parameter, then an `abbrev` restoring the old name), on fields named `mk`/`rec`/`some`; a field named like a binder shadows it; a variable `F` clashes with `F p`. The derive comes out **broken, not absent**, so it shows up as a wide cascade (`HAdd Type Type`, `Function expected`, `fromComponents_toComponents`, and `cases` failing far away) — one such root hit `maxErrors` in one file.
- `Circuit.forEach (Vector.finRange n)` needs `Inhabited (Fin n)` (fails for general `n`) and **leaves a `sorry` in the circuit**, surfacing later as `elaborate_circuit` unsolved goals → loop over `Vector.ofFn`, as `ReadOld.listMain` does.
- Circuit calling a big sub-circuit times out (`whnf`), or default `requirementsChannelsLawful` times out/stalls/needs `maxRecDepth` → pin in the sub-circuit: `elaborate_circuit_with { localLength _ := N, channelsWithGuarantees := [..], output _ i0 := closed form } using (…)` (see Template), `set_option maxRecDepth 100000 in`.
- `elaborate_circuit` kernel timeout (circuit-parameter circuits, offset-dependent inputs) → hand-written `ElaboratedCircuit` instance; carry per-position constants as row cells.
- Default `requirementsChannelsLawful` fails on `pullIf`, `EqTable`, gated pulls, `rangeCheck` wrappers, circuit parameters → state by hand (`@[circuit_norm] theorem sub_channelsWithRequirements : … = [] := rfl`) / `eqTabSucc` script with `simp [hR]`; make wrappers `@[reducible]`.
- `Circuit.mapFinRange` over a big body or generic n: `infer_constant_length` times out / needs `[NeZero n]` → pass `⟨len, fun i o => lemma …⟩` or `Circuit.map (Vector.ofFn …)`. `Vector.mapM` of sub-circuits → `Circuit.map`. `Circuit.foldl` needs `Inhabited` → fold over a zip of variables.
- Big `circuit_proof_start` contexts (`obtain` over assumptions/facts, `set`, restating ~10 outputs: 8M heartbeats) → hand the whole hypothesis to an outside value-level lemma (`elimN`, `complete_of`), one hypothesis per output, prover assumptions `@[irreducible]`; split a row of ~30 sub-circuits; per-slot work in a sub-circuit.
- `circuit_proof_start` unfolds the circuit's own `Spec`/`Assumptions` (`apply specLemma` then times out) → `@[irreducible]`, `unfold` in helpers; leaves `h_holds` unreduced → `circuit_proof_start [main, Sub, subSpec]`; `h_env` unknown after `obtain := h_input` → destructure `h_holds` first.
- `eval env x` vs `ProvableStruct.eval env x` → `ProvableStruct.eval_eq_eval` (`eval = ProvableStruct.eval`; `←` goes back); `getElem_eval_vector`; `v[r]` with `r : Fin n` → `Fin.getElem_fin`; `rw [eval_vector]` "motive" → `simp only [eval_vector] at h ⊢`; don't `subst` then `rw [eval_vector]` on long vectors.
- A binder named `P` (e.g. a config `(P : ArmLbPub W)`) shadows the prime in `F P`: "argument `P` … expected `ℕ` in `F P`", then `rcases … not an inductive datatype` cascades → rename (`cfgP`).
- "motive is not type correct" in `rw` with dependent indices (`v[⟨j,hj⟩]`, `Nat.find`, `ZMod.val (a : F P)`) → `subst`, `simp only`, `.trans`, or `omega` on a `have`.
- `FormalCircuit` has one `Assumptions` for both directions; a checking gadget must not assume its property → `GeneralFormalCircuit` with `ProverAssumptions`, or `FormalAssertion`. Goals: `pullIf` soundness `Spec ∧ (mult = 0 ∨ mult = 1)`; `FormalAssertion` `Spec ∧ Requirements`; completeness `constraints ∧ ProverSpec`.
- Sub-circuit without `ProverSpec` (`toBits`) tells the caller nothing → `ProverSpec := True` in the caller or extend the gadget; chaining completeness needs `ProverSpec := Spec`.
- `witness` takes witness-IR (`FExpr`: add, mul, inv, const, ite, bit ops; no closures): `witness (e : field (Witgen.FExpr (F p)))`; `Unit`-output `GeneralFormalCircuit` → pass `(Input := …) (Output := …)`.
- Straight-line witness programs: `rfl` on `evalSteps` times out at ~36 steps → absolute positions, `evalSteps_append`, a lemma per step shape. A wrong `has_push` count shows as an `isDefEq` timeout.
- Channel membership in `tables_channels`: `unfold ElaboratedCircuit.channelsWithGuarantees at h; dsimp only at h; simp only [List.mem_cons, or_self_left, List.mem_flatten, List.mem_ofFn] at h; aesop` (`try` the first steps on a `GeneralFormalCircuit`). `rw [h] at hc` fails on hidden types → `mem_of_eq`; `decide` "free variables" → rewrite names to literals by `rfl` first.
- `h_input : ⟨…⟩ = input` → `obtain` and `subst`; nested struct inputs flatten to a nested conjunction (`input_var_t_key`).
- `2 * x` on `Cubic`/`Expression` doesn't simplify → `x + x` / `(2 : Expression (F p)) * x`. `∑` over `Expression F` → `exprSum`. `ZMod.val_one` needs `Fact (1 < p)`. `Clean.Gadgets.IsZeroField` isn't built → inline. Range checks: `Gadgets.ToBits.rangeCheck n h`.
- `omega` fails on struct projections, `(o, s).2.x` atoms, costly `Fin n` bounds, `sibOf (x / 2^t)` → `dsimp only at h` / `generalize` / rewrite `n` first.
- **`omega` sees `poss[↑⟨i, hi⟩]` and `poss[i]` as DIFFERENT atoms** — a bound obtained as `hb ⟨i, hi⟩` will not apply to a goal written with `poss[i]`. → restate it on the plain index first (`have hb' : (poss[i]).val < _ := hb ⟨i, hi⟩`). Also, `Nat.mod_eq_of_lt (by omega)` with a metavariable pattern can rewrite the OUTER `%` first; give it the hypothesis explicitly (13 Nov, `K2ClosePos.rowOf_poss`).
- **`omega` can TIME OUT at `whnf` (200000 heartbeats), not just fail**, when an atom is an `abbrev` over a big term (`nLive` = `ProvableType.size (LiveR …)`): omega compares atoms by defeq, which unfolds the abbrev and whnf's the whole thing. **Adding `have : oX w = … := rfl` to help it makes it WORSE** — more such atoms in context. → don't run `omega` over those atoms at all; close the goal with explicit `Nat.add_assoc`/`Nat.add_comm` terms after rewriting the lengths away (13 Nov, `K2RecordCore` `pi_flag`/`pi_num`/`pi_tv`).
- `List ℕ` mapped `(n : F P)` goes through the list monad → state lemmas in that form (`K3Cells.castL`) or use a named function.
- Upstream word arithmetic unfolds under `rfl`/`simp`/`congr` (max recursion, whnf timeout, kernel "deep recursion") → `attribute [local irreducible]`, define by `List.foldl` + cons equation, abstract frames, small `rfl` lemmas; `decide +kernel` for concrete stored facts; never `native_decide`.
- Section-wide `include h` makes `h` an explicit argument of EVERY later declaration (callers shift) → `include h in` on the ones whose bodies use it. `@f {Q} (R : StateRelR Q.σ)` can't infer `Q` from an unfolded `R` → pass `(Q := …)` (15 Nov).
- Same names in two opened namespaces (`P` in `Contract`/`Draw`, `Mul`/`toE` after `open E3`/`OnBytes.Slice`, `F` after `open OnBytes`) → "ambiguous": open only what you need, full names, `open … hiding`.
- A new explicit argument shifts call sites → make it implicit; implicit structure args (`?r.msg =?= t`) are slow → explicit fields. A `Vector` length that is a plain `def` blocks `Vector.map_append` → `abbrev`.
- Unique channel names for a generic ensemble: `Merkle.toString_inj`; ordering by ranks: `soundChannels_of_rank`.

## Ensembles and export
- `tableSoundness_of_soundChannels`: every puller before every pusher (consumers first, lookups last). The verifier may only pull; `SoundEnsemble` needs an empty verifier → hand-built `Ensemble` + `soundness_of_tableSoundness_and_specConsistency`.
- Demand-mode `input` wants `Cell`s (`.witness (.expr x)`). Witness generator spins at 100% CPU on unbalanced demand or invalid padding rows → `padding := <a valid input>`, run under a timeout; a refusal is not circuit evidence.
- State `theorem soundness : (ensemble n).Soundness …` directly (a `FormalEnsemble` wrapper timed out); a theorem about `ens` doesn't typecheck for `ens.withProverInput …` → transport the witness.
- Goldilocks primality: `Code.pGold_prime` (no `native_decide`). Rust backend: CLean `f3abad7`, `vendor/clean/backends/plonky3`.
- Generated Rust: opt-level 0 for the generated crate; Linux needs ~17–20 GB; messages over 32 elements need the printer's `extend_from_slice` (re-export after updating).
- A wrong public input is rejected at proof of work only (binding, not constraints) → also prove for the wrong input. Harness BLAKE2b: `Blake2bVarCore::new_with_params(salt, persona, 0, 32)`, test against the fixture first.
- `lean_exe` "`main` already declared" (upstream `OnBytes.Main`) → `#eval` an `IO` action under `lake env lean`; a root `def main` in a library module gets imported by `Axioms` → own `lean_exe` file.
- Kinds over a log relation or `Classical.choose` are `noncomputable` → make the core decidable before export. Big-record `Ser` makes a def time out → `@[reducible, noinline] def serN` per type; 46 fields → `synthInstance.maxSize 2048`.

## FlashProve definitions
- Unfolding upstream folds/do-blocks: one fold step → `unfold f; rw [List.foldl_cons]`; do-blocks with `have`/`mut`/`throw`: `dsimp only at h`, small repeated steps (`ok_of_have_if`, `ok_of_bind`); `split at h` fails on `Option`/`Except` do-blocks → `cases hX : call` per step, `simp [hX, bind, Option.bind]`.
- Read upstream `Form`s by value laws (`Form.fixLow_val`, `entry_addForm`, `dot_val`). Look for existing upstream bridges before proving one (`OnBytes.Slice.toE_mulE`, `Code.Cubic.mul_adj`, `Fmt.HO_oracle`, `Rt.k4_returns`).
- Missing names → imports: `destutter_eq_dedup` needs `Mathlib.Data.List.Destutter`; `Fmt.listOf_mem` needs `Fmt.Rules6Laws`. `Fmt.blake2b` is `@[irreducible]` → `unfold`. Concrete byte facts: `by decide`.
- Two compiler copies (root `Compile.Batch`/`Run.*` vs `TypedOracleCompiler.*`): "Ambiguous term" → state the theorem in the copy's namespace (`theorem _root_.FlashVerify.….name`) with the upstream file's `open`s; `_root_.Run.famOf`.
- Eq-table bit order: `Model.eqTab` top bit first, `Mle.eqTable`/`EqTable` lowest first → `E3.revPt`.
- Definition in an unbuilt big-closure module → prove lemmas on the written-out body with step functions as arguments, link by one `unfold` later.
- `subst` fails on a field projection (`cf.kFD = 16`) → helper over a variable with `hkk : cf.kFD = k`. `rw [← pol_zFull]` at stored files → rewrite the hypothesis, `maxRecDepth 100000`.
- `decide` stuck on `List.mergeSort` (→ `mergeSort_of_pairwise`), planner `PG.entries` (→ `KB8.entriesG_eq`), stored scripts → rewrite to a plain list first.
- Not in Lean 4.29: `Array.size_mk`, `Vector.toList_flatten`, `Array.size_emptyWithCapacity`, `List.Sublist.pairwise` (→ `List.Pairwise.sublist`), `ConstantInfo.getUsedConstants` (→ `…AsSet`).
- `simp` rewrites `a.getD i d` to `a[i]?.getD d`, `(b.extract i j).data` to `b.data.extract …` → state hyps that way / `ByteArray.data_extract`, `getD_of_lt`.
- `import Johnson.Top.H.KeyRangesFull` breaks simps → `attribute [-instance] Cb.instNonemptyPGD`. `local notation` on a long upstream term → `set_option quotPrecheck false in`.
- Scratch build trees of directory symlinks make `lean -o` write into upstream's build dir → real dirs, `--root=../upstream/FlashProve/lean`.

## Template: a new exportable circuit, ensemble and export
- Pattern from `FlashVerify/Blake2b/Vertex.lean`, `Slice/{Ensemble,Export}.lean`, `slice/rust`: pinned-elaboration `FormalCircuit` → row `GeneralFormalCircuit` → demand component → verifier pulls facts → hand ensemble → `theorem soundness` → `lean_exe` (`Backends.lower … 4000000000`, `Print.programToRustFile`) → Rust harness. Code in the full file.

## `lake build` of one module can start an upstream rebuild (8 Nov 2026, SW-0b)
- Stale upstream traces make `lake build <our module>` rebuild upstream; Lake deletes each `.olean` on start, so stopping breaks imports for every session → first `lake build --no-build <mod>`; upstream targets listed = build on a remote machine. Repair: `.trace` without `.olean` → `lake build +<modules>`.

## `set_option … in` goes before the doc comment (8 Nov 2026)
- `/-- doc -/ set_option … in theorem` is a parse error and Lean silently uses 200k heartbeats → `set_option … in /-- doc -/ theorem`; same for `omit … in`.

## K3-C on MS-1 (9 Nov 2026, `Lane/Lookup/K3Chunk*.lean`)
- **A def or theorem applying the chunk ensemble to a concrete 9,581-entry stored plan (`ens … plan …`
  with `cuts2 … plan …`) hit "(kernel) deterministic timeout" at 44 GB** (on a large cloud machine; stuck
  at 16 GB on the build server), though the same statement generic in the plan checks in seconds. `@[irreducible]` on the
  plan string does not help the kernel. → state the export defs and the exported-soundness theorems
  generic in the place (`K3ChunkExport.ensCut`, `exported_cut`), and instantiate them only by
  application (`exported_key := exported_cut lab … plan …`); cut bounds such as `c ≤ plan.length`
  are run-time `dite`s in the IO export, never kernel facts.
- **`open X in do` inside a `do` block does not parse.** → put the opened-namespace code in its own
  `section … open X … def … end` and call it.
- **`HintTable` unknown** in an export file. → `open Air.Flat`.
- **MS-1 gated pull in a step sub-circuit:** `requirementsChannelsLawful` by hand, `intro input offset;
  simp only [stepMain, circuit_norm, seval]; intro env h; exact (mul_eq_zero.mp h.1).imp id
  sub_eq_zero.mp` (the step's first constraint is `en (en - 1) = 0`).
- **`Std.entry R G` with `R` a concrete `StateRelR TS`: "argument G … expected Gadget ?H
  (StateRelR.Cells ?R)"** (the `Q` with `Q.σ = TS` cannot be inferred). → pass `(Q := placeQ …)`.

## A remote build that "passed" without building (9 Nov 2026)
- `exit=0` with only Lake `USAGE:` text = nothing built → require `Built …`/`Build completed` and `#print axioms` output; launch the build from inside the project folder.
- Check the log's commit/snapshot line against your commit; a full lane build needs ≥ 22 GB of memory (exit 137 = OOM); never check out `FETCH_HEAD` in a shared checkout; a commit pushed to a bare repo isn't in its clones → fetch the exact ref, compare SHAs.

## Soundness-closure listing (9 Nov 2026, `tools/soundness_closure.lean`)
- Roots in a list file (`tools/soundness_roots/*.txt`), build them, `lake env lean --tstack=262144 --run tools/soundness_closure.lean <list>`; exit 1 on any `Honest`/`YesFree`/`closeBaseB` hit; save under `evidence/soundness-closure/`.

## Value-level list and Prop facts (8 Nov 2026, RC-1 stage 2a)
- `simp only [h]` with `h : KindOf d k` (a def of an equation) rewrites nothing → `have h' : … := h`. `List.filter_cons_of_pos hb` picks the wrong `p` → `(p := fun c : T => …)`. `rfl` fails on `… = 0 * m` → `by simp`. `simp only [sub_self, and_true]` leaves `True ∧ …` → add `true_and`.

## Chains of rows, VM tables and `addVm` (G2)
- A chain (row k pulls state k, pushes k + 1) is a cycle, never `SoundChannels`-ordered → CLean VM tables (`Clean/Air/Vm.lean`, `addVm`, `Pilot/ChunkVm.lean`): `pullIf en`/`pushIf en`, verifier pushes first and pulls last; VM tables may pull finished channels, not push to them.
- Struct-output field of a sub-circuit: `generalize c.output x i₀ = ov at *; obtain ⟨od, ox⟩ := ov; simp only [circuit_norm]`; avoid `explicit_provable_type` on 32-cell digests.

- **Kernel `deep recursion` on `(f σ).beta = σ.beta`** for a state structure with `E` fields: the kernel tries
  `f σ ≡ σ` by eta, field by field, and explodes on field arithmetic. Put an always-changed cheap field (a log
  list) FIRST in the structure. (HA-1 SumOps.)

## More traps (13–15 Nov 2026)
- `## set_option placement (13 Nov 2026, `Arm/DutyFull.lean`)`: a `set_option … in` between a docstring and its declaration is a PARSE ERROR, and a `--` comment there silently detaches the docstring — put both above the `/--`.
- `## subst on stored values (13 Nov 2026, `Arm/DutyFull.lean`)`: `subst` runs `whnf` on the equation's RIGHT-hand side before checking which side is the variable, so `h : x = <stored value>` evaluates the stored data — flip it (`replace h := h.symm`) and `subst` returns at once.
- **A search whose shape does not match its claim was the dominant failure of 14 Nov — nine distinct
  kinds in one day, every one confident** (substring inside an identifier; `pgrep` is ERE so `\|` is
  literal; a character class running past a brace; a per-line regex against Lean's wrapped axiom
  lists; counting lines not processes; `head -20` voiding an enumeration; concluding absence from one
  namespace; `git log --name-only` blind to merge commits; unfetched remote-tracking refs).
  **Defence: state the pattern, state the total, make the arithmetic reconcile, run a positive
  control, check the control is not contaminated, and check the code path is reachable.**
- **A grep over a build log's wrapped lines is unsound in BOTH directions** (14 Nov): `[propext,` wraps, so an exclusion grep gives false alarms and an inclusion grep false clears. Join wrapped lines, parse the bracket, and positive-control the parser with a planted `sorryAx`.
- **Structure-instance fields are `sepByIndent` — all at ONE column** (14 Nov): a field continued at another column ends the list and reports `unexpected identifier; expected '}'` at the next field.
- **`rw` cannot rewrite a `match` discriminant** (14 Nov): it fails while printing a target that contains the pattern. Use `simp only [h]`, which iota-reduces the matcher.
- **No `Except.bind_ok`** (14 Nov): use `simp only [Except.bind]` / `simp only [Except.map]`.
- **`rw`'s trailing `rfl` is reducible-only** (14 Nov): a goal true only by unfolding a plain `def` survives `rw` as `unsolved goals`. Add an explicit `rfl`. Bit `rounds_finishPlace` and then `rounds_headPlace`.

- `## A grep says where a token appears, never which thing it feeds (14 Nov 2026)`: before grepping for a producer, read the header of the file that CONSUMES it; a grep hit is not a file read, and `At`/`joinRun` have 3/6 unrelated definitions.
- **Never sum RSS across Lean workers** (14 Nov): they `mmap` the same mathlib oleans, so shared pages
  are counted once per process — measured 35.0 GiB summed vs **9.8 GiB PSS** for one job, and two jobs
  summed to 63 GiB on a 30 GiB box. Use summed `Pss` from `/proc/<pid>/smaps_rollup` for cost, and
  **max single-process RSS** for a memory declaration (9.8 PSS would have justified the 8 GiB we
  declared; the real need was 11.7, so ~14 GiB at peak+20%).
- **A `simp only` of yours can MOVE the term a neighbouring `rw`/`simp` was written for — twice in one lane, 15 Nov**: `viewOfRow_vals` being `@[simp]` rewrote `(viewOfRow h).vals` before the lemma stated about it could fire; later, `simp only [SeqSpec.runFrom, if_pos rfl]` normalised `k = k` to `True` and left `if True then …` unreduced, so the following `rw` could not find its pattern. **BOTH times the tell was the linter's "This simp argument is unused" on a lemma the author knew was relevant — treat that warning as a first-class signal, not noise.** Fixes: state a helper in the simp normal form its caller will actually meet, or hoist the step into a `have`.
- **`rfl` fails on `0 + n = n` for a VARIABLE `n` (15 Nov)**: `Nat.add` recurses on its SECOND argument, so `0 + n` is stuck while `n + 0` reduces. Use `Nat.zero_add`. Bit `hdown_lloc` on `0 + (n + 1) = n + 1`.
- **`P` has FOUR namespaces; copy the one your OWN imports supply** (15 Nov): `Code.pGold`,
  `FlashVerify.E3.P`, `FlashVerify.Draw.P`, `FlashVerify.Contract.P` are one abbrev chain but four
  import closures. Copying `open FlashVerify.Draw (P P_eq)` into a `Lane/Enc/` file gives
  `unknown namespace FlashVerify.Draw` and then ten `Unknown identifier P` plus `F sorry`
  hypotheses that break every downstream `omega` for unrelated-looking reasons — **only the first
  error names the cause.** Under `Lane/Enc/` use `FlashVerify.Contract (P)`; where `P_eq` is out of
  reach use `Code.pGold_eq`.
- **A lemma whose RHS indexes a `Vector` is INDEX-DEPENDENT; pass the index equation in** (15 Nov):
  `rw [hidx] at h` on `(v.toList).getD i.val 0 = v[i.val]` fails `motive is not type correct`, and
  the error names the orphaned `getElem` proof. Take `(j : Fin Lc) (hij : j.val = i)` and `subst`.
- **Normalise against the GOAL, not the hypotheses, after `circuit_proof_start`** (15 Nov): a
  hypothesis arrives over `input_var[↑(wl ⟨↑j, _⟩)]` and the goal over
  `(Vector.map (Expression.eval env) input_var)[↑(wl j)]` — two gaps, and `simp only … at h` closes
  neither. Use `refine lemma ?_ ?_ ?_` + one `simpa … using hN j` per premise. **The "unused simp
  argument" linter warning on a list copied from a working `simpa` is the tell.**
- **A silently-failed commit gates the wrong tree** (15 Nov): an embedded `"` in `git commit -m`
  ends the shell string, so `add` runs and `commit` does not. A check of the working tree looks
  healthy, while a check that diffs refs runs WITHOUT your change. Use `git commit -F -` with a
  heredoc, and reconcile a printed module count against the files you know you changed — a count
  that is too SMALL is the dangerous direction.
- **Copy a gadget's BINDING, not just its expression** (15 Nov): inlining `drawMain`'s
  `let d := hi32 w - 4294967295` into the product gives
  `failed to synthesize HSub ℕ (Expression (F P)) _` — the bracket's type is postponed and the
  literal `1` defaults to `ℕ`. In a CLean file that one failure cascades to ~17 errors (kernel
  mismatches, `rfl`, LCNF, `channelsWithGuarantees`), none of them real: **read the FIRST error
  and ignore the rest.** A kernel error that cannot be pretty-printed is usually a `sorry` body
  from an earlier failure in the same file.
- **`lake`'s `[n/m]` is a JOB counter, not a rebuild count** (15 Nov): up-to-date modules are
  counted and print nothing, and the denominator drifts mid-run (1716 → 1878 → 3310 in one log).
  A run reading `[3310/3310]` rebuilt ONE module in 15 s. Count `Built` lines for rebuilds; quote
  wall time and the slowest module for cost. I inferred "~8,000 modules" from this counter and had
  to retract it — **when an inferred figure implies a cost the clock contradicts, the figure is
  wrong, not the clock.**
- **A gate's "0 sorry, 0 non-standard axioms" is scoped to what BUILT** (15 Nov): if the run failed
  before `FlashVerify/Axioms/Lane/<Lane>.lean`, none of its `#print axioms` lines ran and the zeros
  are vacuous. Confirm the axioms module shows `Built` or `Replayed` before quoting them.
- **An anonymous-constructor arity error is reported at the OUTERMOST bracket** (15 Nov): the
  column points at the `⟨` of the whole `refine`, and the printed expected type is the slot's, not
  your term's — so it locates nothing. Don't re-count an eleven-component tuple; introduce a `?_`
  boundary (`refine ⟨⟨…⟩, ?_⟩`) so the next error names one goal. Tell: the position is an opening
  bracket you did not change.
- **A guard placed below branches that both exit early is dead in exactly its motivating case** (15 Nov):
  a missing-axioms check computed after two branches that both end in a FAIL verdict never runs when
  there are errors or `sorry`s. Confirm `(Built|Replayed)
  FlashVerify.Axioms.Lane.<Lane>` by hand before quoting any axiom count. **General rule: a new
  guard is not done until it has been made to FIRE once.**
- **A `@[circuit_norm]` lemma changes the ARITY of goals in OTHER files** (15 Nov): tagging
  `rows_guar`/`rows_req` so two `rfl`s could be checked cheaply also made `circuit_proof_start`
  discharge those conjuncts in `close_soundness`, shrinking its goal. Three builds were spent
  supplying components for obligations already removed. **Before adding an attribute a proof
  automation consumes, ask which other files' goals it shapes.**
- **Removing a structure field changes its arity at every USE SITE** (15 Nov): dropping `XSpec`'s
  `l1`/`l2` removed the only fields mentioning `Ly`, so the section variable stopped being
  auto-bound and `XSpec Ly L2 h t` became `XSpec L2 h t`. The declaration still compiles; the
  callers fail with an argument *type* mismatch. Grep the use sites after any field removal.
  ADDING a field instead shifts every positional `obtain ⟨…⟩ := hS`; the error is a far-off
  `cases … Dependent elimination failed`. Grep `:= hS` and add a `-`.
- **zsh does not word-split `$VAR`: `for r in $REFS` runs ONCE with the whole string.** A cross-ref sweep then
  reports a clean, confident ZERO over every ref (register-verify, 15 Nov: 15 refs, 3 terms, all "absent").
  Use an array or `bash -c`, and put ONE KNOWN-PRESENT term in every sweep so a broken sweep cannot read as an
  empty one. Same family: zsh reads `$M:r…` as a modifier and mangles a refspec (`${M}` fixes it).- **`git grep -E` (POSIX ERE) does not support `\s` (nor, on macOS, `\b`): the pattern silently matches NOTHING.**
  Use `[[:space:]]`. Measured 15 Nov: 0 hits vs 2 for the same declaration search (register-verify). Also search
  IDENTIFIERS, not substrings: `seqC` matched inside `seqChannel`. Put a known-present case in every search.
- **A background task's exit code is the LAST command's (e.g. `echo`), not the build's; read the log's `exit=` line.**
