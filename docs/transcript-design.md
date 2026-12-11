# Transcript (Fiat-Shamir chain) design (7 Nov 2026)

Paths relative to `upstream/FlashProve/lean` (pinned `9e2bdd8f`).

## Which chain does `executableVerifier` run?

**The parsed-form, typed-oracle chain.** `executableVerifier files c p o proof =
PV.Ride.verdictThe files Fmt.oracle proof (…)` (`AtFullSide/Face/ExecutableVerifierIsLeanVerifier.lean:40-44`)
reads *parsed* files. Each arm runs `verifyBSX` (`OnBytes/TypedOracleCompiler/Compile/Batch/LessWire.lean:204-221`),
whose first step is the chain replay `chainBX` (`:72-112`): per round it asks the typed chain oracle
`OracleName.fb t` (and `OracleName.g t` at a joining round), takes the challenges as `w.chal ans.1`
and goes on with `next (List.ofFn ans.2)`. It never calls `Fmt.Chain.queryW` and never sees bytes.

How that chain meets bytes (all upstream, all proved):
- The typed oracle functions come from the string hash `Fmt.oracle` (merkle-design.md §8: `famFQ_reads`,
  `gOf O _ s = bytesToDig (O (toBytes s))`).
- **Per round:** `Run/ChainRow.lean` (`famB_row`, `famP_row`, `blockNo_*`): the typed answer to a chain
  query, at the oracle functions that O induces, is the format's row of blocks of that round,
  `Fmt.blockW (HO O) …` (block b = half b mod 2 of call b div 2), and the chain value is block
  `firstBlock w − 1`.
- **Whole chain:** `Run/PageIsChain.lean`, `Spec.pi_chain`: the compiled chain (`chainP`, the evaluable
  form of the compiled verifier, `thin_verify`) at those oracle functions does not refuse, yields each
  round's root as the lenient reader has it, draws what the reader says was drawn
  (`msgA_eq`, `drawn_eq`), and its test bits pass exactly when every round's proof-of-work test of the
  format page passes (`pass_bits`, `passL`).
- On the hash's domain, `Fmt.oracle (oStr …) = Fmt.formatHash …` (`HO_oracle`, `Fmt/Rules23Laws.lean:411`).

So the parsed-form chain is, round by round, `Fmt.Chain.queryW Fmt.formatHash` — the same call the
strict byte reader `Fmt.step` makes (`Fmt/Rules8.lean:442`, with `K = (wordsAtMost e k + 3) / 4`)
before it draws with `drawRound P.field r.entry r.kind (rowOf vb)` (`:446`).

## Target of our circuits

- One round: `Query.circuit` (FlashVerify/Transcript/Query.lean), spec
  `Chain.queryW Fmt.formatHash ⟨lab, rho, r⟩ msg kind w nonce K = some (⟨lab, next, r+1⟩, blocks)`.
- Rounds in sequence: `Rounds.chainW` (the queries of `Fmt.step`, round after round, without the
  message parsing and the openings), `Rounds.Two.circuit` for two rounds.
- Draws: `Draws.drawRound_eq` / `drawRound_of_specs` against `Fmt.drawRound .two e k (rowOf vb)`,
  with `rowOf (msgA …)` tied to the calls' limb words (`rowOf_msgBlocks`, `rowOf_cs`).
- The link to the typed chain that actually runs is FlashVerify/Transcript/Tie.lean:
  `famB_oracle` (upstream `famB_row` at `Fmt.oracle`, then `HO_oracle`: typed blocks = our
  `queryW` blocks), `tie_rows` (our `chainW` = the lenient reader's rows `rowsL`, last chain and
  `passL`), `tie_draws` (under `TraceL`), and `compiled_draws` / `compiled_draws_of_circuit`
  (with `pi_chain`: the compiled chain `chainP` at `Fmt.oracle` succeeds, draws `drawRound` of our
  verifier blocks and passes the work tests). Hypotheses: `LaxFacts` of the reader's output (upstream
  `pi_facts` gives them for a read file) and `DomL` (label < 2^48, round < 2^63, message ≤ 2^32 −
  160 bytes, a 32-byte chain value at each round).
- To the executable's `chainBX`: FlashVerify/Transcript/TieExec.lean, `exec_draws` and
  `exec_draws_of_circuit`. `executableVerifier` runs the compiler's copy under `TypedOracleCompiler`
  (OnBytes/…), so these use that copy's `pi_chain` (OnBytes/TypedOracleCompiler/Run/PageIsChain.lean;
  its `LaxFacts`/`TraceL` are the root ones, re-exported) and the upstream chain of equalities, all in
  the copy: `chainBX_eq` (LessWireLaws: `chainBX … (lessS …) = recomputeChain …`), `chainT_eq`
  (TwinTie: `chainT L.early L.late = recomputeChain` at `up S`), `chainT_det` (TwinDetProofs:
  `(chainT …).det g = chainTF g …`), `chainP_eq` (ThinTieProofs: `chainP (fun _ => L) g = chainTF g`).
  `LbS`'s `early = id`, `late = none` hold by definition (`Lo3`). Statement: under `pi_chain`'s
  hypotheses at `Fmt.oracle`, `(chainBX .onl … (lessS _ _ (wqS …).sh) …).det (famOf Fmt.oracle …) =
  some (…)`, its draws are `drawRound` of our verifier blocks, and its work tests pass.
- Note: Tie.lean's `compiled_draws` uses the root library's `pi_chain` (`Run.PQ`, `Compile.Batch`),
  a separate copy from the one the executable runs; `exec_draws` is the one to cite.
- `DomL`'s size clause is derived (`Tie.domL_of`, from `size_nextOf`); `exec_draws_of_circuit`
  takes `DomL0` (label < 2^48, round < 2^63, message size + 16 ≤ 2^32 − 144).

## Not done
- Positions (`drawPos`: low `logN` bits of a row word) as circuit cells; the round circuit only
  exposes the words. Trits, seeds and seals.
- A generic chain circuit over a list of rounds (each round's message size differs, so the input
  type depends on the schedule); `chainW_cons` makes each further round one more step of the same
  proof as `Two`.
