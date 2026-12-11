# Step 4.0 results: the step-3 leftovers (7 Nov 2026)

Status: **in progress.** Full `lake build` passes with the files below (297 audited theorems, axioms clean). For the 4.1 contract's premise ledger. Per item: what is proved (theorem,
commit) and what premise is left, as an exact Lean statement with upstream file:line. Upstream paths
are relative to `upstream/FlashProve/lean` (pinned `9e2bdd8f`).

## 1. Tables
- **Head FE/FC at the stored files: proved up to one premise** (`FlashVerify/Tables/HeadStored.lean`).
  `HeadStored.headShape_stored` (the verifier's head shape at the stored files is the closed record
  `hSW`, via `Values.lPd_W`), `layout_closed`, **`tableAt_FE`**, **`tableAt_FC`** (for every head
  layout L the verifier returns at the stored files and every FE/FC call of L, the circuit with the
  words `tauFEOf 24 8 4` / `tauFCw` computes `Forest.tableAt c u`).
  - **Closed:** the head layout returns at the stored files, `HeadLayout.layout_stored`
    (`∃ L, Head.layout (Verify.headShape Stored.PWc Values.yFull) Values.yFull.tauFC = .ok L`), from
    upstream's `AtFull.Head.layout_returns` (Johnson/AtFull/Head/LayoutAtFull.lean:263). Its module
    (2,000 upstream modules not in the Mathlib-style cache) was built on the build server (37 min, 10.5 GB peak) and the
    new `lib` + `ir` files copied to the development machine (`lake build --no-build` up to date). No premise left
    for `tableAt_FE/FC` and `head_place`.
- **K3 place values (`joinedTableAt`) at the stored files: proved for all four kinds of place**
  (`FlashVerify/Tables/PlaceStored.lean`). `PlaceS.place_of_shape` (if `Forest.shape calls lid = .ok
  h0` and each call matches its description, `PlaceAt kT cK NC desc` outputs the row of
  `Forest.pad`, Look.lean:414–415; wiring: `u` = `zb0[0..kT)`, `zc` = `zb0[kT..kT+cK)`), `rowOK_of`;
  **`layer_place`** (place G:2, 8 calls R16 R16 R16 R8 FC FS FL R16, cK 3, kT 16, at `yFull`),
  **`head_place`** (H:3, 6 calls R16 R16 R8 FE FE FC, for the head layout the verifier returns), **`att_place`** (A:2, for each of the twelve attention plans: KR, KFD, R16,
  WH; shift list [8]), **`tail_place`** (G:7, A:7, H:8: the tail's smallness lookup, two range
  calls of 10 and 8 bits, for any `tl0.piecesF = .ok tl`).
  - **Tail at the pad's own record: proved** (`FlashVerify/Tables/TailStored.lean`):
    `TailS.pieces_of_shapeF` (`tl.shapeF … = .ok tl' → ∃ tl0, tl0.piecesF = .ok tl'`, Tail.lean:470),
    `FromPieces tl` (z1, z2 are those of a `piecesF` result), kept by `addTrees`, `ownerIs`,
    `borderMeans`, `closeFuns`, `drawMatrixF` (`*_keeps`), `tail_row`, **`tail_place_pad`** (from
    `FromPieces tl` and `tl.drawMatrixF F c = .ok ((tl2, F'), c')`: `RowOK 10 1 2 tailDesc
    #[tl2.z1.call, tl2.z2.call]`, the pad's call list at Tail.lean:724).
    Premise left (plan side, small): `FromPieces` of the record each sub-proof hands to `transcriptF`,
    e.g. layer `∀ P g O hp, Layer.planG P g O = .ok hp → TailS.FromPieces hp.tl` (LayerPlan.lean:209–239:
    `shape`, `addTrees`, `ownerIs`, `borderMeans`, all with keep lemmas; only the do-block walk is
    missing); head at `planH2` (HeadPlan.lean:190); attention `Seam.shape` (AttentionPlan.lean:104) then
    `Seam.start`. About 30–60 min each; then tie each plan record to the `hp` the link runs (4.6 K3 lane).
  - Upstream facts: callers of `Forest.pad`: layer Layer.lean:126 (`y.cl`), attention
    Attention.lean:186, head HeadHeard.lean:206 (`L.cl`, `h.LIDB`), tail Tail.lean:724.

## 2. Merkle
- **Stored-table leaves (number 174): proved** (`FlashVerify/Merkle/LeafLawStored.lean`). `LeafLaw.Exec.leafLaw_famFQ_stored` (the leaf law at
  `famFQ … (prepF …)` for `sh.stored = true`, body `spell2 174 …`, salt `leafSalt c sl`; the start
  is forced to be the configuration digest c), `leafLaw_famFQ_embX` (the same in upstream's
  `embX` spelling, under `storedOK`, `sh.tree = 0`), `SpellsLeafS`, `SpellsLeafAny` (own or
  stored), `runForest_famFQ_leavesAll`, `spellsLeafS_of_circuit` (`Leaf.circuit` already hashes
  under 174 when stored; new conditions: tree 0 and the circuit's start input = c). No premise left.
  Upstream: `storedStr` = the 174 spelling (Run/Tag174.lean:240), `embX_stored`
  (OnBytes/TypedOracleCompiler/StringsStoredAt.lean:107), `leafOK2` asks start = cfg (:164).
- **Siblings at the verifier's reads (4b): proved up to one premise** (`FlashVerify/Merkle/ForestMatch.lean`).
  - Proved: `Merkle.sibVals A d V idx` (the grid valuation at the sibling places `sibs d idx`),
    `forestBody_of_val` (the pure walk says yes with exactly `sibVals`), `runForest_reads_of_val`,
    `runForests_readsF` (each forest yes at its own reads ⇒ `(runForests Fs (readsF Fs)).det g =
    true`; uses upstream `Forest.length_reads`, ForestFacts.lean:143), `reads_of_paths` (`PathsOK`:
    the checks' paths meet V at the lone sibling places ⇒ `Fo.reads = sibVals …`), `reads_of_fill`
    (paths = `Octopus.fill` of a list s of length `need`, the parser's `OpenB.paths`,
    Run/ParseBS.lean:79 ⇒ `Fo.reads = s`); byte level `GridRowT.ForestGTV d m V`, `forestGT_iff`,
    `runForest_reads_of_forestGTV`; at the executable family `ForestMatch.Exec.runForest_famFQ_match`,
    `runForests_famFQ_match`, `soundness_runForest_famFQ_reads` (ensemble accepts ⇒ every matching
    forest is accepted **at its reads**).
  - **Premise left (needs a circuit change, not a lemma):**
    `∀ V, GridRowT.ForestGTV d m V → Fo.reads = (Merkle.sibVals a d V Fo.idx).map _root_.Run.bytesToDig`.
    Today the level rows' lone sibling cells are free, so V there is not fixed (deriving it would need
    collision resistance). Fix, for the layout: put each slot's path `P_k : d × 32 bytes` in the
    opening message and constrain `σ_k = P_k[t]` in level row t where slot k is first at its place and
    no slot sits at the sibling place (one equality per such slot and level); then `PathsOK` holds and
    `reads_of_paths` gives the premise. (Alternative: a table of `((sibs d idx)[n], given[n])` and
    `reads_of_fill`.) Upstream's own route for parsed openings: `forest_tree`, `forests_ind`
    (OnBytes/TypedOracleCompiler/Run/PageIsForest.lean:99, 340), `TieTree.forestV_checksOf`, `checksOf`
    (Run/Toy1TieTree.lean:217, 233: `Ob.paths = fill a idx given`).
- **Parsed-forest match (4a): partly proved, premises named.**
  - Proved (from upstream's construction): `ForestMatch.mem_forestsT` (an own forest is one tree,
    whole or split: tree number 0 everywhere, `treeRoot` constant, depth = the tree's),
    `checksCompL_sublist`, `checksTreesL_pairwise`, `idx_of_zero`, `pairwise_forestsBX` (under
    `SortedRd rd`, every own forest of `forestsBX` has strictly increasing idx). The match is the
    structure `GridRowT.ForestMatch Leaf Fo d m V` (fields `depth`, `roots`, `idx_lt`, `idx_mem`,
    `leaf`, `reads`).
  - Premises left, each a field of `ForestMatch` or a hypothesis of `pairwise_forestsBX`:
    - `idx_mem`: `∀ x, x ∈ Fo.idx ↔ ∃ j : Fin N, GridRow.posN m.b[j] = x` (the grid's public positions
      are the forest's leaves; pairing with rd, which comes from the draws: 4.7 wiring).
    - `roots`: `∀ x < T, Fo.treeRoot x = bytesToDig (GridRowT.rootOfT m x)`; for own forests T = 1 and
      `m.R[0]` = the chain's root `rt` of `rts` (LessWire.lean:138–150): 4.7 wiring with the transcript.
    - `leaf`: `SpellsLeaf`/`SpellsLeafS` for `embS` and the parsed openings. Upstream assumes the same
      (`hi` in `afterX`, OnBytes/TypedOracleCompiler/Run/StoredTop.lean:287; `ownLeaf_armD`'s `hsel`,
      `stoLeaf_armD`'s `hsel`, OnBytes/TypedOracleCompiler/Run/ArmLaws.lean:107, 171).
    - `SortedRd (mkRd x ρ plains)`: upstream `LeavesT` (ListedForests.lean:116) gives sorted lists
      (filters of `List.range`); that they are the right lists is a premise upstream too.
    - External-oracle forests (`forestExtL`, ListedExt.lean:86): not covered; idx sorted only if `rdE`
      is ordered by tree number, then leaf: a premise on `mkRdE`.
  - Other `afterBOX` tests (LessWire.lean:196–198): `(flatF Fs).length ≤ nOpen` depends on the draws
    (upstream `cnt_le`, OnBytes/TypedOracleCompiler/Run/PageIsRows.lean:375, from `ok S`, `LaxFacts`);
    `wellFormed` path length = depth (from fill paths, `Octopus.length_of_mem_fill`,
    Hash/OctopusFacts.lean:144) and `j < 2^depth` (`ok_list`, Run/Toy1TieTree.lean:460): parsed-form
    facts; `depth ≤ maxDepth`: public schedule, closable by kernel evaluation.
  - **Correction to step-3 statements:** own forests have a constant `treeRoot` (Verifier.lean:455–456),
    so the premise `hR : ∀ x, Fo.treeRoot x = bytesToDig (rootOfT m x)` of
    `NodeLaw.Exec.runForest_famFQ`/`soundness_runForest_famFQ` and `LeafLaw.Exec.runForest_famFQ_leaves`
    cannot hold past T. Use the new `∀ x < T` versions in ForestMatch.lean; the old ones stay as they
    are (true, but not usable for own forests).

## 3. Transcript
**Finding: `TieExec.exec_draws` is not at the executable's arguments.** It speaks of one Fmt-page
chain at `.onl`, family `famOf Fmt.oracle (PDS …)` (upstream `pi_chain`). The executable's proof arm
replays the **whole proof file's three chains** (front round | chain 1 | joining round | chain 2 |
seam | chain 3, OnBytes/Maker/Whole.lean:132) at `.onl`, under the executable family `famFQ`. So
`pi_chain`'s `LaxFacts`/`KitFits` are the wrong hypotheses to discharge; the right route is upstream's
three-chain tie (`held_of_readL`, OnBytes/Maker/DrawsOfLine.lean:94; `whole_line_read`,
OnBytes/TypedOracleCompiler/Joined/K/RunsLineRead.lean:168). (`StoredChain.chainX`/`famXPd` belong to
`innerCompiledVerifier`, not to the executable.)

- **Trace, proved down to `chainBX`** (`FlashVerify/Transcript/TieRide.lean`):
  `executableVerifier` (AtFullSide/Face/ExecutableVerifierIsLeanVerifier.lean:40) → `verdictThe`
  (Johnson/PVR/RideThe.lean:102) → `rideOf` (RideAll.lean:64: `tiePremB`, `decodeD`) →
  `stepsFullAllAt` (Johnson/Goal/Tie/RunPureFull.lean:415) → `stepsFAt` (Johnson/Top/Fire/Code/Vals/FastFull.lean:270;
  family `F = famPrepQ … = famFQ … Bq O (prepF …)` by `famBound_eq` :242) → `fastStepsT`
  (Johnson/PV/KitWholeF.lean:43) → `armBET` (Johnson/PV/KitArmsF.lean:74) = `armBE`
  (VerifyVFastStepsD.lean:66) → `verifyWholeX` (OnBytes/Maker/LessWhole.lean:159) → `verifyBSX`
  (LessWire.lean:204) → `chainBX .onl (e.cm :: e.cm :: codeA e.rcd.2) (some (some x, r₀, r₀))
  πB.salt πB.rtreq (chainsOf (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ∅).sh … (lessWhole …)
  id 0 .first πB.roots πB.plains` with `πB := piBE … fB`. Key arm: `armTET` (KitArmsF.lean:53), the
  same at `.test`, `DK`. Link arm: `armLE` → `stagesWL` (Johnson/RunOne/StrictLinkWL.lean:68),
  `recomputeChain .link …` through `Ask.runOk F` (not `.det`).
- **Proved**: `TieRide.chainBX_whole`,
  `verifyWholeX_det`, `chainBX_read` (under upstream `ReadL`: the replay succeeds, each stretch
  draws what the strict reader drew, all three `passSL` true, `DrawsHeldA`), `armB_chain`,
  `armT_chain` (the arms = a continuation of that `chainBX` value, at exactly the arguments above),
  `armB_read` (`KitFits` closed by upstream `Run.PQ.kit_pull .two K`, Run/PageIsProofs.lean:107),
  `strict_draws`, **`armB_draws`** (at `Fmt.oracle`, with our `chainW` over each of the three chains:
  the draws are `drawRound` of our blocks per chain, passes, `DrawsHeldA`).
- **Premises left:**
  - `ReadL` at `F = famFQ … Bq Fmt.oracle (prepF …)` with data `DP.at frS.P.T.a` (the `A` hypothesis
    of `armB_draws`). Upstream's `readL_of_read` (OnBytes/Maker/Page/Runs.lean:258, not built) needs
    (i) the data as `WholeD.of a W` (executable: `DP.at frS.P.T.a`; not shown upstream), (ii) `πB` as
    `typeFile … r` of a strict byte reading (executable: `piBE fB` of a parsed file; the parser is
    outside Lean), (iii) `GRows` at F (OnBytes/Maker/Page/RunsTools.lean:157).
  - **(iii) closed up to the queries' fitness** (`FlashVerify/Transcript/SpeaksExec.lean`):
    `SpeaksExec.Exec.famFQ_famRun` (F = `famRun (cutAll (bothAt …)) bk oBits`, by `famFQ_reads`),
    **`famFQ_speaks_onl`** / **`famFQ_speaks_test`** (`SpeaksQ` at F for the proof file and the key
    file, Q = `QProof`/`QKey`, upstream's own narrowest conditions, OnBytes/K/Arm/ProofCoding.lean,
    KeyCoding.lean:175), **`famFQ_grows`** (`GRows` at F for the proof file's whole description, by
    upstream `rowsQ_fill`, OnBytes/Maker/Page/RowsAtQ.lean:110; data = exactly what `armBE` passes,
    since `(bothAt …).P.proof` is `fillJ … ((silentProof …).withPd dP)` by definition).
    Premises of `famFQ_grows` left: `Qa : QuietAtQ …` (RowsAtQ.lean:80; the executable's queries meet
    `fitPAny` and `inDom`), `H₁`–`H₃ : HeadFits Fmt.oracle Sᵢ oᵢ …` (OnBytes/Maker/Page/Rows.lean:61;
    its `pd_eq` asks `dP.dᵢ = pdOf (Fmt.HO Fmt.oracle) Sᵢ`), and `rowsQ_fill`'s shape facts (`hsalt`,
    `hF`, `hJ`, `h3`, `t₁`…`u₃`, `late₁`, `late₃`, `hrs`, `some₂`); exact list: the hypotheses of
    `famFQ_grows`. `.link` has no `SpeaksQ` analogue upstream (`cutAll` at `.link` is the page's own
    `C.P.link`).
  - **Reader-free route exists:** `whole_line` (OnBytes/TypedOracleCompiler/Joined/K/RunsLine.lean:355)
    gives `whole_line_read`'s conclusions from `StretchFacts` (Run/ChainFrom.lean:353: `fit`, `room`,
    `trace : TraceL …` (Run/PageIs.lean:225), `plains`), the row laws (= `GRows`' rows), seed laws, wire
    equations (OnBytes/Maker/LineAt.lean `hw₁`–`hw₃`), 32-byte chain values. `TraceL`'s per-round
    `drawn` clause is what our `Tie.tie_rows`/`query_step` give; open: `OpenFacts` for opening rounds and
    `plainsSL` against π's plain parts. Recommended for 4.1 instead of `ReadL` (the executable has no
    strict reader).
  - `DomL` per chain: by `Tie.domL_of` from `DomL0` and a 32-byte start, as in
    `exec_draws_of_circuit`; not wired into `armB_draws` yet (small).
  - Key arm (`ReadL` at `.test`/DK) and link arm (`stagesWL`, `.link`, `runOk`): not done.
  - Design point for 4.1: `ReadL`'s `read₁`–`read₃` are strict-reader facts, while the executable
    takes a parsed `FormBytes`. A reader-free route would build the lenient-trace facts
    (`StretchFacts`, which `whole_line` in OnBytes/TypedOracleCompiler/Joined/K/RunsLine.lean takes as
    letters) from the circuit's data. Not tried.
