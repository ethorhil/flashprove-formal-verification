# Design study: fixed function tables and token-indexed reads (6 Nov 2026)

Read-only study of `upstream/FlashProve` at `9e2bdd8f`. Paths are relative to `lean/`. No code was
written or run. "Inferred" marks a judgment, not something read in code.

## A1. The fixed tables

All are built from the public files by the planner (`thePlan` = `plannedAtO … publicOfO`,
`Johnson/Goal/Description/Plan.lean:56`, `Johnson/Desc/Ok/PlanWritten/PublicAt.lean:124`).

| Table | Lean definition | Rows × width | Digest line |
|---|---|---|---|
| SILU (gate) | `gateTables 8 4095 true true`.1 (`OnBytes/Model/LayerTables.lean:217`, `siluWord` :110, 320-bit fixed point) | 65,536 words of 13 bits | `tsilu` |
| FS (sigmoid, then clamp) | `gateTables …`.2 | 65,536 words | `tsig` (whole table) |
| Rotary | `ropeTable 12 500000 128 10` (`LayerTables.lean:203`) | 2 × 1,024 × 64 = 131,072 words (cos, then sin, +4096) | `trope` |
| Exponentials | `Attention.expTable 12 8` (`OnBytes/Model/AttentionExp.lean:69`) | 2,307 words (`Johnson/Unfolds/Exp/Digest.lean:27`) | `texp` |

The lookup calls use packed rows, one field element per row, `Call.tau : Option (Array UInt64)`
(`OnBytes/Model/Frame.lean:182`); `none` means the range table, row t = t:
- layer: FL row `t + 2^28·silu[t]`, FS `rowFS`, FC `rowFC` (a clamp formula, no digest)
  (`OnBytes/Model/LayerLayout.lean:449,455,555–558,565`); R16, R8 are range tables;
- attention: KR `rowKR sh`, WH `rowWH`, KFD `rowKFD Tt … sh` (built from the exp table), one
  table per shift sh for KR and KFD (`OnBytes/Model/AttentionShape.lean:478–513`);
- head: FC, and FE `tauFEOf 24 8 4` (`OnBytes/Model/HeadLayout.lean:255,384`).
Each explicit table has 2^16 rows (KFD: 2^kFD, kFD = 16 in policy.txt).

**What is checked against policy.txt.** The four lines `tsilu*`, `tsig*`, `trope*`, `texp*` (8
words of 32 bits each) are digests: `tableDigest` = the second hash function under number 72 over
the table's 32-bit words (`OnBytes/Model/Config.lean:739–759`, `tableHeld`). The verifier
**recomputes** each table from its definition and compares digests: `tableHeldO` in `publicOfO`
(`PublicAt.lean:132,133,143`; exp at :110). This runs on the public files only, inside `thePlan` and
`protocolDataWellFormed`. Upstream already proves it returns at the stored files, by kernel
evaluation: `AtFullSide.Top.theLive_zFull` (`AtFullSide/Top/LiveAtFull.lean:60`),
`planLaid_zFull` (`AtFullSide/Planner/MadeReturns.lean:94`), and per table `silu_held` … `exp_held`
(`Johnson/Unfolds/TablesHeld.lean`). `InScope` fixes policy.txt byte for byte except 8 free numbers
(`Ladder.lean:307`), so the digest lines are pinned. FC, KR, WH, FE have no digest: pure formulas.

## A2. Who reads the tables, and what is checked

- **K3 lookup** (`Johnson/Desc/First/Look/K3Lookup.lean:196–197`, the port's `Forest.pad`,
  `OnBytes/Model/Look.lean:414`) does **not** test membership of (input, output) pairs. It
  evaluates each call's table as a multilinear polynomial at a challenge point:
  `tableAt c u = Σ_t tau[t]·eqTab(u)[t]` (`Look.lean:283`), then `joinedTableAt` (:297) mixes the
  calls with the shift theta. Membership is the product-tree argument's job; the circuit only has to
  compute this one value per call correctly. Range tables have a linear closed form.
- 50 K3 places: 12 layer groups × 2, 12 attention × 2, head × 2
  (`Johnson/Desc/Ok/PlanWritten/CutLit.lean`). Inferred: the explicit tables sit in the first of each
  pair (`G:2`, `A:2`, `H:3`); the second pair member looks like the smallness test's (range) lookup.
- **Rotary table** is not a lookup: `ropeFactor` sums `et[t]·ropeC(l,t,i)` over 1,024 tokens for
  64 pairs (`OnBytes/Model/LayerPanels.lean:376,452`), inside the layer claims (K4).
- **Head K3** also runs `rowsOk` on its tables (`Johnson/Desc/Kinds/HeadTables.lean`,
  `K3CallerHeadTests.lean:48`): public data only.

## A3. Proposed design for A

1. **No CLean `Lookup` for the function tables.** Since the verifier needs `tableAt`, not
   membership, one gadget `TableAt k w` does it: build `eqTab u` (2^k E3 products, reuse
   `FlashVerify/Field/E3.lean`), then a dot product with the constant words `w` (linear, no
   products). All calls of one K3 place share the same 16 coordinates, so one `eqTab` per place.
   Range tables: the closed form, about k cells.
2. **Constants are FlashProve's own terms**, e.g. `w := tauFLw` (`Johnson/Meaning/GateLut.lean`),
   `(Lay.tauOf y "FC")`, `tableOf 16 (rowKR sh)`. The soundness proof is generic in `w`
   ("output = `tableAt` for any array of size 2^k"), so **no kernel check over rows is needed**.
   The exporter evaluates the words with compiled code (as for any constant).
3. **Tie to the plan.** One lemma per call kind: at the stored files, the plan's call has
   `tau = some w`. Upstream has most pieces: `tables_at_scan` (`Johnson/Unfolds/TablesAtLayout.lean:107`),
   `tables_of_base` (`Johnson/Goal/Meaning/PadScope.lean:85`), `silu_word`
   (`Johnson/Meaning/GateRows.lean:52`), `isLut_FL/FS/FC/FE` (premise `c.tau = some …`).
   **Status (7 Nov 2026), proved, not committed:** `FlashVerify/Tables/TableAtTie.lean` (layer FL, FS,
   FC: `Tables.tableAt_FL/FS/FC`, from `layout h pc = .ok y` and, for FL/FS, the premises that
   upstream's `tables_at_scan` gives), `TableAtHead.lean` (head FE, FC: `Tables.Head.tableAt_FE/FC`),
   `TableAtAttention.lean` (KR, WH, KFD per shift: `Tables.Att.tableAt_KR/WH/KFD`, from
   `Attention.shape cf = .ok S`). Not done: the attention words at the stored files (shift list, `Tt`
   = `expTable 12 8`, kFD = 16) and `joinedTableAt`.
   **K3 place** (`JoinedAt.lean`, namespace `Join`): `RangeAt k` (range table, Σ 2^(k−1−i)·u_i, 3
   cells; `rangeAt_of_spec` against `Forest.tableAt` with `tau = none`), `JoinAt cK NC`
   (`EqTable cK` on zc, 2^cK products, a sum; `joinAt_of_spec` against `Forest.joinedTableAt`),
   `PlaceAt kT cK NC desc` (one shared `EqTable kT` on the row point, a dot with constant words per
   explicit table, the range closed form on the last k coordinates per range table, then `JoinAt`;
   `placeAt_of_spec`: the output is `joinedTableAt h theta tT zc` with FlashProve's
   `tT = calls.map (tableAt · (zb0.extract (kT − k) kT))`, Look.lean:414–415). Cells for one place
   with kT = 16: about 3·2^16 (shared table) + 3·NC + 6·2^cK + 3, plus `EqTable cK`.
   FL/FS at the stored shape (`TableAtShape.lean`): `tableAt_FL_of_shape`, `tableAt_FS_of_shape`
   (premises: the shape's eg = 8, smax = 4095, p3, gcl), `tableAt_FL_FS_of_hKF` (for the shape
   `{ hKF with eps1, eps2, epsF }`). The one premise left is upstream's `shape_of_scan`
   (`Johnson/Unfolds/TablesAtLayout.lean`, `layerShape P = { hKF with … }` at a scan of the stored
   policy file). Not built: `Johnson.Unfolds.TablesAtLayout` has 2,616 unbuilt modules (433k lines);
   its pieces `Johnson.Goal.Meaning.ScopeScan` (`scan_closed`) 749 (169k lines) and
   `Johnson.Goal.Meaning.Pub34Scope` (`shape_of_closed`) 1,544 (367k lines).
   **Now discharged** (`TablesAtFiles.lean`, upstream closure built): `Files.tables_at_files`,
   `Files.tableAt_FL_files`, `tableAt_FS_files`, `tableAt_FC_files` at every public file set in
   scope (`InScope Z`, `readFiles Z = .ok pp`, `polScan Z.pol = .ok P`, layer layout returns), via
   `tables_at_scan`, `shape_of_scan` and `Hd.policy_of_scope`; no premise on the layer.
   Attention (`AttAtRef.lean`): at S = 12, rx = 8 the shape's exponentials are the library's `refL`
   (`Att.tt_ref`, `expTable_W`), so `Att.tableAt_KFD_ref` has fixed words per shift. Not done: S = 12,
   rx = 8, kFD = 16 and the shift list at the stored files come from upstream's certificate `attB`
   (`Johnson/AtFull/Public/AttLaws.lean`, `att_at`), whose module is not built.
   **Stored files** (`StoredFiles.lean`, namespace `Stored`): `scan_stored` (the stored parameter
   file scans to `PWc`, upstream's `scan_zFull` re-proved), `tableAt_FL/FS/FC_stored` (premise left:
   the verifier's layer layout at `PWc` returns; upstream's closed `Values.layout_returns` needs
   `Johnson.AtFull.Public.Values` and 26 more unbuilt modules). Attention: `cfg_stored` (a group's
   `fill` configuration has S = 12, rx = 8, kFD = 16 by kernel evaluation of `PWc`, and every shift
   is 8 at the stored scale words `scalesF`), `sh_mem`, `tableAt_KR_stored` (words `rowKR 8`),
   `tableAt_WH_stored`, `tableAt_KFD_stored` (words `rowKFD refL (shdOf 2307 Smax 8) 8`). Premises
   left: `fill` returns, the scales are `scalesOf … scalesF`, (g + 1)·Lam ≤ 48, the shape returns.
   **Closed** (`StoredClosed.lean`, namespace `Closed`): `layout_stored` (the layer layout at the
   stored files is upstream's `Values.yFull`, via `polLayout_W` and `Hd.layout_of_polLayout`);
   `Closed.tableAt_FL/FS/FC` (premises: the call of `yFull` and the circuit's readings only);
   `att_stored` (the attention configuration returns with twelve plans, `AttAtW.config_returns`
   with `attB_W`, `twelve_W`, `exp_held`; each plan's lookup reads an attention shape's calls with
   S = 12, rx = 8, kFD = 16, shift 8, ldh = 7); **`att_tables_stored`**: for every call a plan's
   lookup reads, the KR (`rowKR 8`), WH (`rowWH`) and KFD (`rowKFD refL (shdOf 2307 smaxW 8) 8`)
   circuits compute its `Forest.tableAt`, and R16 calls are range tables.
4. **The digest check needs no circuit:** cite `theLive_zFull`; the circuit is fixed to those files.
5. **Rotary:** a constant 1,024 × 128 matrix times the vector `et`, linear, per rotary layer.
6. **Kernel time, if we did copy tables as literals:** avoid it. Upstream needed chunked kernel
   runs (SILU digest in 8 files of 8,192 words; the 320-bit SILU rows via 257 evaluations,
   `Johnson/Meaning/GateWords.lean`). Cheap formulas (rowFC, rowKR, rowWH) would take seconds to
   minutes by `decide +kernel` in chunks (inferred), but plan 2 makes it unnecessary.
7. **Cost (inferred, low confidence):** ~25 places × (65,536 E3 products + 65,536 linear terms
   per table) ≈ 15–25M cells; rotary ≈ 36 layers × 131k linear terms ≈ 5M.

## B1. Token-indexed reads

- **Embedding:** `claimE` (`LayerPanels.lean:494`) builds `psi` over the vocabulary, V = 202,048:
  `psi[tokv[t]] += eq(tok, t)` for the T = 1,024 positions (:502–504). `tokv` are the request
  words (`coveredOf`, `OnBytes/Model/HeadLayout.lean:511`, which also checks `tokv[t] < V`).
- **Output head:** `weightsClaim` (`OnBytes/Model/Head.lean:61`): `AV[win[t]] += wx·eH[t]` over
  covered positions (:71–77). `win` is the next request token, and at the last position the
  reply that the prover names (`replyToken`, `winOf`, `OnBytes/Model/HeadHeard.lean:63,71`).
- Both vectors feed the claim on the committed weight matrix: `wsGammaAdd` → `wsPending`
  (`OnBytes/Model/Weights.lean:434`, `Pending.lean:77`) → `memberWeightsOnRows`
  (`OnBytes/Iop/Lin.lean:415`) → tensor folds → the last dot with a proof vector (`baseVerify`,
  `OnBytes/Iop/Prox.lean:103,125`). Inferred: the circuit sees them only through that chain.
- **The index is not a constant:** prompt and output tokens are per-request public inputs; the
  reply token comes from the proof. The rotary table is indexed by position (static). Merkle
  positions are dynamic too, but not token-indexed (see the Merkle study).

## B2. Proposed design for B

1. **Never build V-sized vectors.** Everything after `psi`/`AV` is linear, so the final value is
   `Σ_t eq_t · L(tokv[t])`, where `L(v)` is that chain applied to the unit vector at v. Lemma:
   `Σ_v psi[v]·L v = Σ_t eq_t·L(tokv t)` (a sum over fibres; about 100 lines).
2. **Compute `L(v)` from the bits of v** when it is an eq-product over the row number's bits:
   row = offset + stride·v (+ digit), bit-decompose with a range check, then `EqEval`
   (`FlashVerify/Field/EqEval.lean`). About 20 E3 products per token per claim.
3. **Fallback, if the folds do not factor:** compute `L` over all V once per claim (~200k E3 cells)
   and read `L(tokv[t])` through a read-only memory channel keyed by index: a CLean `Lookup` whose
   table is a witness column (index, value), soundness via `contains_iff` "value = L index".
4. Statement: "the gadget's output = the value that `claimE`/`weightsClaim` and the weight chain
   give", plus `tokv[t] < V` as an in-circuit range check against the public input.

## B3. Answer to the open question: how the token vectors reach the verifier (7 Nov 2026)

Read in `upstream/FlashProve` at `9e2bdd8f` (paths under `lean/OnBytes/Model/`).

**Answer: yes, and simpler than asked.** The token index is never on the rows. The layout puts it on
the **columns** of W, and the V-sized vector reaches the verifier as one scalar: its multilinear
value at the merge's column point. That value is an eq-product over the bits of the token id (not a
row number). No proof vector is read at a token-dependent place.

Evidence:
1. The two token units are `[A_ "v" V, E_ "x" d true]` (embedding, kind 12) and
   `[A_ "x" V, E_ "kk" d false]` (head, kind 13), `Weights.lean:257–258`. The token group is
   class 'A' and comes first, so `place` gives it `t = clog2 V` column bits from bit `cb0 = 0` on
   when they fit (`Weights.lean:192–197`).
2. They must fit: `wsLayOf` refuses unless `clog2 V ≤ lkW` (`tokenFactorTaken`, `:278`, `:296–300`),
   and `tokenFactorUnits` (`:283`) refuses unless every class-'A' group of kinds 12 and 13 is
   `aTaken` (on the columns).
3. On the columns, a taken 'A' factor is `wsDot R AV (eqTab (X (cb0 + t − 1 − s))_s)`
   (`WsFac.onColumns`, `:366–372`): Σ_v AV[v] · eqTab(col point)[v]. `wsEpsT` (`:381`) multiplies the
   groups' column values; `X b = rm[lk − 1 − b]`, rm = the merge's sumcheck challenges.
4. On the rows the taken 'A' group leaves nothing: `onRows` gives `{}` (`:395`), its row table is
   `#[oneE]` (`:414`), so `wsGamma` (`:426`) and everything after it (`wsGammaAdd` → `wsPending` →
   `memberWeightsOnRows` → `Form.fixLow` folds → `Form.dot`) never sees AV. The only route is the
   scalar `ka = rho_a · wsEpsT lay c rm` in `wsForkEnd` (`Merge.lean:112`).
5. The vectors: embedding `AV = psi`, `psi[tokv[t]] += eqTab(tok)[t]` (`LayerPanels.lean:496–506`,
   `tokv[t] < V` tested at `:496`); head `AV[v] = wx·Σ_{covered t, win[t]=v} eH[t] − sR·ew0[v]`
   (`Head.lean:70–77`, `win[t] < V` tested).

So, with `L(v) = eqTab(col point)[v] = Π_{b < t} (bit b of v ? X(b) : 1 − X(b))`:
- embedding: `Σ_v psi[v]·L(v) = Σ_t eqTab(tok)[t] · L(tokv[t])` (the fibre lemma, B2 item 1);
- head: `wx · Σ_{covered t} eH[t]·L(win[t]) − sR · Σ_v ew0[v]·L(v)`. The second sum is public data
  times a dense eq table: `ew0[v] = eqTab(zj)[pos_HD0[v]]`, and `pos` is laid in power-of-two blocks
  at aligned offsets (`Calls.lean:88–91`, `place` :100), so per block it factors bit by bit
  (closed form by levels proved in `HeadDense.lean`, given the layout's alignment; see below).

**Circuit plan.** Per token claim (one embedding claim in the first group, one head claim):
1. `EqTable lt` on the position point (1,024 entries, ≈ 3k cells; the head shares eH with K-chips).
2. Per position t: the token id as 18 bit cells (booleanity, recomposition = the public word,
   `id < V` by a comparison with the constant V − 1), then `L(id) = Π_b (1 − X_b + bit_b (2X_b − 1))`:
   each factor linear in the bit, 17 E3 products. ≈ 18 E3 products ≈ 60–100 cells per position.
3. One dot Σ_t eq_t · L_t: 1,024 E3 products.
Cost ≈ 1,024 × 19 E3 products ≈ 20k products ≈ 60k–100k cells per claim, against ≈ 200k E3
products (V = 202,048) for the fallback channel of B2 item 3. The fallback is not needed.
The token ids are request words (public input cells) and, at the last position, the reply token,
a proof word the circuit already holds; no read-only memory channel is needed.

**Proved so far:**
- `FlashVerify/Tables/TokenRead.lean`, on the written-out bodies of `claimE`'s psi and `wsDot`
  (`OnBytes.Model.LayerPanels`/`Weights` are not built): `TokenRead.readE_dot_psi` (the fibre lemma),
  `TokenRead.readE_dot_psi_eqTab` (with the column eq table, as the bit product `eqW`).
- `FlashVerify/Tables/TokenClaim.lean`, the circuit: `Tok.TokL nb V` (one position: the word as nb
  bits by CLean's `toBits`, `V − 1 − w` range-checked to nb bits, so w < V when 2^(nb+1) < p, then
  `Tok.BitEq`, per bit one `Mul` and one degree-2 select) and `Tok.TokenClaim lt nb V` (`EqTable lt`,
  `TokL` per position, products, sum), both `GeneralFormalCircuit`s: soundness assumes nothing,
  completeness needs every token below V. `Tok.tokenClaim_eq_psi`: its output reads as
  `wsDot V psi (eqTab z)`, and every token is below V (`claimE`'s test). Points are wired lowest
  bit first. Measured size: 3·2^lt + 2^lt·(8·nb + 3) + 3 cells, at lt = 10, nb = 18 about 154k
  cells (above the 60k–100k first guessed: the bits and the range check take 2·nb cells per position).
- `FlashVerify/Tables/HeadDense.lean`, the head's dense term Σ_{v<V} eqW(z, col v)·eqW(X, v):
  `Dense.dense_step` (one level: a boundary term when V is odd, plus eq1(z₀, X₀) times the same sum
  with V/2, the column map halved and both points shifted), `Dense.dense_eq_rec` (L levels, as the
  explicit recursion `denseRec`), `Dense.aligned_of_blocks` (the condition in block form: at level k,
  each aligned block of 2^(k+1) entries below V starts at a column that is a multiple of 2^(k+1)).
  Cost: per level one boundary term (two eqW at public indices, about m + mx products) and one
  product, so about 18 × 40 ≈ 700 E3 products.
- `FlashVerify/Tables/HeadAlign.lean`: the head layout is aligned. `Align.piecesBelow_filter` (a
  segment's pieces: one per bit of its length, the highest first, each at an offset aligned to its
  size, inside the first free column), `Align.blockAt_columnsOf` / `Align.aligned_columnsOf` (the
  column map of every segment of length < 2^41 satisfies `BlockAt` at every level, for every V up
  to its length), `Align.place_seg` (the segments of `place`), `Align.head_dense` (the dense sum of
  `ewOf`'s body, `g.pos.map (eqTab z)[·]`, is `denseRec` for any number of levels). The link to
  `ewOf` itself is by unfolding (`OnBytes.Model.HeadForms`, `HeadHeard` are not built).
- `FlashVerify/Tables/DenseClaim.lean`, the circuit: `DenseC.denseRec_unroll` (Σ_{k<L} [V_k odd] ·
  A_k · B_k · C_k), `DenseC.ProdV`, `DenseC.TermK` (one level, every factor linear in the cells),
  `DenseC.DenseCirc L m mx col V` (spec: the output is `denseRec L m mx z X col V` when V < 2^L),
  `DenseC.dense_head` (its output is the head claim's dense sum). Size: L·(L + m + mx + 3) `Mul`s,
  about 1,000 products (3k cells) at L = mx = 18, m ≈ 18: uniform per level (trivial factors and the
  even levels are computed and weighted 0), so a bit above the 700 counted for the recursion.

- `FlashVerify/Tables/RealNames.lean`, against FlashProve's own names (`LayerPanels`, `Weights`,
  `HeadForms`, `HeadHeard` now built): `Real.claimE_psi` (what `claimE` returns: T tokens below V,
  and the "v" group's factor is `{ AV := psi }` with psi at `eqTab` of the last lt coordinates of
  ZE), `Real.onColumns_taken` (a taken 'A' factor on the columns is `wsDot`), `Real.dotBody_eq`,
  **`Real.tokenClaim_eq_claimE`** (the `TokenClaim` output is `WsFac.onColumns` of that factor);
  `Real.ewOf_eq` (the body of `ewOf`), `Real.layoutH_placed` (every head call is `place`d),
  **`Real.dense_head_ewOf`** (the `DenseCirc` output is the dense sum of what `ewOf R sn` returns,
  with the circuit's point read as `zjOf R.L R.x.g1 q` reversed).

**Not covered here:** the head's margin term `placeTermH` (`HeadForms.lean:86`, prefix sums of ew
up to `win[t]`) is another token-indexed read, outside the weight chain; by the same block layout it
is a "less than win[t]" sum over dyadic blocks (inferred, about 18 × 18 products per position).

## C. Effort, risks, hard question

- **A:** 1,000–1,800 Lean lines (TableAt gadget and `tableAt` bridge 400; range closed form 100;
  `joinedTableAt` 150; plan-tie lemmas 200–600; rotary 200; citing digest theorems 20).
- **B:** 1,500–3,000 lines (fibre lemma 100; bits and EqEval 300; tracing the weight chain
  800–2,000, reusing upstream's `Form.fixLow_val`, `Form.dot_val`; fallback channel 300–500).
- **Risks:** the plan-tie facts for the KFD and KR tables per shift (shift list and `shdOf`) may
  need new kernel runs over the plan; cell cost of `tableAt`; the second K3 per sub-proof is not
  yet read.
- **Hard question: for A, no. For B, one open design question, not a research blocker:** does the
  weight chain (`wsGamma` → `memberWeightsOnRows` → `Form.fixLow` folds → `Form.dot`) map the unit
  vector at token v to an eq-product over the bits of v's row number times one read of a short
  proof vector? If yes, B is cheap; if not, the fallback costs about V cells per claim. **Answered in B3: yes (the token index is on the columns).**
