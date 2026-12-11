# MS-1 spec (r2): multi-shape chunk kinds (shape-indexed step tables plus a plan)

Card MS-1 (Layers, decision of 9 Nov). **Spec only.** It was written for a Fable design review,
and nothing builds on it before that review. Lean signatures:
`FlashVerify/Lane/Layers/MS1Spec.lean` (checked with `lake env lean --tstack=262144`, no `sorry`).
`ChunkVm.lean` is not changed.

Starting points:
- Lookup's K3-C (commit 68edee1 of the working repository, `Lane/Lookup/K3Chunk.lean`: `placeQ`,
  `planL`, `stepRowJ`, `stepCompJ`, `vmM`, `vmM_soundness`);
- K5's 16-shape, 162-round plan (`Lane/Layers/K5Chain.lean`);
- K4's HEAR, which is 7 masked sumchecks over 4 loops (`K4Hear.lean`);
- HA-1's needs (`docs/ha-1-spec.md` section 4, c3c048d);
- Head's public-view chain `ChunkVmPub` (commit 34f0e1d of the working repository,
  `Lane/Head/ChunkVmPub.lean`, moving to `Pilot/ChunkVmPub.lean`; MS-1 must include it).

**r2 changes** (after the r1 review round):
1. public binding: `Ends` is now an interface over the chain guarantee, with a plain and a
   public-view (`ChunkVmPub`) variant; `oneShape` covers both;
2. Q4: an append-only default for the ledger and heard tables;
3. Q5 decided: one plan-slice table per chunk;
4. per-shape `cost` in `ChunkFits`, decidable;
5. 12 and 13 shapes confirmed; `aux` replaces the round-name guards.

## 1. The interface in plain words

A chunk is still one chain: the message `(k, d, x)`, the state guarantee `Reach`, the entry row,
the exit row and the verifier. **The ends** (begin and end messages, entry, exit, verifier) come in
two variants:
- plain `ChunkVm`, where the verifier pulls `(n + 2, digOut, 0)`;
- the **public view** `ChunkVmPub`, where the verifier pulls `(n + 2, digOut, pv c)` and the finish
  is `FinZ m.x`, so a `Finish` that reads `pub` can be met (K7's reply, K1, the front).

MS-1 takes the ends as an interface (`Ends`) and changes only the middle.

- There are **`m` shapes** (index `Fin m`). Shape `s` has its own table, its own hint cells `H s`
  and its own step circuit `step s`. All shapes share one carried-cell type `C`, the union state.
- A **plan** fixes which shape runs at each position. Each chunk stores its **slice** of the place's
  plan as a fixed lookup table of rows `(p − lo, s + 1, aux…)`. It is keyed globally: the key is
  the global position minus the slice's start. Every enabled step row pulls `(pos − lo, own code,
  aux)` from that table. A row of shape `s` can therefore only run where the plan says `s`, and its
  `aux` cells are that position's plan constants.
- The **step sees `en`**: its input is the whole row `StepA C H q = (en, k, x, h, aux)`. It gates
  its own lookups with `en`, so padding rows (`en = 0`) need no valid dummy round.
- Per shape, a lane proves one thing, the position duty `PosDuty`: on an enabled row at position
  `pos` where the plan puts this shape (with these constants), the step carries every represented
  state by `Q.Segment pos (pos + w)`, or a collision.
- Once and generically, the layer gives:
  - the read-back of the plan slice;
  - the row's soundness and completeness on any ends whose guarantee is `Reach` at the states;
  - the VM over `[entry] ++ List.ofFn steps ++ [exit]`;
  - ensemble soundness (`ChunkSpecR`, proved from the ends' verifier).
- Nothing about cuts changes. Cut cells, cut digests (`CutHashI` through `CutDigest.Gadget`) and
  blobs are shape-free. The chunk cap stays a parameter. "A chunk fits" is a per-shape-cost sum
  over the stored plan, decided (`ChunkFits`).
- One-shape kinds embed as `m = 1` with the free check (`oneShape`), on either variant: `ofKind`
  (plain), and `ofPubKind` once `Pilot/ChunkVmPub.lean` lands. `ChunkVm.lean`, K7 and `ChunkVmEx`
  are untouched.

## 2. Lean signatures (`MS1Spec.lean`)

```lean
-- the plan table (generic form of Lookup's `planL`; q = 0 form proved: `contains_iff`)
structure PlanRow (F) where p : F; c : F
def planL (tname : String) (plan : List (Fin m)) : Lookup (F P) PlanRow   -- rows (p, plan[p]+1), 0 past the end

-- the plan check: per shape, a gated sub-circuit on (en, pos, aux) pinning the row's q plan-constant cells
structure PosA (q) (F) where en : F; pos : F; aux : Vector F q
structure PlanCheck (m q : ℕ) where
  At       : Fin m → ℕ → Vector (F P) q → Prop          -- "plan puts s at p, with constants aux"
  circ     : Fin m → GeneralFormalCircuit (F P) (PosA q) unit
  assume   : ∀ s a d, (circ s).Assumptions a d
  sound    : ∀ s a o d, (circ s).Spec a o d → a.en = 1 → At s a.pos.val a.aux
  route    : Fin m → Expression (F P) → Witgen.BExpr (F P)  -- witness generation: which table answers
  auxCells : Expression (F P) → Vector (Cell (F P)) q        -- witness generation: the aux cells at pos
def PlanCheck.free (m) : PlanCheck m 0                    -- At := True, no table (defined)
def tableMain tname lo slice s : Var (PosA 0) (F P) → Circuit (F P) Unit  -- gated pull of (pos − lo, s+1) (defined)
def tableAt lo slice s p _ := lo ≤ p ∧ slice[p - lo]? = some s;  def planSlice plan lo hi := (plan.drop lo).take (hi - lo)

-- a shape's row = its step's input
structure StepA (C H : TypeMap) (q : ℕ) (F) where en : F; k : F; x : C F; h : H F; aux : Vector F q

-- what a lane proves per shape
def PosDuty (Q) (RC) (At : ℕ → Vector (F P) q → Prop) (off w n) (step : GeneralFormalCircuit (F P) (StepA C H q) C) : Prop :=
  ∀ a o d, step.Spec a o d → a.en = 1 → 1 ≤ a.k.val → a.k.val ≤ n →
    At (off + (a.k.val - 1) * w) a.aux → ∀ s, RC a.x s →
      (∃ s', RC o s' ∧ Q.Segment (off + (a.k.val-1)*w) (off + (a.k.val-1)*w + w) s s') ∨ HashCollision

-- the ends: an interface over the chain guarantee (plain ChunkVm or public-view ChunkVmPub)
def chainOf (G : ChunkPub nP nO (F P) → Msg C (F P) → Prop) (name) : Channel (F P) (Msg C)  -- as ChunkVm.chain
structure Ends nP nO R cuts sb Start Finish i C RC w n name where
  G       : ChunkPub nP nO (F P) → Msg C (F P) → Prop
  hstate  : ∀ c j d x, j ≤ n → (G c ⟨j+1, d, x⟩ ↔ Reach R cuts sb Start i RC w c j x)   -- states are Reach
  entryC exitC : Component (F P);  entryOK : ChainOK (chainOf G name) entryC;  exitOK : … exitC
  verifier : Verifier.Program (F P) (ChunkPub nP nO)
  verSpec  : ∀ c d, verifier.Spec c d → ChunkSpecR R cuts sb Start Finish i c
  verChan, verReq : (VmTables' verifier_channel / verifier_requirements on chainOf G name)
def Ends.ofKind (K : ChunkVm.Kind …) : Ends …           -- defined: G := ChunkVm.Guar, rest from K.vm
def PubGuar … FinZ …                                     -- mirror of ChunkVmPub.Guar; pubGuar_state proved
-- Ends.ofPubKind (K : ChunkVmPub.Kind …): G := ChunkVmPub.Guar, hstate := its guar_state, rest from K.vm

-- the multi-shape kind
structure MKind nP nO R cuts sb Start Finish i C RC w n name (m q : ℕ) where
  ends : Ends …;  check : PlanCheck m q
  off : ℕ;  hoff : cuts.pos i.val = off;  hP : n + 2 < P;  hpos : off + n * w < P
  hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w
  H : Fin m → TypeMap;  [iH : ∀ s, ProvableType (H s)];  tag : Fin m → String
  hnames : (ends.entryC.circuit.name :: List.ofFn (fun s => name ++ ":step:" ++ tag s) ++ [ends.exitC.circuit.name]).Nodup
  step  : (s : Fin m) → GeneralFormalCircuit (F P) (StepA C (H s) q) C
  stepA : ∀ s a d, (step s).Assumptions a d
  stepS : ∀ s, PosDuty Q RC (check.At s) off w n (step s)
  stepN, checkN : (no channel named `name` inside)
  stepHint : (s : Fin m) → Var (Msg C) (F P) → H s (Cell (F P));  stepPad : (s : Fin m) → StepA C (H s) q (F P)

-- the generic row (defined, with its ElaboratedCircuit instance)
def stepMainM G w n name off check step (r : Var (StepA C H q) (F P)) : Circuit (F P) Unit :=   -- on chainOf G name
  -- en boolean; pullIf en (k, 0, x); k ∉ {0, n+1, n+2}; check (en, off + (k-1)·w, aux);
  -- x' ← step r; pushIf en (k+1, 0, x')
```

Generic statements (as `def … : Prop`, to prove in the build step): `PlanReadBackStmt`,
`SliceStmt`, `TableCheckStmt`, `RowSoundStmt` (for any `G` with `hstate`), `RowCompleteStmt`,
`VmStmt`.

Proved in the spec file:
- `pos_succ`, `stepOK_of_posDuty`, `posDuty_of_stepOK`;
- `pubGuar_state` (the public-view guarantee is `Reach` at the states);
- `soundness_of_ends` and `MKind.soundness` (ensemble soundness from the ends' verifier, either
  variant);
- `Ends.ofKind`, `liftKX` (with its soundness and completeness);
- `oneShape`, `ofKind`, `ofKind_step`, `ofKind_verifier`, `ofKind_chain` (the chain is
  `ChunkVm.chain`, `rfl`);
- the `Decidable (ChunkFits …)` instance.

## 3. The shape family

- **Index `Fin m`.** It is concrete per instance:
  - K3 key place: 12 shapes;
  - K3 proof place: 13 (adds "LKP shift"; JOIN `K = 23`, ZERO `K = 108`), confirmed by Lookup;
  - K5: 16;
  - K4: one per round shape of its seven sumchecks. A `Fin m` index lets the VM's table list be
  `List.ofFn`, so one proof covers all shapes and nothing is unrolled per shape.
- **Per shape:** the hint type `H s` (its own message words, nonce, next chain value, drawn cells,
  HA scratch cells), the step circuit, its duty, its witness hint and its padding row. The carried
  cells `C` are shared. A shape that does not touch part of `C` passes it through as expressions,
  which costs no output cells, but every row still holds `|C|` input cells.
- **Names:** table `name ++ ":step:" ++ tag s`. The tags are per-shape strings, unique by `hnames`
  (`decide` on the closed list at the instance). This fixes Lookup's pain point (2) for the step
  tables; see section 9 for the round-fact channels.
- **No round-name guards.** Lookup's K3-C needed per-shape guards on the upstream round name
  (`"round:" ++ sh.e.name ≠ nm` and name-dependent kinds). With `aux`, everything a shape reads off
  the round's name becomes a plan constant at the position, pinned by the plan lookup: the kind,
  the draw counts, and the K5/K3 micro-op selector. A step is then generic in the name, and two
  upstream shapes with one name but different word counts are just two codes.
- **Arity:** one row is one step of `w` positions. With mixed shapes `w = 1` is the normal case:
  one row per round. `w` stays general so the one-shape case embeds.

## 4. The plan: how a chunk's row sequence is fixed and checked

- **The sequence knows the plan.** The lane's `SeqSpec` dispatches on the plan:
  `Q.step p s ω := match plan[p]? with | some j => stepOf j p s ω | none => none`. This is Lookup's
  `placeQ` pattern. So `PosDuty` for shape `s` only needs to cover positions with
  `plan[p] = s`, and a proof unfolds `Q.step` at such a `p` to `stepOf s`.
- **In circuit, by a lookup into the chunk's plan slice, keyed by global position.** This is
  decided (r1 Q5).
  - Step `k` of chunk `i` sits at global position `pos = off + (k - 1)·w`, where `off = cuts.pos i`
    is a circuit constant (`hoff`).
  - The chunk's table is the slice `planSlice plan lo hi` (`lo = cuts.pos i`, `hi = cuts.pos (i+1)`),
    rows `(p − lo, s + 1, aux…)`.
  - The row computes the key `pos − lo` as a linear expression (no cells), and the check pulls
    `(pos − lo, s + 1, aux)`, **gated by `en`**.
  - `At s p := lo ≤ p ∧ slice[p − lo] = s` (`tableAt`), and `SliceStmt` gives `slice[p − lo] = plan[p]`
    inside `[lo, hi)`.
  - K3 key place: a 512-round first chunk needs a 512-row table, not 16,384.

  Why it is sound:
  - the slice is fixed (preprocessed) data, so it is part of the circuit the verifier fixes;
  - read-back (`PlanReadBackStmt`): `Contains (p, s + 1)` with `p < P`, `slice.length < P` and
    `m < P` gives `slice[p] = s`;
  - `pos.val = off + (k-1)·w` needs `off + n·w < P` (`hpos`) and `1 ≤ k ≤ n`, which the row
    already establishes from the state guarantee.
- **Why a lookup.** A periodic or arithmetic description, such as K5's 12 identical groups, could
  replace it with range constraints, but the lookup is generic and cheap (section 8), and the plan
  is the stored plan, compared by `decide` to upstream's `rounds`/`entries` (K5Chain `plan_msg`,
  `plan_kind`, `plan_drawE`).
- **Plan constants (HA-1).** HA-1 needs per position:
  - the slot offset;
  - the form-recipe id;
  - the weight kind and moments;
  - the sum index;
  - the value-slot index.

  These are plan data (Rule 3: no carried cells). They become `q` extra columns of the plan table.
  They are `q` row cells (`StepA.aux`, filled by `check.auxCells` from the table); the check pulls
  `(pos, s+1, aux)`, which pins them, and the step reads them from its row.
  `At s p aux` then says `plan[p] = (s, aux)`. Constants that depend only on the shape stay circuit
  constants inside `step s`, with no cells. Cost: `q` cells per row and still one lookup.
  `planL` in the spec file is the `q = 0` form, with its proof. The `q > 0` table is the same
  pattern with `q` more `codes` arrays.
- **Witness generation.** Each shape's demand component answers the chain messages whose position
  the plan gives that shape: guard `check.route s (posOf m.k)`, as Lookup's
  `planCell … =? code`, reading the table by `dataGet`. This is prover side only, so it has no
  soundness weight.
- **Free check.** `PlanCheck.free`: `At := True`, no circuit, no table. Used for one-shape kinds,
  or shapes legal at every position. With it, `PosDuty` is a duty at every position.

## 5. Cuts, public binding, logs and the chunk cap with mixed shapes

- **Cuts do not change.** The ends own the cut cells and the cut digest:
  - `ChunkVm.Std` / `ChunkVmPub.Std` build them from `G : CutDigest.Gadget H R.Cells` with
    `hH : H.hash = stateHash`, so the hash is the `CutHashI` parameter and step 5 may swap it
    (PLAN decision 12);
  - cut positions are `cuts.pos`;
  - a cut inside a place costs the `vp`/`Psc.r` prefix (contract 16.2 rule 2; Lookup's table: about
    0.5k compressions at round 512). These live in the cut cells as handles
    (`PartSplit`/`StateRelR.ofParts`), uniform over shapes.
- **Public binding (`ChunkVmPub`).** A table circuit cannot read the public input, so a `Finish` that
  reads `pub` needs the public-view end message.
  - The exit pushes `(n + 2, d, z)`.
  - The verifier pulls `(n + 2, digOut, pv c)`.
  - The end guarantee is `ChunkSpecR … (fun _ y => FinZ m.x y)`, and `hpv` turns it into
    `ChunkSpecR … Finish`.

  For MS-1 only `Ends` sees this: the shape rows touch state messages only, and both variants'
  guarantees are `Reach` there (`hstate`: `guar_state`, `pubGuar_state`). The rows are therefore
  written once, on `chainOf ends.G name`, and `soundness_of_ends` serves both variants. Head's kinds
  (K7 after K7-1b, K1, the front) get the one-shape form by `oneShape (Ends.ofPubKind K) …`.
- **Ledger and heard tables: the append-only default (r2).** HA-1's ledger (G1) and heard table
  (G13) are prover-filled tables that step rows pull, gated (VM tables may pull a finished channel,
  never push one).
  - **Append-only holds** for:
    - K3: `vp` is written at `F.next` and the counter moves on; `Psc.r` only pushes;
    - K5: `take = runW F.next v 1`, end values at plan slots in order, HA-1 G14
      `F.next = p.first + offset(pos)`; challenges, points and per-sum `eps`/`claim`/`T` are
      written once each, in round order;
    - K4: the same `claimsIn`/`pscEnds` writes through `hideRun` at the next slot [likely; tie to
      upstream `hear_slots`/`HearNums` when K4-C builds it].
  - **Default design:**
    1. **Function table.** The table `T` has a fixed index column (row `r` is slot `base + r`) and a
       value column, so one value per index holds by construction, with no sort and no
       permutation argument.
    2. **Running hash in the carried cells.** `C` holds the log handle `h` (8 limb cells) and the
       slot counter (G14). It is seeded from the entry cut's handle.
    3. **Writes.** A step that writes slot `j` (with `j` = the counter, so in write order) pulls
       `(j, v)` from `T`, gated, absorbs `v` into `h`, and moves the counter on. Absorbs are
       buffered to 16 cells per compression: a buffer of ≤ 15 cells plus a count in `C`, flushed
       by the writer that fills it.
    4. **Exit.** The exit puts `h` into the exit cut cells, so the next chunk's entry handle is the
       chain's end. This is a log in the sense of contract 14.1 / 16.2 rule 2 ("logs remain for data
       written incrementally across chunks"); the pilot's `LogTable`/`LogAppend` (G1) is the model.
    5. **Reads.** A read pulls `(j, v)` from `T` with `j <` the counter (one range check). It is
       sound for slots written in this chunk: their writer pulled the same row.
  - **Slots written before the chunk** (`j <` the entry counter) are bound only through the entry
    handle. Read them by re-absorbing the prefix in a seed pass that ends in a comparison with the
    entry handle (Lookup's "written once, read once" cost), or cut where no read crosses the cut:
    K5 (whole in chunk B) and K4 (one layer step per chunk) read nothing across a cut; K3's inner
    cuts do. The seed pass needs rows before step 1, see Q4.
  - The general (non-append-only) case stays open (Q4).
- **Chunk cap.** It stays a parameter (`cap`), never a literal.
  `ChunkFits cuts i cost plan ends cap := planCost cost plan (pos i) (pos (i+1)) + ends ≤ cap`:
  - `cost : Fin m → ℕ` is the **per-shape** compression count from the census (round fact, plus HA
    hashing such as log absorbs);
  - `ends` is the two cut digests plus the blobs.

  It is `Decidable` (instance in the spec file) and checked by `decide` on the stored plan; Lookup
  confirms this works for K3's 9,581-round plan. `planCount plan s a b` is shape `s`'s table
  height before padding, and `n = (pos (i+1) - pos i) / w` by `hlen`.

## 6. Who proves what

| | Per shape (a lane) | Once (MS-1, generic) |
|---|---|---|
| Soundness | `PosDuty` for `step s` (via the planned `SeqSpec`, unfolding `Q.step` at a planned `p`); the step's own sub-gadgets' specs (HA-1 micro-ops) | `PlanReadBackStmt`, `SliceStmt`, `TableCheckStmt` (the check); `stepOK_of_posDuty` (proved); `RowSoundStmt` (each table pushes only states meeting `G`, for any ends with `hstate`); `VmStmt` (the VM, `tables_channel` by one lemma over `List.ofFn`, the ends by `entryOK`/`exitOK`); `MKind.soundness` (proved) |
| Completeness | `step s`'s completeness under its `ProverAssumptions`; a padding row that meets the ungated constraints | `RowCompleteStmt` (`StepHonestM`: padding, or a real state at a position the plan gives `s`, with the check's constants) |
| Instance | the shapes, plan, tags (Nodup by `decide`), hints, pads; `plan` against upstream by `decide`; per-shape `cost` and `ChunkFits` by `decide` | builders (section 9) so an instance is a list, not ~300 lines |
| Ends | the variant: `Ends.ofKind` (plain) or `Ends.ofPubKind` (public view, with `pv`, `FinZ`, `hpv`) | `soundness_of_ends` (proved) |

**Ensemble soundness.** All the soundness weight is in building the VM. Each table is a
`GeneralFormalCircuit` whose soundness proves that the pushed state meets `G` from the pulled one:
`RowSoundStmt`, from `PosDuty`, the check and `hstate`. `SoundVmEnsemble` (CLean's `addVm`) turns
the balanced chain into the verifier's guarantee, and `soundness_of_ends` (proved) gives
`ChunkSpecR` from `verSpec`, for either variant.

## 7. One-shape kinds (plain and public view)

- **Unchanged.** `ChunkVm.lean`, `ChunkVmStd.lean` and `ChunkVmEx.lean` are not touched, and neither
  is Head's `ChunkVmPub`. K7 (head branch), K1, the front and the counter example build exactly as
  now. MS-1's implementation goes in a new `Pilot/ChunkVmM.lean`, which imports `ChunkVm` and
  `ChunkVmPub` and reuses `Msg`, `Reach`, the two `Guar`s and chains, `EnIn`/`ExIn`, the entry and
  exit rows, the verifiers and both `Std`s.
- **Embedding.** `oneShape E step … : MKind … 1 0` (defined), on any ends `E`:
  - the free check, `off := cuts.pos i`;
  - step `liftKX step` (the old `KX` step on `(k, x, h)`, ignoring `en` and `aux`; proved sound and
    complete);
  - duty `posDuty_of_stepOK` from the old `StepOK` duty (proved).

  The two variants:
  - `ofKind K := oneShape (Ends.ofKind K) K.step …` (defined). `ofKind_verifier` and `ofKind_chain`
    (`rfl`): the verifier is `K.vm.verifier` and the chain is `ChunkVm.chain`, so
    `MKind.soundness` at `ofKind K` is `Kind.soundness`.
  - `ofPubKind K := oneShape (Ends.ofPubKind K) K.step …` for `ChunkVmPub.Kind`: the same line,
    written in the build once `Pilot/ChunkVmPub.lean` is on main. The spec file cannot import it
    yet (it is on the head branch only), so it mirrors the guarantee (`PubGuar`, `pubGuar_state`).

  New inputs:
  - `hpos` (positions below `P`; trivial for one-shape kinds);
  - `hN` (the lifted step's channel freshness, a `simp` from `K.stepN` in the build);
  - `hnames` (three distinct table names, `by simp` at a concrete kind).
- **Not claimed.** `(ofKind K).vm = K.vm` is not claimed: the lifted row nests the step one level
  deeper and adds the empty check. K7 can migrate later with a one-line wrapper, or never.

## 8. Cost notes

**K5** (one chunk B holds all 12 groups: 1,944 rounds). The figures are cells of the step tables
alone, with `2 + 9 + 3 + 2n + 2 + 8 + 3·drawE + 1` cells per row (en, k, `TCut` 9, 3 inverses,
message, nonce, next, drawn, Lookup's `rc+1` inverse), computed from `K5Chain.shapesS`/`planStrS`:

| Layout | Cells |
|---|---|
| one table per shape (MS-1), unpadded | 132k |
| one table per shape, each padded to a power of two | 192k |
| one union table with selectors (width of the 612-word shape, 1,249) | 2,048 × 1,249 = **2.56M** |

That is why MS-1 keeps one table per shape: the union layout is ~13× worse.

| Shape | Rows (12 groups) | Width |
|---|---:|---:|
| b ("PSC round", 9 words) | 1,320 | 46 |
| l, n | 120 each | 40 / 94 |
| d (120 words) | 84 | 265 |
| p (612 words) | 12 | 1,249 |

The rest are 12 to 84 rows.

**Plan check:**
- one lookup interaction per enabled row: 1,944 for K5;
- `q` aux cells per row: at `q ≈ 4`, about 7.8k cells;
- the fixed plan-slice table: K5's chunk B slice, 1,944 rounds plus the other kinds' positions, so
  ~2,048–4,096 rows × (2 + q) columns.

**HA state:** ~13 carried cells (HA-1 section 4), plus the log handle and buffer (8 + ≤ 16), over
1,944 rows: about 72k cells. The ledger table has 543 rows per K5 group (HA-1), 5 cells each. Log
absorbs: 543 × 3 cells / 16 ≈ 102 compressions per group, ~1.2k per chunk B. That goes into the
per-shape `cost` of the writing shapes.

Against K5's round-fact hashing (~0.97k compressions × ~20k cells ≈ 19M cells, the K5-C estimate),
everything MS-1 adds is under 0.5%. Padding with gating costs no dummy round facts. Lookup's
ungated design needed one valid `padRound` per shape, plus its round-fact row.

**K3 key place:**
- 9,581 rounds and 12 shapes;
- the plan-slice table is 512 rows at Lookup's first chunk (rounds 0..511), not 16,384 for the
  whole place (decided, r1 Q5);
- a 12-shape instance today is ~300 lines of round-fact wiring and a 1 h 50 min check that
  never finished; section 9 is for that.

**Degree.** Gating a pull is free (the multiplicity is the expression `en`). Gating an
`assertZero` by `en` raises its degree by 1. Shapes should keep their ungated constraints
satisfiable at the padding row instead (e.g. `x = 0`).

## 9. Lookup's pain points, addressed

1. **Boilerplate (~300 lines per place).** Two list-generic builders, to write in the build step:
   - `MKind.vm` over `List.ofFn`: one `tables_channel` lemma for every `stepMainM` table, one
     `hnames` by `decide`;
   - `addAux : SoundEnsemble → (ts : List AuxTable) → names Nodup and fresh → (guarantees
     finished) → SoundEnsemble`, by recursion on the list. `AuxTable` bundles a channel, its
     component (round-fact row, ledger, heard table) and its channel lists. One `decide` on the
     closed name list replaces the twelve `addR` steps, with their `e_k_chs`/`e_k_tbs` `rfl`
     lemmas. Lookup's trick still applies: `decide` refuses goals that mention the free
     `balance`, so state the name lists in closed form first.
2. **Channel-name clashes.** Two shapes can share an upstream entry name ("PSC Y" with 2 or 3
   coefficients). Step tables are named by `tag s` (unique by `hnames`). Round-fact channels
   (`roundChannel`, named `"round:" ++ e.name`):
   - with `aux`, the step itself no longer needs the name (section 3, "No round-name guards"); only
     the round-fact channel's name remains;
   - proposed fix: give each shape the renamed entry `{e with name := e.name ++ "#" ++ tag s}`,
     after checking that `RoundOK` does not read the name. `Fmt.drawRound` reads `e.logN`,
     `e.poss`, `e.trits`, the draw counts and the kind (`Fmt/Rules6Round.lean:114`), so
     `drawRound {e with name := t} = drawRound e` should be `rfl` (Q3);
   - fallback: a tagged `roundChannel` (a Contract change).
3. **Ungated step pulls.** The step input carries `en` (`StepA`), and shapes `pullIf en` their
   round fact and HA tables. A padding row is `en = 0` with any `k`. It needs no plan position of
   its shape and no `padRound`.
4. **`--tstack=262144`.** This is already in `docs/lean-pitfalls.md`. The
   spec file is checked that way.

## 10. HA-1: how the hear arithmetic plugs in

- **As sub-gadgets inside a shape's step.** This is the normal case. HA-1's micro-op table maps
  each shape to its gadgets (K5: `a/e/f/h/i` take + G3 + G4; `b/l/m/n` PscRound; `c/o` G5;
  `d/p` end values G1·β; `g` G6; `j` G13; `k` take + G6 + G3). The step of shape `s` is the chain
  round, then its micro-ops, reading:
  - the message words and drawn cells from its hint cells (the round fact certifies them);
  - plan constants from `aux`;
  - the open sum (c, eps, T, β, next slot: ~13 cells) from `x`.

  It writes and reads ledger slots by gated pulls from the ledger table. The `PosDuty` of such a
  shape is the small-step `hear` (K5-C's "small-step form of `hear`"), proved per shape from the
  gadget specs.
- **As shapes of their own.** Some steps run no chain round: the closing row's suffix products
  (HA-1 option (a)), a K4 merge `lay`, or end rows if they ever need many rows. These become extra
  shapes at extra positions of the lane's `SeqSpec`. The plan gives them positions like rounds, and
  the step does no round-fact pull.
- **Carried state.** `C` = the chain cut cells (`TCut`, 9) plus the HA state (~13). Values and
  challenges stay in the G1/G13 tables, not in `C`, so `C` does not grow with the shape.
- **The ledger and heard tables.** The default is append-only (section 5): a fixed-index function
  table plus a running log handle in `C`, seeded at the entry, absorbed by the writing shapes,
  handed to the exit. The gadgets are HA-1's (G1, G13, G14). MS-1 supplies the gated pull, the plan
  indices (`aux`) and the room in `C`.

## 11. Estimates for the build step (after the review)

- generic layer in `Pilot/ChunkVmM.lean`: 7–10 h. It covers:
  - `planL` with `q` columns, the slice and the read-back, `PlanCheck.table`;
  - `stepRowM` soundness and completeness on any `Ends`, `stepCompM`, `MKind.vm`, `addAux`;
  - `Ends.ofKind` / `Ends.ofPubKind`, `ofPubKind`;
- port Lookup's K3-C key instance onto it: 2–3 h (Lookup lane);
- K5 chain-only instance: 2 h.

The Lean builds are chunk-sized, so they go to the build server.

## 12. Open questions for the Fable review

Settled since r1:
- Q5 (a plan slice per chunk, keyed globally) is decided.
- Public binding: `ChunkVmPub` is part of MS-1 through `Ends`.

Open:
1. **Plan check in the row, or in the step?** The spec puts the check in the generic row (one
   read-back proof; lanes never touch the plan). Lookup put it inside each step. The row
   placement needs `hpos`, and an `aux` interface for HA constants. The constants are row cells,
   not the check's output: a check output fed into the step makes the step's input depend on the
   row offset, and `elaborate_circuit` then fails in the kernel (found while checking the spec).
   Is the `PlanCheck` record (with `At`, `sound`, `route`) the right abstraction, or should the
   generic row hard-wire the slice table and drop the free mode? The one-shape kinds are the only
   users of the free mode.
2. **`StepA` (`en` and `aux` in the step input) against the old `KX`.** Gating needs `en`, but it
   breaks definitional equality with `Kind.vm` for the embedding (section 7). Is "K7 unchanged,
   `ofKind`/`ofPubKind` for new users" acceptable, or should `ChunkVm.Kind`/`ChunkVmPub.Kind`
   themselves move to `StepA` (touches K7, K1, the front)?
3. **Round-fact channel names.** Is the entry rename sound and enough? It needs
   `drawRound`/`RoundOK` to be independent of `e.name`, checked by `rfl`. Or should `roundChannel`
   take a tag (Contract change)?
4. **Ledger and heard tables beyond the append-only default.**
   - (a) **Pre-chunk reads.** A seed pass that re-absorbs the prefix and compares with the entry
     handle needs rows before step 1: a "seed phase" of chain messages with their own guarantee (a
     change to the chain guarantee), or seed positions in the lane's `SeqSpec`. Which, or avoid it
     by cutting K3 only where no read crosses?
   - (b) **The general case** (a slot rewritten, or written out of order): is it ever needed? K3,
     K5 and (likely) K4 are append-only. If it is, it needs an offline memory check (a permutation
     or a sorted copy).
   - (c) **Absorb buffering in `C`** (≤ 15 cells plus a count), or one absorb per writing row with
     partial blocks?
5. **Public view for mid-chain chunks.** `pv` and `FinZ` matter only at the last chunk
   (`i + 1 = N`). Should every chunk of a public-view kind use `ChunkVmPub` (one variant per kind),
   or only the last (two `Ends` per kind)?
6. **One union state `C` for all shapes.** K4's seven sumchecks have different open-sum states.
   Is a union `C` (~22 cells plus the log handle and buffer, pass-through) fine, or is a per-loop
   sub-chain (a separate chain channel per loop, joined at loop boundaries) worth it?
7. **`w` general against `w = 1`.** Mixed shapes use `w = 1`. Keep `w` only for the embedding, or
   allow a shape to cover several positions (variable widths would need `pos` from a prefix sum in
   the plan table, `aux`)?
8. **Duplicate rows.** Two tables (or two rows) may answer the same chain message; forks are
   harmless because every pushed state meets `G`. With the append-only log this still holds: a
   forked row's write is a pull of the fixed-index table plus an absorb into its own copy of `h`,
   and only the copy that reaches the exit is bound by the exit handle.

## 13. Built (9 Nov; what changed from r2)

Files: `FlashVerify/Pilot/ChunkVmM.lean` (generic), `FlashVerify/Pilot/ChunkVmMEx.lean` (a
two-shape example) and `FlashVerify/Pilot/ChunkVmMPubEx.lean` (a one-shape public-view kind through
`ofPubKind`). `ChunkVm.lean`, `ChunkVmStd.lean`, `ChunkVmEx.lean`, `ChunkVmPub.lean` are unchanged.
`ChunkVmM` imports `Pilot/ChunkVmPub.lean` (main e5e2ae7).

Every spec statement is now a proved theorem:
`planReadBack` (`PlanReadBackStmt`), `slice_get` (`SliceStmt`), `tableCheck` (`TableCheckStmt`),
`rowSound` (`RowSoundStmt`), `rowComplete` (`RowCompleteStmt`), `vmStmt` (`VmStmt`); plus
`MKind.soundness`, `soundness_of_ends`, `ofKind`, `ChunkFits` decidable.

Changes from r2 (review changes 1–4 and the decisions applied; then K12's needs):
1. **Ledger write-only inside a chunk** (review 1). No function table and no in-chunk reads in the
   layer; nothing here is prover-filled. A writing step absorbs into a log handle in `C` with
   `LogTable.Pull` (10-cell blocks, review 2); a value read later in the chunk rides in `C`.
2. **The tail length** (review 2). `LogAppend`'s `t` is structural (it fixes the circuit), so it
   cannot be a row cell. A code's table therefore has one `t`: where the tail at a position
   varies for one shape, the lane splits the shape by tail length (a code per (shape, t); codes are
   cheap). `aux` carries `t` as a field value only if a spec needs it.
3. **`lo := off`, read-back bounds** (review 3). The check needs `lo + slice.length < P` and
   `m < P` only. `planHeight < P` turned out unneeded: the code test (`s + 1 ≠ 0`) bounds the index
   by the slice length (`planL_readback`). `MKind.vm_assumptions` gives the trivial `hA` facts.
4. **Public view in every chunk** (review 4): `chunkSpecR_mid` (mid-chain chunks ignore `Finish`,
   so `pv := 0` there).
5. **`q` plan constants** are built: the plan is `List (PlanE m q)` with `PlanE m q = Fin m × Vector ℕ q`,
   the table has `2 + q` columns, `tableAt` gives the entry and `aux = auxOf (s, a)`;
   `tableAt_slice` turns it into the place's plan; `planL_contains` is the honest side.
6. **A gated pull in a sub-circuit re-asserts `en (en - 1) = 0`** (`tableMain`). The pull's own
   requirement is `en ∈ {0, 1}`; `RequirementsChannelsLawful` reads only the sub-circuit's
   constraints, and the plan channel is finished, so it cannot be a requirement channel. One
   degree-2 constraint, no cell. Steps that gate their own pulls do the same.
7. **`hle` in `Ends`**: the row needs "the guarantee rejects `k > n + 2`" (`le_of_guar`,
   `le_of_guarR`, `pubGuar_le`); `RowSoundStmt` was not provable without it.
8. **Progress `ρ` instead of `w`** (Prox's K12 requirement 1, refining Q7). A row may cover 0, 1, 2…
   positions. The chain counter counts rows; `ρ j` is the sequence position after `j` rows
   (`ReachR ρ`, `StepOKR`, `GuarR`); the plan is keyed by global **row** index `off + (k - 1)`.
   `PosDuty` is `Segment (ρ (k-1)) (ρ k)`. `w` survives only in `linP cuts i w`
   (`ρ j = cuts.pos i + j·w`), where `ReachR` is `ChunkVm.Reach` by `rfl`, so the one-shape kinds embed
   unchanged. `progOf wid plan base lo` builds `ρ` from per-row widths in the plan
   (`progOf_succ`, `progOf_mono`). Ends for any `ρ`: `Ends.prog` / `Ends.progStd` (new entry/exit
   rows and verifier on the `GuarR` chain, `ρ 0 = cuts.pos i`, `ρ n = cuts.pos (i+1)`).
9. **`cost : Fin m → Vector ℕ q → ℕ`**: `planCost`, `ChunkFitsR` (rows `[lo, hi)`), and
   `ChunkFits` (position-keyed), both decidable.
10. **`RunSafe`** (K12 requirement 3): a decidable "no chunk boundary on a row flagged inside a run".
    Soundness does not need it; nothing forbids runs of one shape.
11. **`ofKind` needs no hypotheses**: `hpos` is gone (`off := 0`), `hN` follows from `K.stepN`
    (`liftKX_N`), `hnames` by `simp` (`ofKind_names`). `ofKind_verifier`, `ofKind_chain` are `rfl`.
12. Q3 (round-channel names) is not touched here: the layer has no round-fact channel. The `rfl`
    check of `drawRound` against the name belongs to the first instance with round facts.

**K12 (Prox) requirements, how they are handled:**
1. variable progress: `ρ` (item 8), with widths and the cumulative position as `aux` plan constants
   (`progOf`); the lane proves `ρ (k-1) = aux.pos` and `ρ k - ρ (k-1) = width` from the stored plan.
2. authenticated selectors: on every enabled row the check pulls `(off + k - 1, s + 1, aux)` from
   the fixed plan table, so the shape (`s`, a table per shape), and every `aux` cell (stage index,
   next shape, cumulative counter, width) are the plan's (`tableAt`). The counter `k` is the pulled
   chain message's, `n + 1` (terminal) is a circuit constant, and `ρ n = cuts.pos (i+1)` is an
   `Ends.prog` hypothesis. No selector is a free witness; padding rows (`en = 0`) push nothing.
3. runs of one shape: consecutive plan rows with one code are just rows of one table; the
   accumulator is in `C`. `RunSafe` states "no cut inside a run" for `decide`.
4. public binding: `Ends.ofPubKind` (one shape, `ChunkVmPub.Guar`); `Ends.mkPub` over `PubGuar`
   for a multi-shape public-view kind with variable progress `ρ`.

**Example** (`ChunkVmMEx`, the counter as two shapes, variable progress): shape 0 adds one position,
shape 1 covers `a` positions where `a` is its row's plan constant (so 0, 1, 2, … positions per row).
`ensemble_soundness`: the hash chips + the plan table + the VM give `ChunkSpecR` at every balance.

**Public view (`ChunkVmPub`), built:**
- `Ends.ofPubKind K` for `K : ChunkVmPub.Kind`: `G := ChunkVmPub.Guar` (the real one), `hstate` its
  `guar_state`, `hle` its `le_of_guar`, tables `K.entryC`/`K.exitC`, verifier `K.vm.verifier`, and the
  channel facts straight from `K.vm` (`tables_channel`, `verifier_channel`, `verifier_requirements`).
  `Ends.ofPubKind_verifier`, `Ends.ofPubKind_chain` (= `ChunkVmPub.chain`), `Ends.ofPubKind_G`
  (= `PubGuar` at `linP`) are `rfl`.
- `ofPubKind K := oneShape (Ends.ofPubKind K) K.step …`, no new hypotheses (`ofPubKind_names`);
  `ofPubKind_verifier` (= `K.vm.verifier`), `ofPubKind_chain` (= `ChunkVmPub.chain`),
  `ofPubKind_step`: all `rfl`.
- The mirror `PubGuar` stays, generalised to any `ρ` (used by `Ends.mkPub` for multi-shape public-view
  kinds); `pubGuar_lin`: at `ρ = linP cuts i w` it is `ChunkVmPub.Guar` (`rfl`).
- Mid-chain (`pv := 0`): `chunkSpecR_mid` covers it, since a mid-chain chunk's `Finish` is
  vacuous. `Ends.mid hi E` moves any ends to another `Finish` when `i + 1 ≠ N` (same tables and
  verifier, `Ends.mid_verifier`). So a mid-chain public-view chunk is a `ChunkVmPub.Kind` with
  `pv := fun _ => zeroC` and a trivial `hpv` (`Finish := fun _ _ => True`, or `FinZ := fun _ _ =>
  False`, whose `hfin` is vacuous mid-chain), then `Ends.mid`.
- Check (`ChunkVmMPubEx`): `ChunkVmEx`'s counter with a public finish (the final value is
  `pub.output[nO - 1]`, K7's pattern: `view`, `FinZ`, `pv`, `hpv`), built with `ChunkVmPub.Std.kind`
  (`pubKind`), embedded as `mkind := ofPubKind pubKind`; `mkind_verifier`, `mkind_chain`,
  `mkind_soundness` (`ChunkSpecR … Finish` through `MKind.soundness`).

**Not done:** `addAux` (the list builder for round-fact/ledger tables in
the base ensemble, section 9.1): instances use `addLookup`/`addTable` directly for now; a K5
chain-only instance.
