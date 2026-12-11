import FlashVerify.Lane.Batch.K10Kind
import FlashVerify.Lane.Batch.OwnBatch
import FlashVerify.Lane.Batch.K13Pile
import Johnson.Desc.K10.Honest.BaseB
import Johnson.Desc.K10.Honest.AtS
import Johnson.Desc.K10.Honest.Split
import Johnson.Desc.First.Close.Law.LayBlocks
import Johnson.Desc.Own.SwitchRows

/-!
# K10-C, part 1: chunk D's premises from the record in front (lane level)

Upstream (read-only, pinned `9e2bdd8f`): `Johnson/Desc/K10/Honest/BaseB.lean` (`closeBaseB`, the
test with code on the record in front of the closing: `closeBase_of`, `close_yes_of`),
`Johnson/Desc/K10/Honest/Base.lean` (`CloseBase`, `closeFront_all`, whose first lines are replayed in
`begun_facts`), `Johnson/Desc/Means/Lays.lean` (`RowIn.fits`, `RowIn.maskFits`),
`Johnson/Desc/Means/Layout.lean` (`layFacts`, `layout_eq`),
`Johnson/Desc/First/Close/Law/LayBlocks.lean` (`layout_blocksOk`),
`Johnson/Desc/Means/Keeps.lean` (`extends_begun`, `begun_group`, `GroupOk.extends`, `RowIn.extends`,
`layoutOf_extends`), `Johnson/Desc/K10/Honest/RowFits.lean` (`batch_returns`, through BX-1's
`fits_of_rowIn`), `MaskLaws.lean` (`Row.maskSum`).

**Soundness note (lead, 9 Nov):** sections 1, 2 and 6 use `close_yes_of` (completeness side) and
serve the honest side only; chunk D's soundness goes through section 8 (`guards_of_split`,
`guarded_step_split`, from upstream's iff `close_yes_split`).

**What this file settles.** Every premise of K10's lane theorems that is not a cell fact reduces to
**one test on the record in front of the closing, upstream's own Bool `closeBaseB P s`** (it names
no element that the closing's own rounds send or draw):
* `guards_of_base`: at every list of 2 + k rounds of the kind's shape (`ShapedAll`), K10-1's
  `Guards` hold and the block's decision returns `closeOut` (so `k10_sound`'s and `k10_mask`'s
  `hg`).
* `begin_of_base`: the begun run `(input, d)` exists, and BX-1's `Fits d.st g input` (so
  `Own.batch d.st g input x = some row` at every draw: `OwnBatch.batch_of_chain`'s `hF`) and
  `MaskOk d.st input` (`MaskBlocksOk`, `RowFits`, `MaskFits`: `K10.k10_mask`'s `hL`/`hr`,
  `batch_of_chain`'s `hM`).
* `premises_of_base`: both at once, with the draw of "BAT" tied (`K10.guards_batch`).
* `h_zero_of_written`: `K10.k10_mask`'s `hh : G.h = 0` from `WrittenGroups` (K10-2), and
  `written_closeOut`: the closing keeps `WrittenGroups` (its frame changes rows, mask, link, next
  only), so the invariant passes from one link's chunk D to the next.
* `pile_closing_step`: the pile append at the closing (K13-5's `clearWith_step`), with the writer's
  fact by decoding (`Fact.ofDec`) and the recipe `recipeOf` (`pendingRowO_recipe`): the message's
  items decode to no recipe where no row is laid and to `recipeOf im c w` (the ledger's entry `c`)
  where `w`'s row is laid.
* `guarded_step_base`: chunk D's block step (upstream's guarded member of the first chain) says
  yes at the record's test, and the state behind is `putRec t ⟨none, closeOut …, d2.st⟩` at
  `Guards`: the value a chunk's `StepOK` names. `stepD_premises`: that step and every non-cell
  premise of `k10_sound`, `k10_mask` and `batch_of_chain` (Guards, begun run, batched row, `Fits`,
  `MaskOk`, `G.h = 0`) in one statement, at the two named entry facts below.
* `maskSum_free`, `maskSums_free`: a row with no summand on a mask table adds 0 at every index of
  the group's mask table, so the `maskSum` table (BX-1's `M J i`) needs cells only for the rows that
  have mask summands (`MaskFree` rows contribute nothing to `batch_mask`'s sum).

**Open, named, with owners** (not proved here):
* `closeBaseB P s = true` at chunk D's entry state: a fact of the record the first chain hands to
  the closing (upstream: "whether the record that an honest run leaves in front of the block meets
  the facts is not said"). It reads shapes, sizes, marks, and the pairs `(1, 1)` of earlier written-out
  variables, no element of the closing's own rounds. **Owner: the plan-shape invariant** (CL-1e
  item 2, "the shape at the claim point is the plan's", lead to assign; Batch holds the K9/K10
  part). It enters chunk D's relation as a carried fact of the state (no cells).
* `WrittenGroups s.frame`: at the chain's start (the frame's shape and groups are the written
  request's); kept by every closing (`written_closeOut`). **Owner: the first chain's frame start
  (lead; K10-C proves the closing's step).**
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10Seq

open OnBytes OnBytes.Means
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open ProofFile.Honest.K10.YesFree (closeBaseB closeBase_of close_yes_of CloseBase BaseData ShapedAll)

/-! ## 1. Guards from the record -/

/-- **K10's guards from the record in front.** Where upstream's test `closeBaseB P s` says yes, at
every list of 2 + k rounds of the kind's shape, `Guards` hold and the block's decision returns the
record behind with `closeOut`. -/
theorem guards_of_base {Cl : Type} {P : Par} {s : Rec} (h : closeBaseB P s = true)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) (hl : rs.length = 2 + P.k)
    (hs : ShapedAll rs) :
    ∃ G lay row m d2 sum eps ms,
      K10.Guards s.owed s.frame s.st (entries P) rs G lay row m d2 sum eps ms ∧
      ((kind (Cl := Cl)) P).decide s rs gs =
        .ok ⟨none, K10.closeOut s.frame G lay row m d2.st sum eps ms, d2.st⟩ := by
  obtain ⟨s', hs'⟩ := close_yes_of (Cl := Cl) h rs gs hl hs
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, hg, rfl⟩ := (K10.kind_ok_iff P s s' rs gs).1 hs'
  exact ⟨G, lay, row, m, d2, sum, eps, ms, hg, hs'⟩

/-! ## 2. The batching's premises from the record -/

/-- The begun statement's facts behind `CloseBase` (the first lines of upstream's `closeFront_all`):
the group is there in the begun statement, its layout is the record's, it is in order, and every
row the test takes in is in it. -/
theorem begun_facts {P : Par} {s : Rec} {D : BaseData} (H : CloseBase P s D) :
    (D.S1 s).groups[s.frame.group]? = some { D.G with inRun := true, rows := #[] } ∧
    (D.S1 s).layout s.frame.group = some (Own.layoutOf s.st D.G) ∧
    GroupOk (D.S1 s) { D.G with inRun := true, rows := #[] } ∧
    ∀ r ∈ (Slice.runRows s.st D.G).toList,
      RowIn (D.S1 s) { D.G with inRun := true, rows := #[] } r := by
  have hE := extends_begun s.st s.frame.group D.G
  have hG' := begun_group s.st s.frame.group D.G H.there
  have hOk' : GroupOk (D.S1 s) { D.G with inRun := true, rows := #[] } :=
    H.inOrder.extends hE rfl rfl rfl rfl
  have eL := ProofFile.Honest.K10.YesFree.layoutOf_same H.there
  have hL' : (D.S1 s).layout s.frame.group = some (Own.layoutOf s.st D.G) := by
    show (Slice.begun s.st s.frame.group D.G).layout s.frame.group = _
    rw [layout_eq _ _ _ hG', eL,
      layoutOf_extends (G' := { D.G with inRun := true, rows := #[] }) hE H.inOrder rfl rfl rfl rfl]
  exact ⟨hG', hL', hOk', fun r h => RowIn.extends (G := D.G) hE (fun _ c => c) (H.rowsIn r h)⟩

/-- The begun run that `CloseBase` names: the record's layout and run rows, the begun statement. -/
theorem beginRun_of_base {P : Par} {s : Rec} {D : BaseData} (H : CloseBase P s D) :
    Ground.beginRunP (onSt s.st) s.frame.group =
      some (⟨Own.layoutOf s.st D.G, Slice.runRows s.st D.G⟩, { onSt s.st with st := D.S1 s }) := by
  unfold Ground.beginRunP
  have hb : Ground.ok (Ground.beginRunL (onSt s.st).st s.frame.group) = true := H.beginRun
  have ht : (onSt s.st).st.groups[s.frame.group]? = some D.G := H.there
  rw [if_pos hb, ht]
  rfl

/-- **The batching's premises from the record.** Where `closeBaseB P s` says yes, the begun run
`(input, d)` exists, the batching returns a row at every draw (BX-1's `Fits`), and the premises of
upstream's mask law hold at the begun statement (BX-1's `MaskOk`: `MaskBlocksOk`, and every batched
row `RowFits` and `MaskFits`). -/
theorem begin_of_base {P : Par} {s : Rec} (h : closeBaseB P s = true) :
    ∃ input d, Ground.beginRunP (onSt s.st) s.frame.group = some (input, d) ∧
      OwnBatch.Fits d.st s.frame.group input ∧ OwnBatch.MaskOk d.st input := by
  obtain ⟨D, H⟩ := closeBase_of h
  obtain ⟨hG', hL', hOk', hr'⟩ := begun_facts H
  refine ⟨_, _, beginRun_of_base H, OwnBatch.fits_of_rowIn hG' hL' hOk' hr', ?_⟩
  have F := layFacts hG' hL' hOk'
  exact ⟨(OnBytes.LayLaw.layout_blocksOk _ _ _ hL').2,
    fun r hr => ⟨(hr' r hr).fits, (hr' r hr).maskFits F⟩⟩

/-- **Everything K10's lane theorems ask that is not a cell fact**, from the record's test: at
every list of 2 + k rounds of the kind's shape whose "BAT" round drew `t`, the guards (with the
decision's yes), the begun run, the batched row `Own.batch d.st g input x = some row` at
`x = E.ofTriple t` with `lay = input.layout`, `Fits` and `MaskOk`. -/
theorem premises_of_base {Cl : Type} {P : Par} {s : Rec} (h : closeBaseB P s = true)
    (rB : Fmt.RoundView) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (hl : (rB :: rs).length = 2 + P.k) (hs : ShapedAll (rB :: rs)) (t : Fmt.Ext)
    (ht : rB.drawn.elems = [t]) :
    ∃ G lay row m d2 sum eps ms input d,
      K10.Guards s.owed s.frame s.st (entries P) (rB :: rs) G lay row m d2 sum eps ms ∧
      ((kind (Cl := Cl)) P).decide s (rB :: rs) gs =
        .ok ⟨none, K10.closeOut s.frame G lay row m d2.st sum eps ms, d2.st⟩ ∧
      Ground.beginRunP (onSt s.st) s.frame.group = some (input, d) ∧
      Own.batch d.st s.frame.group input (E.ofTriple t) = some row ∧ lay = input.layout ∧
      OwnBatch.Fits d.st s.frame.group input ∧ OwnBatch.MaskOk d.st input := by
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, hg, hd⟩ := guards_of_base (Cl := Cl) h _ gs hl hs
  obtain ⟨input, d, hb, hF, hM⟩ := begin_of_base h
  obtain ⟨hrow, hlay⟩ := K10.guards_batch hg hb ⟨t, ht, rfl⟩
  exact ⟨G, lay, row, m, d2, sum, eps, ms, input, d, hg, hd, hb, hrow, hlay, hF, hM⟩

/-! ## 3. The frame invariant `WrittenGroups` and `G.h = 0` -/

/-- **The closing keeps the frame invariant**: `closeOut` changes the frame's rows, mask, link and
next only. -/
theorem written_closeOut {f : ReqFrame} (hf : K10Kind.WrittenGroups f) (G : ReqGroup)
    (lay : GroupLayout) (row : GroupRow) (m : Nat) (S2 : Statement) (sum eps : E)
    (ms : List (E × E × E)) : K10Kind.WrittenGroups (K10.closeOut f G lay row m S2 sum eps ms) :=
  hf

/-- **`K10.k10_mask`'s `hh : G.h = 0`** at the record's test's guards, under `WrittenGroups`. -/
theorem h_zero_of_written {owed : Option Nat} {f : ReqFrame} {S : Statement} {es : List Fmt.Entry}
    {rs : List Fmt.RoundView} {G : ReqGroup} {lay : GroupLayout} {row : GroupRow} {m : Nat}
    {d2 : _root_.Desc.Plain.DState Unit} {sum eps : E} {ms : List (E × E × E)}
    (hf : K10Kind.WrittenGroups f) (hg : K10.Guards owed f S es rs G lay row m d2 sum eps ms) :
    G.h = 0 :=
  K10Kind.guards_h_zero hf hg

/-! ## 4. The pile append at the closing (K13-5) -/

section Pile
open VerifiableInference.Desc.First (S)
open Johnson.Desc.First.Walk (LinkPub clearWith)
open OnBytes.Model (WsForkOut)
open K13Pile

/-- **The pile at the closing, with the writer's fact by decoding.** The ledger stands for the pile
before (as interpreted recipes); the message's items decode, with nothing left, to no recipe where
the closing lays no row, and to `recipeOf im c w` where it lays `w`'s row, `c` the entry taken from
the index-mask message's ledger. Then the pushed ledger stands for the pile after. -/
theorem pile_closing_step {X : LinkPub} {counts : S → Except String Unit}
    {left : S → Option WsForkOut} {lay : OnBytes.Model.WsLay} {Sh : OnBytes.Params.LinShape}
    {s t : S} {L : PileLedger} {m : PileAppend}
    (h : clearWith X counts left (rowFnOf lay Sh) s = .ok t)
    (hI : L.InvR recipeC (interpRow lay Sh) s.out.pending)
    (h0 : t.out.pending = s.out.pending → recipeC.decL m.k m.items = some ([], []))
    (h1 : ∀ w r os c l l', VerifiableInference.Desc.First.Pend.pendingRowO lay s.out.indexMasks w
        X.NCL Sh s.st.oracles = .ok (r, os) → t.out.pending = s.out.pending ++ [r] →
        (s.st.oracles[s.out.indexMasks]?).bind (·.ledger) = some l → VerifiableInference.Desc.First.Pend.takeEntry l = some (c, l') →
        recipeC.decL m.k m.items = some ([recipeOf s.out.indexMasks c w], [])) :
    (L.push m).InvR recipeC (interpRow lay Sh) t.out.pending := by
  refine clearWith_step h hI (fun he => PileAppend.Fact.ofDec (h0 he)) ?_
  intro w r os hr he
  obtain ⟨c, l, l', hl, hc, -, hrec⟩ := pendingRowO_recipe hr
  exact ⟨recipeOf s.out.indexMasks c w, PileAppend.Fact.ofDec (h1 w r os c l l' hr he hl hc),
    interpRow_of hrec⟩

end Pile

/-! ## 5. Rows with no mask summand add nothing to the mask vector -/

/-- A row with no summand on a mask table (no term, single entry or run with `part = .mask`). -/
def MaskFree (r : Row) : Prop :=
  (∀ t ∈ r.terms.toList, t.part ≠ .mask) ∧ (∀ u ∈ r.units.toList, u.part ≠ .mask) ∧
    ∀ w ∈ r.runs.toList, w.part ≠ .mask

theorem sum_map_zero {α K : Type} [AddCommMonoid K] (l : List α) (f : α → K)
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self, zero_add]
    exact ih fun b hb => h b (List.mem_cons_of_mem a hb)

/-- **A mask-free row adds 0 at every index of the group's mask table** (`Row.maskSum`, at any
weight). So the `maskSum` table (BX-1's cells `M J i`) needs no cells for mask-free rows: their
`M J i` is the constant 0. -/
theorem maskSum_free {K : Type} [CommRing K] (ρ : Model.Reading K) (S : Statement)
    (L : GroupLayout) (x : E) (r : Row) (hr : MaskFree r) (J : Nat) :
    r.maskSum ρ S L x J = 0 := by
  obtain ⟨ht, hu, hw⟩ := hr
  unfold Row.maskSum
  rw [sum_map_zero _ _ (fun t h => if_neg (ht t h)), sum_map_zero _ _ (fun u h => if_neg (hu u h)),
    sum_map_zero _ _ (fun w h => if_neg (hw w h))]
  simp

/-- The rows' mask terms with those of rows that a test `b` marks (mask-free rows) set to the
constant 0 are unchanged: the batched mask vector of `K10.batch_mask` / `OwnBatch.Spec` reads the
mask-bearing rows only. -/
theorem maskSums_free {K : Type} [CommRing K] (ρ : Model.Reading K) (S : Statement)
    (L : GroupLayout) (x : E) (J : Nat) (b : Row → Bool) (hb : ∀ r, b r = true → MaskFree r)
    (rows : List Row) :
    rows.map (fun r => r.maskSum ρ S L x J) =
      rows.map (fun r => if b r then 0 else r.maskSum ρ S L x J) := by
  refine List.map_congr_left fun r _ => ?_
  cases h : b r
  · rfl
  · rw [if_pos rfl, maskSum_free ρ S L x r (hb r h) J]

/-! ## 6. Chunk D's block step at the record's test, with its value

The first chain runs the closing as `guardMark (K9.closing P)` under the driver's reply guard
(upstream `AtS.lean`, `guarded_step_of`: the step says yes for some record). Here the record behind
is named: `putRec t ⟨none, closeOut …, d2.st⟩` at `Guards` on the digest-free round views, so a
chunk's `StepOK` can name the state behind (the proof replays upstream's `guarded_step_of` with the
record fixed by `guards_of_base`). -/

section Step
open ProofFile.Honest.K10.YesFree
open VerifiableInference.Desc.First (S)

/-- The lifted block's decision is the kind's at the record, laid back. -/
theorem closing_decide {Cl : Type} (P : Par) (t : S) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) :
    (K9.closing (Cl := Cl) P).decide t rs gs =
      (((kind (Cl := Cl)) P).decide (K9.recOf t) rs gs).map (K9.putRec t) := rfl

/-- **Chunk D's block step, with the record behind.** Where `closeBaseB P (recOf t)` says yes and
`t` bears no mark, at every list of 2 + k rounds of the kind's shape and every list of columns, the
guarded member's step says yes, and the state behind is `putRec t` of the record `closeOut` names at
K10's `Guards` (on the rounds without their digests). -/
theorem guarded_step_base {P : Par} {t : S} (h : closeBaseB P (K9.recOf t) = true)
    (hm : t.failed = none) (ft : Nat) (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (hl : rs.length = 2 + P.k) (hs : ShapedAll rs) :
    ∃ G lay row m d2 sum eps ms,
      K10.Guards (K9.recOf t).owed (K9.recOf t).frame (K9.recOf t).st (entries P)
        (rs.map noDigest) G lay row m d2 sum eps ms ∧
      ((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply First.hearsReply).step ft t
        rs cols = .ok (K9.putRec t ⟨none, K10.closeOut (K9.recOf t).frame G lay row m d2.st sum eps ms,
          d2.st⟩, 0) := by
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, hg, hk⟩ :=
    guards_of_base (Cl := ProofFile.Cl) h (rs.map noDigest) [] (by rw [List.length_map, hl])
      (shapedAll_noDigest hs)
  refine ⟨G, lay, row, m, d2, sum, eps, ms, hg, ?_⟩
  generalize hr : (⟨none, K10.closeOut (K9.recOf t).frame G lay row m d2.st sum eps ms, d2.st⟩ :
    Rec) = r at hk ⊢
  have d0 : (K9.closing (Cl := ProofFile.Cl) P).decide t (rs.map noDigest) [] =
      .ok (K9.putRec t r) := by
    rw [closing_decide, hk]
    rfl
  have hk' : (K9.putRec t r).failed = none := (putRec_keeps t r).2.2.1.trans hm
  have dm : (ProofFile.guardMark (K9.closing P)).decide t (rs.map noDigest) [] =
      .ok (K9.putRec t r) := by
    show ((K9.closing (Cl := ProofFile.Cl) P).decide t (rs.map noDigest) []).bind _ = _
    rw [d0]
    show (match (K9.putRec t r).failed with
      | none => Except.ok (K9.putRec t r)
      | some m => .error ("marked: " ++ m)) = _
    rw [hk']
  have hsame : ProofFile.sameReply t (K9.putRec t r) = true := by
    unfold ProofFile.sameReply
    rw [(putRec_keeps t r).2.2.2.1]
    exact beq_self_eq_true _
  have d : ((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply First.hearsReply).decide t
      (rs.map noDigest) [] = .ok (K9.putRec t r) := by
    show (if First.hearsReply (ProofFile.guardMark (K9.closing P)).place then
        (ProofFile.guardMark (K9.closing P)).decide t (rs.map noDigest) [] else
      ((ProofFile.guardMark (K9.closing P)).decide t (rs.map noDigest) []).bind
        (seatSame ProofFile.sameReply t)) = _
    have hp : First.hearsReply (ProofFile.guardMark (K9.closing P)).place = false := rfl
    rw [hp, if_neg (by decide), dm]
    show seatSame ProofFile.sameReply t (K9.putRec t r) = _
    unfold seatSame
    rw [if_pos hsame]
  have g : groupsOf ft ((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply
      First.hearsReply).rounds (rs.map (·.drawn)) = [] := groups_nil ft (entries P) _
  have f : roundsFit ((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply
      First.hearsReply).rounds rs = true := rounds_fit (Cl := ProofFile.Cl) P rs hl hs
  unfold Block.step
  rw [f, g]
  show (((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply First.hearsReply).decide t
    (rs.map noDigest) []).bind _ = _
  rw [d]
  rfl

/-- **Chunk D's step, everything but the cells.** At the record's test, with no mark, at round
views `rB :: rR` of the kind's shape whose "BAT" round drew `t`: the guarded member's step says yes
with the record behind named, at K10's `Guards` on the digest-free views; the begun run; the batched
row at `x = E.ofTriple t` (`lay = input.layout`); BX-1's `Fits` and `MaskOk`; and, under the frame
invariant, `G.h = 0`. These are all the non-cell premises of `K10.k10_sound`, `K10.k10_mask` and
`OwnBatch.batch_of_chain`. -/
theorem stepD_premises {P : Par} {t : S} (h : closeBaseB P (K9.recOf t) = true)
    (hm : t.failed = none) (hW : K10Kind.WrittenGroups (K9.recOf t).frame) (ft : Nat)
    (rB : Fmt.RoundView) (rR : List Fmt.RoundView) (cols : List OpenedColumn)
    (hl : (rB :: rR).length = 2 + P.k) (hs : ShapedAll (rB :: rR)) (x : Fmt.Ext)
    (hx : rB.drawn.elems = [x]) :
    ∃ G lay row m d2 sum eps ms input d,
      K10.Guards (K9.recOf t).owed (K9.recOf t).frame (K9.recOf t).st (entries P)
        (noDigest rB :: rR.map noDigest) G lay row m d2 sum eps ms ∧
      ((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply First.hearsReply).step ft t
        (rB :: rR) cols = .ok (K9.putRec t ⟨none, K10.closeOut (K9.recOf t).frame G lay row m d2.st
          sum eps ms, d2.st⟩, 0) ∧
      Ground.beginRunP (onSt (K9.recOf t).st) (K9.recOf t).frame.group = some (input, d) ∧
      Own.batch d.st (K9.recOf t).frame.group input (E.ofTriple x) = some row ∧
      lay = input.layout ∧ OwnBatch.Fits d.st (K9.recOf t).frame.group input ∧
      OwnBatch.MaskOk d.st input ∧ G.h = 0 := by
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, hg, hstep⟩ := guarded_step_base h hm ft _ cols hl hs
  obtain ⟨input, d, hb, hF, hM⟩ := begin_of_base h
  obtain ⟨hrow, hlay⟩ := K10.guards_batch hg hb ⟨x, hx, rfl⟩
  exact ⟨G, lay, row, m, d2, sum, eps, ms, input, d, hg, hstep, hb, hrow, hlay, hF, hM,
    K10Kind.guards_h_zero hW hg⟩

end Step

/-! ## 7. Which of K10's batched rows have mask summands: the switch's rows have none

Upstream (`OnBytes/Iop/Cs.lean`, `Johnson/Desc/Own/SwitchRows.lean`, `OnBytes/Iop/Req.lean:97-101`):
a code switch lays its rows (`Own.swRows`: the carried claim `swCarried`, the kept members' old
sample rows `swOldSamples`, the generator rows `switchGenerators`) with summands on g's table
`W.restPart = T.rest.part` and on the new kept messages' **main** tables only. Every request group's
target has `rest.part = .main` (`reqGroupAt_rest_part`, by `rfl`). So **every row a first-chain
switch lays is mask-free** (`swRows_req_maskFree`): in K10's batch only the rows not laid by the
switch (K9's door row, the members' sample rows) have mask summands, and BX-1's `M J i` cells are
needed for those rows alone (`maskSums_free`). -/

section MaskFreeRows

theorem push_toList_mem {α : Type} {xs : Array α} {a b : α} (h : b ∈ (xs.push a).toList) :
    b ∈ xs.toList ∨ b = a := by
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at h
  exact h

theorem maskFree_empty : MaskFree ({} : Row) :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem MaskFree.add {r : Row} (h : MaskFree r) (o : Nat) {part : Part} (hp : part ≠ .mask)
    (v : Tensor) : MaskFree (r.add o part v) := by
  refine ⟨fun t ht => ?_, h.2.1, h.2.2⟩
  rcases push_toList_mem ht with ht | rfl
  · exact h.1 t ht
  · exact hp

theorem MaskFree.addForm {r : Row} (h : MaskFree r) (o : Nat) (c : Form) :
    MaskFree (r.addForm o c) := h

theorem MaskFree.addRun {r : Row} (h : MaskFree r) (o : Nat) {part : Part} (hp : part ≠ .mask)
    (first step : Nat) (c : Coeffs) : MaskFree (r.addRun o part first step c) := by
  refine ⟨h.1, h.2.1, fun w hw => ?_⟩
  rcases push_toList_mem hw with hw | rfl
  · exact h.2.2 w hw
  · exact hp

theorem MaskFree.addUnit {r : Row} (h : MaskFree r) (o : Nat) {part : Part} (hp : part ≠ .mask)
    (index : Nat) (coeff : E) : MaskFree (r.addUnit o part index coeff) := by
  refine ⟨h.1, fun u hu => ?_, h.2.2⟩
  rcases push_toList_mem hu with hu | rfl
  · exact h.2.1 u hu
  · exact hp

theorem MaskFree.with {r : Row} (h : MaskFree r) (k : RowKind) (t : E) :
    MaskFree { r with kind := k, target := t } := h

theorem MaskFree.restF {part : Part} (hp : part ≠ .mask) (g : Nat) (coeff : Array OnBytes.F) :
    ∀ (pieces : List SwitchPiece) (r : Row), MaskFree r →
      MaskFree (switchAddRestF r g part pieces coeff)
  | [], _, h => h
  | p :: ps, r, h => by
    unfold switchAddRestF
    rw [List.foldl_cons]
    exact MaskFree.restF hp g coeff ps _ (h.addRun g hp _ _ _)

theorem MaskFree.restE {part : Part} (hp : part ≠ .mask) (g : Nat) (coeff : Array E) :
    ∀ (pieces : List SwitchPiece) (r : Row), MaskFree r →
      MaskFree (switchAddRestE r g part pieces coeff)
  | [], _, h => h
  | p :: ps, r, h => by
    unfold switchAddRestE
    rw [List.foldl_cons]
    exact MaskFree.restE hp g coeff ps _ (h.addRun g hp _ _ _)

theorem MaskFree.kept {restPart : Part} (hp : restPart ≠ .mask) (anew g : Nat)
    (places : SwitchPlaces) (oldPadAt : Nat) (c : Form) :
    ∀ (pad : List (PadPlace × Nat)) (r : Row), MaskFree r →
      MaskFree (pad.foldl (fun r p =>
        let there := c.entry p.1.index
        (r.addUnit anew .main p.1.index (negE there)).addUnit g restPart
          (places.get (oldPadAt + p.2)) there) r)
  | [], _, h => h
  | p :: ps, r, h => by
    rw [List.foldl_cons]
    exact MaskFree.kept hp anew g places oldPadAt c ps _
      ((h.addUnit anew (by decide) _ _).addUnit g hp _ _)

theorem MaskFree.addKept {W : SwitchFrame} (hW : W.restPart ≠ .mask) {r : Row} (h : MaskFree r)
    (k : KeptPlace) (c : Form) : MaskFree (W.addKept r k c) :=
  MaskFree.kept hW _ _ _ _ c _ _ (h.addForm _ _)

/-- A fold in `Option` keeps a property that every step keeps. -/
theorem foldlM_keep {α β : Type} (Q : β → Prop) (f : β → α → Option β)
    (hf : ∀ b a b', Q b → f b a = some b' → Q b') :
    ∀ (l : List α) (b b' : β), Q b → l.foldlM f b = some b' → Q b'
  | [], b, b', hb, h => by
    simp only [List.foldlM_nil] at h
    cases h; exact hb
  | a :: l, b, b', hb, h => by
    rw [List.foldlM_cons] at h
    cases hfa : f b a with
    | none => rw [hfa] at h; cases h
    | some c =>
      rw [hfa] at h
      exact foldlM_keep Q f hf l c b' (hf b a c hb hfa) h

/-- Every member of a list that `mapM` returns in `Option` is an image of a member. -/
theorem mem_mapM {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → ∀ b ∈ l', ∃ a ∈ l, f a = some b
  | [], l', h, b, hb => by
    simp only [List.mapM_nil] at h
    cases h; simp at hb
  | a :: l, l', h, b, hb => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some c =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some cs =>
        simp [hfa, hl] at h
        subst h
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨a, List.mem_cons_self, hfa⟩
        · obtain ⟨a', ha', e⟩ := mem_mapM f l cs hl b hb
          exact ⟨a', List.mem_cons_of_mem a ha', e⟩

theorem swCarried_maskFree {W : SwitchFrame} (hW : W.restPart ≠ .mask) {old : SingleRows}
    {r : Row} (h : Own.swCarried W old = some r) : MaskFree r := by
  unfold Own.swCarried at h
  try dsimp only at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h]
  rw [← Array.foldlM_toList] at hb
  have hb' : MaskFree b := foldlM_keep MaskFree _ (fun r f r' hr hs => by
      obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.mp hs
      rw [← Option.some.inj hk]
      exact MaskFree.addKept hW hr k f.c) _ _ _ (maskFree_empty.addForm _ _) hb
  clear hb h
  refine MaskFree.with ?_ _ _
  generalize (List.range old.masks) = js
  induction js generalizing b with
  | nil => exact hb'
  | cons j js ih =>
    rw [List.foldl_cons]
    exact ih _ (MaskFree.restE hW _ _ _ _ hb')

theorem swOldSamples_maskFree {S : Statement} {W : SwitchFrame} (hW : W.restPart ≠ .mask)
    {rows : List Row} (h : Own.swOldSamples S W = some rows) : ∀ r ∈ rows, MaskFree r := by
  unfold Own.swOldSamples at h
  obtain ⟨lss, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  intro r hr
  obtain ⟨ls, hls, hr⟩ := List.mem_flatten.1 hr
  obtain ⟨k, -, hk⟩ := mem_mapM _ _ _ hm ls hls
  obtain ⟨sample, -, hs⟩ := mem_mapM _ _ _ hk r hr
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp hs
  rw [← Option.some.inj hc]
  exact MaskFree.with (MaskFree.addKept hW maskFree_empty k c) _ _

theorem switchGenerators_maskFree {W : SwitchFrame} (hW : W.restPart ≠ .mask) (old : SingleRows)
    (x : Nat) (sy : Nat → E) : ∀ r ∈ switchGenerators W old x sy, MaskFree r := by
  intro r hr
  unfold switchGenerators at hr
  try dsimp only at hr
  rcases List.mem_cons.1 hr with h | hr
  · rw [h]
    exact MaskFree.with (MaskFree.restF hW _ _ _ _ (maskFree_empty.addForm _ _)) _ _
  rcases List.mem_append.1 hr with hr | hr
  · -- the kept rows: every row the two folds cons is mask-free
    have key : ∀ {γ : Type} (ks : List γ) (step : List Row × Nat → γ → List Row × Nat),
        (∀ s k, (∀ r ∈ s.1, MaskFree r) → ∀ r ∈ (step s k).1, MaskFree r) →
        ∀ s : List Row × Nat, (∀ r ∈ s.1, MaskFree r) → ∀ r ∈ (ks.foldl step s).1, MaskFree r := by
      intro γ ks
      induction ks with
      | nil => intro step _ s hs; exact hs
      | cons k ks ih =>
        intro step hstep s hs
        rw [List.foldl_cons]
        exact ih step hstep _ (hstep s k hs)
    refine key _ _ (fun s k hs => key _ _ (fun s' b hs' => ?_) s hs) ([], 0)
      (fun r h => by simp at h) r (List.mem_reverse.1 hr)
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with h | hr
    · rw [h]
      exact MaskFree.with (MaskFree.restF hW _ _ _ _ (MaskFree.addKept hW maskFree_empty k _)) _ _
    · exact hs' r hr
  · obtain ⟨j, -, h⟩ := List.mem_map.1 hr
    rw [← h]
    refine MaskFree.with (MaskFree.restF hW _ _ _ _ ?_) _ _
    split
    · exact maskFree_empty.add _ hW _
    · exact MaskFree.restF hW _ _ _ _ maskFree_empty

/-- **Every row a code switch lays is mask-free** when its target's rest is on a main table. -/
theorem swRows_maskFree {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : Nat}
    {anew : Array Nat} {pos : Positions} {y : Array E} {rows : List Row}
    (hT : T.rest.part ≠ .mask) (h : Own.swRows S old T g anew pos y = some rows) :
    ∀ r ∈ rows, MaskFree r := by
  unfold Own.swRows at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨W, hWf, h⟩ := Option.bind_eq_some_iff.mp h
  have hW : W.restPart ≠ .mask := by
    unfold Own.swFrame at hWf
    try dsimp only at hWf
    obtain ⟨_, -, h1⟩ := Option.bind_eq_some_iff.mp hWf
    obtain ⟨_, -, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨_, -, h3⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨_, -, h4⟩ := Option.bind_eq_some_iff.mp h3
    rw [← Option.some.inj h4]
    exact hT
  obtain ⟨carried, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨samples, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gens, hg, h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h]
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact swCarried_maskFree hW hc
  rcases List.mem_append.1 hr with hr | hr
  · exact swOldSamples_maskFree hW hs r hr
  · obtain ⟨l, hl, hr⟩ := List.mem_flatten.1 hr
    obtain ⟨x, -, hx⟩ := mem_mapM _ _ _ hg l hl
    obtain ⟨_, -, hx⟩ := Option.bind_eq_some_iff.mp hx
    rw [← Option.some.inj hx] at hr
    exact switchGenerators_maskFree hW old x _ r hr

/-- Every request group's switch target has its rest on a main table (`Req.lean:100`). -/
theorem reqGroupAt_rest_part (s : Params.ReqShape) (l : Nat) (alive : List ReqAlive) :
    (reqGroupAt s l alive).1.target.rest.part = .main := rfl

theorem reqGroupsFrom_rest_part (s : Params.ReqShape) :
    ∀ (count l : Nat) (alive : List ReqAlive),
      ∀ G ∈ reqGroupsFrom s count l alive, G.target.rest.part = .main
  | 0, _, _, _, h => nomatch h
  | count + 1, l, alive, G, h => by
    rw [reqGroupsFrom] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact reqGroupAt_rest_part s l alive
    · exact reqGroupsFrom_rest_part s count (l + 1) _ G h

theorem reqGroups_rest_part {s : Params.ReqShape} {m : Nat} {G : ReqGroup}
    (hG : (reqGroups s)[m]? = some G) : G.target.rest.part = .main := by
  rw [reqGroups_eq] at hG
  exact reqGroupsFrom_rest_part s (s.link.length + 1) 0 [] G
    (by simpa using Array.mem_of_getElem? hG)

/-- **The first chain's switches lay mask-free rows only**: at a request group's target, every row
of `Own.swRows` (carried claim, kept members' old sample rows, generator rows) is mask-free. So in a
link's K10 batch, `M J i = 0` at every switch-made row; BX-1's mask cells are needed only at the
rows the switch does not lay. -/
theorem swRows_req_maskFree {s : Params.ReqShape} {m : Nat} {G : ReqGroup}
    (hG : (reqGroups s)[m]? = some G) {S : Statement} {old : SingleRows} {g : Nat}
    {anew : Array Nat} {pos : Positions} {y : Array E} {rows : List Row}
    (h : Own.swRows S old G.target g anew pos y = some rows) : ∀ r ∈ rows, MaskFree r :=
  swRows_maskFree (by rw [reqGroups_rest_part hG]; decide) h

end MaskFreeRows

/-! ## 8. The soundness side: the closing's decision from its iff (`Split.close_yes_split`)

Lead's standing rule (9 Nov): a chunk hypothesis is never discharged by a completeness lemma.
`guards_of_base`, `begin_of_base`, `premises_of_base`, `guarded_step_base`, `stepD_premises` above
go through `close_yes_of` (the completeness direction) and are **for the honest side only**. The
soundness side is upstream's iff `close_yes_split`: the decision says yes just if the rounds are
2 + k of the kind's shape, `closeShapeB P s` and `closeValsB s rs` (the batching returns at what
"BAT" drew and the row fits the fold). Both Bools are checks of chunk D's circuit. -/

section Split
open ProofFile.Honest.K10.YesFree
open VerifiableInference.Desc.First (S)

/-- **K10's guards from the two tests (soundness side).** -/
theorem guards_of_split {Cl : Type} {P : Par} {s : Rec} (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (hl : rs.length = 2 + P.k) (hs : ShapedAll rs)
    (h1 : closeShapeB P s = true) (h2 : closeValsB s rs = true) :
    ∃ G lay row m d2 sum eps ms,
      K10.Guards s.owed s.frame s.st (entries P) rs G lay row m d2 sum eps ms ∧
      ((kind (Cl := Cl)) P).decide s rs gs =
        .ok ⟨none, K10.closeOut s.frame G lay row m d2.st sum eps ms, d2.st⟩ := by
  obtain ⟨s', hs'⟩ := (close_yes_split (Cl := Cl) P s rs gs).2 ⟨hl, hs, h1, h2⟩
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, hg, rfl⟩ := (K10.kind_ok_iff P s s' rs gs).1 hs'
  exact ⟨G, lay, row, m, d2, sum, eps, ms, hg, hs'⟩

/-- **The guarded member's step from the kind's decision** (any record `r` it returns). -/
theorem guarded_step_of_decide {P : Par} {t : S} {r : Rec} (hm : t.failed = none) (ft : Nat)
    (rs : List Fmt.RoundView) (cols : List OpenedColumn) (hl : rs.length = 2 + P.k)
    (hs : ShapedAll rs)
    (hk : ((kind (Cl := ProofFile.Cl)) P).decide (K9.recOf t) (rs.map noDigest) [] = .ok r) :
    ((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply First.hearsReply).step ft t
      rs cols = .ok (K9.putRec t r, 0) := by
  have d0 : (K9.closing (Cl := ProofFile.Cl) P).decide t (rs.map noDigest) [] =
      .ok (K9.putRec t r) := by
    rw [closing_decide, hk]
    rfl
  have hk' : (K9.putRec t r).failed = none := (putRec_keeps t r).2.2.1.trans hm
  have dm : (ProofFile.guardMark (K9.closing P)).decide t (rs.map noDigest) [] =
      .ok (K9.putRec t r) := by
    show ((K9.closing (Cl := ProofFile.Cl) P).decide t (rs.map noDigest) []).bind _ = _
    rw [d0]
    show (match (K9.putRec t r).failed with
      | none => Except.ok (K9.putRec t r)
      | some m => .error ("marked: " ++ m)) = _
    rw [hk']
  have hsame : ProofFile.sameReply t (K9.putRec t r) = true := by
    unfold ProofFile.sameReply
    rw [(putRec_keeps t r).2.2.2.1]
    exact beq_self_eq_true _
  have d : ((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply First.hearsReply).decide t
      (rs.map noDigest) [] = .ok (K9.putRec t r) := by
    show (if First.hearsReply (ProofFile.guardMark (K9.closing P)).place then
        (ProofFile.guardMark (K9.closing P)).decide t (rs.map noDigest) [] else
      ((ProofFile.guardMark (K9.closing P)).decide t (rs.map noDigest) []).bind
        (seatSame ProofFile.sameReply t)) = _
    have hp : First.hearsReply (ProofFile.guardMark (K9.closing P)).place = false := rfl
    rw [hp, if_neg (by decide), dm]
    show seatSame ProofFile.sameReply t (K9.putRec t r) = _
    unfold seatSame
    rw [if_pos hsame]
  have g : groupsOf ft ((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply
      First.hearsReply).rounds (rs.map (·.drawn)) = [] := groups_nil ft (entries P) _
  have f : roundsFit ((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply
      First.hearsReply).rounds rs = true := rounds_fit (Cl := ProofFile.Cl) P rs hl hs
  unfold Block.step
  rw [f, g]
  show (((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply First.hearsReply).decide t
    (rs.map noDigest) []).bind _ = _
  rw [d]
  rfl

/-- **Chunk D's block step from the circuit's two checks (soundness side).** With no mark, at
round views of the kind's shape, where `closeShapeB P (recOf t)` and `closeValsB (recOf t)` on the
digest-free views say yes, the guarded member's step says yes, the state behind is
`putRec t ⟨none, closeOut …, d2.st⟩`, at K10's `Guards`. -/
theorem guarded_step_split {P : Par} {t : S} (hm : t.failed = none) (ft : Nat)
    (rs : List Fmt.RoundView) (cols : List OpenedColumn) (hl : rs.length = 2 + P.k)
    (hs : ShapedAll rs) (h1 : closeShapeB P (K9.recOf t) = true)
    (h2 : closeValsB (K9.recOf t) (rs.map noDigest) = true) :
    ∃ G lay row m d2 sum eps ms,
      K10.Guards (K9.recOf t).owed (K9.recOf t).frame (K9.recOf t).st (entries P)
        (rs.map noDigest) G lay row m d2 sum eps ms ∧
      ((ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply First.hearsReply).step ft t
        rs cols = .ok (K9.putRec t ⟨none, K10.closeOut (K9.recOf t).frame G lay row m d2.st sum eps ms,
          d2.st⟩, 0) := by
  obtain ⟨G, lay, row, m, d2, sum, eps, ms, hg, hk⟩ :=
    guards_of_split (Cl := ProofFile.Cl) (rs.map noDigest) [] (by rw [List.length_map, hl])
      (shapedAll_noDigest hs) h1 h2
  exact ⟨G, lay, row, m, d2, sum, eps, ms, hg, guarded_step_of_decide hm ft rs cols hl hs hk⟩

/-- **`Fits` and `MaskOk` from upstream's Bool tests on the group and its rows** (soundness side:
`groupOkB_iff`, `rowInB_iff`, BX-1's `fits_of_rowIn`). With the record's test on shapes and the two
in-order tests (each a candidate circuit check), the begun run exists and BX-1's `Fits` and `MaskOk`
hold at the begun statement. -/
theorem begin_of_inB {P : Par} {s : Rec} (h1 : closeShapeB P s = true) {D : BaseData}
    (hD : baseData s = some D) (hG : OnBytes.Means.groupOkB s.st D.G = true)
    (hr : (Slice.runRows s.st D.G).toList.all (OnBytes.Means.rowInB s.st D.G) = true) :
    ∃ input d, Ground.beginRunP (onSt s.st) s.frame.group = some (input, d) ∧
      OwnBatch.Fits d.st s.frame.group input ∧ OwnBatch.MaskOk d.st input := by
  obtain ⟨-, -, -, hthere⟩ := baseData_some hD
  have hsh : shapeAtB P s D = true := by
    unfold closeShapeB at h1; rw [hD] at h1; exact h1
  have hb : Ground.ok (Ground.beginRunL s.st s.frame.group) = true := by
    unfold shapeAtB at hsh
    simp only [Bool.and_eq_true] at hsh
    exact hsh.1.1.1.1.1.1.1.2
  have hOk := OnBytes.Means.groupOkB_iff.1 hG
  have hIn : ∀ r ∈ (Slice.runRows s.st D.G).toList, RowIn s.st D.G r :=
    fun r h => OnBytes.Means.rowInB_iff.1 (List.all_eq_true.1 hr r h)
  have hE := extends_begun s.st s.frame.group D.G
  have hG' := begun_group s.st s.frame.group D.G hthere
  have hOk' : GroupOk (D.S1 s) { D.G with inRun := true, rows := #[] } :=
    hOk.extends hE rfl rfl rfl rfl
  have eL := ProofFile.Honest.K10.YesFree.layoutOf_same hthere
  have hL' : (D.S1 s).layout s.frame.group = some (Own.layoutOf s.st D.G) := by
    show (Slice.begun s.st s.frame.group D.G).layout s.frame.group = _
    rw [layout_eq _ _ _ hG', eL,
      layoutOf_extends (G' := { D.G with inRun := true, rows := #[] }) hE hOk rfl rfl rfl rfl]
  have hr' : ∀ r ∈ (Slice.runRows s.st D.G).toList,
      RowIn (D.S1 s) { D.G with inRun := true, rows := #[] } r :=
    fun r h => RowIn.extends (G := D.G) hE (fun _ c => c) (hIn r h)
  have hbr : Ground.beginRunP (onSt s.st) s.frame.group =
      some (⟨Own.layoutOf s.st D.G, Slice.runRows s.st D.G⟩, { onSt s.st with st := D.S1 s }) := by
    unfold Ground.beginRunP
    have hb' : Ground.ok (Ground.beginRunL (onSt s.st).st s.frame.group) = true := hb
    have ht : (onSt s.st).st.groups[s.frame.group]? = some D.G := hthere
    rw [if_pos hb', ht]
    rfl
  refine ⟨_, _, hbr, OwnBatch.fits_of_rowIn hG' hL' hOk' hr', ?_⟩
  have F := layFacts hG' hL' hOk'
  exact ⟨(OnBytes.LayLaw.layout_blocksOk _ _ _ hL').2,
    fun r hr => ⟨(hr' r hr).fits, (hr' r hr).maskFits F⟩⟩

end Split

end FlashVerify.Lane.Batch.K10Seq
