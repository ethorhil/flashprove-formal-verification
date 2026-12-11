import FlashVerify.Lane.Batch.K10
import FlashVerify.Lane.Prep.KindShapes
import FlashVerify.Lane.Prep.MaskRows
import Johnson.Desc.ProofFile.Honest.K10.Slot.Written

/-!
# K10-2: K10's kind and its 25 written instances (D-L)

Upstream (read-only, pinned `9e2bdd8f`): `Johnson/Desc/First/Close/Kind.lean` (`Par`, `entries`,
`kind`), `Johnson/Desc/ProofFile/Honest/K10/Slot/Written.lean` (`writtenPar`, `writtenClosings`: the
25 closings spelled; upstream's own `closings_written`/`groups_written` hold them against the written
first chain and the written request's groups).

**What is tied here, by `rfl`/`decide` (census-style).**
* `census_tie`: the 25 written closings, run through upstream's `kind`, give exactly the K10 rows
  of our written census `Census.proofFirst` (place, number of rounds, trees in front), in order.
* `pars_length`: 25, from `census_tie` and `MaskRows.written_k10_count`.
* `pars_closed`: instance l is `parAt l`: link l, piece 11 (13 at l = 24), k = 8 at even l and 7 at
  odd l, h = 0, the trees 0 .. 3l+3 in front, the batched rows 6 / 3295 / 1324 / 1322.
* `pars_rounds`: the rounds number 10·13 + 9·12 = 238 (the proof arm of `Kinds.proof_K10`).
* `pars_plan`: each instance passes the kind's own plan test (1 ≤ k, h ≤ k), has `Par.h = 0`, and
  k ∈ {7, 8}. This is the closing's PARAMETER h. It does NOT discharge `K10.k10_mask`'s premise
  `hh : G.h = 0`: that is `ReqGroup.h` of the frame's group `f.groups[f.link]` (`K10.Guards`).
* `guards_h_zero`: that premise, from `Guards` and the named frame invariant `WrittenGroups f`
  (the frame stands on the written request `ReqLit.shapeFull` and its groups are
  `reqGroups f.shape`), by `MaskRows.written_link_mask_shape` (every written link group has h = 0).
  K10-C owns `WrittenGroups` for the live frame (it is a frame invariant, not proved here).
* `inst_shape`: at each instance, the kind has 2 + k rounds (`K10.kind_rounds`), its entries number
  k + 2 (`Kinds.k10_rounds`), no claims and no after-checks (`Kinds.k10_bare`), it sits on chain 1
  (`MaskRows.k10_chain`), opens nothing, and its trees in front are `(1, n)`, n < 3l + 4.
* `inst_ok_iff`: at each instance, `K10.kind_ok_iff` (the block says yes iff the guards hold and
  the new record is `closeOut`).

Not here: that a live description has these blocks (upstream's `PlanAlike WP F`, Written.lean), the
chunk kind (K10-C), and the work bits (0 in `writtenPar`; the round-parameters JSON shows 1 at
the entries, a discovery fact, not used).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10Kind

open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open ProofFile.Honest.K10.Slot (writtenPar writtenClosings)

/-- The 25 written closings, upstream's spelling. -/
abbrev pars : List Par := writtenClosings

/-- The census row of a K10 block: its place, its number of rounds, its trees in front. -/
def row (P : Par) : Place × Nat × List (Nat × Nat) :=
  ((kind (Cl := Unit) P).place, (kind (Cl := Unit) P).rounds.length, (kind (Cl := Unit) P).before)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The written closings are the census's K10 rows**, in order. -/
theorem census_tie :
    pars.map row = Census.proofFirst.filter (fun r => r.1.kind == .K10) := by decide +kernel

/-- **25 instances**, from the census count (`MaskRows.written_k10_count`). -/
theorem pars_length : pars.length = 25 := by
  have h := congrArg List.length census_tie
  rw [List.length_map] at h
  rw [h]
  exact FlashVerify.Lane.Prep.MaskRows.written_k10_count

/-- Instance l in closed form. -/
def parAt (l : Nat) : Par :=
  writtenPar l (if l = 24 then 13 else 11) (if l % 2 = 1 then 7 else 8)
    (if l = 24 then 1322 else if l % 2 = 1 then 3295 else if l = 0 then 6 else 1324) (3 * l + 4)

/-- **The 25 instances, closed form.** -/
theorem pars_closed : pars = (List.range 25).map parAt := by decide

theorem pars_get (l : Nat) (hl : l < 25) : pars[l]? = some (parAt l) := by
  rw [pars_closed, List.getElem?_map, List.getElem?_range hl]
  rfl

/-- **The rounds**: 238 in all, 13 closings of 10 and 12 of 9. -/
theorem pars_rounds :
    (pars.map fun P => (kind (Cl := Unit) P).rounds.length).sum = 238 ∧
    (pars.filter fun P => P.k = 8).length = 13 ∧ (pars.filter fun P => P.k = 7).length = 12 := by
  decide

/-- **Each instance passes the kind's plan test, has `Par.h = 0` and k ∈ {7, 8}.** `Par.h` is the
closing's parameter; `K10.k10_mask` needs `ReqGroup.h = 0` of the frame's group instead
(`guards_h_zero`). -/
theorem pars_plan : ∀ P ∈ pars,
    (kind (Cl := Unit) P).planOk = true ∧ P.h = 0 ∧ (P.k = 7 ∨ P.k = 8) := by
  decide

/-- The trees in front of instance P are 0 .. 3·link + 3. -/
theorem pars_sent : ∀ P ∈ pars, P.sent = List.range (3 * P.link + 4) := by decide

/-- **The kind's shape at each instance**, by the KindShapes / MaskRows facts. -/
theorem inst_shape {Cl : Type} (P : Par) (hP : P ∈ pars) :
    (kind (Cl := Cl) P).rounds.length = 2 + P.k ∧
    (entries P).length = P.k + 2 ∧
    (kind (Cl := Unit) P).claims = [] ∧ (kind (Cl := Unit) P).after = [] ∧
    (kind (Cl := Unit) P).place = ⟨1, some P.link, P.piece, .K10⟩ ∧
    (kind (Cl := Unit) P).place.chain = 1 ∧
    (kind (Cl := Cl) P).oracles = (entries P).map (fun _ => []) ∧
    (kind (Cl := Cl) P).before = (List.range (3 * P.link + 4)).map (fun n => (1, n)) := by
  refine ⟨K10.kind_rounds P, FlashVerify.Lane.Prep.Kinds.k10_rounds P,
    (FlashVerify.Lane.Prep.Kinds.k10_bare P).1, (FlashVerify.Lane.Prep.Kinds.k10_bare P).2, rfl,
    FlashVerify.Lane.Prep.MaskRows.k10_chain P, rfl, ?_⟩
  show P.sent.map _ = _
  rw [pars_sent P hP]

/-- **K10's decision at each instance**: `K10.kind_ok_iff` there. -/
theorem inst_ok_iff {Cl : Type} (P : Par) (_hP : P ∈ pars) (s s' : Rec)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) :
    ((kind (Cl := Cl)) P).decide s rs gs = .ok s' ↔
      ∃ G lay row m d2 sum eps ms,
        K10.Guards s.owed s.frame s.st (entries P) rs G lay row m d2 sum eps ms ∧
        s' = ⟨none, K10.closeOut s.frame G lay row m d2.st sum eps ms, d2.st⟩ :=
  K10.kind_ok_iff P s s' rs gs

/-! ## `k10_mask`'s premise `G.h = 0`, under a named frame invariant -/

section Frame
open OnBytes

/-- **The frame invariant** (a hypothesis here; K10-C owns it for the live frame): the frame stands
on the written full-size request, and its groups are the request's own, `reqGroups` of its shape. -/
def WrittenGroups (f : ReqFrame) : Prop :=
  f.shape = ReqLit.shapeFull ∧ f.groups = reqGroups f.shape

/-- Under `WrittenGroups`, the group at the present link has `ReqGroup.h = 0`
(`MaskRows.written_link_mask_shape`). -/
theorem group_h_zero {f : ReqFrame} {G : ReqGroup} (hf : WrittenGroups f)
    (hG : f.groups[f.link]? = some G) : G.h = 0 := by
  have hall := (FlashVerify.Lane.Prep.MaskRows.written_link_mask_shape).2.2.1
  rw [List.all_eq_true] at hall
  rw [hf.2, hf.1] at hG
  have hm : G ∈ (reqGroups ReqLit.shapeFull).toList :=
    Array.mem_toList_iff.2 (Array.mem_of_getElem? hG)
  simpa using hall G hm

/-- **`K10.k10_mask`'s premise `hh : G.h = 0`**: from `Guards` (`K10.group`:
`f.groups[f.link]? = some G`) and the frame invariant `WrittenGroups f`. -/
theorem guards_h_zero {owed : Option Nat} {f : ReqFrame} {S : Statement} {es : List Fmt.Entry}
    {rs : List Fmt.RoundView} {G : ReqGroup} {lay : GroupLayout} {row : GroupRow} {m : Nat}
    {d2 : _root_.Desc.Plain.DState Unit} {sum eps : E} {ms : List (E × E × E)}
    (hf : WrittenGroups f) (hg : K10.Guards owed f S es rs G lay row m d2 sum eps ms) : G.h = 0 :=
  group_h_zero hf hg.2.2.1

end Frame

end FlashVerify.Lane.Batch.K10Kind
