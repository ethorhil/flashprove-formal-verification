import FlashVerify.Lane.Batch.K9Sums
import Johnson.Desc.First.Batch.TestsAtSLaw
import Johnson.Desc.First.Batch.Shape.TestsNamed
import Johnson.Desc.ProofFile.Lot.K9

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K9 `Link.tests` at a layers or an attention link (a port of Head's `tests_ok`)

`ProofFile.k9Tests Z l = (testsWhere Z.p.X l 0).map testsText`. At a `.layers` or `.attention`
segment `countsAt` gives two tests (`claims-counted`, `tables-held`); the head's two extra tests
do not appear. So the segment test passes from facts about the RECORD FIELDS only (no cell layout):

* `testsText_ok`: the core lemma. `s.fork? = some F`, `s.tl? = some tl`, `s.funs? = some funs`,
  `mergeOf s = m`, `F.nClaim = nLin`, `tl.funsHeld funs` (`closedList_eq`: `tablesHeld` by `rfl`; the
  same hypothesis as `K8Claims.equations_of_head`'s `hheld`), and the free slot (Batch's `K9Sums.freeSlot_read_iff`):
  the first `filled` words of `F.LS` are `okE`, and each reads 0 exactly at the merge's slot.
* `tests_ok_layers` / `tests_ok_attention`: resolve `testsWhere` for the sort and apply it.
  Plan side conditions (the link is not the head; `l % step = 0` resp. not; `G`/`A` has the
  entry) are explicit hypotheses.
-/

namespace FlashVerify.Lane.Lookup.K9LinkTests

open OnBytes OnBytes.Model
open OnBytes.Slice (readV)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K9

/-- **The core**: the segment test passes at a layers/attention sort, from field-level facts. -/
theorem testsText_ok {k : SegSort} {nLin : ℕ} {tw : TWhere} (hk : k ≠ .head) {s : S} {F : Fork}
    {tl : HTailF2} {funs : Array HFun} {m : Option ℕ}
    (hF : s.fork? = some F) (hT : s.tl? = some tl) (hfuns : s.funs? = some funs)
    (hM : mergeOf s = m)
    (hnc : F.nClaim = nLin) (hheld : tl.funsHeld funs = true)
    (hok : ∀ j < tw.filled, okE (F.LS.getD j zeroE) = true)
    (hfree : ∀ j < tw.filled, (readV F.LS j = 0 ↔ m = some j)) :
    Shape.testsText (k, nLin, tw) s = .ok () := by
  have hf : freeSlot tw.filled m F = .ok () := by
    rw [FlashVerify.Lane.Batch.K9Sums.freeSlot_read_iff _ _ _ hok]
    exact hfree
  have hc : (F.nClaim == nLin) = true := by simp [hnc]
  have hth : tablesHeld s = true := by
    unfold tablesHeld
    rw [hT, hfuns]
    exact (closedList_eq tl funs).trans hheld
  unfold Shape.testsText
  simp only [tAtS, hF, hT, hM, there, bind, Except.bind, Option.bind, pure, hf]
  cases k
  · simp [countsHold, countsAt, claimsCounted, need, hF, hc, hth]
    rfl
  · simp [countsHold, countsAt, claimsCounted, need, hF, hc, hth]
    rfl
  · exact absurd rfl hk

/-- **A layers link** (`Z.p.X.G[l / step] = hp`, `l` a multiple of `step`, not the head): the link's
tests pass at a record `s` open at a layers segment `a`. The merge slot is `a.own`'s end value. -/
theorem tests_ok_layers (Z : ProofFile.Pub) {l : ℕ} {hp : _}
    (hG : Z.p.X.G[l / (if Z.p.X.p4 then 2 else 1)]? = some hp)
    (hnh : (l == (if Z.p.X.p4 then 2 else 1) * Z.p.X.NGr) = false)
    (hmod : (l % (if Z.p.X.p4 then 2 else 1) == 0) = true)
    {s : S} {a : _} (ha : s.here = .lay a) {o : _} (ho : a.own = some o)
    (hnc : a.F.nClaim = hp.nLin) (hheld : a.tl.funsHeld o.funs = true)
    (hok : ∀ j < hp.used, okE (a.F.LS.getD j zeroE) = true)
    (hfree : ∀ j < hp.used, (readV a.F.LS j = 0 ↔ a.own.map (·.wo.sFv) = some j)) :
    ∃ f, ProofFile.k9Tests Z l = some f ∧ f s = .ok () := by
  have hw : testsWhere Z.p.X l 0 =
      some (.layers, hp.nLin, ⟨1, l, 0, hp.used, hp.nU⟩) := by
    unfold testsWhere
    dsimp only
    rw [if_neg (show ¬ ((l == (if Z.p.X.p4 then 2 else 1) * Z.p.X.NGr) = true) by rw [hnh]; simp),
      if_pos hmod, hG]
    rfl
  refine ⟨_, by unfold ProofFile.k9Tests; rw [hw]; rfl, ?_⟩
  exact testsText_ok (by decide) (F := a.F) (tl := a.tl) (funs := o.funs)
    (m := a.own.map (·.wo.sFv)) (by simp [S.fork?, ha]) (by simp [S.tl?, ha])
    (by simp [S.funs?, ha, ho]) (by simp [mergeOf, ha]) hnc hheld hok hfree

/-- **An attention link** (`Z.p.X.A[l / step] = a'`, not the head, `l` not a multiple of `step`):
the link's tests pass at a record `s` open at an attention segment `a`. There is no merge slot, so
every filled slot is nonzero. -/
theorem tests_ok_attention (Z : ProofFile.Pub) {l : ℕ} {ap : _}
    (hA : Z.p.X.A[l / (if Z.p.X.p4 then 2 else 1)]? = some ap)
    (hnh : (l == (if Z.p.X.p4 then 2 else 1) * Z.p.X.NGr) = false)
    (hmod : (l % (if Z.p.X.p4 then 2 else 1) == 0) = false)
    {s : S} {a : _} (ha : s.here = .att a) {t : _} (ht : a.t = some t)
    (hnc : a.F.nClaim = ap.nLin) (hheld : a.tl.funsHeld t.funs = true)
    (hok : ∀ j < ap.nMsg, okE (a.F.LS.getD j zeroE) = true)
    (hfree : ∀ j < ap.nMsg, readV a.F.LS j ≠ 0) :
    ∃ f, ProofFile.k9Tests Z l = some f ∧ f s = .ok () := by
  have hw : testsWhere Z.p.X l 0 =
      some (.attention, ap.nLin, ⟨1, l, 0, ap.nMsg, ap.seam.nU⟩) := by
    unfold testsWhere
    dsimp only
    rw [if_neg (show ¬ ((l == (if Z.p.X.p4 then 2 else 1) * Z.p.X.NGr) = true) by rw [hnh]; simp),
      if_neg (show ¬ ((l % (if Z.p.X.p4 then 2 else 1) == 0) = true) by rw [hmod]; simp), hA]
    rfl
  refine ⟨_, by unfold ProofFile.k9Tests; rw [hw]; rfl, ?_⟩
  exact testsText_ok (by decide) (F := a.F) (tl := a.tl) (funs := t.funs) (m := none)
    (by simp [S.fork?, ha]) (by simp [S.tl?, ha]) (by simp [S.funs?, ha, ht])
    (by simp [mergeOf, ha]) hnc hheld hok
    (fun j hj => by simpa using hfree j hj)

end FlashVerify.Lane.Lookup.K9LinkTests
