import FlashVerify.Lane.Batch.K9Carry
import FlashVerify.Lane.Batch.K9Chunk

/-!
# Draw/adds/door on K9's full-state relation

The claims callback is run at the actual state behind the draw, before adding its result.
Its state effects are retained. There is no commuting of claim runs with additions.
The statements deliberately retain `Adds` and `OneOk`: their remaining word/equation/effect
circuit realizations are K9-C duties, not consequences of the carry relation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9CarrySteps

open FlashVerify.Contract
open FlashVerify.Serial
open VerifiableInference.Desc (Claim)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K9 (atS)

/-- Same elementary lens argument as upstream `Batch/Law/AtSLens.lean:26`; copied to avoid
bringing that file's much larger semantic closure into the component. -/
theorem read_set (s : S) (a : K9Seq.Part) (h : (atS.get? s).isSome = true) :
    ∃ q, atS.get? (atS.set s a) = some q ∧ q.F = a.F ∧ q.L = a.L ∧ q.d.st = a.d.st := by
  obtain ⟨st, book, roots, rowsOwed, failed, check, out, here, req⟩ := s
  cases here with
  | lay x => exact ⟨_, rfl, rfl, rfl, rfl⟩
  | att x => exact ⟨_, rfl, rfl, rfl, rfl⟩
  | head x =>
    by_cases ho : x.opened = true
    · cases hs : x.slot with
      | none => simp [atS, S.link?, S.fork?, S.tl?, VerifiableInference.Desc.K9.usedOf, ho, hs] at h
      | some n => simp [atS, S.putLink, S.putFork, S.link?, S.fork?, S.tl?,
          VerifiableInference.Desc.K9.usedOf, ho, hs]
    · simp [atS, S.link?, ho] at h
  | between => simp [atS, S.link?] at h
  | fin x => simp [atS, S.link?] at h
  | mem x => simp [atS, S.link?] at h

theorem adds_decide (p : VerifiableInference.Desc.K9.Where) (piece : ℕ) (what : String)
    (claims : S → Except String (List Claim × S)) {s t : S} {a b : K9Seq.Part}
    {cs : List Claim} {g : OnBytes.Model.Fork}
    (ha : atS.get? s = some a) (hh : a.L.handed = true)
    (hc : claims s = .ok (cs, t)) (hb : atS.get? t = some b)
    (hg : K9AddRows.Adds b.F cs g) :
    (VerifiableInference.Desc.K9.adds (Cl := Claim) atS p piece what claims).decide s [] [] =
      .ok (atS.set t { b with F := g }) := by
  have hadd := K9AddRows.adds_sound hg
  simp only [VerifiableInference.Desc.K9.adds, VerifiableInference.Desc.K9.Lens.part,
    ha, hb, VerifiableInference.Desc.K9.there, VerifiableInference.Desc.K9.need,
    hh, hc, hadd, bind, Except.bind, pure, Except.pure, ↓reduceIte]

/-- The real batching block at `First.S`, not a projection-only step. `hc` is a duty of the
claim-producing lanes (including the K8 bypass splice); `hg` retains K9's word-update duty.
`ht` is their frame fact: claim production keeps 4.4's rest. -/
theorem batch_step (p : VerifiableInference.Desc.K9.Where) (ft : ℕ)
    {s : S} {a : K9Seq.Part} (ha : atS.get? s = some a)
    (i : K9Batch.DrawIn (F P)) (o : K9Batch.DrawCells (F P))
    (hr : K9Batch.Rel i.st a) (hs : K9Batch.Spec p.rows i o)
    (claims : S → Except String (List Claim × S)) {t : S} {b : K9Seq.Part}
    {cs : List Claim} {g : OnBytes.Model.Fork}
    (hc : claims (atS.set s (K9Batch.drawPart p.rows (K9Batch.eOf i.chi) a)) = .ok (cs, t))
    (hb : atS.get? t = some b) (hg : K9AddRows.Adds b.F cs g)
    (ht : firstRest t = firstRest s) :
    blockStep ft (VerifiableInference.Desc.K9.batch atS p claims) s ([K9Batch.viewOf i.chi], []) =
      some (atS.set t { b with F := g }) ∧
      firstRest (atS.set t { b with F := g }) = firstRest s := by
  refine ⟨?_, (K9Carry.set_rest t _).trans ht⟩
  apply (K9Batch.batch_step atS p ft ha hr hs claims).2
  obtain ⟨q, hq, -, hL, -⟩ := read_set s (K9Batch.drawPart p.rows (K9Batch.eOf i.chi) a)
    (by simp [ha])
  exact adds_decide p p.piece "the segment's" claims hq (by rw [hL]; rfl) hc hb hg

/-- The real roundless door and its unchanged serialized rest. `OneOk` still includes the
equation/asRow/addRowP circuit duties; this theorem never derives them from honest acceptance. -/
theorem door_step (p : VerifiableInference.Desc.K9.Where) (ft : ℕ)
    {s : S} {a : K9Seq.Part} (ha : atS.get? s = some a)
    (q : VerifiableInference.Desc.K9.Equation × OnBytes.Model.Fork)
    (d : VerifiableInference.Desc.K9.St Unit) (h : K9One.OneOk a q d) :
    blockStep ft (VerifiableInference.Desc.K9.oneEquation (Cl := Claim) atS p) s ([], []) =
      some (atS.set s { a with owed := none, F := q.2, d := d }) ∧
      firstRest (atS.set s { a with owed := none, F := q.2, d := d }) = firstRest s := by
  refine ⟨?_, K9Carry.set_rest s _⟩
  have hap : atS.part s = .ok a := by
    simp [VerifiableInference.Desc.K9.Lens.part, ha, VerifiableInference.Desc.K9.there]
  have hd := (K9One.oneEquation_ok_iff atS p s
    (atS.set s { a with owed := none, F := q.2, d := d }) [] []).2
      ⟨a, q, d, hap, h, rfl⟩
  rw [K9One.oneEquation_blockStep, ← K9One.oneEquation_decide atS p s [] [], hd]
  rfl

/-- Base-relation transport for any of the above transitions, with the output's full core
checked by the enclosing row. The log is copied, without an additional hash call. -/
theorem base_transport (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → FirstCore)
    {x : (FirstBlockRel CC absCore).Cells (F P)} {s s' : S}
    (hr : (FirstBlockRel CC absCore).rel.Rel x s) (hf : firstRest s' = firstRest s)
    (c : CC (F P)) (hc : absCore c = firstCore s') :
    (FirstBlockRel CC absCore).rel.Rel (c, x.2) s' :=
  wholeRel_frame CC absCore firstParting hr hf c hc

end FlashVerify.Lane.Batch.K9CarrySteps
