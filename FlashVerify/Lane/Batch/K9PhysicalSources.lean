import FlashVerify.Lane.Batch.K9NestedWords

/-! Concrete exact-word source views for the nested update rows. These are read-only views
of the full input state, using K9SourceViews' authenticated `other := id` reader. No source
log is forwarded to a changed state. The enclosing source producer/log opener remains required.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9PhysicalSources

open FlashVerify.Contract FlashVerify.Serial
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K9 (atS)
open OnBytes.Model
open OnBytes (E)
open K9WordRows K9NestedWords

abbrev Source := Array E × Nat × E

def decode {n : Nat} (x : UpdateIn n (F P)) : Option Source :=
  some (words x.words, x.address.val, K9Batch.eOf x.coefficient)

def inPart (view : Fork → Option Source) (s : S) : Option Source := do
  let p ← atS.get? s
  view p.F

def slot (a : Nat × E) (f : Fork) : Option Source := some (f.LS, a.1, a.2)

def entry (a : Ent) (f : Fork) : Option Source := do
  let r ← K9Sums.rowOf f.trees a.tree a.row
  pure (r.L, a.idx - r.L0, a.coef)

def run (a : Run2) (i : Nat) (f : Fork) : Option Source := do
  let r ← K9Sums.rowOf f.trees a.tree a.row
  pure (r.L, a.first - r.L0 + i, a.w.getD (a.w0 + i) OnBytes.zeroE)

def marks (f : Fork) : Option Source :=
  some (f.kapMapF.map K9WordEffects.markWord, f.nClaim, OnBytes.oneE)

def constantDecode (x : CellIn (F P)) : Option (E × E) :=
  some (K9Batch.eOf x.old, K9Batch.eOf x.coefficient)

def constantView (cl : VerifiableInference.Desc.Claim) (s : S) : Option (E × E) :=
  (atS.get? s).map fun p => (p.F.c0, cl.form.const)

def thetaDecode (x : E3.Ext (F P)) : Option E := some (K9Batch.eOf x)

def thetaView (s : S) : Option E := (atS.get? s).map fun p => p.F.theta

variable (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → FirstCore)

abbrev rel (n : Nat) (view : Fork → Option Source) :=
  K9SourceViews.sourceRel CC absCore (UpdateIn n) decode (inPart view)

abbrev constantRel (cl : VerifiableInference.Desc.Claim) :=
  K9SourceViews.sourceRel CC absCore CellIn constantDecode (constantView cl)

abbrev thetaRel := K9SourceViews.sourceRel CC absCore E3.Ext thetaDecode thetaView

theorem constant_source {cl : VerifiableInference.Desc.Claim}
    {x : (constantRel CC absCore cl).Cells (F P)} {s : S} {p : K9Seq.Part}
    {o : CellIn (F P)} {d : ProverData (F P)}
    (hr : (constantRel CC absCore cl).Rel x s) (hp : atS.get? s = some p)
    (hs : (K9SourceViews.readC CC absCore CellIn).Spec x o d) :
    K9Batch.eOf o.old = p.F.c0 ∧ K9Batch.eOf o.coefficient = cl.form.const := by
  have h := K9SourceViews.binding CC absCore hr hs
  simpa only [constantDecode, constantView, hp, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] using h

theorem theta_source {x : (thetaRel CC absCore).Cells (F P)} {s : S} {p : K9Seq.Part}
    {o : E3.Ext (F P)} {d : ProverData (F P)}
    (hr : (thetaRel CC absCore).Rel x s) (hp : atS.get? s = some p)
    (hs : (K9SourceViews.readC CC absCore E3.Ext).Spec x o d) :
    E3.toE o = OnBytes.Slice.readE p.F.theta := by
  have h := K9SourceViews.binding CC absCore hr hs
  have he : K9Batch.eOf o = p.F.theta := by
    simpa only [thetaDecode, thetaView, hp, Option.map_some, Option.some.injEq] using h
  rw [← he, read_eOf]

/-- Reads exactly n old words, one address and one coefficient (3n+4 cells).
The three weight cells in UpdateIn are checked separately by the power/factor chain. -/
theorem binding {n : Nat} {view : Fork → Option Source}
    {x : (rel CC absCore n view).Cells (F P)} {s : S} {p : K9Seq.Part}
    {o : UpdateIn n (F P)} {d : ProverData (F P)}
    (hr : (rel CC absCore n view).Rel x s) (hp : atS.get? s = some p)
    (hs : (K9SourceViews.readC CC absCore (UpdateIn n)).Spec x o d) :
    view p.F = some (words o.words, o.address.val, K9Batch.eOf o.coefficient) := by
  have h := K9SourceViews.binding CC absCore hr hs
  simpa only [decode, inPart, hp, Option.bind_some] using h.symm

theorem slot_source {n : Nat} {a : Nat × E}
    {x : (rel CC absCore n (slot a)).Cells (F P)} {s : S} {p : K9Seq.Part}
    {o : UpdateIn n (F P)} {d : ProverData (F P)}
    (hr : (rel CC absCore n (slot a)).Rel x s) (hp : atS.get? s = some p)
    (hs : (K9SourceViews.readC CC absCore (UpdateIn n)).Spec x o d) :
    words o.words = p.F.LS ∧ o.address.val = a.1 ∧ K9Batch.eOf o.coefficient = a.2 := by
  have h := binding CC absCore hr hp hs
  simpa only [slot, Option.some.injEq, Prod.mk.injEq] using h.symm

theorem entry_source {n : Nat} {a : Ent}
    {x : (rel CC absCore n (entry a)).Cells (F P)} {s : S} {p : K9Seq.Part}
    {o : UpdateIn n (F P)} {d : ProverData (F P)}
    (hr : (rel CC absCore n (entry a)).Rel x s) (hp : atS.get? s = some p)
    (hs : (K9SourceViews.readC CC absCore (UpdateIn n)).Spec x o d) :
    ∃ r, K9Sums.rowOf p.F.trees a.tree a.row = some r ∧
      words o.words = r.L ∧ o.address.val = a.idx - r.L0 ∧ K9Batch.eOf o.coefficient = a.coef := by
  have h := binding CC absCore hr hp hs
  unfold entry at h
  cases he : K9Sums.rowOf p.F.trees a.tree a.row with
  | none => simp [he] at h
  | some r =>
    refine ⟨r, rfl, ?_⟩
    simpa [he] using h.symm

theorem run_source {n : Nat} {a : Run2} {i : Nat}
    {x : (rel CC absCore n (run a i)).Cells (F P)} {s : S} {p : K9Seq.Part}
    {o : UpdateIn n (F P)} {d : ProverData (F P)}
    (hr : (rel CC absCore n (run a i)).Rel x s) (hp : atS.get? s = some p)
    (hs : (K9SourceViews.readC CC absCore (UpdateIn n)).Spec x o d) :
    ∃ r, K9Sums.rowOf p.F.trees a.tree a.row = some r ∧
      words o.words = r.L ∧ o.address.val = a.first - r.L0 + i ∧
        K9Batch.eOf o.coefficient = a.w.getD (a.w0 + i) OnBytes.zeroE := by
  have h := binding CC absCore hr hp hs
  unfold run at h
  cases he : K9Sums.rowOf p.F.trees a.tree a.row with
  | none => simp [he] at h
  | some r =>
    refine ⟨r, rfl, ?_⟩
    simpa [he] using h.symm

theorem marks_source {n : Nat}
    {x : (rel CC absCore n marks).Cells (F P)} {s : S} {p : K9Seq.Part}
    {o : UpdateIn n (F P)} {d : ProverData (F P)}
    (hr : (rel CC absCore n marks).Rel x s) (hp : atS.get? s = some p)
    (hs : (K9SourceViews.readC CC absCore (UpdateIn n)).Spec x o d) :
    words o.words = p.F.kapMapF.map K9WordEffects.markWord ∧
      o.address.val = p.F.nClaim ∧ K9Batch.eOf o.coefficient = OnBytes.oneE := by
  have h := binding CC absCore hr hp hs
  simpa only [marks, Option.some.injEq, Prod.mk.injEq] using h.symm

/-- The authenticated reader and physical update Spec compose without an old-word,
address or coefficient equality premise. The weight comes from the checked power/factor row. -/
theorem update_of_read {n : Nat} (hn : n ≤ P) {view : Fork → Option Source}
    {x : (rel CC absCore n view).Cells (F P)} {s : S} {p : K9Seq.Part}
    {input : UpdateIn n (F P)} {output : Vector (E3.Ext (F P)) n}
    {d : ProverData (F P)} {old : Array E} {address : Nat} {coefficient weight : E}
    (hr : (rel CC absCore n view).Rel x s) (hp : atS.get? s = some p)
    (hs : (K9SourceViews.readC CC absCore (UpdateIn n)).Spec x input d)
    (hv : view p.F = some (old, address, coefficient))
    (hw : K9Batch.eOf input.weight = weight) (hu : UpdateSpec input output) :
    words output = old.modify address (fun v => OnBytes.addE v (OnBytes.mulE weight coefficient)) := by
  have hb := binding CC absCore hr hp hs
  rw [hv] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  rw [update_words hn hu, ← hb.1, ← hb.2.1, hw, ← hb.2.2]

theorem source_size (n : Nat) (view : Fork → Option Source) :
    ProvableType.size (rel CC absCore n view).Cells = ProvableType.size CC + 63 + 3 * n := by
  rw [K9SourceViews.source_size]
  change ProvableType.size CC + 56 + (1 + (n * 3 + (3 + (3 + 0)))) = _
  omega

end FlashVerify.Lane.Batch.K9PhysicalSources
