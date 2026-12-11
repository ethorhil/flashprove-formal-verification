import FlashVerify.Lane.Prox.K12Base
import FlashVerify.Lane.Prox.RecordSum
import FlashVerify.Contract.Blob

/-!
# K12-BV: BASE consumes the settled value (contract 17)

`partials[j]` is one settle output, not a Form or a replay history. BASE adds
these blocks and its internal contribution, and binds the result to the input
of K12-7's arithmetic. `SettleSpec` is owned by K12-ST; `ShapeLemma` by K12-6S.
Neither is a new axiom. The delta format/writer remains Batch's K10-C.
-/

namespace FlashVerify.Lane.Prox.K12BaseValue

open FlashVerify.E3 VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A partial is a dense E3 block: three cells per coefficient. -/
abbrev Partial (width : Nat) := ProvableVector Ext width

theorem partial_cells (width : Nat) : ProvableType.size (Partial width) = 3 * width := by
  change width * 3 = 3 * width
  omega

theorem partial_cells_le (width : Nat) (h : 3 * width ≤ 768) :
    ProvableType.size (Partial width) ≤ 768 := by
  rw [partial_cells]; exact h

/-- Inputs contain one fixed-width block per settle chunk, and K12's own block. -/
structure Inputs (C Z : Fmt.M1.Code) (t n w : Nat) (F : Type) where
  base : K12Base.Base C Z t F
  partials : Vector (Partial w F) n
  internal : Partial C.l F
deriving ProvableStruct

/-- Offsets and widths are fixed by the settle schedule, never witness cells.
Blocks may overlap (different links contribute at the same dense coordinate). -/
def blockAt {w : Nat} {F : Type} [OfNat F 0]
    (start : Nat) (block : Partial w F) (k : Nat) : Ext F :=
  if h : start ≤ k ∧ k < start + w then block[k - start] else ⟨0, 0, 0⟩

/-- The coordinate column passed to the generic sum gadget includes the internal part. -/
def column {C Z : Fmt.M1.Code} {t n w : Nat} {F : Type} [OfNat F 0]
    (starts : Vector Nat n) (i : Inputs C Z t n w F) (k : Fin C.l) : Vector (Ext F) (n + 1) :=
  (Vector.ofFn fun j : Fin n => blockAt starts[j] i.partials[j] k.val).push i.internal[k]

def main (C Z : Fmt.M1.Code) (t n w : Nat) (starts : Vector Nat n)
    (i : Var (Inputs C Z t n w) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.ofFn fun k : Fin C.l =>
    (column starts i k, i.base.c.c[k])) fun (xs, target) => do
      let s ← Record.sum (n + 1) xs
      s === target
  K12Base.circuit C Z t i.base

instance elaborated (C Z : Fmt.M1.Code) (t n w : Nat) (starts : Vector Nat n) :
    ElaboratedCircuit (F P) (Inputs C Z t n w) unit (main C Z t n w starts) := by
  elaborate_circuit

def Spec {C Z : Fmt.M1.Code} {t n w : Nat} (starts : Vector Nat n)
    (i : Inputs C Z t n w (F P)) : Prop :=
  (∀ k : Fin C.l, toE i.base.c.c[k] = ((column starts i k).toList.map toE).sum) ∧
    K12Base.BaseOK i.base

theorem eval_column {width n w : Nat} (starts : Vector Nat n)
    (env : Environment (F P)) (pv : Var (ProvableVector (Partial w) n) (F P))
    (p : Vector (Partial w (F P)) n) (hp : eval env pv = p)
    (iv : Var (Partial width) (F P)) (i : Partial width (F P)) (hi : eval env iv = i)
    (k : Fin width) :
    eval env ((Vector.ofFn fun j : Fin n => blockAt starts[j] pv[j] k.val).push iv[k] :
      ProvableVector Ext (n + 1) (Expression (F P))) =
      (Vector.ofFn fun j : Fin n => blockAt starts[j] p[j] k.val).push i[k] := by
  simp only [eval_vector, Vector.map_push, Vector.map_ofFn]
  congr 1
  · apply Vector.ext; intro j hj
    simp only [Vector.getElem_ofFn, Function.comp_apply, Fin.getElem_fin]
    unfold blockAt
    split
    · rw [getElem_eval_vector, getElem_eval_vector, hp]
    · simp [circuit_norm, explicit_provable_type]
  · simp only [Fin.getElem_fin]
    exact eval_vector_eq_get env iv i hi k.val k.isLt

theorem soundness (C Z : Fmt.M1.Code) (t n w : Nat) (starts : Vector Nat n) :
    FormalAssertion.Soundness (F P) (main C Z t n w starts) (fun _ => True) (Spec starts) := by
  circuit_proof_start [main, Record.sum, K12Base.circuit]
  refine ⟨?_, h_holds.2⟩
  intro k
  have h := h_holds.1 k
  have ec := eval_column starts env _ _ h_input.2.1 _ _ h_input.2.2 k
  simp only [Fin.getElem_fin] at ec
  have et := K12Base.eval_ext_at env _ _ h_input.1.1.1 k.val k.isLt
  simp only [column, Record.sumSpec, circuit_norm, explicit_provable_type, et, ec] at h
  simpa only [h.2] using h.1

theorem completeness (C Z : Fmt.M1.Code) (t n w : Nat) (starts : Vector Nat n) :
    FormalAssertion.Completeness (F P) (main C Z t n w starts) (fun _ => True) (Spec starts) := by
  circuit_proof_start [main, Record.sum, K12Base.circuit]
  refine ⟨?_, h_spec.2⟩
  intro k
  have ec := eval_column starts env.toEnvironment _ _ h_input.2.1 _ _ h_input.2.2 k
  simp only [Fin.getElem_fin] at ec
  have et := K12Base.eval_ext_at env.toEnvironment _ _ h_input.1.1.1 k.val k.isLt
  have hs := h_spec.1 k
  have hw := h_env k
  simp only [column, Record.sumSpec, circuit_norm, explicit_provable_type, ec] at hw
  rw [et]
  apply (show Function.Injective toE from fun a b h => by cases a; cases b; cases h; rfl)
  exact hw.trans hs.symm

def circuit (C Z : Fmt.M1.Code) (t n w : Nat) (starts : Vector Nat n) :
    FormalAssertion (F P) (Inputs C Z t n w) where
  main := main C Z t n w starts
  Spec := Spec starts
  soundness := soundness C Z t n w starts
  completeness := completeness C Z t n w starts

/-- K12-ST supplies the link contributions at the final K12 draws and their
linear decomposition of the upstream dense vector. It must bind each partial
to the authenticated delta blobs, and compute K12's internal contribution.
The reconstruction law is deliberately visible: it is not proved by BASE. -/
structure SettleSpec {C Z : Fmt.M1.Code} {t n w : Nat} (starts : Vector Nat n)
    (i : Inputs C Z t n w (F P)) (row : OnBytes.GroupRow) (vars : Nat)
    (link : Fin n → Fin C.l → Cb.Gl.E) (inside : Fin C.l → Cb.Gl.E) : Prop where
  bounded : 3 * w ≤ 768
  partials_eq : ∀ j k, toE (blockAt starts[j] i.partials[j] k.val) = link j k
  internal_eq : ∀ k, toE i.internal[k] = inside k
  reconstruct : K12.dense (row.c.fixLow [OnBytes.zeroE]) vars =
    (Vector.ofFn fun k : Fin C.l => OnBytes.Slice.ofE
      (((List.ofFn fun j : Fin n => link j k).sum) + inside k)).toArray

/-- The circuit's sum is exactly the upstream dense claim, in canonical words. -/
theorem dense_of_spec {C Z : Fmt.M1.Code} {t n w : Nat} (starts : Vector Nat n)
    (i : Inputs C Z t n w (F P)) (h : Spec starts i) (row : OnBytes.GroupRow) (vars : Nat)
    (link : Fin n → Fin C.l → Cb.Gl.E) (inside : Fin C.l → Cb.Gl.E)
    (settle : SettleSpec starts i row vars link inside) :
    (K12Base.claim i.base).c = K12.dense (row.c.fixLow [OnBytes.zeroE]) vars := by
  rw [settle.reconstruct]
  apply Array.ext
  · simp [K12Base.claim]
  · intro k hk hl
    simp only [K12Base.claim, List.getElem_toArray, List.getElem_map,
      Vector.getElem_toList, Vector.getElem_toArray, Vector.getElem_ofFn]
    unfold K12Base.words
    congr 1
    have hk' : k < C.l := by simpa [K12Base.claim] using hk
    have hs := h.1 ⟨k, hk'⟩
    simp only [Fin.getElem_fin] at hs
    rw [hs]
    have hp (j : Fin n) := settle.partials_eq j ⟨k, hk'⟩
    have hin := settle.internal_eq ⟨k, hk'⟩
    simp only [Fin.getElem_fin] at hp hin
    simp [column, Vector.toList_push, Vector.toList_ofFn, List.map_ofFn,
      Function.comp_def, hp, hin]

/-- The mask vector and target are small record bindings; dense c is computed. -/
structure ClaimBindings {C Z : Fmt.M1.Code} {t : Nat}
    (i : K12Base.Base C Z t (F P)) (row : OnBytes.GroupRow) : Prop where
  mask : (K12Base.claim i).d = row.d.map (·.triple)
  target : (K12Base.claim i).tau = row.target.triple

theorem claimAt_of_spec {C Z : Fmt.M1.Code} {t n w : Nat} (starts : Vector Nat n)
    (i : Inputs C Z t n w (F P)) (h : Spec starts i) (row : OnBytes.GroupRow)
    (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage) (code : OnBytes.Code)
    (hc : codes.base[stage.code]? = some code) (hk : stage.k = 0)
    (he : row.kept.isEmpty = true) (binding : ClaimBindings i.base row)
    (link : Fin n → Fin C.l → Cb.Gl.E) (inside : Fin C.l → Cb.Gl.E)
    (settle : SettleSpec starts i row (OnBytes.ceilLog2 code.ell) link inside) :
    K12.claimAt codes stage row = some (K12Base.claim i.base) := by
  have hd := dense_of_spec starts i h row _ link inside settle
  simp [K12.claimAt, hc, hk, he, ← hd, ← binding.mask, ← binding.target]

/-- Abstract plan-shape API, standing in for K12-6S. No shape cells enter BASE. -/
structure ShapeModel (Plan Shape : Type) where
  shape : OnBytes.Form → Shape
  shapeRecipe : Plan → Nat → Shape
  fixLowShape : Shape → Nat → Shape
  formFitsS : Shape → Nat → Bool

/-- Owner K12-6S: the shape projection, its plan tie, and the plan's BASE fit.
The fixLow projection is explicit so a value-dependent shape check cannot hide. -/
structure ShapeLemma {Plan Shape : Type} (M : ShapeModel Plan Shape)
    (plan : Plan) (idx : Nat) (c : OnBytes.Form) (vars : Nat) : Prop where
  formFits : ∀ f v, Own.formFits f v = M.formFitsS (M.shape f) v
  closing : M.shape c = M.shapeRecipe plan idx
  fixLow : M.shape (c.fixLow [OnBytes.zeroE]) = M.fixLowShape (M.shape c) 1
  planFits : M.formFitsS (M.fixLowShape (M.shapeRecipe plan idx) 1) vars = true

theorem formFits_of_shape {Plan Shape : Type} (M : ShapeModel Plan Shape)
    (plan : Plan) (idx : Nat) (c : OnBytes.Form) (vars : Nat)
    (shape : ShapeLemma M plan idx c vars) :
    Own.formFits (c.fixLow [OnBytes.zeroE]) vars = true := by
  rw [shape.formFits, shape.fixLow, shape.closing, shape.planFits]

/-- BASE's summed input is upstream's input, with both value and shape
obligations discharged through their named producer contracts. -/
theorem guarded_base_of_circuit {Plan Shape : Type} (M : ShapeModel Plan Shape)
    (plan : Plan) (idx : Nat) (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (dL dB : Fmt.DeclaredRound) (t : K12.T12) (n w : Nat) (starts : Vector Nat n)
    (offset : Nat) (env : Environment (F P))
    (iv : Var (Inputs cur.C cur.Z cur.t n w) (F P))
    (i : Inputs cur.C cur.Z cur.t n w (F P)) (hi : eval env iv = i)
    (hh : ConstraintsHold.Soundness env ((main cur.C cur.Z cur.t n w starts iv).operations offset))
    (rL rB : Fmt.RoundView) (g : List (Nat × List UInt64)) (xs : Vector Nat cur.t)
    (v : K12Base.ViewBindings (K12.basePar p cur) i.base rL rB g xs)
    (G : K12Base.Guards p j cur dL dB t rL rB g)
    (code : OnBytes.Code) (hc : t.st.codes.base[G.stage.code]? = some code)
    (hk : G.stage.k = 0) (he : G.r.kept.isEmpty = true)
    (binding : ClaimBindings i.base G.r)
    (link : Fin n → Fin cur.C.l → Cb.Gl.E) (inside : Fin cur.C.l → Cb.Gl.E)
    (settle : SettleSpec starts i G.r (OnBytes.ceilLog2 code.ell) link inside)
    (shape : ShapeLemma M plan idx G.r.c (OnBytes.ceilLog2 code.ell)) :
    (K12.guardedProximityTestParts.base p j cur [dL, dB]).planOk = true ∧
    (K12.guardedProximityTestParts.base p j cur [dL, dB]).decide t [rL, rB] [g] =
      .ok (K12Base.finish t G.star G.tree) := by
  have hs := (soundness cur.C cur.Z cur.t n w starts offset env iv i hi trivial hh).1
  have hclaim := claimAt_of_spec starts i hs G.r t.st.codes G.stage code hc hk he binding
    link inside settle
  have hform : ((t.st.codes.base[G.stage.code]?).any fun k =>
      Own.formFits (G.r.c.fixLow [OnBytes.zeroE]) (OnBytes.ceilLog2 k.ell)) = true := by
    rw [hc]; exact formFits_of_shape M plan idx G.r.c _ shape
  exact ⟨G.plan, K12Base.guarded_base_of_decide p j cur dL dB t rL rB g
    G.r G.layout G.stage (K12Base.claim i.base) G.member G.star G.tree
    G.pass G.stageAt hclaim hform
    (K12Base.baseDecide_of_spec (K12.basePar p cur) i.base hs.2 rL rB g xs v)
    G.columns G.lastMember G.mask G.pair G.lastTree G.range⟩

end FlashVerify.Lane.Prox.K12BaseValue
