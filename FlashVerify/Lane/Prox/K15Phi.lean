import FlashVerify.Lane.Prox.K14LaysRec
import FlashVerify.Lane.Prox.K14Loc
import Johnson.Desc.K15.K15

/-! K15-3: eqPhi. The compact tensors are upstream recipes, with zero target.
The reusable coefficient circuit computes the equality product at an entry,
then selects zero beyond the cut and negates for the second fold. No sum or
coefficient evaluation is supplied by a hypothesis. PX-R owns row admission.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace FlashVerify.Lane.Prox.K15Phi
open FlashVerify.E3
open Desc.K15
open OnBytes
open OnBytes.Slice (readE)
open VerifiableInference.Desc.Ground
set_option maxHeartbeats 2000000

def parts (S : OnBytes.Params.LinkShape) (z : List E) (s : E) : List Tensor :=
  (tensorBelow (Tensor.eq z s) 0 S.entryBits S.cut).getD []

theorem parts_some (S : OnBytes.Params.LinkShape) (z : List E) (s : E)
    (hz : z.length = S.entryBits) (hc : S.cut ≤ 2 ^ S.entryBits) :
    tensorBelow (Tensor.eq z s) 0 S.entryBits S.cut = some (parts S z s) := by
  obtain ⟨ts, ht⟩ := K14Exists.tensorBelow_some (Tensor.eq z s) rfl
    0 S.entryBits S.cut (by simp [Tensor.vars, Tensor.eq, hz]) hc
  simp [parts, ht]

def row (S : OnBytes.Params.LinkShape) (z : List E) (o0 o1 : FoldedRow) : Row :=
  o1.addAll (o0.addAll {} (parts S z oneE)) (parts S z (negE oneE))

theorem eqPhi_eq (S : OnBytes.Params.LinkShape) (z : List E) (o0 o1 : FoldedRow)
    (hz : z.length = S.entryBits) (hc : S.cut ≤ 2 ^ S.entryBits) :
    eqPhi S z o0 o1 = some (row S z o0 o1) := by
  simp [eqPhi, hz, parts_some S z oneE hz hc, parts_some S z (negE oneE) hz hc, row]

theorem addAll_target (u : FoldedRow) (r : Row) (ts : List Tensor) :
    (u.addAll r ts).target = r.target := by
  unfold FoldedRow.addAll addLaid
  induction ts generalizing r with
  | nil => rfl
  | cons t ts ih => exact ih _

theorem row_target (S : OnBytes.Params.LinkShape) (z : List E) (o0 o1 : FoldedRow) :
    (row S z o0 o1).target = zeroE := by
  simp [row, addAll_target]

/-- Computed sum of the compact recipe's entries, including the exact cut. -/
theorem parts_value (S : OnBytes.Params.LinkShape) (z : List E) (s : E) (j : Nat)
    (hz : z.length = S.entryBits) (hc : S.cut ≤ 2 ^ S.entryBits)
    (hj : j < 2 ^ S.entryBits) :
    ((parts S z s).map fun t => readE (t.entry j)).sum =
      if j < S.cut then readE ((Tensor.eq z s).entry j) else 0 := by
  have h := Desc.K14.Law.tensorBelow_val OnBytes.Slice.rdE (Tensor.eq z s) rfl
    0 S.entryBits S.cut (parts S z s) (parts_some S z s hz hc) j
  simpa only [OnBytes.Slice.rdE_val, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hj] using h

structure Outputs (F : Type) where
  plus : Ext F
  minus : Ext F
deriving ProvableStruct

def main (k j cut : Nat) (i : Var (K14LaysRec.EqTrace k) (F P)) :
    Circuit (F P) (Var Outputs (F P)) := do
  K14LaysRec.eqAt k j i
  let a := if j < cut then i.products[k] else ⟨0, 0, 0⟩
  return ⟨a, subV ⟨0, 0, 0⟩ a⟩

instance elaborated (k j cut : Nat) :
    ElaboratedCircuit (F P) (K14LaysRec.EqTrace k) Outputs (main k j cut) := by
  elaborate_circuit

def Spec {k : Nat} (j cut : Nat) (i : K14LaysRec.EqTrace k (F P))
    (o : Outputs (F P)) : Prop :=
  K14LaysRec.EqOK j i ∧
    toE o.plus = (if j < cut then toE i.products[k] else 0) ∧
    toE o.minus = -toE o.plus

theorem soundness (k j cut : Nat) :
    Soundness (F P) (main k j cut) (fun _ => True) (Spec j cut) := by
  circuit_proof_start [main, K14LaysRec.eqAt, Spec]
  obtain ⟨hz, hp⟩ := h_input
  have hp' := K12Base.eval_ext_at env _ _ hp k (by omega)
  refine ⟨h_holds, ?_, ?_⟩
  · split <;> apply Code.Cubic.ext <;>
      simp_all [circuit_norm, explicit_provable_type, toE]
  · apply Code.Cubic.ext <;> simp [subV, toE, circuit_norm, explicit_provable_type]

theorem completeness (k j cut : Nat) :
    Completeness (F P) (main k j cut) (fun i => K14LaysRec.EqOK j i) := by
  circuit_proof_start [main, K14LaysRec.eqAt]
  exact h_assumptions

def circuit (k j cut : Nat) :
    GeneralFormalCircuit (F P) (K14LaysRec.EqTrace k) Outputs where
  main := main k j cut
  Assumptions _ _ := True
  Spec i o _ := Spec j cut i o
  soundness := by
    intro offset env iv i hi ha hh
    exact soundness k j cut offset env iv i hi ha hh
  ProverAssumptions i _ _ := K14LaysRec.EqOK j i
  completeness := by
    intro offset env iv he i hi ha
    exact ⟨completeness k j cut offset env iv he i hi ha, trivial⟩

/-- The two arithmetic outputs equal the two actual tensor-recipe sums.
Only phi coordinates are bound; products and sums are computed by the circuit. -/
theorem coefficients_of_spec (S : OnBytes.Params.LinkShape) (z : List E) (j : Nat)
    (i : K14LaysRec.EqTrace S.entryBits (F P)) (o : Outputs (F P))
    (hb : K14LaysRec.PointBinding i.z z) (hc : S.cut ≤ 2 ^ S.entryBits)
    (hj : j < 2 ^ S.entryBits) (hs : Spec j S.cut i o) :
    ((parts S z oneE).map fun t => readE (t.entry j)).sum = toE o.plus ∧
    ((parts S z (negE oneE)).map fun t => readE (t.entry j)).sum = toE o.minus := by
  have he := K14LaysRec.eq_tensor hs.1 hb
  rw [parts_value S z oneE j hb.1 hc hj, parts_value S z (negE oneE) j hb.1 hc hj]
  refine ⟨?_, ?_⟩
  · rw [hs.2.1]
    split <;> simp_all
  · rw [hs.2.2, hs.2.1]
    by_cases h : j < S.cut
    · rw [if_pos h, if_pos h]
      rw [OnBytes.Slice.readE_eq, OnBytes.Slice.readE_neg, OnBytes.Slice.readE_one]
      rw [he, OnBytes.Slice.readE_eq, OnBytes.Slice.readE_one]
      ring
    · simp [h]

def next (p : Par15) (d : St) (r : Fmt.RoundView) : St :=
  { d with st := OnBytes.Slice.withRow d.st d.loc.g (row p.S (Desc.K14.drawn r) d.loc.o0 d.loc.o1) }

/-- Owner PX-R: rowL on the exact equality row (including its no-pad test). -/
def RecordOk (p : Par15) (d : St) (r : Fmt.RoundView) : Prop :=
  ok (rowL d.st d.loc.g (row p.S (Desc.K14.drawn r) d.loc.o0 d.loc.o1)) = true

theorem phi_eq (p : Par15) (d : St) (r : Fmt.RoundView)
    (hz : (Desc.K14.drawn r).length = p.S.entryBits)
    (hc : p.S.cut ≤ 2 ^ p.S.entryBits) (hr : RecordOk p d r) :
    phi p d [r] = some (next p d r) := by
  have hr' : ok (rowL d.st d.loc.g (row p.S (Desc.K14.drawn r) d.loc.o0 d.loc.o1)) = true := hr
  simp [phi, eqPhi_eq p.S _ d.loc.o0 d.loc.o1 hz hc, addRowP, hr', next]

theorem phi_of_circuit (j : Nat) (p : Par15) (d : St) (r : Fmt.RoundView)
    (hc : p.S.cut ≤ 2 ^ p.S.entryBits) (hj : j < 2 ^ p.S.entryBits)
    (hr : RecordOk p d r) :
    Soundness (F P) (main p.S.entryBits j p.S.cut)
      (fun i => K14LaysRec.PointBinding i.z (Desc.K14.drawn r))
      (fun _ o => phi p d [r] = some (next p d r) ∧
        ((parts p.S (Desc.K14.drawn r) oneE).map fun t => readE (t.entry j)).sum = toE o.plus ∧
        ((parts p.S (Desc.K14.drawn r) (negE oneE)).map fun t => readE (t.entry j)).sum = toE o.minus) := by
  intro offset env iv i hi hb hh
  obtain ⟨hs, hreq⟩ := soundness p.S.entryBits j p.S.cut offset env iv i hi trivial hh
  exact ⟨⟨phi_eq p d r hb.1 hc hr, coefficients_of_spec p.S _ j i _ hb hc hj hs⟩, hreq⟩

theorem phi_frame (p : Par15) (d : St) (r : Fmt.RoundView) :
    (next p d r).loc = d.loc ∧ (next p d r).book = d.book ∧
    (next p d r).roots = d.roots ∧ (next p d r).opened = d.opened := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end FlashVerify.Lane.Prox.K15Phi
