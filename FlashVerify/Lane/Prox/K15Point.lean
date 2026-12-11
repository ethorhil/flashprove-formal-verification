import FlashVerify.Field.E3
import OnBytes.Slice.BlkTens
import Johnson.Desc.K15.K15

/-! K15-1: the point and the bookkeeping behind K1's sending.
Code checks are evaluated on fixed plan data; no record predicate is a witness bit.
The incoming code/count and authenticated round binding belong to K15-C / RC-1.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K15Point
open FlashVerify.E3
open Desc.K15
open OnBytes
open VerifiableInference.Desc.Ground

def next (p : Par15) (d : St) (r : Fmt.RoundView) : St :=
  { d with st := withGroup d.st p.S.code p.S.maskCode, loc := { d.loc with gamma := Desc.K14.drawn r, g := d.st.groups.size } }

theorem point_eq (p : Par15) (d : St) (r : Fmt.RoundView)
    (h : ok (groupL d.st.codes p.S.code p.S.maskCode) = true) :
    point p d [r] = some (next p d r) := by
  simp [point, newGroupP, newGroupL, h, next]

theorem point_frame (p : Par15) (d : St) (r : Fmt.RoundView) :
    (next p d r).st.groups.size = d.st.groups.size + 1 ∧
    (next p d r).st.codes = d.st.codes ∧ (next p d r).st.oracles = d.st.oracles ∧
    (next p d r).book = d.book ∧ (next p d r).roots = d.roots ∧
    (next p d r).opened = d.opened ∧ (next p d r).loc.key0 = d.loc.key0 ∧
    (next p d r).loc.key1 = d.loc.key1 ∧ (next p d r).loc.o0 = d.loc.o0 ∧
    (next p d r).loc.o1 = d.loc.o1 ∧ (next p d r).loc.firstMask = d.loc.firstMask := by
  simp [next, withGroup]

structure Outputs (n : Nat) (F : Type) where
  gamma : Vector (Ext F) n
  group : F
  groups : F
deriving ProvableStruct

def main (p : Par15) (codes : Codes) (n : Nat)
    (i : Var (ProvableVector Ext p.S.table.v) (F P)) :
    Circuit (F P) (Var (Outputs p.S.table.v) (F P)) := do
  (.const (if ok (groupL codes p.S.code p.S.maskCode) then (0 : F P) else 1) :
    Expression (F P)) === 0
  return ⟨i, .const (n : F P), .const ((n + 1 : Nat) : F P)⟩

instance elaborated (p : Par15) (codes : Codes) (n : Nat) :
    ElaboratedCircuit (F P) (ProvableVector Ext p.S.table.v) (Outputs p.S.table.v)
      (main p codes n) := by elaborate_circuit

def Spec (p : Par15) (codes : Codes) (n : Nat)
    (i : Vector (Ext (F P)) p.S.table.v) (o : Outputs p.S.table.v (F P)) : Prop :=
  ok (groupL codes p.S.code p.S.maskCode) = true ∧ o.gamma = i ∧
    o.group = (n : F P) ∧ o.groups = ((n + 1 : Nat) : F P)

theorem soundness (p : Par15) (codes : Codes) (n : Nat) :
    Soundness (F P) (main p codes n) (fun _ => True) (Spec p codes n) := by
  circuit_proof_start [main, Spec]
  cases h : ok (groupL codes p.S.code p.S.maskCode) <;> simp_all

theorem completeness (p : Par15) (codes : Codes) (n : Nat) :
    Completeness (F P) (main p codes n)
      (fun _ => ok (groupL codes p.S.code p.S.maskCode) = true) := by
  circuit_proof_start [main]
  simp_all

def circuit (p : Par15) (codes : Codes) (n : Nat) :
    GeneralFormalCircuit (F P) (ProvableVector Ext p.S.table.v) (Outputs p.S.table.v) where
  main := main p codes n
  Assumptions _ _ := True
  Spec i o _ := Spec p codes n i o
  soundness := by
    intro offset env iv i hi ha hh
    exact soundness p codes n offset env iv i hi ha hh
  ProverAssumptions _ _ _ := ok (groupL codes p.S.code p.S.maskCode) = true
  completeness := by
    intro offset env iv he i hi ha
    exact ⟨completeness p codes n offset env iv he i hi ha, trivial⟩

def DrawBinding (p : Par15) (i : Vector (Ext (F P)) p.S.table.v)
    (r : Fmt.RoundView) : Prop :=
  i.toList.map toE = (Desc.K14.drawn r).map OnBytes.Slice.readE

def Represents (p : Par15) (o : Outputs p.S.table.v (F P)) (d : St) : Prop :=
  o.gamma.toList.map toE = d.loc.gamma.map OnBytes.Slice.readE ∧
    o.group = (d.loc.g : F P) ∧ o.groups = (d.st.groups.size : F P)

theorem point_of_spec (p : Par15) (codes : Codes) (n : Nat) (d : St) (r : Fmt.RoundView)
    (i : Vector (Ext (F P)) p.S.table.v) (o : Outputs p.S.table.v (F P))
    (hc : d.st.codes = codes) (hn : d.st.groups.size = n)
    (hb : DrawBinding p i r) (hs : Spec p codes n i o) :
    point p d [r] = some (next p d r) ∧ Represents p o (next p d r) := by
  refine ⟨point_eq p d r (by simpa [hc] using hs.1), ?_⟩
  refine ⟨by simpa [next, hs.2.1] using hb, ?_, ?_⟩
  · simpa [next, hn] using hs.2.2.1
  · simpa [next, withGroup, hn] using hs.2.2.2

theorem point_of_circuit (p : Par15) (codes : Codes) (n : Nat) (d : St) (r : Fmt.RoundView)
    (hc : d.st.codes = codes) (hn : d.st.groups.size = n) :
    Soundness (F P) (main p codes n) (fun i => DrawBinding p i r)
      (fun _ o => point p d [r] = some (next p d r) ∧ Represents p o (next p d r)) := by
  intro offset env iv i hi hb hh
  obtain ⟨hs, hr⟩ := soundness p codes n offset env iv i hi trivial hh
  exact ⟨point_of_spec p codes n d r i _ hc hn hb hs, hr⟩

def noted (p : Par15) (d : St) (a b : Nat) (mask : Option Nat) : St :=
  let lay := vectorLay d.st.codes (p.S.side false p.samples).u p.S.rowsHigh
  { d with loc := { d.loc with o0 := ⟨a, lay⟩, o1 := ⟨b, lay⟩, firstMask := mask } }

/-- K1 owns the IDs and statement update. Behind only reads those very IDs.
There is no separate admission predicate or supplied verdict here. -/
theorem behind_eq (p : Par15) (d : St) (ids : Array Nat) (a b : Nat) (mask : Option Nat)
    (ha : ids[0]? = some a) (hb : ids[1]? = some b)
    (hm : (if p.S.masksAhead then (ids[2]?).map some else some none) = some mask) :
    behind p d ids = some (noted p d a b mask) := by
  cases hma : p.S.masksAhead with
  | false =>
    have hm' : mask = none := by simpa [hma] using hm.symm
    subst mask
    simp [behind, hma, ha, hb, noted]
  | true =>
    cases h2 : ids[2]? with
    | none => simp [hma, h2] at hm
    | some c =>
      have hm' : mask = some c := by simpa [hma, h2] using hm.symm
      subst mask
      simp [behind, hma, h2, ha, hb, noted]

theorem behind_frame (p : Par15) (d : St) (a b : Nat) (mask : Option Nat) :
    (noted p d a b mask).st = d.st ∧ (noted p d a b mask).book = d.book ∧
    (noted p d a b mask).roots = d.roots ∧ (noted p d a b mask).opened = d.opened ∧
    (noted p d a b mask).loc.gamma = d.loc.gamma ∧
    (noted p d a b mask).loc.g = d.loc.g ∧
    (noted p d a b mask).loc.key0 = d.loc.key0 ∧
    (noted p d a b mask).loc.key1 = d.loc.key1 := by
  simp [noted]

theorem behind_missing_second (p : Par15) (d : St) (ids : Array Nat)
    (h : ids[1]? = none) : behind p d ids = none := by
  simp only [behind]
  split <;> simp [h, Option.bind_eq_bind]

end FlashVerify.Lane.Prox.K15Point
