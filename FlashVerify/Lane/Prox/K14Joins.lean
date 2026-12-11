import FlashVerify.Field.E3
import Johnson.Desc.K14.Text

/-!
# K14-5: the roundless joinings

The assertion checks the tree-alone clause and every clause of each active `joinP`.
Checks for the second and third joins refer to the *updated* statements. The exact
successor uses upstream's `withMessageInGroup`, including the sorted insertion of
members/kept flags and the reciprocal oracle-to-group lists.

`Bindings` is an explicit integration boundary, as in K12Front: check cells must
represent the actual carried-record predicates. Computing/authenticating those
predicates in cells is not implemented here. No predicate is assumed true, and no
successful upstream call is assumed by `joins_of_circuit`. This is a conditional
block refinement, not a closed chunk or a whole K14 circuit.
-/

namespace FlashVerify.Lane.Prox.K14Joins

open FlashVerify.E3
open Desc.K14 (St)
open Desc.Plain (Par)
open VerifiableInference.Desc.Ground (Clauses ok joinL joinP)

/-- A total version of the successful join update. The missing-group branch is
unreachable when the join clauses hold. Every join in K14 has `kept = false`. -/
def joined (d : St) (g o : Nat) : St :=
  match d.st.groups[g]? with
  | none => d
  | some G => { d with st := OnBytes.Slice.withMessageInGroup d.st g o false G }

theorem joinP_eq_if (d : St) (g o : Nat) :
    joinP d g o false = if ok (joinL d.st g o false) then some (joined d g o) else none := by
  cases hg : d.st.groups[g]? with
  | none => simp [joinP, joinL, ok, hg]
  | some G => simp [joinP, joined, hg]

def afterOmega (d : St) : St := joined d d.loc.gOmega d.loc.oOmega

def afterSpOmega (d : St) : St := joined (afterOmega d) d.loc.gOmega d.loc.oSp

/-- The precise ordered update, using the identifiers from the incoming local record. -/
def next (p : Par) (d : St) : St :=
  if p.S.sharedSplitNeeded then joined (afterSpOmega d) d.loc.gU d.loc.oSp
  else afterOmega d

/-- One tree clause, eight omega clauses, and sixteen more clauses when split.
In particular the third join sees the split mask already joined to G_omega. -/
def clauses (p : Par) (d : St) : Clauses :=
  Desc.K14.joinsL d ++ joinL d.st d.loc.gOmega d.loc.oOmega false ++
    if p.S.sharedSplitNeeded then
      joinL (afterOmega d).st d.loc.gOmega d.loc.oSp false ++
      joinL (afterSpOmega d).st d.loc.gU d.loc.oSp false
    else []

def width (p : Par) : Nat := if p.S.sharedSplitNeeded then 25 else 9

theorem clauses_length (p : Par) (d : St) : (clauses p d).length = width p := by
  cases hs : p.S.sharedSplitNeeded <;>
    simp [clauses, width, hs, Desc.K14.joinsL, joinL]

/-- This executable deliberately ignores its rounds argument; `Block.step` owns
the zero-round shape check. This equality includes every refusal path. -/
theorem joins_eq (p : Par) (d : St) (rs : List Fmt.RoundView) :
    Desc.K14.joins p d rs = if ok (clauses p d) then some (next p d) else none := by
  have hc : ok (clauses p d) =
      (ok (Desc.K14.joinsL d) && ok (joinL d.st d.loc.gOmega d.loc.oOmega false) &&
        if p.S.sharedSplitNeeded then
          ok (joinL (afterOmega d).st d.loc.gOmega d.loc.oSp false) &&
          ok (joinL (afterSpOmega d).st d.loc.gU d.loc.oSp false)
        else true) := by
    cases hs : p.S.sharedSplitNeeded <;> simp only [clauses, hs, Bool.false_eq_true,
      if_false, if_true, ok, List.all_append, List.all_nil]
  rw [hc]
  cases ha : ok (Desc.K14.joinsL d) <;>
    cases ho : ok (joinL d.st d.loc.gOmega d.loc.oOmega false) <;>
    cases hs : p.S.sharedSplitNeeded <;>
    cases h2 : ok (joinL (afterOmega d).st d.loc.gOmega d.loc.oSp false) <;>
    cases h3 : ok (joinL (afterSpOmega d).st d.loc.gU d.loc.oSp false) <;>
    simp only [afterSpOmega, afterOmega] at h2 h3 <;>
    simp [Desc.K14.joins, next, afterOmega, afterSpOmega, ha, ho, hs, h2, h3, joinP_eq_if]

theorem joins_eq_some_iff (p : Par) (d d' : St) (rs : List Fmt.RoundView) :
    Desc.K14.joins p d rs = some d' ↔ ok (clauses p d) = true ∧ d' = next p d := by
  rw [joins_eq]
  cases h : ok (clauses p d) <;> simp [eq_comm]

theorem joined_frame (d : St) (g o : Nat) :
    (joined d g o).loc = d.loc ∧ (joined d g o).book = d.book ∧
    (joined d g o).roots = d.roots ∧ (joined d g o).opened = d.opened ∧
    (joined d g o).st.codes = d.st.codes ∧
    (joined d g o).st.groups.size = d.st.groups.size ∧
    (joined d g o).st.oracles.size = d.st.oracles.size := by
  cases hg : d.st.groups[g]? <;> simp [joined, hg, OnBytes.Slice.withMessageInGroup]

/-- The entire local record (including key/points/ids), book, roots, opening count,
codes and array sizes are preserved. Membership is changed on both sides. -/
theorem next_frame (p : Par) (d : St) :
    (next p d).loc = d.loc ∧ (next p d).book = d.book ∧
    (next p d).roots = d.roots ∧ (next p d).opened = d.opened ∧
    (next p d).st.codes = d.st.codes ∧
    (next p d).st.groups.size = d.st.groups.size ∧
    (next p d).st.oracles.size = d.st.oracles.size := by
  have h1 := joined_frame d d.loc.gOmega d.loc.oOmega
  have h2 := joined_frame (afterOmega d) d.loc.gOmega d.loc.oSp
  have h3 := joined_frame (afterSpOmega d) d.loc.gU d.loc.oSp
  cases hs : p.S.sharedSplitNeeded <;>
    simp_all [next, afterOmega, afterSpOmega]

def bit (b : Bool) : F P := if b then 1 else 0

theorem bit_eq_one (b : Bool) : bit b = 1 ↔ b = true := by
  cases b <;> simp [bit]

/-- No witness cells: each active clause is checked on its supplied input wire. -/
def main (n : Nat) (i : Var (ProvableVector field n) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach i fun x => x === 1

instance elaborated (n : Nat) :
    ElaboratedCircuit (F P) (ProvableVector field n) unit (main n) := by
  elaborate_circuit

def Spec {n : Nat} (i : Vector (F P) n) : Prop := ∀ k : Fin n, i[k] = 1

theorem soundness (n : Nat) :
    FormalAssertion.Soundness (F P) (main n) (fun _ => True) Spec := by
  circuit_proof_start [main, Spec]
  intro k
  have h := h_holds k
  simpa [← h_input, eval_vector] using h

theorem completeness (n : Nat) :
    FormalAssertion.Completeness (F P) (main n) (fun _ => True) Spec := by
  circuit_proof_start [main, Spec]
  intro k
  simpa [← h_input, eval_vector] using h_spec k

def circuit (p : Par) : FormalAssertion (F P) (ProvableVector field (width p)) where
  main := main (width p)
  Spec := Spec
  soundness := soundness (width p)
  completeness := completeness (width p)

theorem localLength (n : Nat) (i : Var (ProvableVector field n) (F P)) :
    (main n i).localLength = 0 := by
  simp [main, circuit_norm]

/-- Ordered clause bindings, with no truth/acceptance assumption. These must be
established from the incoming state and the two intermediate states at integration. -/
def Bindings (p : Par) (d : St) {n : Nat} (i : Vector (F P) n) : Prop :=
  i.toList = (clauses p d).map (fun c => bit c.2)

theorem bindings_length (p : Par) (d : St) {n : Nat} (i : Vector (F P) n)
    (hb : Bindings p d i) : n = width p := by
  have h := congrArg List.length hb
  simpa [clauses_length] using h

theorem spec_iff (p : Par) (d : St) {n : Nat} (i : Vector (F P) n)
    (hb : Bindings p d i) : Spec i ↔ ok (clauses p d) = true := by
  have hv : Spec i ↔ ∀ x ∈ i.toList, x = 1 := by
    constructor
    · intro h x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact h ⟨k, by simpa using hk⟩
    · intro h k
      exact h _ (by simp)
  rw [hv, hb]
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    exact (bit_eq_one c.2).mp (h _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · intro h x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (bit_eq_one c.2).mpr (List.all_eq_true.mp h c hc)

/-- Acceptance implies upstream's named executable returns this exact state. -/
theorem joins_of_spec (p : Par) (d : St) (rs : List Fmt.RoundView)
    {n : Nat} (i : Vector (F P) n) (hb : Bindings p d i) (h : Spec i) :
    Desc.K14.joins p d rs = some (next p d) := by
  exact (joins_eq_some_iff p d _ rs).mpr ⟨(spec_iff p d i hb).mp h, rfl⟩

theorem joins_of_circuit (p : Par) (d : St) (rs : List Fmt.RoundView) :
    FormalAssertion.Soundness (F P) (main (width p)) (Bindings p d)
      (fun _ => Desc.K14.joins p d rs = some (next p d)) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hr⟩ := soundness (width p) offset env input_var input hi trivial hh
  exact ⟨joins_of_spec p d rs input hb hs, hr⟩

/-- The canonical predicate inputs. This is a Lean value constructor, not an
authenticated record-to-cells circuit. -/
def cells (p : Par) (d : St) : Vector (F P) (width p) :=
  ⟨((clauses p d).map (fun c => bit c.2)).toArray, by simp [clauses_length]⟩

theorem cells_binding (p : Par) (d : St) : Bindings p d (cells p d) := by
  simp [Bindings, cells]

/-- Conversely, any successful upstream call supplies inputs satisfying the
assertion spec; the assertion's completeness then supplies its constraints. -/
theorem joins_complete (p : Par) (d d' : St) (rs : List Fmt.RoundView)
    (h : Desc.K14.joins p d rs = some d') :
    Bindings p d (cells p d) ∧ Spec (cells p d) ∧ d' = next p d := by
  obtain ⟨hc, hd⟩ := (joins_eq_some_iff p d d' rs).mp h
  exact ⟨cells_binding p d, (spec_iff p d _ (cells_binding p d)).mpr hc, hd⟩

end FlashVerify.Lane.Prox.K14Joins
