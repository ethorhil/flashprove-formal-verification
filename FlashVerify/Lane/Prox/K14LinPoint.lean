import FlashVerify.Field.E3
import Johnson.Desc.K14.Text

/-!
# K14-1: LIN point

`Desc.K14.linPoint` copies the drawn point and appends one or two empty groups. All its
refusal checks depend only on the fixed codes and shape. The circuit checks these constants,
passes through the point, and returns the group numbers and new group count as constants of
the fixed layout. There are no witness cells or transcript/hash calls in this gadget.

`linPoint_of_circuit` targets the named upstream executable and its exact returned state,
including the unchanged fields. Its premises bind the fixed codes/count and the input point
to the incoming state and decoded round. Authenticating that round and the surrounding
`Block.step` checks remain the caller's obligations.
-/

namespace FlashVerify.Lane.Prox.K14LinPoint

open FlashVerify.E3
open Desc.K14 (St)
open OnBytes (Codes)
open Desc.Plain (Par)
open VerifiableInference.Desc.Ground (ok groupL withGroup)

def tw (e : OnBytes.E) : Cb.Gl.E := OnBytes.Slice.toE e.triple

/-- Every refusal check made by LIN point, evaluated on fixed layout data. -/
def checks (p : Par) (codes : Codes) : Bool :=
  VerifiableInference.Desc.Own.lengthsFit codes &&
  VerifiableInference.Desc.Own.linFits codes p.S &&
  ok (groupL codes p.S.fold.u.code p.S.sharedMaskCode) &&
  (!p.S.sharedSplitNeeded || ok (groupL codes p.S.omega.code p.S.sharedMaskCode))

/-- The exact statement update, using upstream's group constructor. -/
def grouped (p : Par) (d : St) : St :=
  let u := { d with st := withGroup d.st p.S.fold.u.code p.S.sharedMaskCode }
  if p.S.sharedSplitNeeded then
    { u with st := withGroup u.st p.S.omega.code p.S.sharedMaskCode }
  else u

def omegaId (p : Par) (n : Nat) : Nat := if p.S.sharedSplitNeeded then n + 1 else n

def groupCount (p : Par) (n : Nat) : Nat := if p.S.sharedSplitNeeded then n + 2 else n + 1

/-- Only groups, psiSh, gU and gOmega are changed. In particular the key is preserved. -/
def next (p : Par) (d : St) (r : Fmt.RoundView) : St :=
  { grouped p d with loc := { d.loc with psiSh := Desc.K14.drawn r, gU := d.st.groups.size, gOmega := omegaId p d.st.groups.size } }

theorem linPoint_eq (p : Par) (d : St) (r : Fmt.RoundView)
    (h : checks p d.st.codes = true) :
    Desc.K14.linPoint p d [r] = some (next p d r) := by
  simp only [checks, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hl, hf⟩, hu⟩, ho⟩ := h
  have hp : ok (Desc.K14.linPointL p d) = true := by
    simp [Desc.K14.linPointL, ok, hl, hf]
  cases hs : p.S.sharedSplitNeeded with
  | false =>
    simp [Desc.K14.linPoint, hp, VerifiableInference.Desc.Ground.newGroupP,
      VerifiableInference.Desc.Ground.newGroupL, hu, hs, next, grouped, omegaId]
  | true =>
    have hO : ok (groupL d.st.codes p.S.omega.code p.S.sharedMaskCode) = true :=
      ho.resolve_left (by simp [hs])
    simp [Desc.K14.linPoint, hp, VerifiableInference.Desc.Ground.newGroupP,
      VerifiableInference.Desc.Ground.newGroupL, withGroup, hu, hO, hs,
      next, grouped, omegaId]

theorem next_groups_size (p : Par) (d : St) (r : Fmt.RoundView) :
    (next p d r).st.groups.size = groupCount p d.st.groups.size := by
  cases hs : p.S.sharedSplitNeeded <;>
    simp [next, grouped, withGroup, groupCount, hs, Nat.add_assoc]

/-- Every field outside the newly appended groups and the three local writes is retained. -/
theorem next_frame (p : Par) (d : St) (r : Fmt.RoundView) :
    (next p d r).st.codes = d.st.codes ∧ (next p d r).st.oracles = d.st.oracles ∧
    (next p d r).book = d.book ∧ (next p d r).roots = d.roots ∧
    (next p d r).opened = d.opened ∧ (next p d r).loc.oU = d.loc.oU ∧
    (next p d r).loc.firstMask = d.loc.firstMask ∧
    (next p d r).loc.oOmega = d.loc.oOmega ∧ (next p d r).loc.oSp = d.loc.oSp ∧
    (next p d r).loc.zFd = d.loc.zFd ∧ (next p d r).loc.key = d.loc.key := by
  cases hs : p.S.sharedSplitNeeded <;> simp [next, grouped, withGroup, hs]

structure Outputs (k : Nat) (F : Type) where
  psiSh : Vector (Ext F) k
  gU : F
  gOmega : F
  groups : F
deriving ProvableStruct

/-- Fixed codes and incoming group count are layout parameters, not prover-supplied flags. -/
def main (p : Par) (codes : Codes) (n : Nat)
    (i : Var (ProvableVector Ext p.S.kCol) (F P)) :
    Circuit (F P) (Var (Outputs p.S.kCol) (F P)) := do
  (Expression.const (if checks p codes then (0 : F P) else 1)) === 0
  return ⟨i, .const (n : F P), .const (omegaId p n : F P), .const (groupCount p n : F P)⟩

instance elaborated (p : Par) (codes : Codes) (n : Nat) :
    ElaboratedCircuit (F P) (ProvableVector Ext p.S.kCol) (Outputs p.S.kCol)
      (main p codes n) := by elaborate_circuit

def Spec (p : Par) (codes : Codes) (n : Nat)
    (i : Vector (Ext (F P)) p.S.kCol) (o : Outputs p.S.kCol (F P)) : Prop :=
  checks p codes = true ∧ o.psiSh = i ∧ o.gU = (n : F P) ∧
    o.gOmega = (omegaId p n : F P) ∧ o.groups = (groupCount p n : F P)

theorem soundness (p : Par) (codes : Codes) (n : Nat) :
    Soundness (F P) (main p codes n) (fun _ => True) (Spec p codes n) := by
  circuit_proof_start [main, Spec]
  cases hc : checks p codes <;> simp_all

theorem completeness (p : Par) (codes : Codes) (n : Nat) :
    Completeness (F P) (main p codes n) (fun _ => checks p codes = true) := by
  circuit_proof_start [main]
  simp_all

def circuit (p : Par) (codes : Codes) (n : Nat) :
    GeneralFormalCircuit (F P) (ProvableVector Ext p.S.kCol) (Outputs p.S.kCol) where
  main := main p codes n
  Assumptions _ _ := True
  Spec i o _ := Spec p codes n i o
  soundness := by
    intro offset env input_var input h_input h_assumptions h_holds
    exact soundness p codes n offset env input_var input h_input h_assumptions h_holds
  ProverAssumptions _ _ _ := checks p codes = true
  completeness := by
    intro offset env input_var h_env input h_input h_assumptions
    exact ⟨completeness p codes n offset env input_var h_env input h_input h_assumptions,
      trivial⟩

theorem localLength (p : Par) (codes : Codes) (n : Nat)
    (i : Var (ProvableVector Ext p.S.kCol) (F P)) :
    (main p codes n i).localLength = 0 := rfl

/-- The output cells describe the new local point, group identifiers and group count. -/
def Represents (p : Par) (o : Outputs p.S.kCol (F P)) (d : St) : Prop :=
  o.psiSh.toList.map toE = d.loc.psiSh.map tw ∧
    o.gU = (d.loc.gU : F P) ∧ o.gOmega = (d.loc.gOmega : F P) ∧
    o.groups = (d.st.groups.size : F P)

/-- Under the layout's size bound, the identifier cells recover the actual natural numbers,
not just their residues. The exact-state theorem below does not need this extra bound. -/
theorem spec_numbers (p : Par) (codes : Codes) (n : Nat)
    (i : Vector (Ext (F P)) p.S.kCol) (o : Outputs p.S.kCol (F P))
    (hn : n + 2 < P) (h : Spec p codes n i o) :
    o.gU.val = n ∧ o.gOmega.val = omegaId p n ∧ o.groups.val = groupCount p n := by
  obtain ⟨_, _, hU, hO, hN⟩ := h
  rw [hU, hO, hN]
  cases hs : p.S.sharedSplitNeeded <;>
    simp only [omegaId, groupCount, hs, Bool.false_eq_true, if_false, if_true] <;>
    simp only [ZMod.val_natCast_of_lt (show n < P by omega),
      ZMod.val_natCast_of_lt (show n + 1 < P by omega), ZMod.val_natCast_of_lt hn, and_self]

/-- Binding the input vector also enforces the planned number of element draws. -/
theorem drawn_length (p : Par) (r : Fmt.RoundView)
    (i : Vector (Ext (F P)) p.S.kCol)
    (hi : i.toList.map toE = (Desc.K14.drawn r).map tw) :
    r.drawn.elems.length = p.S.kCol := by
  have h := congrArg List.length hi
  simpa [Desc.K14.drawn] using h.symm

/-- No success/guard hypothesis is assumed: all LIN point guards follow from the circuit spec. -/
theorem linPoint_of_spec (p : Par) (codes : Codes) (n : Nat) (d : St) (r : Fmt.RoundView)
    (i : Vector (Ext (F P)) p.S.kCol) (o : Outputs p.S.kCol (F P))
    (hc : d.st.codes = codes) (hn : d.st.groups.size = n)
    (hi : i.toList.map toE = (Desc.K14.drawn r).map tw) (h : Spec p codes n i o) :
    Desc.K14.linPoint p d [r] = some (next p d r) ∧ Represents p o (next p d r) := by
  obtain ⟨hcheck, hpoint, hU, hO, hN⟩ := h
  refine ⟨linPoint_eq p d r (by simpa [hc] using hcheck), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [next, hpoint] using hi
  · simpa only [next, hn] using hU
  · simpa only [next, hn] using hO
  · simpa only [next_groups_size, hn] using hN

/-- Circuit acceptance implies that upstream LIN point returns the exact updated state. -/
theorem linPoint_of_circuit (p : Par) (codes : Codes) (n : Nat) (d : St) (r : Fmt.RoundView)
    (hc : d.st.codes = codes) (hn : d.st.groups.size = n) :
    Soundness (F P) (main p codes n)
      (fun i => i.toList.map toE = (Desc.K14.drawn r).map tw)
      (fun _ o => Desc.K14.linPoint p d [r] = some (next p d r) ∧
        Represents p o (next p d r)) := by
  intro offset env input_var input hi ha hh
  obtain ⟨hs, hr⟩ := soundness p codes n offset env input_var input hi trivial hh
  exact ⟨linPoint_of_spec p codes n d r input _ hc hn ha hs, hr⟩

end FlashVerify.Lane.Prox.K14LinPoint
