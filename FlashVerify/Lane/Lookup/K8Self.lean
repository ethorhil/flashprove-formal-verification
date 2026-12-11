import FlashVerify.Lane.Lookup.K8Col
import Johnson.Desc.First.TailClaims.SelfTests

/-! The complete first self-test, with the actual upstream array addresses.
`Plan.valid` contains only shape/bounds checks. It is a layout parameter, never
a witness bit. Every field-valued check is performed by the circuit. The record
encoding `selfInput` binds those cells to the upstream arrays (including getD's
zero defaults); no successful upstream guard is a soundness assumption.

This module does not implement rkSelfTestP or equation generation. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Self
open OnBytes OnBytes.Model OnBytes.Model.HTailF2
open VerifiableInference.Desc.First.TailClaims FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 200000
set_option Elab.async false

theorem allFrom_iff (f : Nat → Bool) (n a : Nat) :
    allFrom f n a = true ↔ ∀ j, j < n → f (a + j) = true := by
  induction n generalizing a with
  | zero => simp [allFrom]
  | succ n ih =>
    rw [allFrom, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j => simpa only [Nat.add_assoc, Nat.add_comm 1] using hs j (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun j hj => by
        simpa only [Nat.add_assoc, Nat.add_comm 1] using h (j+1) (by omega)⟩

def FirstOK (tl : HTailF2) (nU : Array Nat) (F : Fork) : Prop :=
  nU = tl.nUF ∧
  (selfUnits tl nU F && selfDigits tl F && selfLinked tl F && selfPlanes tl F &&
    selfSymbols tl F) = true ∧
  tl.lsTail.size = tl.slotB - tl.slotA ∧ selfSlots tl F = true

theorem guard_next_iff {α : Type} (p : Prop) [Decidable p] (e : String)
    (x : Except String α) (a : α) :
    (if p then x else .error e) = .ok a ↔ p ∧ x = .ok a := by
  by_cases hp : p
  · simp [hp]
  · simp only [hp, false_and, iff_false]
    intro h
    cases h

theorem first_ok_iff (tl : HTailF2) (nU : Array Nat) (F : Fork) :
    selfTestP tl nU F = .ok () ↔ FirstOK tl nU F := by
  unfold selfTestP FirstOK
  simp only [bind, Except.bind, pure, Except.pure, beq_iff_eq]
  simp only [guard_next_iff]
  simp

structure Plan where
  valid : Bool
  words : List E

def Plan.check (p : Plan) : Bool := p.valid && p.words.all (!isZeroE ·)

def empty : Plan := ⟨true, []⟩
def join (a b : Plan) : Plan := ⟨a.valid && b.valid, a.words ++ b.words⟩
def collect {α : Type} (xs : List α) (f : α → Plan) : Plan :=
  xs.foldr (fun x a => join (f x) a) empty
def interval (xs : Array E) (first count : Nat) : Plan :=
  ⟨decide (first + count ≤ xs.size), (xs.extract first (first + count)).toList⟩
def single (x : E) : Plan := ⟨true, [x]⟩

theorem check_empty : empty.check = true := rfl
theorem check_join (a b : Plan) : (join a b).check = (a.check && b.check) := by
  simp [Plan.check, join, List.all_append, Bool.and_assoc, Bool.and_left_comm]
theorem check_collect {α : Type} (xs : List α) (f : α → Plan) :
    (collect xs f).check = xs.all (fun x => (f x).check) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [collect, List.foldr_cons, List.all_cons, check_join] using
      (congrArg (fun z => (f x).check && z) ih)
theorem check_interval (xs : Array E) (first count : Nat) :
    (interval xs first count).check = noneZero xs first count := by
  simp only [interval, Plan.check, noneZero, Array.all_toList]
theorem check_single (x : E) : (single x).check = !isZeroE x := by
  simp [single, Plan.check]

def units (tl : HTailF2) (nU : Array Nat) (F : Fork) : Plan :=
  collect (List.range 3) fun n =>
    match tl.ix.U.getD n none with
    | none => empty
    | some t =>
      let Kw := (F.trees.getD t {}).K
      collect (List.range (nU.getD n 0)) fun x =>
        single ((weightsOf F t (x / Kw)).getD (x % Kw) zeroE)
def digits (tl : HTailF2) (F : Fork) : Plan :=
  collect (List.range tl.zzBlocks) fun b =>
    join (interval (weightsOf F tl.ix.ZZ b) 0 tl.mz)
      (interval (weightsOf F tl.ix.ZZ (tl.zzBlocks + b)) tl.mz tl.mz)
def linked (tl : HTailF2) (F : Fork) : Plan :=
  join (interval (weightsOf F tl.ix.ZZ tl.zzRowReads) 0 (2 * tl.mz))
    (interval (weightsOf F tl.ix.ZZ tl.zzRowTies) 0 (2 * tl.mz))
def planes (tl : HTailF2) (F : Fork) : Plan :=
  collect (List.range 3) fun r => interval (weightsOf F tl.ix.BZ r) 0 tl.bzColumns
def symbols (tl : HTailF2) (F : Fork) : Plan :=
  collect (List.range tl.NM) fun mu =>
    let s := tl.shp.getD mu {}
    interval (weightsOf F (tl.gtTree.getD mu 0) 0) 0 (s.J * s.k)
def selfPlan (tl : HTailF2) (nU : Array Nat) (F : Fork) : Plan :=
  join (join (join (join (units tl nU F) (digits tl F)) (linked tl F)) (planes tl F))
    (symbols tl F)

theorem check_units (tl : HTailF2) (nU : Array Nat) (F : Fork) :
    (units tl nU F).check = selfUnits tl nU F := by
  simp only [units, selfUnits, check_collect]
  congr 1
  funext n
  cases h : tl.ix.U.getD n none with
  | none => simp only [check_empty]
  | some t =>
    simp only [check_collect, check_single]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, allBelow, allFrom_iff, Nat.zero_add]
theorem check_digits (tl : HTailF2) (F : Fork) :
    (digits tl F).check = selfDigits tl F := by
  simp only [digits, selfDigits, check_collect, check_join, check_interval]
theorem check_linked (tl : HTailF2) (F : Fork) :
    (linked tl F).check = selfLinked tl F := by
  simp only [linked, selfLinked, check_join, check_interval]
theorem check_planes (tl : HTailF2) (F : Fork) :
    (planes tl F).check = selfPlanes tl F := by
  simp only [planes, selfPlanes, check_collect, check_interval]
theorem check_symbols (tl : HTailF2) (F : Fork) :
    (symbols tl F).check = selfSymbols tl F := by
  simp only [symbols, selfSymbols, check_collect, check_interval]
theorem check_selfPlan (tl : HTailF2) (nU : Array Nat) (F : Fork) :
    (selfPlan tl nU F).check =
      (selfUnits tl nU F && selfDigits tl F && selfLinked tl F && selfPlanes tl F && selfSymbols tl F) := by
  simp only [selfPlan, check_join, check_units, check_digits, check_linked, check_planes, check_symbols]

/-- Canonical words are needed only for completeness of the word/field bridge. -/
theorem nonzero_iff (x : E) (hx : okE x = true) :
    K8Word.readE x ≠ 0 ↔ isZeroE x = false := by
  constructor
  · exact K8Col.isZeroE_false x
  · intro h hz
    have := (OnBytes.Slice.isZeroE_iff x hx).2 hz
    simp_all

def readExt (x : E) : Ext (ZMod Code.pGold) :=
  ⟨(K8Word.readE x).c0, (K8Word.readE x).c1, (K8Word.readE x).c2⟩
theorem toE_readExt (x : E) : toE (readExt x) = K8Word.readE x := rfl

structure Cells (n k : Nat) (F : Type) where
  nz : Vector (Ext F) n
  current : Vector (Ext F) k
  saved : Vector (Ext F) k
deriving ProvableStruct

def sameMain (i : Var Pair (ZMod Code.pGold)) : Circuit (ZMod Code.pGold)
    (Var Ext (ZMod Code.pGold)) := do
  i.a.c0 === i.b.c0
  i.a.c1 === i.b.c1
  i.a.c2 === i.b.c2
  return i.a
instance sameElaborated : ElaboratedCircuit (ZMod Code.pGold) Pair Ext sameMain := by
  elaborate_circuit
theorem same_soundness : GeneralFormalCircuit.Soundness (ZMod Code.pGold) sameMain
    (fun _ _ => True) (fun i _ _ => toE i.a = toE i.b) := by
  circuit_proof_start [sameMain]
  obtain ⟨h0, h1, h2⟩ := h_holds
  exact Code.Cubic.ext h0 h1 h2
theorem same_completeness : GeneralFormalCircuit.Completeness (ZMod Code.pGold) sameMain
    (fun i _ _ => toE i.a = toE i.b) (fun _ _ _ => True) := by
  circuit_proof_start [sameMain]
  exact ⟨congrArg Code.Cubic.c0 h_assumptions, congrArg Code.Cubic.c1 h_assumptions,
    congrArg Code.Cubic.c2 h_assumptions⟩
def sameCircuit : GeneralFormalCircuit (ZMod Code.pGold) Pair Ext where
  main := sameMain
  ProverAssumptions i _ _ := toE i.a = toE i.b
  Spec i _ _ := toE i.a = toE i.b
  soundness := same_soundness
  completeness := same_completeness

def slotPairs {n k : Nat} (i : Var (Cells n k) (ZMod Code.pGold)) :
    Vector (Var Pair (ZMod Code.pGold)) k :=
  i.current.zipWith (fun a b => (⟨a, b⟩ : Var Pair (ZMod Code.pGold))) i.saved

/-- The shape bit is fixed by the layout; a false layout yields 1 = 0.
No prover-provided success flag or semantic assertion is used. -/
def main {n k : Nat} (valid : Bool) (i : Var (Cells n k) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var (ProvableVector Ext n) (ZMod Code.pGold)) := do
  (if valid then (0 : Expression (ZMod Code.pGold)) else 1) === 0
  let out ← Circuit.map i.nz fun x => K8Col.circuit x
  let _ ← Circuit.map (slotPairs i) fun ab => sameCircuit ab
  return out
instance elaborated {n k : Nat} (valid : Bool) :
    ElaboratedCircuit (ZMod Code.pGold) (Cells n k) (ProvableVector Ext n) (main valid) := by
  elaborate_circuit

def Spec {n k : Nat} (valid : Bool) (i : Cells n k (ZMod Code.pGold)) : Prop :=
  valid = true ∧ (∀ j : Fin n, toE i.nz[j] ≠ 0) ∧
    ∀ j : Fin k, toE i.current[j] = toE i.saved[j]

theorem soundness {n k : Nat} (valid : Bool) :
    GeneralFormalCircuit.Soundness (ZMod Code.pGold) (main (n := n) (k := k) valid)
      (fun _ _ => True) (fun i _ _ => Spec valid i) := by
  circuit_proof_start [main, K8Col.circuit, sameCircuit]
  obtain ⟨hv, hn, he⟩ := h_holds
  refine ⟨?_, ?_, ?_⟩
  · cases valid <;> simp_all [circuit_norm]
  · intro j
    have hj := (hn j).1
    simpa [circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using hj
  · intro j
    have hj := he j
    simpa [slotPairs, circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using hj

theorem completeness {n k : Nat} (valid : Bool) :
    GeneralFormalCircuit.Completeness (ZMod Code.pGold) (main (n := n) (k := k) valid)
      (fun i _ _ => Spec valid i) (fun _ _ _ => True) := by
  circuit_proof_start [main, K8Col.circuit, sameCircuit]
  obtain ⟨hv, hn, he⟩ := h_assumptions
  refine ⟨?_, ?_, ?_⟩
  · simp [hv, circuit_norm]
  · intro j
    simpa [circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using hn j
  · intro j
    simpa [slotPairs, circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using he j

def circuit {n k : Nat} (valid : Bool) :
    GeneralFormalCircuit (ZMod Code.pGold) (Cells n k) (ProvableVector Ext n) where
  main := main valid
  ProverAssumptions i _ _ := Spec valid i
  Spec i _ _ := Spec valid i
  soundness := soundness valid
  completeness := completeness valid

def slotWindow (tl : HTailF2) (F : Fork) : Array E := F.LS.extract tl.slotA tl.slotB

def selfValid (tl : HTailF2) (nU : Array Nat) (F : Fork) : Bool :=
  (nU == tl.nUF) && (selfPlan tl nU F).valid &&
    (tl.lsTail.size == tl.slotB - tl.slotA) &&
    ((slotWindow tl F).size == tl.lsTail.size)

/-- The representation is a function of the actual record, not free guard
operands. Specialization fixes the lengths, bounds, and routes from public
shape data. An enclosing state relation must use precisely this encoding. -/
def selfInput (tl : HTailF2) (nU : Array Nat) (F : Fork) :
    Cells (selfPlan tl nU F).words.length tl.lsTail.size (ZMod Code.pGold) where
  nz := Vector.ofFn fun j => readExt ((selfPlan tl nU F).words[j])
  current := Vector.ofFn fun j => readExt ((slotWindow tl F).getD j.val zeroE)
  saved := Vector.ofFn fun j => readExt (tl.lsTail.getD j.val zeroE)

theorem list_nonzero_iff (xs : List E)
    (hc : ∀ x ∈ xs, okE x = true) :
    (∀ j : Fin xs.length, K8Word.readE xs[j.val] ≠ 0) ↔ xs.all (!isZeroE ·) = true := by
  simp only [List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (nonzero_iff _ (hc _ (List.getElem_mem hj))).1 (h ⟨j, hj⟩)
  · intro h j
    exact (nonzero_iff _ (hc _ (List.getElem_mem j.isLt))).2 (h _ (List.getElem_mem j.isLt))

theorem array_reads_iff (xs ys : Array E) (hlen : xs.size = ys.size)
    (cx : ∀ x ∈ xs, okE x = true)
    (cy : ∀ y ∈ ys, okE y = true) :
    (∀ j : Fin ys.size, K8Word.readE (xs.getD j.val zeroE) =
      K8Word.readE (ys.getD j.val zeroE)) ↔ xs = ys := by
  constructor
  · intro h
    apply Array.ext hlen
    intro j hx hy
    have hh := h ⟨j, hy⟩
    rw [← Array.getElem_eq_getD (h := hx) zeroE,
      ← Array.getElem_eq_getD (h := hy) zeroE] at hh
    exact beq_iff_eq.mp ((OnBytes.Slice.beq_iff_readE _ _ (cx _ (Array.getElem_mem hx))
      (cy _ (Array.getElem_mem hy))).2 hh)
  · rintro rfl
    intro j
    rfl

/-- Exact bidirectional upstream bridge for the entire first self-test.
Canonicity binds word equality to field equality. No successful guard,
nonzero value, equality, or upstream execution is assumed. -/
theorem spec_iff_selfTest (tl : HTailF2) (nU : Array Nat) (F : Fork)
    (cn : ∀ x ∈ (selfPlan tl nU F).words, okE x = true)
    (cw : ∀ x ∈ slotWindow tl F, okE x = true)
    (cs : ∀ x ∈ tl.lsTail, okE x = true) :
    Spec (selfValid tl nU F) (selfInput tl nU F) ↔ selfTestP tl nU F = .ok () := by
  rw [first_ok_iff]
  unfold Spec selfInput
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, toE_readExt]
  rw [list_nonzero_iff _ cn]
  unfold selfValid FirstOK
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨hn, hv⟩, hs⟩, hl⟩, hz, he⟩
    have eqs := (array_reads_iff _ _ hl cw cs).1 he
    refine ⟨hn, ?_, hs, ?_⟩
    · have hc : (selfPlan tl nU F).check = true := by
        simpa only [Plan.check, Bool.and_eq_true] using (And.intro hv hz)
      rw [check_selfPlan] at hc
      simpa only [Bool.and_eq_true] using hc
    · simpa only [selfSlots, slotWindow, beq_iff_eq] using eqs
  · rintro ⟨hn, hp, hs, he⟩
    have eqs : slotWindow tl F = tl.lsTail := by
      simpa only [selfSlots, slotWindow, beq_iff_eq] using he
    have hl : (slotWindow tl F).size = tl.lsTail.size := congrArg Array.size eqs
    have hc : (selfPlan tl nU F).check = true := by
      rw [check_selfPlan]
      simpa only [Bool.and_eq_true] using hp
    have hf : (selfPlan tl nU F).valid = true ∧
        (selfPlan tl nU F).words.all (!isZeroE ·) = true := by
      simpa only [Plan.check, Bool.and_eq_true] using hc
    obtain ⟨hv, hz⟩ := hf
    exact ⟨⟨⟨⟨hn, hv⟩, hs⟩, hl⟩, hz, (array_reads_iff _ _ hl cw cs).2 eqs⟩

end FlashVerify.Lane.Lookup.K8Claims.Self
