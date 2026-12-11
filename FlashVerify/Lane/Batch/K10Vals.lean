import FlashVerify.Lane.Batch.K10Step
import FlashVerify.Transcript.Positions

/-!
# K10-C: `closeValsB`, with a checked fold-row operand stream

`closeVals_iff` has no premise. The Bool does not test the later FOLD rounds: their
shape belongs to `close_yes_split`, and their arithmetic to `K10.k10_sound`.

`foldTests` compiles **all** of `Own.foldRowFits`, including the literal UInt64
coordinates of dense-variable markers, to equalities, inequalities and disequalities
of natural operands. No reduction modulo the field is used for those comparisons.
`FoldRead` below is the named missing read: the complete batched row's operands,
in this order, from the run-row blob / its batching recipe, not just its target and
mask vector. `OwnBatch.Out` alone does not determine its main and kept forms.
The small shape view `K10Cells.relShape` does not contain these operands.

The check circuit is generic in the three operand counts. Bounds of 32 bits are
needed only for the inequality row's completeness. Soundness assumes no bounds
and no checked property. Operand transport, including the sums/powers in slice
bounds and table sizes, is explicit in `FoldRead`; this file does not build the
blob reader or the form-recipe circuit that supplies that transport.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10Vals

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open ProofFile.Honest.K10.YesFree
open FlashVerify.E3 (P Ext toE maddSpec)

def inputOf (s : Rec) (D : BaseData) : RunInput :=
  ⟨Own.layoutOf s.st D.G, Slice.runRows s.st D.G⟩

/-- Exactly the value decision: base data, one BAT draw, a returned row, its fit. -/
def ValsOk (s : Rec) (rs : List Fmt.RoundView) : Prop :=
  ∃ D t row, baseData s = some D ∧ batDraw rs = [t] ∧
    Own.batch (D.S1 s) s.frame.group (inputOf s D) (E.ofTriple t) = some row ∧
    Own.foldRowFits (spent (D.S1 s) D.m) (D.F s) row = true

theorem closeVals_iff (s : Rec) (rs : List Fmt.RoundView) :
    closeValsB s rs = true ↔ ValsOk s rs := by
  unfold closeValsB ValsOk inputOf
  constructor
  · intro h
    split at h
    · rename_i D t hD ht
      split at h
      · rename_i row hr
        exact ⟨D, t, row, hD, ht, hr, h⟩
      · cases h
    · cases h
  · rintro ⟨D, t, row, hD, ht, hr, hf⟩
    rw [hD, ht]
    dsimp only
    rw [hr]
    exact hf

/-! A small compiler to natural operand tests. -/

structure Tests where
  eqs : List (Nat × Nat) := []
  les : List (Nat × Nat) := []
  nes : List (Nat × Nat) := []

def Tests.Holds (t : Tests) : Prop :=
  (∀ q ∈ t.eqs, q.1 = q.2) ∧ (∀ q ∈ t.les, q.1 ≤ q.2) ∧ ∀ q ∈ t.nes, q.1 ≠ q.2

def join (a b : Tests) : Tests := ⟨a.eqs ++ b.eqs, a.les ++ b.les, a.nes ++ b.nes⟩
def eqT (a b : Nat) : Tests := ⟨[(a, b)], [], []⟩
def leT (a b : Nat) : Tests := ⟨[], [(a, b)], []⟩
def neT (a b : Nat) : Tests := ⟨[], [], [(a, b)]⟩
def collect {α : Type} (l : List α) (f : α → Tests) : Tests :=
  l.foldr (fun a acc => join (f a) acc) {}

@[simp] theorem holds_empty : Tests.Holds {} := by simp [Tests.Holds]
@[simp] theorem holds_eq (a b : Nat) : (eqT a b).Holds ↔ a = b := by simp [Tests.Holds, eqT]
@[simp] theorem holds_le (a b : Nat) : (leT a b).Holds ↔ a ≤ b := by simp [Tests.Holds, leT]
@[simp] theorem holds_ne (a b : Nat) : (neT a b).Holds ↔ a ≠ b := by simp [Tests.Holds, neT]
@[simp] theorem holds_join (a b : Tests) : (join a b).Holds ↔ a.Holds ∧ b.Holds := by
  simp only [Tests.Holds, join, List.forall_mem_append]
  tauto

@[simp] theorem holds_collect {α : Type} (l : List α) (f : α → Tests) :
    (collect l f).Holds ↔ ∀ a ∈ l, (f a).Holds := by
  induction l with
  | nil => simp [collect, Tests.Holds]
  | cons a l ih =>
    change (join (f a) (collect l f)).Holds ↔ _
    rw [holds_join, ih]
    simp only [List.forall_mem_cons]

/-- Literal word equality, not equality modulo Goldilocks. -/
def elemTests (a b : E) : Tests :=
  ⟨[(a.c0.toNat, b.c0.toNat), (a.c1.toNat, b.c1.toNat), (a.c2.toNat, b.c2.toNat)], [], []⟩

theorem elemTests_iff (a b : E) : (elemTests a b).Holds ↔ a = b := by
  simp only [Tests.Holds, elemTests, List.mem_cons, forall_eq_or_imp,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, UInt64.toNat_inj]
  exact ⟨fun h => E.ext3 h.1 h.2.1 h.2.2, fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩

def distinctTests : List Nat → Tests
  | [] => {}
  | d :: ds => join (collect ds (neT d)) (distinctTests ds)

theorem distinctTests_iff (ds : List Nat) : (distinctTests ds).Holds ↔ ds.Nodup := by
  induction ds with
  | nil => simp [distinctTests, Tests.Holds]
  | cons d ds ih =>
    simp only [distinctTests, holds_join, holds_collect, holds_ne, ih, List.nodup_cons]
    constructor
    · rintro ⟨hn, ht⟩
      exact ⟨fun hd => hn d hd rfl, ht⟩
    · rintro ⟨hn, ht⟩
      exact ⟨fun a ha he => hn (he.symm ▸ ha), ht⟩

def markerTests (v : Tensor) (d : Nat) : Tests :=
  match v.pairs[d]? with
  | none => eqT 0 1
  | some ab => join (elemTests ab.1 oneE) (elemTests ab.2 oneE)

theorem markerTests_iff (v : Tensor) (d : Nat) :
    (markerTests v d).Holds ↔ v.pairs[d]? = some (oneE, oneE) := by
  unfold markerTests
  cases h : v.pairs[d]? with
  | none => simp
  | some ab => simp [elemTests_iff, Prod.ext_iff]

def tensorTests (v : Tensor) : Tests :=
  join (leT v.pairs.length 63)
    (join (if v.denseVars.isEmpty then {} else leT (v.first + 2 ^ v.denseVars.length) v.values.size)
      (join (collect v.denseVars (markerTests v)) (distinctTests v.denseVars)))

theorem tensorTests_iff (v : Tensor) : (tensorTests v).Holds ↔ Own.tensorInOrder v = true := by
  unfold tensorTests Own.tensorInOrder
  simp only [holds_join, holds_le, holds_collect, markerTests_iff, distinctTests_iff,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, Bool.or_eq_true]
  cases v.denseVars.isEmpty <;> simp [Tests.Holds, leT, and_assoc]

def formTests (f : Form) (vars : Nat) : Tests :=
  join (collect f.tensors fun v => join (eqT v.pairs.length vars) (tensorTests v))
    (collect f.entries fun e => leT (e.1 + 1) (2 ^ vars))

theorem formTests_iff (f : Form) (vars : Nat) :
    (formTests f vars).Holds ↔ Own.formFits f vars = true := by
  simp only [formTests, holds_join, holds_collect, holds_eq, holds_le, tensorTests_iff,
    Own.formFits, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  simp only [Nat.add_one_le_iff]

def keptTests (S : Statement) (F : FoldShape) (f : KeptForm) : Tests :=
  join (eqT (if (match F.layout.members.idxOf? f.oracle with
    | some i => F.layout.kept.getD i false
    | none => false) then 1 else 0) 1) (formTests f.c (S.tableBits f.oracle .main))

def foldTests (S : Statement) (F : FoldShape) (row : GroupRow) : Tests :=
  join (formTests row.c (F.layout.k + ceilLog2 (S.codes.base.getD F.code default).ell))
    (join (eqT row.d.size ((S.codes.mask.getD F.maskCode default).ell * 2 ^ F.layout.h))
      (collect row.kept.toList (keptTests S F)))

/-- Every operand test, including kept forms, is exactly upstream's fold-row test. -/
theorem foldTests_iff (S : Statement) (F : FoldShape) (row : GroupRow) :
    (foldTests S F row).Holds ↔ Own.foldRowFits S F row = true := by
  simp only [foldTests, holds_join, holds_collect, holds_eq, formTests_iff, keptTests,
    Own.foldRowFits, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem,
    Array.mem_toList_iff,
    and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro f
  apply imp_congr_right
  intro _
  cases F.layout.members.idxOf? f.oracle with
  | none => simp
  | some i => cases F.layout.kept.getD i false <;> simp

/-! The three check rows and their composition. -/

structure PairCells (F : Type) where
  a : F
  b : F
deriving ProvableStruct

def absPair (x : PairCells (F P)) : Nat × Nat := (x.a.val, x.b.val)

def eqMain (x : Var PairCells (F P)) : Circuit (F P) Unit := do
  assertZero (x.a - x.b)

instance eqElab : ElaboratedCircuit (F P) PairCells unit eqMain := by elaborate_circuit

def EqRow : GeneralFormalCircuit (F P) PairCells unit where
  main := eqMain
  Assumptions _ _ := True
  Spec x _ _ := x.a.val = x.b.val
  ProverAssumptions x _ _ := x.a.val = x.b.val
  ProverSpec x _ _ := x.a.val = x.b.val
  soundness := by
    circuit_proof_start [eqMain]
    exact congrArg ZMod.val (sub_eq_zero.mp h_holds)
  completeness := by
    circuit_proof_start [eqMain]
    exact ⟨sub_eq_zero.mpr (ZMod.val_injective P h_assumptions), h_assumptions⟩

open FlashVerify.Transcript.Positions (pow_lt_P)

def leMain (x : Var PairCells (F P)) : Circuit (F P) Unit := do
  let d : Expression (F P) ← witness
    (Witgen.FExpr.expr (x.b - x.a) : field (Witgen.FExpr (F P)))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.a
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) d
  assertZero (x.b - x.a - d)

instance leElab : ElaboratedCircuit (F P) PairCells unit leMain := by elaborate_circuit

theorem le_sound : GeneralFormalCircuit.Soundness (Input := PairCells) (Output := unit)
    (F P) leMain (fun _ _ => True) (fun x _ _ => x.a.val ≤ x.b.val) := by
  circuit_proof_start [leMain]
  obtain ⟨ha, hd, he⟩ := h_holds
  have ha : input_a.val < 2 ^ 32 := ha trivial
  have hd : (env.get i₀).val < 2 ^ 32 := hd trivial
  have hp : 2 ^ 32 + 2 ^ 32 < P := by decide
  have hsum : input_a.val + (env.get i₀).val < P := by omega
  have he' : input_b = input_a + env.get i₀ := by linear_combination he
  have heval := congrArg ZMod.val he'
  rw [ZMod.val_add_of_lt hsum] at heval
  refine ⟨?_, Or.inr trivial, Or.inr trivial⟩
  rw [heval]
  exact Nat.le_add_right _ _

theorem le_complete : GeneralFormalCircuit.Completeness (Input := PairCells) (Output := unit)
    (F P) leMain (fun x _ _ => x.a.val ≤ x.b.val ∧ x.b.val < 2 ^ 32)
      (fun x _ _ => x.a.val ≤ x.b.val) := by
  circuit_proof_start [leMain]
  obtain ⟨hle, hb⟩ := h_assumptions
  have hd : (input_b - input_a).val < 2 ^ 32 := by rw [ZMod.val_sub hle]; omega
  refine ⟨⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩, ?_⟩, hle⟩
  · change input_a.val < 2 ^ 32
    exact lt_of_le_of_lt hle hb
  · simpa only [h_env] using hd
  · rw [h_env]; ring

def LeRow : GeneralFormalCircuit (F P) PairCells unit where
  main := leMain
  Assumptions _ _ := True
  Spec x _ _ := x.a.val ≤ x.b.val
  ProverAssumptions x _ _ := x.a.val ≤ x.b.val ∧ x.b.val < 2 ^ 32
  ProverSpec x _ _ := x.a.val ≤ x.b.val
  soundness := le_sound
  completeness := le_complete

def neMain (x : Var PairCells (F P)) : Circuit (F P) Unit := do
  let inv : Expression (F P) ← witness
    (Witgen.FExpr.inv (Witgen.FExpr.expr (x.a - x.b)) : field (Witgen.FExpr (F P)))
  assertZero ((x.a - x.b) * inv - 1)

instance neElab : ElaboratedCircuit (F P) PairCells unit neMain := by elaborate_circuit

def NeRow : GeneralFormalCircuit (F P) PairCells unit where
  main := neMain
  Assumptions _ _ := True
  Spec x _ _ := x.a.val ≠ x.b.val
  ProverAssumptions x _ _ := x.a.val ≠ x.b.val
  ProverSpec x _ _ := x.a.val ≠ x.b.val
  soundness := by
    circuit_proof_start [neMain]
    intro he
    have he' := ZMod.val_injective P he
    rw [he', sub_self, zero_mul, zero_sub] at h_holds
    exact neg_ne_zero.mpr one_ne_zero h_holds
  completeness := by
    circuit_proof_start [neMain]
    have hn : input_a - input_b ≠ 0 := by
      intro he
      exact h_assumptions (congrArg ZMod.val (sub_eq_zero.mp he))
    exact ⟨by rw [h_env, mul_inv_cancel₀ hn, sub_self], h_assumptions⟩

structure FoldCells (e l n : Nat) (F : Type) where
  eqs : ProvableVector PairCells e F
  les : ProvableVector PairCells l F
  nes : ProvableVector PairCells n F
deriving ProvableStruct

def foldMain (e l n : Nat) (x : Var (FoldCells e l n) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach x.eqs fun q => EqRow q
  Circuit.forEach x.les fun q => LeRow q
  Circuit.forEach x.nes fun q => NeRow q

instance foldElab (e l n : Nat) :
    ElaboratedCircuit (F P) (FoldCells e l n) unit (foldMain e l n) := by elaborate_circuit

def FoldSpec {e l n : Nat} (x : FoldCells e l n (F P)) : Prop :=
  (∀ i : Fin e, x.eqs[i].a.val = x.eqs[i].b.val) ∧
  (∀ i : Fin l, x.les[i].a.val ≤ x.les[i].b.val) ∧
    ∀ i : Fin n, x.nes[i].a.val ≠ x.nes[i].b.val

def FoldHonest {e l n : Nat} (x : FoldCells e l n (F P)) : Prop :=
  FoldSpec x ∧ ∀ i : Fin l, x.les[i].b.val < 2 ^ 32

theorem eval_pair_at {m : Nat} (env : Environment (F P))
    (v : Var (ProvableVector PairCells m) (F P)) (x : ProvableVector PairCells m (F P))
    (h : eval env v = x) (i : Fin m) : ProvableStruct.eval env v[i.val] = x[i.val] := by
  rw [← h, eval_vector]
  simp [ProvableStruct.eval_eq_eval]

theorem fold_soundness (e l n : Nat) :
    GeneralFormalCircuit.Soundness (Input := FoldCells e l n) (Output := unit) (F P)
      (foldMain e l n) (fun _ _ => True) (fun x _ _ => FoldSpec x) := by
  circuit_proof_start [foldMain, EqRow, LeRow, NeRow]
  obtain ⟨he, hl, hn⟩ := h_holds
  obtain ⟨hiE, hiL, hiN⟩ := h_input
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h := he i
    have hv := eval_pair_at env input_var_eqs input_eqs hiE i
    simpa only [hv] using h
  · intro i
    have h := hl i
    have hv := eval_pair_at env input_var_les input_les hiL i
    simpa only [hv] using h
  · intro i
    have h := hn i
    have hv := eval_pair_at env input_var_nes input_nes hiN i
    simpa only [hv] using h

theorem fold_completeness (e l n : Nat) :
    GeneralFormalCircuit.Completeness (Input := FoldCells e l n) (Output := unit) (F P)
      (foldMain e l n) (fun x _ _ => FoldHonest x) (fun x _ _ => FoldSpec x) := by
  circuit_proof_start [foldMain, EqRow, LeRow, NeRow]
  obtain ⟨⟨he, hl, hn⟩, hb⟩ := h_assumptions
  obtain ⟨hiE, hiL, hiN⟩ := h_input
  refine ⟨⟨?_, ?_, ?_⟩, ⟨he, hl, hn⟩⟩
  · intro i
    have hv := eval_pair_at env input_var_eqs input_eqs hiE i
    simpa only [hv] using he i
  · intro i
    have hv := eval_pair_at env input_var_les input_les hiL i
    simpa only [hv] using And.intro (hl i) (hb i)
  · intro i
    have hv := eval_pair_at env input_var_nes input_nes hiN i
    simpa only [hv] using hn i

/-- Full fold-row check on its operand stream; no correctness premise for soundness. -/
def FoldRow (e l n : Nat) : GeneralFormalCircuit (F P) (FoldCells e l n) unit where
  main := foldMain e l n
  Assumptions _ _ := True
  Spec x _ _ := FoldSpec x
  ProverAssumptions x _ _ := FoldHonest x
  ProverSpec x _ _ := FoldSpec x
  soundness := fold_soundness e l n
  completeness := fold_completeness e l n

def readTests {e l n : Nat} (x : FoldCells e l n (F P)) : Tests :=
  ⟨x.eqs.toList.map absPair, x.les.toList.map absPair, x.nes.toList.map absPair⟩

theorem all_read {n : Nat} (v : ProvableVector PairCells n (F P)) (p : Nat × Nat → Prop) :
    (∀ q ∈ v.toList.map absPair, p q) ↔ ∀ i : Fin n, p (absPair v[i]) := by
  simp only [List.forall_mem_map]
  constructor
  · intro h i
    exact h _ (by simp)
  · intro h q hq
    have hq' : q ∈ v := by simpa using hq
    obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.1 hq'
    exact h ⟨i, hi⟩

theorem readTests_iff {e l n : Nat} (x : FoldCells e l n (F P)) :
    (readTests x).Holds ↔ FoldSpec x := by
  simp only [Tests.Holds, readTests, all_read, FoldSpec, absPair]

/-- Missing operand read from the **full** batched row / its recipe. This is an
equality of data, not an assumption that any of the tests succeeds. It includes
all source fields and the arithmetic operands enumerated by `foldTests`.
Needs: main/kept tensor pair counts, denseVars, first, values.size; dense marker
raw words; entry indices; d.size; kept oracle IDs and their layout kept flags;
the codes' ell, layout k/h and kept members' tableBits. Row targets, d values,
entry coefficients, tensor scale and dense values are never operands here. -/
def FoldRead {e l n : Nat} (S : Statement) (Fs : FoldShape) (row : GroupRow)
    (x : FoldCells e l n (F P)) : Prop := readTests x = foldTests S Fs row

theorem foldRow_sound {e l n : Nat} {S : Statement} {Fs : FoldShape} {row : GroupRow}
    {x : FoldCells e l n (F P)} (hr : FoldRead S Fs row x) (h : FoldSpec x) :
    Own.foldRowFits S Fs row = true := by
  apply (foldTests_iff S Fs row).1
  rw [← hr]
  exact (readTests_iff x).2 h

/-- Converse at cells read from that same complete row. The extra 32-bit bounds
for circuit completeness remain visible; they are not needed by this iff. -/
theorem foldRow_complete {e l n : Nat} {S : Statement} {Fs : FoldShape} {row : GroupRow}
    {x : FoldCells e l n (F P)} (hr : FoldRead S Fs row x)
    (h : Own.foldRowFits S Fs row = true) : FoldSpec x := by
  apply (readTests_iff x).1
  rw [hr]
  exact (foldTests_iff S Fs row).2 h

/-- The same circuit with its spec stated directly as upstream's Bool. Its
soundness assumption is solely the missing data read, never the checked fit.
The statement, shape and row occur in the proof interface, not as constants
in `main`, which is the same generic operand checker for all of them. -/
def foldRowCircuit (e l n : Nat) (S : Statement) (Fs : FoldShape) (row : GroupRow) :
    GeneralFormalCircuit (F P) (FoldCells e l n) unit where
  main := foldMain e l n
  Assumptions x _ := FoldRead S Fs row x
  Spec _ _ _ := Own.foldRowFits S Fs row = true
  ProverAssumptions x _ _ := FoldRead S Fs row x ∧ Own.foldRowFits S Fs row = true ∧
    ∀ i : Fin l, x.les[i].b.val < 2 ^ 32
  ProverSpec _ _ _ := Own.foldRowFits S Fs row = true
  soundness := by
    intro i env v x hi hr hh
    obtain ⟨hs, hreq⟩ := fold_soundness e l n i env v x hi trivial hh
    exact ⟨foldRow_sound hr hs, hreq⟩
  completeness := by
    intro i env v hw x hi h
    obtain ⟨hr, hf, hb⟩ := h
    obtain ⟨hh, -⟩ := fold_completeness e l n i env v hw x hi ⟨foldRow_complete hr hf, hb⟩
    exact ⟨hh, hf⟩

/-- The sparse chain's conclusion suffices, with the **full-row** read and the
new check. In particular `hbatch` is supplied by `K10Step.batch_of_sparse`, not
by a closing's guards (which would already assume the check being proved). -/
theorem vals_sound {s : Rec} {rs : List Fmt.RoundView} {D : BaseData} {t : Fmt.Ext}
    (hD : baseData s = some D) (ht : batDraw rs = [t])
    {e l n : Nat} {x : FoldCells e l n (F P)}
    (hbatch : ∃ row, Own.batch (D.S1 s) s.frame.group (inputOf s D) (E.ofTriple t) = some row ∧
      FoldRead (spent (D.S1 s) D.m) (D.F s) row x) (hcheck : FoldSpec x) :
    closeValsB s rs = true := by
  obtain ⟨row, hb, hr⟩ := hbatch
  exact (closeVals_iff s rs).2 ⟨D, t, row, hD, ht, hb, foldRow_sound hr hcheck⟩

theorem vals_complete {s : Rec} {rs : List Fmt.RoundView} (h : closeValsB s rs = true) :
    ∃ D t row, baseData s = some D ∧ batDraw rs = [t] ∧
      Own.batch (D.S1 s) s.frame.group (inputOf s D) (E.ofTriple t) = some row ∧
      ∀ e l n (x : FoldCells e l n (F P)),
        FoldRead (spent (D.S1 s) D.m) (D.F s) row x → FoldSpec x := by
  obtain ⟨D, t, row, hD, ht, hb, hf⟩ := (closeVals_iff s rs).1 h
  exact ⟨D, t, row, hD, ht, hb, fun _ _ _ _ hr => foldRow_complete hr hf⟩

/-- Direct connection to BX's sparse BAT/mask chain. The read must describe
the actual returned row, including its main and kept forms, not just `Out`. -/
theorem vals_of_sparse {s : Rec} {rs : List Fmt.RoundView} {D : BaseData} {t : Fmt.Ext}
    (hD : baseData s = some D) (ht : batDraw rs = [t])
    (hF : OwnBatch.Fits (D.S1 s) s.frame.group (inputOf s D))
    (hM : OwnBatch.MaskOk (D.S1 s) (inputOf s D)) (b : Nat → Bool)
    (hfree : ∀ i (h : i < (inputOf s D).rows.size), b i = false →
      K10Seq.MaskFree (inputOf s D).rows[i])
    (xc : Ext (F P)) (A W T : Nat → Ext (F P)) (Dc M : Nat → Nat → Ext (F P))
    (hbat : ∀ i < (inputOf s D).rows.size,
      K10.batSpec ⟨A i, W i, T i, xc⟩ ⟨A (i + 1), W (i + 1)⟩)
    (hA0 : toE (A 0) = 0) (hW0 : toE (W 0) = 1)
    (hmask : ∀ i < (inputOf s D).rows.size, ∀ J < OwnBatch.maskLen (inputOf s D), b i = true →
      maddSpec ⟨Dc J i, W i, M J i⟩ (Dc J (i + 1)))
    (hcopy : ∀ i < (inputOf s D).rows.size, ∀ J < OwnBatch.maskLen (inputOf s D), b i = false →
      toE (Dc J (i + 1)) = toE (Dc J i))
    (hD0 : ∀ J < OwnBatch.maskLen (inputOf s D), toE (Dc J 0) = 0)
    (hx : toE xc = FlashVerify.Round.tw (E.ofTriple t))
    (hT : ∀ i (h : i < (inputOf s D).rows.size),
      toE (T i) = FlashVerify.Round.tw (inputOf s D).rows[i].target)
    (hMt : ∀ J < OwnBatch.maskLen (inputOf s D), ∀ i (h : i < (inputOf s D).rows.size),
      b i = true → toE (M J i) =
        (inputOf s D).rows[i].maskSum Model.Reading.gl (D.S1 s) (inputOf s D).layout oneE J)
    {e l n : Nat} {x : FoldCells e l n (F P)}
    (hread : ∀ row, Own.batch (D.S1 s) s.frame.group (inputOf s D) (E.ofTriple t) = some row →
      FoldRead (spent (D.S1 s) D.m) (D.F s) row x) (hcheck : FoldSpec x) :
    closeValsB s rs = true := by
  obtain ⟨row, hb, -⟩ := K10Step.batch_of_sparse hF hM b hfree xc A W T Dc M
    hbat hA0 hW0 hmask hcopy hD0 hx hT hMt
  exact vals_sound hD ht ⟨row, hb, hread row hb⟩ hcheck

/-- This is the soundness direction of upstream's iff, without a `CloseBase`
or `Guards` assumption. Later FOLD arithmetic is checked by `k10_sound`. -/
theorem closing_of_vals {Cl : Type} (Q : Par) (s : Rec) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (hl : rs.length = 2 + Q.k)
    (hs : ShapedAll rs) (hshape : closeShapeB Q s = true) (hv : ValsOk s rs) :
    ∃ s', ((kind (Cl := Cl)) Q).decide s rs gs = .ok s' :=
  (close_yes_split Q s rs gs).2 ⟨hl, hs, hshape, (closeVals_iff s rs).2 hv⟩

/-! Exact local cell cost; operand reads / blob hashing are separate. -/

theorem eq_length (x : Var PairCells (F P)) (i : Nat) : (eqMain x).localLength i = 0 := by
  simp [eqMain, circuit_norm]

theorem le_length (x : Var PairCells (F P)) (i : Nat) : (leMain x).localLength i = 65 := by
  simp [leMain, circuit_norm, Gadgets.ToBits.rangeCheck, Gadgets.toBits]

theorem ne_length (x : Var PairCells (F P)) (i : Nat) : (neMain x).localLength i = 1 := by
  simp [neMain, circuit_norm]

theorem fold_localLength (e l n : Nat) (x : Var (FoldCells e l n) (F P)) (i : Nat) :
    (foldMain e l n x).localLength i = 65 * l + n := by
  simp [foldMain, EqRow, LeRow, NeRow, circuit_norm, Nat.mul_comm]

theorem fold_inputCells (e l n : Nat) : ProvableType.size (FoldCells e l n) = 2 * (e + l + n) := by
  simp [size, ProvableStruct.combinedSize, ProvableStruct.combinedSize']
  omega

theorem counts_of_read {e l n : Nat} {S : Statement} {Fs : FoldShape} {row : GroupRow}
    {x : FoldCells e l n (F P)} (h : FoldRead S Fs row x) :
    e = (foldTests S Fs row).eqs.length ∧ l = (foldTests S Fs row).les.length ∧
      n = (foldTests S Fs row).nes.length := by
  exact ⟨by simpa [FoldRead, readTests] using congrArg (fun t : Tests => t.eqs.length) h,
    by simpa [FoldRead, readTests] using congrArg (fun t : Tests => t.les.length) h,
    by simpa [FoldRead, readTests] using congrArg (fun t : Tests => t.nes.length) h⟩

/-- Local witnesses plus all operand cells, with no sharing assumed. Blob
hashing, source-field routing and the arithmetic transport in `FoldRead` are
not charged by this formula. -/
theorem fold_cells (e l n : Nat) (x : Var (FoldCells e l n) (F P)) (i : Nat) :
    ProvableType.size (FoldCells e l n) + (foldMain e l n x).localLength i =
      2 * e + 67 * l + 3 * n := by
  rw [fold_inputCells, fold_localLength]
  ring

theorem fold_cells_of_read {e l n : Nat} {S : Statement} {Fs : FoldShape} {row : GroupRow}
    {x : FoldCells e l n (F P)} (h : FoldRead S Fs row x)
    (v : Var (FoldCells e l n) (F P)) (i : Nat) :
    (foldMain e l n v).localLength i =
      65 * (foldTests S Fs row).les.length + (foldTests S Fs row).nes.length := by
  obtain ⟨_, hl, hn⟩ := counts_of_read h
  rw [fold_localLength, hl, hn]

/-- Uniform operand counts over the 25 links: exact arithmetic, not a census
of the actual operand stream, whose counts depend on the complete row. -/
theorem written_uniform (l n : Nat) :
    K10Kind.pars.length * (65 * l + n) = 1625 * l + 25 * n := by
  rw [K10Kind.pars_length]
  ring

theorem fold_round_length (x : Var (FlashVerify.Round.RoundIn 2 3) (F P)) :
    (FlashVerify.Round.PscRound 2 1 (by decide)).localLength x = 12 :=
  FlashVerify.Round.round_localLength 2 1 (by decide) x

/-- Excludes BAT and operand reads: one epsilon MAdd, k fold rounds and k
s-chain multiplications. Exact gadget lengths give 3 + 15k per link. -/
def foldArithmeticCells (k : Nat) : Nat := 3 + 15 * k

theorem fold_arithmetic_length (k : Nat) (start : Var FlashVerify.E3.Triple (F P))
    (round : Var (FlashVerify.Round.RoundIn 2 3) (F P)) (s : Var FlashVerify.E3.Pair (F P)) :
    FlashVerify.E3.MAdd.localLength start +
      k * (FlashVerify.Round.PscRound 2 1 (by decide)).localLength round +
      k * FlashVerify.E3.Mul.localLength s = foldArithmeticCells k := by
  rw [fold_round_length]
  simp [FlashVerify.E3.MAdd, FlashVerify.E3.Mul, circuit_norm, foldArithmeticCells]
  ring

theorem written_fold_arithmetic :
    (K10Kind.pars.map fun Q => foldArithmeticCells Q.k).sum = 2895 := by decide

/-- BAT targets plus epsilon/fold/s arithmetic over the exact written plan.
The sparse mask table, the new fold-row checks, operand reads and blob hashes
are additional. Per link the local total is
`6*Q.rows + 3*D*m + (3+15*Q.k) + 65*l+n`. Here `m` is an actual flag count;
the older estimate `m ≈ 8` is not promoted to a plan fact. -/
theorem written_bat_fold :
    (K10Kind.pars.map fun Q => 6 * Q.rows + foldArithmeticCells Q.k).sum = 335487 := by decide

end FlashVerify.Lane.Batch.K10Vals
