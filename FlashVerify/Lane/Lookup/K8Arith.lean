import FlashVerify.Lane.Lookup.K8Self

/-! Arithmetic expressions for K8's second computation. Literals are layout
constants; every challenge and record value is a source variable. Multiplication
is lowered through E3.Mul, so expression depth does not increase AIR degree.
The compiler carries its proof and has no semantic success assumptions. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Arith
open FlashVerify.E3 OnBytes OnBytes.Model
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

inductive Term (n : Nat) where
  | source : Fin n → Term n
  | literal : Cb.Gl.E → Term n
  | add : Term n → Term n → Term n
  | sub : Term n → Term n → Term n
  | mul : Term n → Term n → Term n

def Term.value {n : Nat} (xs : Vector (Ext (ZMod Code.pGold)) n) : Term n → Cb.Gl.E
  | .source j => toE xs[j]
  | .literal x => x
  | .add a b => a.value xs + b.value xs
  | .sub a b => a.value xs - b.value xs
  | .mul a b => a.value xs * b.value xs

abbrev Inputs (n : Nat) := ProvableVector Ext n

def leafMain {n : Nat} (t : Fin n ⊕ Cb.Gl.E)
    (xs : Var (Inputs n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) :=
  pure (match t with | .inl j => xs[j] | .inr x => ⟨.const x.c0, .const x.c1, .const x.c2⟩)
instance leafElaborated {n : Nat} (t : Fin n ⊕ Cb.Gl.E) :
    ElaboratedCircuit (ZMod Code.pGold) (Inputs n) Ext (leafMain t) := by elaborate_circuit
def leafValue {n : Nat} (t : Fin n ⊕ Cb.Gl.E)
    (xs : Vector (Ext (ZMod Code.pGold)) n) : Cb.Gl.E :=
  match t with | .inl j => toE xs[j] | .inr x => x
theorem leaf_soundness {n : Nat} (t : Fin n ⊕ Cb.Gl.E) :
    Soundness (ZMod Code.pGold) (leafMain t) (fun _ => True)
      (fun xs o => toE o = leafValue t xs) := by
  circuit_proof_start [leafMain]
  cases t with
  | inl j =>
    simp only [leafValue]
    simp [← h_input, eval_vector, ProvableStruct.eval_eq_eval]
  | inr x =>
    apply Code.Cubic.ext <;> simp [leafValue, toE, circuit_norm, explicit_provable_type]
def leafCircuit {n : Nat} (t : Fin n ⊕ Cb.Gl.E) :
    FormalCircuit (ZMod Code.pGold) (Inputs n) Ext where
  main := leafMain t
  Spec xs o := toE o = leafValue t xs
  soundness := leaf_soundness t
  completeness := by circuit_proof_start [leafMain]

inductive Op where | add | sub | mul

def Op.value (op : Op) (a b : Cb.Gl.E) : Cb.Gl.E :=
  match op with | .add => a+b | .sub => a-b | .mul => a*b

def binaryMain {n : Nat} (op : Op)
    (A B : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (xs : Var (Inputs n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) := do
  let a ← A xs
  let b ← B xs
  match op with
  | .add => pure (addV a b)
  | .sub => pure (subV a b)
  | .mul => E3.Mul ⟨a,b⟩
instance binaryElaborated {n : Nat} (op : Op)
    (A B : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext) :
    ElaboratedCircuit (ZMod Code.pGold) (Inputs n) Ext (binaryMain op A B) := by
  cases op <;> elaborate_circuit

theorem eval_addV (env : Environment (ZMod Code.pGold)) (a b : Var Ext (ZMod Code.pGold)) :
    toE (ProvableStruct.eval env (addV a b)) =
      toE (ProvableStruct.eval env a) + toE (ProvableStruct.eval env b) := by
  apply Code.Cubic.ext <;> simp [addV, toE, circuit_norm, explicit_provable_type]
theorem eval_subV (env : Environment (ZMod Code.pGold)) (a b : Var Ext (ZMod Code.pGold)) :
    toE (ProvableStruct.eval env (subV a b)) =
      toE (ProvableStruct.eval env a) - toE (ProvableStruct.eval env b) := by
  apply Code.Cubic.ext <;> simp [subV, toE, circuit_norm, explicit_provable_type]

theorem binary_soundness {n : Nat} (op : Op)
    (A B : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (a b : Vector (Ext (ZMod Code.pGold)) n → Cb.Gl.E)
    (hA : ∀ xs, A.Assumptions xs) (hB : ∀ xs, B.Assumptions xs)
    (sA : ∀ xs o, A.Spec xs o → toE o = a xs)
    (sB : ∀ xs o, B.Spec xs o → toE o = b xs) :
    Soundness (ZMod Code.pGold) (binaryMain op A B) (fun _ => True)
      (fun xs o => toE o = op.value (a xs) (b xs)) := by
  cases op with
  | add =>
    circuit_proof_start [binaryMain]
    obtain ⟨ha, hb⟩ := h_holds
    have ea := sA _ _ (ha (hA _))
    have eb := sB _ _ (hb (hB _))
    refine ⟨?_, Or.inr (hA _), Or.inr (hB _)⟩
    simpa only [Op.value, eval_addV, ← h_input] using congrArg₂ (· + ·) ea eb
  | sub =>
    circuit_proof_start [binaryMain]
    obtain ⟨ha, hb⟩ := h_holds
    have ea := sA _ _ (ha (hA _))
    have eb := sB _ _ (hb (hB _))
    refine ⟨?_, Or.inr (hA _), Or.inr (hB _)⟩
    simpa only [Op.value, eval_subV, ← h_input] using congrArg₂ (· - ·) ea eb
  | mul =>
    circuit_proof_start [binaryMain, E3.Mul, mulSpec]
    obtain ⟨ha, hb, rest⟩ := h_holds
    have ea := sA _ _ (ha (hA _))
    have eb := sB _ _ (hb (hB _))
    refine ⟨?_, Or.inr (hA _), Or.inr (hB _)⟩
    simpa only [Op.value, ← h_input] using rest.trans (congrArg₂ (· * ·) ea eb)

theorem binary_completeness {n : Nat} (op : Op)
    (A B : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (hA : ∀ xs, A.Assumptions xs) (hB : ∀ xs, B.Assumptions xs) :
    Completeness (ZMod Code.pGold) (binaryMain op A B) (fun _ => True) := by
  cases op <;> circuit_proof_start [binaryMain, E3.Mul]
  all_goals exact ⟨hA _, hB _⟩

def binaryCircuit {n : Nat} (op : Op)
    (A B : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (a b : Vector (Ext (ZMod Code.pGold)) n → Cb.Gl.E)
    (hA : ∀ xs, A.Assumptions xs) (hB : ∀ xs, B.Assumptions xs)
    (sA : ∀ xs o, A.Spec xs o → toE o = a xs)
    (sB : ∀ xs o, B.Spec xs o → toE o = b xs)
    (rA : A.channelsWithRequirements = []) (rB : B.channelsWithRequirements = []) :
    FormalCircuit (ZMod Code.pGold) (Inputs n) Ext where
  main := binaryMain op A B
  Spec xs o := toE o = op.value (a xs) (b xs)
  requirementsChannelsLawful := by
    cases op <;>
      (preserve_tactic_target; dsimp only [binaryMain];
       simp only [circuit_norm, seval];
       try (unfold_formal_circuit_consts; simp only [circuit_norm, seval]))
    all_goals simp [rA, rB]
  soundness := binary_soundness op A B a b hA hB sA sB
  completeness := binary_completeness op A B hA hB

def compiled {n : Nat} : (t : Term n) →
    { c : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext //
      (∀ xs, c.Assumptions xs) ∧
      (∀ xs o, c.Spec xs o → toE o = t.value xs) ∧ c.channelsWithRequirements = [] }
  | .source j => ⟨leafCircuit (.inl j), fun _ => trivial, fun _ _ h => h, rfl⟩
  | .literal x => ⟨leafCircuit (.inr x), fun _ => trivial, fun _ _ h => h, rfl⟩
  | .add a b =>
    let A := compiled a; let B := compiled b
    ⟨binaryCircuit .add A.1 B.1 (a.value) (b.value) A.2.1 B.2.1 A.2.2.1 B.2.2.1
      A.2.2.2 B.2.2.2, fun _ => trivial, fun _ _ h => h, rfl⟩
  | .sub a b =>
    let A := compiled a; let B := compiled b
    ⟨binaryCircuit .sub A.1 B.1 (a.value) (b.value) A.2.1 B.2.1 A.2.2.1 B.2.2.1
      A.2.2.2 B.2.2.2, fun _ => trivial, fun _ _ h => h, rfl⟩
  | .mul a b =>
    let A := compiled a; let B := compiled b
    ⟨binaryCircuit .mul A.1 B.1 (a.value) (b.value) A.2.1 B.2.1 A.2.2.1 B.2.2.1
      A.2.2.2 B.2.2.2, fun _ => trivial, fun _ _ h => h, rfl⟩

def circuit {n : Nat} (t : Term n) : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext :=
  (compiled t).1
theorem circuit_spec {n : Nat} (t : Term n) {xs : Vector (Ext (ZMod Code.pGold)) n}
    {o : Ext (ZMod Code.pGold)} (h : (circuit t).Spec xs o) :
    toE o = t.value xs := (compiled t).2.2.1 xs o h
theorem circuit_assumptions {n : Nat} (t : Term n) (xs : Vector (Ext (ZMod Code.pGold)) n) :
    (circuit t).Assumptions xs := (compiled t).2.1 xs
theorem circuit_requirements {n : Nat} (t : Term n) :
    (circuit t).channelsWithRequirements = [] := (compiled t).2.2.2

def finishMain (nz : Bool) (a : Var Ext (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) :=
  match nz with
  | true => K8Col.circuit a
  | false => Self.sameCircuit ⟨a, ⟨0,0,0⟩⟩
instance finishElaborated (nz : Bool) :
    ElaboratedCircuit (ZMod Code.pGold) Ext Ext (finishMain nz) := by
  cases nz <;> elaborate_circuit
def Test (nz : Bool) (x : Cb.Gl.E) : Prop := if nz then x ≠ 0 else x = 0
theorem finish_soundness (nz : Bool) :
    GeneralFormalCircuit.Soundness (ZMod Code.pGold) (finishMain nz)
      (fun _ _ => True) (fun a _ _ => Test nz (toE a)) := by
  cases nz <;> circuit_proof_start [finishMain, K8Col.circuit, Self.sameCircuit]
  · apply Code.Cubic.ext <;> simp_all [Test, toE, circuit_norm, explicit_provable_type]
  · exact h_holds.1
theorem finish_completeness (nz : Bool) :
    GeneralFormalCircuit.Completeness (ZMod Code.pGold) (finishMain nz)
      (fun a _ _ => Test nz (toE a)) (fun _ _ _ => True) := by
  cases nz <;> circuit_proof_start [finishMain, K8Col.circuit, Self.sameCircuit]
  · simpa [Test, toE, Code.Cubic.ext_iff, circuit_norm, explicit_provable_type]
      using h_assumptions
  · exact h_assumptions
def finishCircuit (nz : Bool) : GeneralFormalCircuit (ZMod Code.pGold) Ext Ext where
  main := finishMain nz
  Spec a _ _ := Test nz (toE a)
  ProverAssumptions a _ _ := Test nz (toE a)
  requirementsChannelsLawful := by
    cases nz <;> dsimp only [finishMain]
    all_goals
      preserve_tactic_target
      simp only [circuit_norm, seval]
      try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
  soundness := finish_soundness nz
  completeness := finish_completeness nz

def assertMain {n : Nat} (nz : Bool) (A : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (xs : Var (Inputs n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) := do
  let a ← A xs
  finishCircuit nz a
instance assertElaborated {n : Nat} (nz : Bool)
    (A : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext) :
    ElaboratedCircuit (ZMod Code.pGold) (Inputs n) Ext (assertMain nz A) := by
  cases nz <;> elaborate_circuit
theorem assert_soundness {n : Nat} (nz : Bool)
    (A : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (a : Vector (Ext (ZMod Code.pGold)) n → Cb.Gl.E)
    (hA : ∀ xs, A.Assumptions xs)
    (sA : ∀ xs o, A.Spec xs o → toE o = a xs) :
    GeneralFormalCircuit.Soundness (ZMod Code.pGold) (assertMain nz A)
      (fun _ _ => True) (fun xs _ _ => Test nz (a xs)) := by
  circuit_proof_start [assertMain, finishCircuit]
  obtain ⟨ha, hz⟩ := h_holds
  have ea := sA _ _ (ha (hA _))
  exact ⟨by simpa only [ea, h_input] using hz, Or.inr (hA _)⟩
theorem assert_completeness {n : Nat} (nz : Bool)
    (A : FormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (a : Vector (Ext (ZMod Code.pGold)) n → Cb.Gl.E)
    (hA : ∀ xs, A.Assumptions xs)
    (sA : ∀ xs o, A.Spec xs o → toE o = a xs) :
    GeneralFormalCircuit.Completeness (ZMod Code.pGold) (assertMain nz A)
      (fun xs _ _ => Test nz (a xs)) (fun _ _ _ => True) := by
  circuit_proof_start [assertMain, finishCircuit]
  obtain ⟨ha, _⟩ := h_env
  have ea := sA _ _ (ha (hA _))
  exact ⟨hA _, by simpa only [ea, h_input] using h_assumptions⟩

def assertion {n : Nat} (t : Term n) (nz : Bool) :
    GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext where
  main := assertMain nz (circuit t)
  Spec xs _ _ := Test nz (t.value xs)
  ProverAssumptions xs _ _ := Test nz (t.value xs)
  requirementsChannelsLawful := by
    preserve_tactic_target
    dsimp only [assertMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [(compiled t).2.2.2]
  soundness := assert_soundness nz (circuit t) t.value (circuit_assumptions t)
    (fun _ _ h => circuit_spec t h)
  completeness := assert_completeness nz (circuit t) t.value (circuit_assumptions t)
    (fun _ _ h => circuit_spec t h)

def Term.pow {n : Nat} (a : Term n) : Nat → Term n
  | 0 => .literal 1
  | k+1 => .mul (a.pow k) a
theorem value_pow {n : Nat} (a : Term n) (k : Nat)
    (xs : Vector (Ext (ZMod Code.pGold)) n) : (a.pow k).value xs = a.value xs ^ k := by
  induction k with
  | zero => simp [Term.pow, Term.value]
  | succ k ih => simp [Term.pow, Term.value, ih, pow_succ]

def Term.word {n : Nat} (xs : Vector E n) : Term n → E
  | .source j => xs[j]
  | .literal x => E.ofTriple (OnBytes.Slice.ofE x)
  | .add a b => addE (a.word xs) (b.word xs)
  | .sub a b => subE (a.word xs) (b.word xs)
  | .mul a b => mulE (a.word xs) (b.word xs)
theorem readE_same (x : E) : K8Word.readE x = OnBytes.Slice.readE x := rfl
theorem word_value {n : Nat} (t : Term n) (xs : Vector E n) :
    OnBytes.Slice.readE (t.word xs) = t.value (xs.map Self.readExt) := by
  induction t with
  | source j => simp [Term.word, Term.value, Self.toE_readExt, readE_same]
  | literal x => simpa only [Term.word, Term.value, OnBytes.Slice.readE,
      E.triple_ofTriple] using OnBytes.Slice.toE_ofE x
  | add a b ha hb => simpa [Term.word, Term.value] using
      (OnBytes.Slice.readE_add (a.word xs) (b.word xs)).trans (congrArg₂ (·+·) ha hb)
  | sub a b ha hb => simpa [Term.word, Term.value] using
      (OnBytes.Slice.readE_sub (a.word xs) (b.word xs)).trans (congrArg₂ (·-·) ha hb)
  | mul a b ha hb => simpa [Term.word, Term.value] using
      (OnBytes.Slice.readE_mul (a.word xs) (b.word xs)).trans (congrArg₂ (·*·) ha hb)

def coord (n j : Nat) : Term n := if h : j < n then .source ⟨j,h⟩ else .literal 0
def eqFactor (n idx j : Nat) : Term n :=
  if idx.testBit (n-1-j) then coord n j else .sub (.literal 1) (coord n j)
def eqTerm (n idx : Nat) : Term n :=
  ((List.range n).map (eqFactor n idx)).foldl Term.mul (.literal 1)

theorem fold_value {n : Nat} (xs : Vector (Ext (ZMod Code.pGold)) n)
    (ts : List (Term n)) (a : Term n) :
    (ts.foldl Term.mul a).value xs = ts.foldl (fun r t => r * t.value xs) (a.value xs) := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => simpa only [List.foldl_cons, Term.value] using ih (.mul a t)

theorem read_fold_mul {α : Type} (xs : List α) (f : α → E) (a : E) :
    OnBytes.Slice.readE (xs.foldl (fun r j => mulE r (f j)) a) =
      xs.foldl (fun r j => r * OnBytes.Slice.readE (f j)) (OnBytes.Slice.readE a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, OnBytes.Slice.readE_mul]

theorem eqTerm_value (n idx : Nat) (z : Vector E n) :
    (eqTerm n idx).value (z.map Self.readExt) = OnBytes.Slice.readE (eqPlainF z.toArray idx) := by
  unfold eqTerm eqPlainF
  rw [fold_value, read_fold_mul]
  simp only [List.foldl_map, Term.value, OnBytes.Slice.readE_one, Vector.size_toArray]
  have he : ∀ j ∈ List.range n,
      (eqFactor n idx j).value (z.map Self.readExt) =
        OnBytes.Slice.readE (if idx.testBit (n-1-j) then z.toArray.getD j zeroE
          else subE oneE (z.toArray.getD j zeroE)) := by
    intro j hj
    have hj' : j < n := List.mem_range.mp hj
    unfold eqFactor
    split <;> simp [coord, Term.value, hj', Array.getD, Self.toE_readExt,
      OnBytes.Slice.readE_sub, OnBytes.Slice.readE_one, readE_same]
  have hh : ∀ (js : List Nat), (∀ j ∈ js, j ∈ List.range n) → ∀ a,
      js.foldl (fun r j => r * (eqFactor n idx j).value (z.map Self.readExt)) a =
      js.foldl (fun r j => r * OnBytes.Slice.readE
        (if idx.testBit (n-1-j) then z.toArray.getD j zeroE
         else subE oneE (z.toArray.getD j zeroE))) a := by
    intro js
    induction js with
    | nil => intros; rfl
    | cons j js ih =>
      intro hj a
      simp only [List.foldl_cons, he j (hj j (by simp))]
      exact ih (fun x hx => hj x (by simp [hx])) _
  exact hh (List.range n) (fun _ h => h) 1

end FlashVerify.Lane.Lookup.K8Claims.Arith
