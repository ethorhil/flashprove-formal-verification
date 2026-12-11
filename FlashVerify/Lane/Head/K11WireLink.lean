import FlashVerify.Lane.Head.K11WireTape
import FlashVerify.Narrow.Vertex
import FlashVerify.Transcript.Draws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11-W (3): the link gadget (reader item cells to the transcript cells)

* `ElL n j`: words `j, j+1, j+2` of a message are range-checked to bytes (`DWord`), read as canonical
  field cells (`DrawL`: below `P`), and those cells are the element cell `x` (`ElSpec`). The words
  must be checked: `RoundOK` binds only their `UInt64` values, and the tape keeps the words as they
  are, while `trOf` reads the cells as canonical words.
* `ExtEq`: two element cells are equal (the drawn element and the transcript's challenge).
* `PlainL`: one plain round (two `ElL`, one `ExtEq`).
-/

namespace FlashVerify.Lane.Head.K11Wire

open FlashVerify.Contract
open FlashVerify.Narrow (Word packV_ok)
open FlashVerify.E3 (Ext)
open FlashVerify.Transcript.Draws (DrawL DrawLSpec)
open FlashVerify.Lane.Head.HaLocal (RndC)

/-! ## 1. Words to an element cell -/

/-- `ElL`'s input: the message words and the element cell. -/
structure ElIn (n : ℕ) (F : Type) where
  w : Vector (Word F) n
  x : Ext F
deriving ProvableStruct

theorem u64OfF_toNat (c : F P) : (u64OfF c).toNat = c.val := by
  unfold u64OfF
  apply UInt64.toNat_ofNat_of_lt'
  exact lt_trans (ZMod.val_lt c) (by rw [show P = 18446744069414584321 from Code.pGold_eq]; decide)

section El

def elMain (n j : ℕ) (hj : j + 3 ≤ n) (i : Var (ElIn n) (F P)) : Circuit (F P) Unit := do
  let _ ← FlashVerify.Narrow.DWord.circuit (i.w[j]'(by omega))
  let _ ← FlashVerify.Narrow.DWord.circuit (i.w[j + 1]'(by omega))
  let _ ← FlashVerify.Narrow.DWord.circuit (i.w[j + 2]'(by omega))
  let c0 ← DrawL (i.w[j]'(by omega))
  let c1 ← DrawL (i.w[j + 1]'(by omega))
  let c2 ← DrawL (i.w[j + 2]'(by omega))
  assertZero (c0 - i.x.c0)
  assertZero (c1 - i.x.c1)
  assertZero (c2 - i.x.c2)

instance elElaborated (n j : ℕ) (hj : j + 3 ≤ n) : ElaboratedCircuit (F P) (ElIn n) unit (elMain n j hj) := by
  elaborate_circuit

theorem elSoundness (n j : ℕ) (hj : j + 3 ≤ n) : GeneralFormalCircuit.Soundness (Input := ElIn n) (Output := unit) (F P)
    (elMain n j hj) (fun _ _ => True) (fun i _ _ => ElSpec j hj i.w i.x) := by
  circuit_proof_start [elMain, FlashVerify.Narrow.DWord.circuit, FlashVerify.Narrow.DWord.Spec, DrawL,
    DrawLSpec, ElSpec]
  obtain ⟨⟨n0, p0⟩, ⟨n1, p1⟩, ⟨n2, p2⟩, q0, q1, q2, a0, a1, a2⟩ := h_holds
  have e : ∀ k (hk : k < n), ProvableStruct.eval env (input_var_w[k]'hk) = input_w[k]'hk :=
    fun k hk => by rw [← h_input.1, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  rw [e j (by omega)] at p0 q0 a0
  rw [e (j + 1) (by omega)] at p1 q1 a1
  rw [e (j + 2) (by omega)] at p2 q2 a2
  have o0 : (input_w[j]'(by omega)).Ok := p0 ▸ (packV_ok n0).1
  have o1 : (input_w[j + 1]'(by omega)).Ok := p1 ▸ (packV_ok n1).1
  have o2 : (input_w[j + 2]'(by omega)).Ok := p2 ▸ (packV_ok n2).1
  obtain ⟨-, v0⟩ := q0 o0
  obtain ⟨-, v1⟩ := q1 o1
  obtain ⟨-, v2⟩ := q2 o2
  simp only [extWordsOf, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat, ← sub_eq_zero.mp a0]; exact v0
  · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat, ← sub_eq_zero.mp a1]; exact v1
  · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat, ← sub_eq_zero.mp a2]; exact v2

/-- What an honest prover's words are: bytes, below `P`, spelling the cell. -/
def ElPre (n j : ℕ) (hj : j + 3 ≤ n) (w : Vector (Word (F P)) n) (x : Ext (F P)) : Prop :=
  ((w[j]'(by omega)).Ok ∧ (w[j]'(by omega)).toU.toNat < P) ∧
  ((w[j + 1]'(by omega)).Ok ∧ (w[j + 1]'(by omega)).toU.toNat < P) ∧
  ((w[j + 2]'(by omega)).Ok ∧ (w[j + 2]'(by omega)).toU.toNat < P) ∧ ElSpec j hj w x

theorem elCompleteness (n j : ℕ) (hj : j + 3 ≤ n) : GeneralFormalCircuit.Completeness (Input := ElIn n) (Output := unit) (F P)
    (elMain n j hj) (fun i _ _ => ElPre n j hj i.w i.x) (fun _ _ _ => True) := by
  circuit_proof_start [elMain, FlashVerify.Narrow.DWord.circuit, FlashVerify.Narrow.DWord.Spec, DrawL,
    DrawLSpec, ElSpec, ElPre]
  obtain ⟨⟨o0, l0⟩, ⟨o1, l1⟩, ⟨o2, l2⟩, hx⟩ := h_assumptions
  obtain ⟨-, -, -, q0, q1, q2⟩ := h_env
  have e : ∀ k (hk : k < n), ProvableStruct.eval env.toEnvironment (input_var_w[k]'hk) =
      input_w[k]'hk :=
    fun k hk => by rw [← h_input.1, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  rw [e j (by omega)] at q0 ⊢
  rw [e (j + 1) (by omega)] at q1 ⊢
  rw [e (j + 2) (by omega)] at q2 ⊢
  have v0 := (q0 ⟨o0, l0⟩).2.2
  have v1 := (q1 ⟨o1, l1⟩).2.2
  have v2 := (q2 ⟨o2, l2⟩).2.2
  simp only [extWordsOf, Prod.mk.injEq] at hx
  obtain ⟨x0, x1, x2⟩ := hx
  have c0 : input_x_c0.val = (input_w[j]'(by omega)).toU.toNat := by
    rw [← u64OfF_toNat]; exact congrArg UInt64.toNat x0
  have c1 : input_x_c1.val = (input_w[j + 1]'(by omega)).toU.toNat := by
    rw [← u64OfF_toNat]; exact congrArg UInt64.toNat x1
  have c2 : input_x_c2.val = (input_w[j + 2]'(by omega)).toU.toNat := by
    rw [← u64OfF_toNat]; exact congrArg UInt64.toNat x2
  refine ⟨o0, o1, o2, ⟨o0, l0⟩, ⟨o1, l1⟩, ⟨o2, l2⟩, ?_, ?_, ?_⟩
  · rw [sub_eq_zero]; exact ZMod.val_injective _ (v0.trans c0.symm)
  · rw [sub_eq_zero]; exact ZMod.val_injective _ (v1.trans c1.symm)
  · rw [sub_eq_zero]; exact ZMod.val_injective _ (v2.trans c2.symm)

/-- **Words to an element cell** (24 byte cells, 3 `DrawL` cells, 3 constraints). -/
def ElL (n j : ℕ) (hj : j + 3 ≤ n) : GeneralFormalCircuit (F P) (ElIn n) unit where
  main := elMain n j hj
  elaborated := elElaborated n j hj
  Spec i _ _ := ElSpec j hj i.w i.x
  ProverAssumptions i _ _ := ElPre n j hj i.w i.x
  soundness := elSoundness n j hj
  completeness := elCompleteness n j hj

end El

/-! ## 2. Two element cells are equal -/

/-- `ExtEq`'s input. -/
structure EqIn (F : Type) where
  a : Ext F
  b : Ext F
deriving ProvableStruct

def eqMain (i : Var EqIn (F P)) : Circuit (F P) Unit := do
  assertZero (i.a.c0 - i.b.c0)
  assertZero (i.a.c1 - i.b.c1)
  assertZero (i.a.c2 - i.b.c2)

instance eqElaborated : ElaboratedCircuit (F P) EqIn unit eqMain := by
  elaborate_circuit

theorem eqSoundness : GeneralFormalCircuit.Soundness (Input := EqIn) (Output := unit) (F P)
    eqMain (fun _ _ => True) (fun i _ _ => i.a = i.b) := by
  circuit_proof_start [eqMain]
  obtain ⟨a, b, c⟩ := h_holds
  exact ⟨sub_eq_zero.mp a, sub_eq_zero.mp b, sub_eq_zero.mp c⟩

theorem eqCompleteness : GeneralFormalCircuit.Completeness (Input := EqIn) (Output := unit) (F P)
    eqMain (fun i _ _ => i.a = i.b) (fun _ _ _ => True) := by
  circuit_proof_start [eqMain]
  obtain ⟨a, b, c⟩ := h_assumptions
  exact ⟨by rw [a, sub_self], by rw [b, sub_self], by rw [c, sub_self]⟩

/-- **Two element cells are equal** (3 constraints). -/
def ExtEq : GeneralFormalCircuit (F P) EqIn unit where
  main := eqMain
  elaborated := eqElaborated
  Spec i _ _ := i.a = i.b
  ProverAssumptions i _ _ := i.a = i.b
  soundness := eqSoundness
  completeness := eqCompleteness

/-! ## 3. One plain round -/

theorem ev_getElem {M : TypeMap} [ProvableStruct M] {n : ℕ} (env : Environment (F P))
    (v : Vector (M (Expression (F P))) n) (k : ℕ) (hk : k < n) :
    ProvableStruct.eval env (v[k]'hk) = (eval env v : Vector (M (F P)) n)[k]'hk := by
  rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]

/-- `PlainL`'s input: the round's message words, its drawn element, the transcript's round. -/
structure PlIn (n : ℕ) (F : Type) where
  m : Vector (Word F) n
  dr : Ext F
  r : RndC F
deriving ProvableStruct

def plMain (n : ℕ) (hn : 6 ≤ n) (i : Var (PlIn n) (F P)) : Circuit (F P) Unit := do
  ElL n 0 (by omega) ⟨i.m, i.r.sent[0]⟩
  ElL n 3 (by omega) ⟨i.m, i.r.sent[1]⟩
  ExtEq ⟨i.dr, i.r.r⟩

instance plElaborated (n : ℕ) (hn : 6 ≤ n) : ElaboratedCircuit (F P) (PlIn n) unit (plMain n hn) := by
  elaborate_circuit

/-- An honest prover's plain round. -/
def PlPre {n : ℕ} (hn : 6 ≤ n) (w : Vector (Word (F P)) n) (dr : Ext (F P)) (r : RndC (F P)) : Prop :=
  ElPre n 0 (by omega) w r.sent[0] ∧ ElPre n 3 (by omega) w r.sent[1] ∧ dr = r.r

theorem plSoundness (n : ℕ) (hn : 6 ≤ n) :
    GeneralFormalCircuit.Soundness (Input := PlIn n) (Output := unit) (F P)
      (plMain n hn) (fun _ _ => True) (fun i _ _ => PlSpec hn i.m i.dr i.r) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, plMain, ElL, ExtEq, ev_getElem] at h_holds ⊢
  exact h_holds

theorem plCompleteness (n : ℕ) (hn : 6 ≤ n) :
    GeneralFormalCircuit.Completeness (Input := PlIn n) (Output := unit) (F P)
      (plMain n hn) (fun i _ _ => PlPre hn i.m i.dr i.r) (fun _ _ _ => True) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, plMain, ElL, ExtEq, ev_getElem] at h_assumptions ⊢
  exact h_assumptions

/-- **One plain round's link** (two `ElL`, one `ExtEq`). -/
def PlainL (n : ℕ) (hn : 6 ≤ n) : GeneralFormalCircuit (F P) (PlIn n) unit where
  main := plMain n hn
  elaborated := plElaborated n hn
  Spec i _ _ := PlSpec hn i.m i.dr i.r
  ProverAssumptions i _ _ := PlPre hn i.m i.dr i.r
  soundness := plSoundness n hn
  completeness := plCompleteness n hn

end FlashVerify.Lane.Head.K11Wire
