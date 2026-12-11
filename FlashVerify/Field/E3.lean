import Clean.Circuit
import Clean.Utils.Tactics
import Mathlib.Tactic.LinearCombination
import OnBytes.Slice.Field
import OnBytes.Field.ExtEq
import OnBytes.Slice.FieldInv

/-!
# Arithmetic in the cubic extension E = F[X]/(X³ − 2), over Goldilocks

FlashProve's verifier computes in `Cb.Gl.E = Cubic Cb.Gl.F 2` (`Code/Field.lean`), with
`Cb.Gl.F = ZMod pGold`. A circuit over Goldilocks has cells in exactly that field, so an element of E
is three cells and E arithmetic is native: no range checks.

Gadgets (each a `FormalCircuit`, three witness cells and three degree-2 constraints):
* `Mul`: c = a · b;
* `MAdd`: c = a + s · x (FlashProve's `maddE`);
* `FoldPair`: c = a + g · (b − a) (FlashProve's `foldPairE`, the MLE fold);
* `Inv`: c = a⁻¹ for a ≠ 0.
Specs are stated in `Cb.Gl.E`. FlashProve's own lemmas (`OnBytes.Slice.toE_mulE`, `toE_inj`, …,
`OnBytes.mulE_triple`, …) carry them to its word forms `Fmt.Fld.two.*E` and `OnBytes.*E`; see
`ofE_mul`, `ofE_madd`, `ofE_foldPair`.
-/

namespace FlashVerify.E3

/-- The Goldilocks prime, FlashProve's `Code.pGold`. -/
abbrev P : ℕ := Code.pGold

/-- An element of E: e₀ + e₁ X + e₂ X². -/
structure Ext (F : Type) where
  c0 : F
  c1 : F
  c2 : F
deriving ProvableStruct

/-- Three cells as an element of FlashProve's `Cb.Gl.E`. -/
def toE (x : Ext (F P)) : Cb.Gl.E := ⟨x.c0, x.c1, x.c2⟩

/-! ## Product -/

/-- The three coordinates of a · b with X³ = 2, as expressions. -/
def mulExpr (a b : Var Ext (F P)) : Var Ext (F P) :=
  ⟨a.c0 * b.c0 + 2 * (a.c1 * b.c2 + a.c2 * b.c1),
   a.c0 * b.c1 + a.c1 * b.c0 + 2 * (a.c2 * b.c2),
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩

structure Pair (F : Type) where
  a : Ext F
  b : Ext F
deriving ProvableStruct

def mulMain (i : Var Pair (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let e := mulExpr i.a i.b
  let c ← witness (⟨.expr e.c0, .expr e.c1, .expr e.c2⟩ : Ext (Witgen.FExpr (F P)))
  c.c0 === e.c0
  c.c1 === e.c1
  c.c2 === e.c2
  return c

instance mulElaborated : ElaboratedCircuit (F P) Pair Ext mulMain := by
  elaborate_circuit

def mulSpec (i : Pair (F P)) (c : Ext (F P)) : Prop := toE c = toE i.a * toE i.b

theorem mul_soundness : Soundness (F P) mulMain (fun _ => True) mulSpec := by
  circuit_proof_start [mulMain, mulExpr]
  obtain ⟨⟨ha0, ha1, ha2⟩, hb0, hb1, hb2⟩ := h_input
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · exact h0
  · exact h1
  · exact h2

theorem mul_completeness : Completeness (F P) mulMain (fun _ => True) := by
  circuit_proof_start [mulMain, mulExpr]
  simp_all

def Mul : FormalCircuit (F P) Pair Ext where
  main := mulMain
  Spec := mulSpec
  soundness := mul_soundness
  completeness := mul_completeness

/-! ## a + s · x and a + g · (b − a) -/

def addV (a b : Var Ext (F P)) : Var Ext (F P) := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
def subV (a b : Var Ext (F P)) : Var Ext (F P) := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩

structure Triple (F : Type) where
  a : Ext F
  s : Ext F
  x : Ext F
deriving ProvableStruct

/-- Witness the three coordinates of `e` and constrain them equal to it. -/
def witnessEq (e : Var Ext (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let c ← witness (⟨.expr e.c0, .expr e.c1, .expr e.c2⟩ : Ext (Witgen.FExpr (F P)))
  c.c0 === e.c0
  c.c1 === e.c1
  c.c2 === e.c2
  return c

def maddMain (i : Var Triple (F P)) : Circuit (F P) (Var Ext (F P)) :=
  witnessEq (addV i.a (mulExpr i.s i.x))

instance maddElaborated : ElaboratedCircuit (F P) Triple Ext maddMain := by
  elaborate_circuit

/-- FlashProve's `maddE`: a + s · x. -/
def maddSpec (i : Triple (F P)) (c : Ext (F P)) : Prop := toE c = toE i.a + toE i.s * toE i.x

theorem madd_soundness : Soundness (F P) maddMain (fun _ => True) maddSpec := by
  circuit_proof_start [maddMain, witnessEq, addV, mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · simp only [toE, Code.Cubic.add_c0, Code.Cubic.mul_c0]; exact h0
  · simp only [toE, Code.Cubic.add_c1, Code.Cubic.mul_c1]; exact h1
  · simp only [toE, Code.Cubic.add_c2, Code.Cubic.mul_c2]; exact h2

theorem madd_completeness : Completeness (F P) maddMain (fun _ => True) := by
  circuit_proof_start [maddMain, witnessEq, addV, mulExpr]
  simp_all

def MAdd : FormalCircuit (F P) Triple Ext where
  main := maddMain
  Spec := maddSpec
  soundness := madd_soundness
  completeness := madd_completeness

structure FoldIn (F : Type) where
  a : Ext F
  b : Ext F
  g : Ext F
deriving ProvableStruct

def foldMain (i : Var FoldIn (F P)) : Circuit (F P) (Var Ext (F P)) :=
  witnessEq (addV i.a (mulExpr i.g (subV i.b i.a)))

instance foldElaborated : ElaboratedCircuit (F P) FoldIn Ext foldMain := by
  elaborate_circuit

/-- FlashProve's `foldPairE`: a + g · (b − a), the step of an MLE fold. -/
def foldSpec (i : FoldIn (F P)) (c : Ext (F P)) : Prop :=
  toE c = toE i.a + toE i.g * (toE i.b - toE i.a)

theorem fold_soundness : Soundness (F P) foldMain (fun _ => True) foldSpec := by
  circuit_proof_start [foldMain, witnessEq, addV, subV, mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · simp only [toE, Code.Cubic.add_c0, Code.Cubic.mul_c0, Code.Cubic.sub_c0]; exact h0
  · simp only [toE, Code.Cubic.add_c1, Code.Cubic.mul_c1, Code.Cubic.sub_c1]; exact h1
  · simp only [toE, Code.Cubic.add_c2, Code.Cubic.mul_c2, Code.Cubic.sub_c2]; exact h2

theorem fold_completeness : Completeness (F P) foldMain (fun _ => True) := by
  circuit_proof_start [foldMain, witnessEq, addV, subV, mulExpr]
  simp_all

def FoldPair : FormalCircuit (F P) FoldIn Ext where
  main := foldMain
  Spec := foldSpec
  soundness := fold_soundness
  completeness := fold_completeness

/-! ## Inverse -/

/-- The cofactors of a (FlashProve's `Code.Cubic.adj`), as expressions. -/
def adjExpr (a : Var Ext (F P)) : Var Ext (F P) :=
  ⟨a.c0 * a.c0 - 2 * (a.c1 * a.c2), 2 * (a.c2 * a.c2) - a.c0 * a.c1, a.c1 * a.c1 - a.c0 * a.c2⟩

/-- The norm of a (FlashProve's `Code.Cubic.nrm`), as an expression. -/
def nrmExpr (a : Var Ext (F P)) : Expression (F P) :=
  a.c0 * (adjExpr a).c0 + 2 * (a.c1 * (adjExpr a).c2 + a.c2 * (adjExpr a).c1)

/-- Witness adj(a) / nrm(a), FlashProve's inverse in `Cubic`, and check a · c = 1. -/
def invMain (a : Var Ext (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let n : Witgen.FExpr (F P) := .inv (.expr (nrmExpr a))
  let c ← witness (⟨.mul (.expr (adjExpr a).c0) n, .mul (.expr (adjExpr a).c1) n,
    .mul (.expr (adjExpr a).c2) n⟩ : Ext (Witgen.FExpr (F P)))
  let e := mulExpr a c
  e.c0 === 1
  e.c1 === 0
  e.c2 === 0
  return c

instance invElaborated : ElaboratedCircuit (F P) Ext Ext invMain := by
  elaborate_circuit

def invSpec (a : Ext (F P)) (c : Ext (F P)) : Prop := toE c = (toE a)⁻¹

theorem inv_soundness : Soundness (F P) invMain (fun _ => True) invSpec := by
  circuit_proof_start [invMain, mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply eq_inv_of_mul_eq_one_right
  apply Code.Cubic.ext
  · simp only [toE, Code.Cubic.mul_c0, Code.Cubic.one_c0]; exact h0
  · simp only [toE, Code.Cubic.mul_c1, Code.Cubic.one_c1]; exact h1
  · simp only [toE, Code.Cubic.mul_c2, Code.Cubic.one_c2]; exact h2

theorem inv_completeness : Completeness (F P) invMain (fun a => toE a ≠ 0) := by
  circuit_proof_start [invMain, mulExpr, adjExpr, nrmExpr]
  obtain ⟨h0, h1, h2⟩ := h_env
  set x := toE ⟨input_c0, input_c1, input_c2⟩ with hx
  have hm : x * x⁻¹ = 1 := mul_inv_cancel₀ h_assumptions
  have e0 : (x⁻¹).c0 = env.get i₀ := by
    rw [h0]; show (Code.Cubic.adj x).c0 * (Code.Cubic.nrm x)⁻¹ = _
    simp only [hx, toE, Code.Cubic.adj, Code.Cubic.nrm]; ring_nf
  have e1 : (x⁻¹).c1 = env.get (i₀ + 1) := by
    rw [h1]; show (Code.Cubic.adj x).c1 * (Code.Cubic.nrm x)⁻¹ = _
    simp only [hx, toE, Code.Cubic.adj, Code.Cubic.nrm]; ring_nf
  have e2 : (x⁻¹).c2 = env.get (i₀ + 1 + 1) := by
    rw [h2]; show (Code.Cubic.adj x).c2 * (Code.Cubic.nrm x)⁻¹ = _
    simp only [hx, toE, Code.Cubic.adj, Code.Cubic.nrm]; ring_nf
  have m0 := congrArg Code.Cubic.c0 hm
  have m1 := congrArg Code.Cubic.c1 hm
  have m2 := congrArg Code.Cubic.c2 hm
  simp only [Code.Cubic.mul_c0, Code.Cubic.mul_c1, Code.Cubic.mul_c2, Code.Cubic.one_c0,
    Code.Cubic.one_c1, Code.Cubic.one_c2] at m0 m1 m2
  rw [e0, e1, e2] at m0 m1 m2
  exact ⟨m0, m1, m2⟩

/-- The inverse of a non-zero element. -/
def Inv : FormalCircuit (F P) Ext Ext where
  main := invMain
  Assumptions a := toE a ≠ 0
  Spec := invSpec
  soundness := by
    intro i₀ env a_var a h_in _ h_holds
    exact inv_soundness i₀ env a_var a h_in trivial h_holds
  completeness := inv_completeness

/-! ## FlashProve's word forms

`OnBytes.Slice.ofE` spells an element of `Cb.Gl.E` as three words below p. The gadgets' outputs,
spelled so, are FlashProve's word-level `Fmt.Fld.two.mulE`, `maddE` (as `addE` of `mulE`) and
`foldPairE` (as `addE`/`mulE`/`subE`) of the spelled inputs. -/

open OnBytes.Slice in
theorem okE_ofE (x : Cb.Gl.E) : Fmt.Fld.two.okE (ofE x) = true := by
  simp only [Fmt.Fld.okE, ofE, ok_ofF, Bool.and_self]

open OnBytes.Slice in
/-- Words of a product are `Fmt.Fld.two.mulE` of the words. -/
theorem ofE_mul (x y : Cb.Gl.E) : ofE (x * y) = Fmt.Fld.two.mulE (ofE x) (ofE y) := by
  apply toE_inj _ _ (okE_ofE _)
  · simp only [Fmt.Fld.okE, Fmt.Fld.mulE, Fmt.Fld.ok_add, Bool.and_self]
  · rw [toE_mulE, toE_ofE, toE_ofE, toE_ofE]

open OnBytes.Slice in
theorem ofE_add (x y : Cb.Gl.E) : ofE (x + y) = Fmt.Fld.two.addE (ofE x) (ofE y) := by
  apply toE_inj _ _ (okE_ofE _)
  · simp only [Fmt.Fld.okE, Fmt.Fld.addE, Fmt.Fld.ok_add, Bool.and_self]
  · rw [toE_addE, toE_ofE, toE_ofE, toE_ofE]

open OnBytes.Slice in
theorem ofE_sub (x y : Cb.Gl.E) : ofE (x - y) = Fmt.Fld.two.subE (ofE x) (ofE y) := by
  apply toE_inj _ _ (okE_ofE _)
  · simp only [Fmt.Fld.okE, Fmt.Fld.subE, Fmt.Fld.ok_sub, Bool.and_self]
  · rw [toE_subE, toE_ofE, toE_ofE, toE_ofE]

open OnBytes.Slice in
/-- **Product against FlashProve's words.** -/
theorem mul_words {i : Pair (F P)} {c : Ext (F P)} (h : mulSpec i c) :
    ofE (toE c) = Fmt.Fld.two.mulE (ofE (toE i.a)) (ofE (toE i.b)) := by
  rw [h, ofE_mul]

open OnBytes.Slice in
/-- **`maddE` against FlashProve's words** (`OnBytes.maddE_triple` gives the program form). -/
theorem madd_words {i : Triple (F P)} {c : Ext (F P)} (h : maddSpec i c) :
    ofE (toE c) = Fmt.Fld.two.addE (ofE (toE i.a)) (Fmt.Fld.two.mulE (ofE (toE i.s)) (ofE (toE i.x))) := by
  rw [h, ofE_add, ofE_mul]

open OnBytes.Slice in
/-- **`foldPairE` against FlashProve's words** (`OnBytes.foldPairE_triple` gives the program form). -/
theorem fold_words {i : FoldIn (F P)} {c : Ext (F P)} (h : foldSpec i c) :
    ofE (toE c) = Fmt.Fld.two.addE (ofE (toE i.a))
      (Fmt.Fld.two.mulE (ofE (toE i.g)) (Fmt.Fld.two.subE (ofE (toE i.b)) (ofE (toE i.a)))) := by
  rw [h, ofE_add, ofE_mul, ofE_sub]

open OnBytes.Slice in
/-- **Inverse against FlashProve's words** (`Fmt.Fld.two.invE`; `OnBytes.invE_triple` gives the
program form). -/
theorem inv_words {a c : Ext (F P)} (h : invSpec a c) :
    ofE (toE c) = Fmt.Fld.two.invE (ofE (toE a)) := by
  rw [h]
  apply toE_inj _ _ (okE_ofE _)
  · simp only [Fmt.Fld.okE, Fmt.Fld.invE, Fmt.Fld.scaleE, Fmt.Fld.ok_mul, Bool.and_self]
  · rw [toE_invE, toE_ofE, toE_ofE]

end FlashVerify.E3
