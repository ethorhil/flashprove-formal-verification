import FlashVerify.Lane.Layers.HA.Row

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G9 `EndTerm`: the summand `S0` on the shown end values (the menu)

A row needs `S0`, the summand at the point on the shown end values (G8). The callers' end terms
(HA-1 inventory row 9) are a short menu:

| term | upstream | gadget | cells |
|------|----------|--------|-------|
| `v₀·v₁` | `ProdV.level` (440 per K3 place), `partsV` (11), K4 `levelIn`, `As·Bs` | `E3.Mul` (no new circuit) | 3 |
| `v₀²·v₁` | `tieV`'s squares (38) | **`Mul3`** at `(v₀, v₀, v₁)` | 3 |
| `v₀ − a·v₁²·v₂` | `tieV`'s tie (1), `K3Tie.tieEnd` | **`EndTie`**: `Mul3`, then one `MAdd` | 6 |
| `x² − x` | the bits' sum (1) | **`EndBits`** | 3 |
| `0` | K4's token sum, K5 (no row) | none | 0 |

* **`Mul3`**: `o = a·b·c` in E, **one degree-3 constraint per coordinate** (rows allow degree 3),
  3 witness cells (instead of two `E3.Mul`, 6 cells).
* **`EndTie`**: `t = v₁·v₁·v₂` (`Mul3`), `S0 = v₀ + (−a)·t` (`E3.MAdd`; the sign is linear).
* **`EndBits`**: `S0 = x·x − x`, one degree-2 constraint per coordinate, 3 cells.
* Spec side: `endAB`, `endSq`, `endBits` (the callers' end-term functions, as upstream writes them
  inside `level`, `partsV`, `tieV`, `messagesV`) and `K3Tie.tieEnd`, each read in the field
  (`endAB_tw`, `endSq_tw`, `tieEnd_tw`, `endBits_tw`), and a tie per gadget (`mul_end_tie`,
  `sq_end_tie`, `endTie_tie`, `endBits_tie`).
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3
open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_one tw_zero toE_zero_ext toE_eval_subV
  toE_eval_mulExpr)
open OnBytes (E zeroE oneE addE subE mulE)

/-! ## 1. The end terms in the field -/

/-- `v₀·v₁` (`ProdV.level`, `partsV`; K4 `levelIn`). -/
def endAB : List E → List E → E := fun _ v => mulE (v.getD 0 zeroE) (v.getD 1 zeroE)

/-- `v₀²·v₁` (`tieV`'s squares: `sq v₀ v₁`). -/
def endSq : List E → List E → E := fun _ v => mulE (mulE (v.getD 0 zeroE) (v.getD 0 zeroE)) (v.getD 1 zeroE)

/-- `x² − x` (the bits' sum in `messagesV`). -/
def endBits : List E → List E → E := fun _ x => subE (mulE (x.getD 0 zeroE) (x.getD 0 zeroE)) (x.getD 0 zeroE)

theorem endAB_tw (r : List E) (v0 v1 : E) (v : List E) :
    tw (endAB r (v0 :: v1 :: v)) = tw v0 * tw v1 := by
  simp [endAB, tw_mul]

theorem endSq_tw (r : List E) (v0 v1 : E) (v : List E) :
    tw (endSq r (v0 :: v1 :: v)) = tw v0 * tw v0 * tw v1 := by
  simp [endSq, tw_mul]

theorem tieEnd_tw (a : E) (r : List E) (v0 v1 v2 : E) (v : List E) :
    tw (FlashVerify.Pilot.K3Tie.tieEnd a r (v0 :: v1 :: v2 :: v)) = tw v0 - tw a * (tw v1 * tw v1 * tw v2) := by
  simp [FlashVerify.Pilot.K3Tie.tieEnd, tw_mul, tw_sub]

theorem endBits_tw (r : List E) (x : E) (v : List E) :
    tw (endBits r (x :: v)) = tw x * tw x - tw x := by
  simp [endBits, tw_mul, tw_sub]

/-! ## 2. `Mul3`: a product of three, one degree-3 constraint per coordinate -/

/-- Three factors. -/
structure Tri (F : Type) where
  a : Ext F
  b : Ext F
  c : Ext F
deriving ProvableStruct

def mul3Main (i : Var Tri (F P)) : Circuit (F P) (Var Ext (F P)) :=
  witnessEq (mulExpr (mulExpr i.a i.b) i.c)

instance mul3Elaborated : ElaboratedCircuit (F P) Tri Ext mul3Main := by
  elaborate_circuit

def mul3Spec (i : Tri (F P)) (o : Ext (F P)) : Prop := toE o = toE i.a * toE i.b * toE i.c

theorem mul3_soundness : Soundness (F P) mul3Main (fun _ => True) mul3Spec := by
  circuit_proof_start [mul3Main, witnessEq, mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · simp only [toE, Code.Cubic.mul_c0, Code.Cubic.mul_c1, Code.Cubic.mul_c2]; rw [h0]
  · simp only [toE, Code.Cubic.mul_c0, Code.Cubic.mul_c1, Code.Cubic.mul_c2]; rw [h1]
  · simp only [toE, Code.Cubic.mul_c0, Code.Cubic.mul_c1, Code.Cubic.mul_c2]; rw [h2]

theorem mul3_completeness : Completeness (F P) mul3Main (fun _ => True) := by
  circuit_proof_start [mul3Main, witnessEq, mulExpr]
  simp_all

/-- **`Mul3`**: `a·b·c`, 3 cells, one degree-3 constraint per coordinate. -/
def Mul3 : FormalCircuit (F P) Tri Ext where
  main := mul3Main
  Spec := mul3Spec
  soundness := mul3_soundness
  completeness := mul3_completeness

/-! ## 3. `EndTie`: `v₀ − a·v₁²·v₂` -/

/-- The factor and three end values. -/
structure TieIn (F : Type) where
  a : Ext F
  v0 : Ext F
  v1 : Ext F
  v2 : Ext F
deriving ProvableStruct

def tieMain (i : Var TieIn (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let t ← Mul3 ⟨i.v1, i.v1, i.v2⟩
  MAdd ⟨i.v0, negV i.a, t⟩

instance tieElaborated : ElaboratedCircuit (F P) TieIn Ext tieMain := by
  elaborate_circuit

def tieSpec (i : TieIn (F P)) (o : Ext (F P)) : Prop :=
  toE o = toE i.v0 - toE i.a * (toE i.v1 * toE i.v1 * toE i.v2)

theorem tie_soundness : Soundness (F P) tieMain (fun _ => True) tieSpec := by
  circuit_proof_start [tieMain, Mul3, mul3Spec, MAdd, maddSpec]
  obtain ⟨⟨ha0, ha1, ha2⟩, -, -, -⟩ := h_input
  obtain ⟨ht, hs⟩ := h_holds
  rw [negV, toE_eval_subV] at hs
  simp only [circuit_norm, explicit_provable_type, ha0, ha1, ha2] at hs
  rw [toE_zero_ext] at hs
  show toE ⟨env.get (i₀ + 3), env.get (i₀ + 3 + 1), env.get (i₀ + 3 + 1 + 1)⟩ = _
  rw [hs, ht]
  ring

theorem tie_completeness : Completeness (F P) tieMain (fun _ => True) := by
  circuit_proof_start [tieMain, Mul3, MAdd]

/-- **`EndTie`**: `S0 = v₀ − a·v₁²·v₂` (`K3Tie.tieEnd`), 6 cells. -/
def EndTie : FormalCircuit (F P) TieIn Ext where
  main := tieMain
  Spec := tieSpec
  soundness := tie_soundness
  completeness := tie_completeness

/-! ## 4. `EndBits`: `x² − x` -/

def bitsMain (x : Var Ext (F P)) : Circuit (F P) (Var Ext (F P)) :=
  witnessEq (subV (mulExpr x x) x)

instance bitsElaborated : ElaboratedCircuit (F P) Ext Ext bitsMain := by
  elaborate_circuit

def bitsSpec (x : Ext (F P)) (o : Ext (F P)) : Prop := toE o = toE x * toE x - toE x

theorem bits_soundness : Soundness (F P) bitsMain (fun _ => True) bitsSpec := by
  circuit_proof_start [bitsMain, witnessEq, mulExpr, subV]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · simp only [toE, Code.Cubic.sub_c0, Code.Cubic.mul_c0]; rw [h0]
  · simp only [toE, Code.Cubic.sub_c1, Code.Cubic.mul_c1]; rw [h1]
  · simp only [toE, Code.Cubic.sub_c2, Code.Cubic.mul_c2]; rw [h2]

theorem bits_completeness : Completeness (F P) bitsMain (fun _ => True) := by
  circuit_proof_start [bitsMain, witnessEq, mulExpr, subV]
  simp_all

/-- **`EndBits`**: `S0 = x·x − x`, 3 cells. -/
def EndBits : FormalCircuit (F P) Ext Ext where
  main := bitsMain
  Spec := bitsSpec
  soundness := bits_soundness
  completeness := bits_completeness

/-! ## 5. The gadgets against the callers' end terms -/

/-- **`v₀·v₁` is `E3.Mul`.** -/
theorem mul_end_tie {i : Pair (F P)} {o : Ext (F P)} (h : mulSpec i o) (r : List E) (v0 v1 : E)
    (v : List E) (h0 : toE i.a = tw v0) (h1 : toE i.b = tw v1) :
    toE o = tw (endAB r (v0 :: v1 :: v)) := by
  rw [endAB_tw, h, h0, h1]

theorem sq_end_tie {i : Tri (F P)} {o : Ext (F P)} (h : mul3Spec i o) (r : List E) (v0 v1 : E)
    (v : List E) (h0 : toE i.a = tw v0) (h0' : toE i.b = tw v0) (h1 : toE i.c = tw v1) :
    toE o = tw (endSq r (v0 :: v1 :: v)) := by
  rw [endSq_tw, h, h0, h0', h1]

theorem endTie_tie {i : TieIn (F P)} {o : Ext (F P)} (h : tieSpec i o) (a : E) (r : List E)
    (v0 v1 v2 : E) (v : List E) (ha : toE i.a = tw a) (h0 : toE i.v0 = tw v0)
    (h1 : toE i.v1 = tw v1) (h2 : toE i.v2 = tw v2) :
    toE o = tw (FlashVerify.Pilot.K3Tie.tieEnd a r (v0 :: v1 :: v2 :: v)) := by
  rw [tieEnd_tw, h, ha, h0, h1, h2]

theorem endBits_tie {x o : Ext (F P)} (h : bitsSpec x o) (r : List E) (y : E) (v : List E)
    (hx : toE x = tw y) : toE o = tw (endBits r (y :: v)) := by
  rw [endBits_tw, h, hx]

end FlashVerify.Lane.Layers.HA
