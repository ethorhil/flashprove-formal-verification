import FlashVerify.Lane.Layers.HA.Walk
import FlashVerify.Pilot.K3Tie

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G8 `RowForm`: the row a sumcheck leaves, as a recipe and in the field

`MaskedSum.row` (K3, K5's claim runs) and `Psc.rowForm` (K4) make the one claim a sumcheck leaves:
`−(c − ε·S0) + ⟨u, H⟩ + ε·P·(T − C) + ε·kept`, with `(u, P)` the hiding walk (G7) at the
challenges, `H` the hiding coefficients under the slots `first, first + 1, …`, `C` the start form and
`T` its public part (upstream `MaskedSumMore.rowForm`, which `row` returns).

**The row is laid as a recipe (HA-1 finding 5).** The step that hears a sum keeps only what the row
is made of: plan data (`first`, the variables' kinds and degrees, the start form's slots, kept as
`RowRecipe`) and values already in the log or carried (the claim `c`, `ε`, `T`, the challenges).
No cell is spent on the row there. Where the claim is used (batched), the coefficients are computed:
G7 for `u` and `P`, G9 for `S0`, and **`RowConst k`** for the rest:

* **`RowConst k`** (`k` = the start form's slots, `kept = {}`): `εP = ε·P` (`E3.Mul`), the constant
  `−(c − ε·S0) + (T − C.const)·εP` (two `E3.MAdd`), and the start slots' coefficients `−w_b·εP`
  (`k` `E3.Mul`; the sign is linear). `9 + 3k` cells, degree 2. The `H` slots' coefficients are `u`
  itself (no cell).
* Spec side:
  - `rowM` (the row in the field from the recipe's values) and `rowForm_tw`: upstream's `rowForm`,
    read in the field, is `rowM` (slots in order: `H`'s, the start form's, `kept`'s; the constant);
    its entries are the start form's and `kept`'s, scaled (no arithmetic);
  - `rowConst_tie`: `RowConst`'s outputs are `rowM`'s constant and start-slot coefficients;
  - `row_recipe`: `rowForm` reads only the recipe's fields (two heard records that agree on them make
    the same row).
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3
open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_one tw_zero toE_zero_ext toE_eval_subV)
open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff)
open VerifiableInference.Desc.Part.MaskedSum (Var Heard hidingAt onSlots rowForm)
open FlashVerify.Pilot.K3Tie (slotsOf onSlots_eq addMul_ents addMul_slots addMul_const)

/-! ## 1. The row in the field -/

/-- The `H` slots and their coefficients: `u` from slot `j` on. -/
def slotsM : ℕ → List Cb.Gl.E → List (ℕ × Cb.Gl.E)
  | _, [] => []
  | j, x :: u => (j, x) :: slotsM (j + 1) u

/-- **The row in the field**: its slots with their coefficients (in order: `H`'s from `first`, the
start form's `−w·εP`, `kept`'s `w·ε`), and its constant `−(c − ε S0) + (T − C.const)·εP + kept.const·ε`. -/
def rowM (first : ℕ) (u : List Cb.Gl.E) (Pw c eps S0 T : Cb.Gl.E) (startS : List (ℕ × Cb.Gl.E))
    (startC : Cb.Gl.E) (keptS : List (ℕ × Cb.Gl.E)) (keptC : Cb.Gl.E) :
    List (ℕ × Cb.Gl.E) × Cb.Gl.E :=
  (slotsM first u ++ startS.map (fun x => (x.1, -x.2 * (eps * Pw))) ++ keptS.map (fun x => (x.1, x.2 * eps)),
    -(c - eps * S0) + (T - startC) * (eps * Pw) + keptC * eps)

/-- A form's slots read in the field. -/
def slotsTw (a : Aff) : List (ℕ × Cb.Gl.E) := a.slots.toList.map fun x => (x.1, tw x.2)

theorem slotsOf_tw : ∀ (j : ℕ) (u : List E),
    (slotsOf j u).map (fun x => (x.1, tw x.2)) = slotsM j (u.map tw)
  | _, [] => rfl
  | j, x :: u => by
    show (j, tw (mulE oneE x)) :: (slotsOf (j + 1) u).map _ = (j, tw x) :: slotsM (j + 1) (u.map tw)
    rw [slotsOf_tw (j + 1) u, tw_mul, tw_one, one_mul]

/-- **Upstream's row, read in the field, is `rowM`** of its recipe's values: `u`, `P` of the hiding
walk (G7 `tw_hidingAt_walk`), the claim, `ε`, `S0`, `T`, the start form and `kept`. The entries are
the start form's (times `−1`, then `ε·P`) and `kept`'s (times `ε`). -/
theorem rowForm_tw (h : Heard) (S0 : E) (kept : Aff) :
    slotsTw (rowForm h S0 kept) =
        (rowM h.first ((hidingAt (h.vars.zip h.r)).1.map tw) (tw (hidingAt (h.vars.zip h.r)).2)
          (tw h.claim) (tw h.eps) (tw S0) (tw h.target) (slotsTw h.start) (tw h.start.const)
          (slotsTw kept) (tw kept.const)).1 ∧
      tw (rowForm h S0 kept).const =
        (rowM h.first ((hidingAt (h.vars.zip h.r)).1.map tw) (tw (hidingAt (h.vars.zip h.r)).2)
          (tw h.claim) (tw h.eps) (tw S0) (tw h.target) (slotsTw h.start) (tw h.start.const)
          (slotsTw kept) (tw kept.const)).2 ∧
      (rowForm h S0 kept).ents.toList =
        (h.start.ents.toList.map fun x => { x with coef := mulE x.coef (subE zeroE oneE) }).map
            (fun x => { x with coef := mulE x.coef (mulE h.eps (hidingAt (h.vars.zip h.r)).2) }) ++
          kept.ents.toList.map fun x => { x with coef := mulE x.coef h.eps } := by
  rcases hw : hidingAt (h.vars.zip h.r) with ⟨u, Pw⟩
  have e : rowForm h S0 kept = Aff.addMul (Aff.addMul (onSlots (Aff.ofConst (subE zeroE
      (subE h.claim (mulE h.eps S0)))) h.first u) (Aff.addMul (Aff.ofConst h.target) h.start
        (subE zeroE oneE)) (mulE h.eps Pw)) kept h.eps := by
    unfold rowForm; rw [hw]; rfl
  obtain ⟨o1, o2, o3⟩ := onSlots_eq u (Aff.ofConst (subE zeroE (subE h.claim (mulE h.eps S0)))) h.first
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · unfold slotsTw
    rw [addMul_slots, addMul_slots, o2, addMul_slots,
      show (Aff.ofConst (subE zeroE (subE h.claim (mulE h.eps S0)))).slots.toList = [] from rfl,
      show (Aff.ofConst h.target).slots.toList = [] from rfl]
    have hA : ∀ x : ℕ × E, (x.1, tw (mulE (mulE x.2 (subE zeroE oneE)) (mulE h.eps Pw))) =
        (x.1, -tw x.2 * (tw h.eps * tw Pw)) := by
      intro x; refine Prod.ext rfl ?_; simp only [tw_mul, tw_sub, tw_zero, tw_one]; ring
    have hB : ∀ x : ℕ × E, (x.1, tw (mulE x.2 h.eps)) = (x.1, tw x.2 * tw h.eps) := by
      intro x; refine Prod.ext rfl ?_; rw [tw_mul]
    simp only [List.nil_append, List.map_append, List.map_map, Function.comp_def,
      slotsOf_tw, rowM, List.append_assoc, hA, hB]
  · rw [addMul_const, addMul_const, o3, addMul_const]
    simp only [rowM, Aff.ofConst, tw_sub, tw_mul, tw_zero, tw_one]
    ring
  · rw [addMul_ents, addMul_ents, o1, addMul_ents]
    rfl

/-! ## 2. The recipe -/

/-- **A row's recipe** (finding 5): the plan data the step keeps instead of the row. With the values
in the log (claim, `ε`, `T`, the challenges) and `S0`, it gives the row (`row_recipe`). -/
structure RowRecipe where
  first : ℕ
  /-- the variables (Y last), as the walk reads them: plain?, `d` -/
  vars : List (Bool × ℕ)
  /-- the start form's slots -/
  startSlots : List ℕ

/-- The recipe of a heard record. -/
def recipeOf (h : Heard) : RowRecipe :=
  ⟨h.first, h.vars.map fun v => (isPlain v, v.d), h.start.slots.toList.map (·.1)⟩

/-- **`rowForm` reads only the recipe's fields**: two heard records that agree on `first`, the
variables, the challenges, the claim, `ε`, `T` and the start form make the same row (`sEnd` is not
read). -/
theorem row_recipe (h h' : Heard) (S0 : E) (kept : Aff) (h1 : h.first = h'.first)
    (h2 : h.vars = h'.vars) (h3 : h.r = h'.r) (h4 : h.claim = h'.claim) (h5 : h.eps = h'.eps)
    (h6 : h.target = h'.target) (h7 : h.start = h'.start) :
    rowForm h S0 kept = rowForm h' S0 kept := by
  unfold rowForm; rw [h1, h2, h3, h4, h5, h6, h7]

/-! ## 3. The circuit `RowConst k` -/

/-- The input: the claim, `ε`, `S0`, `T`, `P`, the start form's constant, its `k` coefficients. -/
structure RowIn (k : ℕ) (F : Type) where
  c : Ext F
  eps : Ext F
  S0 : Ext F
  T : Ext F
  Pw : Ext F
  cc : Ext F
  w : Vector (Ext F) k
deriving ProvableStruct

/-- The output: the row's constant and the start slots' coefficients. -/
structure RowOut (k : ℕ) (F : Type) where
  const : Ext F
  coef : Vector (Ext F) k
deriving ProvableStruct

/-- `−a`, coordinate-wise (linear). -/
def negV (a : Var Ext (F P)) : Var Ext (F P) := subV ⟨0, 0, 0⟩ a

def rowMain (k : ℕ) (i : Var (RowIn k) (F P)) : Circuit (F P) (Var (RowOut k) (F P)) := do
  let eP ← E3.Mul ⟨i.eps, i.Pw⟩
  let t1 ← MAdd ⟨negV i.c, i.eps, i.S0⟩
  let cst ← MAdd ⟨t1, eP, subV i.T i.cc⟩
  let ws ← Circuit.map i.w fun x => E3.Mul ⟨x, eP⟩
  return ⟨cst, ws.map negV⟩

instance rowElaborated (k : ℕ) : ElaboratedCircuit (F P) (RowIn k) (RowOut k) (rowMain k) := by
  elaborate_circuit

/-- **The constant and the start coefficients.** -/
def rowSpec (k : ℕ) (i : RowIn k (F P)) (o : RowOut k (F P)) : Prop :=
  toE o.const = -(toE i.c - toE i.eps * toE i.S0) + (toE i.T - toE i.cc) * (toE i.eps * toE i.Pw) ∧
    ∀ b (hb : b < k), toE o.coef[b] = -toE i.w[b] * (toE i.eps * toE i.Pw)

theorem row_soundness (k : ℕ) : Soundness (F P) (rowMain k) (fun _ => True) (rowSpec k) := by
  circuit_proof_start [rowMain, E3.Mul, mulSpec, MAdd, maddSpec]
  obtain ⟨⟨hc0, hc1, hc2⟩, -, -, ⟨hT0, hT1, hT2⟩, -, ⟨hq0, hq1, hq2⟩, hw⟩ := h_input
  obtain ⟨hm, ht1, hcst, hws⟩ := h_holds
  rw [negV, toE_eval_subV] at ht1
  rw [toE_eval_subV] at hcst
  simp only [circuit_norm, explicit_provable_type, hc0, hc1, hc2, hT0, hT1, hT2, hq0, hq1, hq2]
    at ht1 hcst
  rw [toE_zero_ext] at ht1
  constructor
  · show toE ⟨env.get (i₀ + 3 + 3), env.get (i₀ + 3 + 3 + 1), env.get (i₀ + 3 + 3 + 1 + 1)⟩ = _
    rw [hcst, ht1, hm]
    ring
  · intro b hb
    rw [eval_vector, Vector.getElem_map, Vector.getElem_map, Vector.getElem_mapIdx, negV,
      ProvableStruct.eval_eq_eval, toE_eval_subV]
    have e := hws ⟨b, hb⟩
    have ew : ProvableStruct.eval env input_var_w[b] = input_w[b] := by
      rw [← hw, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
    simp only [ew] at e
    simp only [circuit_norm, explicit_provable_type] at e ⊢
    rw [toE_zero_ext, e, hm]
    ring

theorem row_completeness (k : ℕ) : Completeness (F P) (rowMain k) (fun _ => True) := by
  circuit_proof_start [rowMain, E3.Mul, MAdd]

/-- **G8 `RowConst k`**: a row's constant and its start slots' coefficients, computed where the claim
is used (`9 + 3k` cells, degree 2). -/
def RowConst (k : ℕ) : FormalCircuit (F P) (RowIn k) (RowOut k) where
  main := rowMain k
  Spec := rowSpec k
  soundness := row_soundness k
  completeness := row_completeness k

/-- **`RowConst` makes upstream's row** (`kept = {}`, as K3's levels and K4's hear rows): cells
meaning the claim, `ε`, `S0`, `T`, the walk's `P`, the start form's constant and its coefficients (in
its slot order) give outputs such that the row, read in the field, has the `H` slots with `u` (G7),
then the start slots with `RowConst`'s coefficients, and `RowConst`'s constant. -/
theorem rowConst_tie {k : ℕ} {i : RowIn k (F P)} {o : RowOut k (F P)} (hs : rowSpec k i o)
    (h : Heard) (S0 : E) (hc : toE i.c = tw h.claim) (he : toE i.eps = tw h.eps)
    (h0 : toE i.S0 = tw S0) (hT : toE i.T = tw h.target)
    (hP : toE i.Pw = tw (hidingAt (h.vars.zip h.r)).2) (hcc : toE i.cc = tw h.start.const)
    (hk : h.start.slots.size = k)
    (hw : ∀ b (hb : b < k), tw (h.start.slots[b]'(by omega)).2 = toE i.w[b]) :
    slotsTw (rowForm h S0 {}) = slotsM h.first ((hidingAt (h.vars.zip h.r)).1.map tw) ++
        (List.finRange k).map (fun b => ((h.start.slots[b.val]'(by omega)).1, toE o.coef[b.val])) ∧
      tw (rowForm h S0 {}).const = toE o.const := by
  obtain ⟨r1, r2, -⟩ := rowForm_tw h S0 {}
  obtain ⟨hs1, hs2⟩ := hs
  refine ⟨?_, ?_⟩
  · rw [r1]
    simp only [rowM, show slotsTw ({} : Aff) = [] from rfl, List.map_nil, List.append_nil]
    congr 1
    apply List.ext_getElem (by simp [slotsTw, hk])
    intro b h1 h2
    have hb : b < k := by simpa using h2
    simp only [slotsTw, List.getElem_map, List.getElem_finRange, Array.getElem_toList]
    refine Prod.ext rfl ?_
    show -tw (h.start.slots[b]'(by omega)).2 * (tw h.eps * tw (hidingAt (h.vars.zip h.r)).2) = toE o.coef[b]
    rw [hs2 b hb, hw b hb, he, hP]
  · rw [r2, hs1, hc, he, h0, hT, hP, hcc]
    simp only [rowM, tw_zero, zero_mul, add_zero]

end FlashVerify.Lane.Layers.HA
