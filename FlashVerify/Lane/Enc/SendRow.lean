import FlashVerify.Lane.Enc.SendForm
import FlashVerify.Lane.Enc.SendLoop

/-!
# K1-1d: a whole sample row from cells, and all sample rows of one sending

`RowE R` builds one sample row's left side (upstream `formMade`) from the seed's cells (point `z`,
factor `beta`, each an E3 `Ext` of three cells), at a plan `R` (cube, `padMade`'s places, answer
number, point length):

* two `Prod1` chains (`ProdE (n + 1)` with a last factor 1, so any `n`) give the tensors' scalars
  `front` for the main and the mask table (start `top` / `1 - top` or 1, factors `1 - x`);
* per pad place one `UnitE`: a `Prod1` chain for the entry (`front` times the plan-chosen `x` /
  `1 - x`) and one `E3.MAdd` for the coefficient `beta · w - entry`, where `w` is the plan constant
  `basis` on this answer's pad, else 0 (`Coeff.circuit` with `hit`, `basis` as constant cells; as
  cells they keep `Circuit.map`'s loop body one circuit).

Proved:
* `RowE`: sound and complete (`FormalCircuit`, no assumptions).
* `row_iff`: at cells reading the seed, `RowE`'s spec holds exactly when its outputs are `readE` of
  `formMade`'s two `front` scalars and of every pad unit's coefficient (`unitOf`, in order).
* `sampleRow_cells`: with `formMade_units`, `formMade`'s row has `padMade`'s units in order, each
  coefficient read as the gadget's cell, and as terms the two tensors at the seed's point.
* `loopRows_some` / `loopRows_all`: at plan-fixed shapes (pad fits, answers ≤ seeds, `needL`
  answers), `loopRows` succeeds with no answer left: the row part of `Spec.loop`.
* `loopRows_forms`: every row `loopRows` makes is `formMade`'s row at its seed with the target
  replaced; with `loopRows_targets` the targets are the answers in order (`Target.circuit`).
-/

namespace FlashVerify.Lane.Enc.Send
open FlashVerify.E3

/-! ## A product with any number of factors -/

def oneR : Var Ext (F P) := ⟨1, 0, 0⟩

theorem toE_eval_oneR (env : Environment (F P)) : toE (eval env oneR) = 1 := by
  apply Code.Cubic.ext <;> simp [oneR, toE, circuit_norm, explicit_provable_type]

def prod1Main (n : ℕ) (i : Var (ProdIn n) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  ProdE (n + 1) ⟨i.s, i.f.push oneR⟩

instance prod1Elaborated (n : ℕ) : ElaboratedCircuit (F P) (ProdIn n) Ext (prod1Main n) := by
  elaborate_circuit

def prod1Spec (n : ℕ) (i : ProdIn n (F P)) (o : Ext (F P)) : Prop :=
  toE o = toE i.s * (i.f.toList.map toE).prod

theorem prod1_soundness (n : ℕ) : Soundness (F P) (prod1Main n) (fun _ => True) (prod1Spec n) := by
  circuit_proof_start [prod1Main, ProdE, prodSpec]
  rw [prod1Spec, h_holds, eval_vector, Vector.map_push, ← eval_vector, h_input.2,
    Vector.toList_push, List.map_append, List.prod_append]
  have h1 : (List.map toE [eval env oneR]).prod = 1 := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    apply Code.Cubic.ext <;> simp [oneR, toE, circuit_norm, explicit_provable_type]
  rw [h1, mul_one]

theorem prod1_completeness (n : ℕ) : Completeness (F P) (prod1Main n) (fun _ => True) := by
  circuit_proof_start [prod1Main, ProdE]

/-- **A product chain with any number of factors** (`ProdE (n + 1)` with a last factor 1). -/
def Prod1 (n : ℕ) : FormalCircuit (F P) (ProdIn n) Ext where
  main := prod1Main n
  Spec := prod1Spec n
  soundness := prod1_soundness n
  completeness := prod1_completeness n

/-! ## One pad unit: entry by a product chain, coefficient by `MAdd` -/

structure UnitIn (k : ℕ) (F : Type) where
  s : Ext F
  f : Vector (Ext F) k
  w : Ext F
  beta : Ext F
deriving ProvableStruct

def negR (a : Var Ext (F P)) : Var Ext (F P) := ⟨-a.c0, -a.c1, -a.c2⟩

def unitMain (k : ℕ) (i : Var (UnitIn k) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let e ← Prod1 k ⟨i.s, i.f⟩
  E3.MAdd ⟨negR e, i.beta, i.w⟩

instance unitElaborated (k : ℕ) : ElaboratedCircuit (F P) (UnitIn k) Ext (unitMain k) := by
  elaborate_circuit

def unitSpec (k : ℕ) (i : UnitIn k (F P)) (o : Ext (F P)) : Prop :=
  toE o = toE i.beta * toE i.w - toE i.s * (i.f.toList.map toE).prod

theorem toE_eval_negR (env : Environment (F P)) (x : Var Ext (F P)) :
    toE (ProvableStruct.eval env (negR x)) = - toE (ProvableStruct.eval env x) := by
  apply Code.Cubic.ext <;> simp [negR, toE, circuit_norm, explicit_provable_type]

theorem unit_soundness (k : ℕ) : Soundness (F P) (unitMain k) (fun _ => True) (unitSpec k) := by
  circuit_proof_start [unitMain, Prod1, prod1Spec, E3.MAdd, maddSpec]
  obtain ⟨h1, h2⟩ := h_holds
  simp only [unitSpec]
  rw [h2, toE_eval_negR, h1]
  ring

theorem unit_completeness (k : ℕ) : Completeness (F P) (unitMain k) (fun _ => True) := by
  circuit_proof_start [unitMain, Prod1, E3.MAdd]

/-- **One pad unit's coefficient** `beta · w - s · Π f` (`w` = `basis` on this answer's pad, else
0; `s · Π f` = the equality-tensor entry): one `Prod1` chain and one `MAdd`. -/
def UnitE (k : ℕ) : FormalCircuit (F P) (UnitIn k) Ext where
  main := unitMain k
  Spec := unitSpec k
  soundness := unit_soundness k
  completeness := unit_completeness k

/-! ## The plan of one sample row -/

/-- What the plan fixes for one sample row: the cube, the pad places, the answer number and the
length of the seed's point. -/
structure RowPlan where
  c : OnBytes.SampleCube
  places : List OnBytes.PadPlace
  answer : ℕ
  B : ℕ

namespace RowPlan
def both (R : RowPlan) : Bool := R.c.hasMain && R.c.hasMask
/-- The number of `1 - x` factors of `front` for a table of `tb` bits. -/
def nF (R : RowPlan) (tb : ℕ) : ℕ := if R.both then min (R.c.bits - 1) R.B - tb else 0
/-- The bits of the pad's table. -/
def tb (R : RowPlan) : ℕ := if R.c.hasMask then R.c.maskBits else R.c.mainBits
/-- The number of equality factors of an entry of the pad's table. -/
def k (R : RowPlan) : ℕ := min R.tb R.B
abbrev n (R : RowPlan) : ℕ := R.places.length
end RowPlan

def zAtR (zl : List (Var Ext (F P))) (t : ℕ) : Var Ext (F P) := zl.getD t zeroV'
def omR (x : Var Ext (F P)) : Var Ext (F P) := subV oneR x

def frontStartR (R : RowPlan) (mask : Bool) (zl : List (Var Ext (F P))) : Var Ext (F P) :=
  if R.both then (if mask then zAtR zl (R.c.bits - 1) else omR (zAtR zl (R.c.bits - 1))) else oneR

def frontFacsL (R : RowPlan) (tb : ℕ) (zl : List (Var Ext (F P))) : List (Var Ext (F P)) :=
  if R.both then ((zl.take (R.c.bits - 1)).drop tb).map omR else []

theorem frontFacsL_length (R : RowPlan) (tb : ℕ) (zl : List (Var Ext (F P)))
    (h : zl.length = R.B) : (frontFacsL R tb zl).length = R.nF tb := by
  unfold frontFacsL RowPlan.nF
  split <;> simp [h]

def frontFacsR (R : RowPlan) (tb : ℕ) (z : Vector (Var Ext (F P)) R.B) :
    Vector (Var Ext (F P)) (R.nF tb) :=
  ⟨(frontFacsL R tb z.toList).toArray, by
    rw [List.size_toArray]; exact frontFacsL_length R tb z.toList z.length_toList⟩

def eqFacsL : List (Var Ext (F P)) → ℕ → List (Var Ext (F P))
  | [], _ => []
  | x :: xs, j => (if j % 2 = 1 then x else omR x) :: eqFacsL xs (j / 2)

theorem eqFacsL_length : ∀ (l : List (Var Ext (F P))) (j : ℕ), (eqFacsL l j).length = l.length
  | [], _ => rfl
  | _ :: xs, j => by simp [eqFacsL, eqFacsL_length xs (j / 2)]

def eqFacsR (R : RowPlan) (z : Vector (Var Ext (F P)) R.B) (j : ℕ) : Vector (Var Ext (F P)) R.k :=
  ⟨(eqFacsL (z.toList.take R.tb) j).toArray, by simp [eqFacsL_length, RowPlan.k]⟩

def constR (e : Cb.Gl.E) : Var Ext (F P) := ⟨.const e.c0, .const e.c1, .const e.c2⟩

/-- `basis` on the pad of this answer, else 0. -/
def wOf (R : RowPlan) (p : OnBytes.PadPlace) : Cb.Gl.E :=
  if p.answer == R.answer then OnBytes.Slice.readE p.basis else 0

/-! ## The whole sample row -/

structure SeedIn (B : ℕ) (F : Type) where
  z : Vector (Ext F) B
  beta : Ext F
deriving ProvableStruct

structure RowOut (n : ℕ) (F : Type) where
  fMain : Ext F
  fMask : Ext F
  c : Vector (Ext F) n
deriving ProvableStruct

def unitsR (R : RowPlan) (i : Var (SeedIn R.B) (F P)) (fs : Var Ext (F P)) :
    Vector (Var (UnitIn R.k) (F P)) R.n :=
  Vector.ofFn fun j : Fin R.n =>
    ⟨fs, eqFacsR R i.z (R.places[j.val]).index, constR (wOf R R.places[j.val]), i.beta⟩

def rowMain (R : RowPlan) (i : Var (SeedIn R.B) (F P)) : Circuit (F P) (Var (RowOut R.n) (F P)) := do
  let fMain ← Prod1 (R.nF R.c.mainBits)
    ⟨frontStartR R false i.z.toList, frontFacsR R R.c.mainBits i.z⟩
  let fMask ← Prod1 (R.nF R.c.maskBits)
    ⟨frontStartR R true i.z.toList, frontFacsR R R.c.maskBits i.z⟩
  let cs ← Circuit.map (unitsR R i (if R.c.hasMask then fMask else fMain)) fun u => UnitE R.k u
  return ⟨fMain, fMask, cs⟩

instance rowElaborated (R : RowPlan) : ElaboratedCircuit (F P) (SeedIn R.B) (RowOut R.n) (rowMain R) := by
  elaborate_circuit

/-! ## Evaluating the row's inputs -/

section Eval
variable (env : Environment (F P))

/-- The values of a list of cells. -/
def zsOf (zl : List (Var Ext (F P))) : List Cb.Gl.E := zl.map fun x => toE (ProvableStruct.eval env x)

theorem zsOf_eq {B : ℕ} (zv : Vector (Var Ext (F P)) B) (z : Vector (Ext (F P)) B)
    (hz : eval env zv = z) : zsOf env zv.toList = z.toList.map toE := by
  rw [← hz, eval_vector, Vector.toList_map, List.map_map, zsOf]
  congr 1; funext x; simp [ProvableStruct.eval_eq_eval]

theorem toE_oneR : toE (ProvableStruct.eval env oneR) = 1 := by
  apply Code.Cubic.ext <;> simp [oneR, toE, circuit_norm, explicit_provable_type]

theorem toE_zeroR : toE (ProvableStruct.eval env zeroV') = 0 := by
  apply Code.Cubic.ext <;> simp [zeroV', toE, circuit_norm, explicit_provable_type]

theorem toE_constR (e : Cb.Gl.E) : toE (ProvableStruct.eval env (constR e)) = e := by
  apply Code.Cubic.ext <;> simp [constR, toE, circuit_norm, explicit_provable_type]

theorem toE_omR (x : Var Ext (F P)) :
    toE (ProvableStruct.eval env (omR x)) = 1 - toE (ProvableStruct.eval env x) := by
  apply Code.Cubic.ext <;> simp [omR, subV, oneR, toE, circuit_norm, explicit_provable_type]

theorem toE_zAt (zl : List (Var Ext (F P))) (t : ℕ) :
    toE (ProvableStruct.eval env (zAtR zl t)) = (zsOf env zl).getD t 0 := by
  rw [zAtR, zsOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases zl[t]? <;> simp [toE_zeroR]

theorem toE_frontStart (R : RowPlan) (mask : Bool) (zl : List (Var Ext (F P))) :
    toE (ProvableStruct.eval env (frontStartR R mask zl)) =
      if R.both then
        (if mask then (zsOf env zl).getD (R.c.bits - 1) 0 else 1 - (zsOf env zl).getD (R.c.bits - 1) 0)
      else 1 := by
  unfold frontStartR
  cases R.both <;> cases mask <;> simp [toE_zAt, toE_omR, toE_oneR]

theorem eval_frontFacs (R : RowPlan) (tb : ℕ) (zv : Vector (Var Ext (F P)) R.B) :
    (eval env (frontFacsR R tb zv)).toList.map toE =
      if R.both then (((zsOf env zv.toList).take (R.c.bits - 1)).drop tb).map (fun x => 1 - x)
      else [] := by
  have e : (frontFacsR R tb zv).toList = frontFacsL R tb zv.toList := rfl
  rw [eval_vector, Vector.toList_map, e, frontFacsL]
  cases R.both <;> simp [zsOf, List.map_map, Function.comp_def, ProvableStruct.eval_eq_eval, toE_omR]
  rfl

theorem eqFacs_map : ∀ (l : List (Var Ext (F P))) (j : ℕ),
    (eqFacsL l j).map (fun x => toE (ProvableStruct.eval env x)) = eqFactors (zsOf env l) j
  | [], _ => rfl
  | x :: xs, j => by
    have ih := eqFacs_map xs (j / 2)
    simp only [zsOf] at ih ⊢
    simp only [eqFacsL, List.map_cons, eqFactors, ih]
    congr 1
    split_ifs <;> simp [toE_omR]

theorem eval_eqFacs (R : RowPlan) (zv : Vector (Var Ext (F P)) R.B) (j : ℕ) :
    (eval env (eqFacsR R zv j)).toList.map toE = eqFactors ((zsOf env zv.toList).take R.tb) j := by
  have e : (eqFacsR R zv j).toList = eqFacsL (zv.toList.take R.tb) j := rfl
  rw [eval_vector, Vector.toList_map, e, List.map_map]
  rw [show (toE ∘ eval env) = fun x : Var Ext (F P) => toE (ProvableStruct.eval env x) by
    funext x; simp [ProvableStruct.eval_eq_eval]]
  exact (eqFacs_map env _ j).trans (by rw [zsOf, zsOf, List.map_take])

theorem unitsR_get (R : RowPlan) (i : Var (SeedIn R.B) (F P)) (fs : Var Ext (F P)) (j : ℕ)
    (hj : j < R.n) :
    (unitsR R i fs)[j] = ⟨fs, eqFacsR R i.z (R.places[j]).index, constR (wOf R R.places[j]), i.beta⟩ := by
  simp [unitsR]

end Eval

/-- `front` in `Cb.Gl.E`, on the point's values. -/
def frontV (R : RowPlan) (tb : ℕ) (mask : Bool) (zs : List Cb.Gl.E) : Cb.Gl.E :=
  if R.both then
    (if mask then zs.getD (R.c.bits - 1) 0 else 1 - zs.getD (R.c.bits - 1) 0) *
      (((zs.take (R.c.bits - 1)).drop tb).map fun x => 1 - x).prod
  else 1

def rowSpec (R : RowPlan) (i : SeedIn R.B (F P)) (o : RowOut R.n (F P)) : Prop :=
  toE o.fMain = frontV R R.c.mainBits false (i.z.toList.map toE) ∧
  toE o.fMask = frontV R R.c.maskBits true (i.z.toList.map toE) ∧
  ∀ j (hj : j < R.n), toE o.c[j] = toE i.beta * wOf R R.places[j] -
    toE (if R.c.hasMask then o.fMask else o.fMain) *
      (eqFactors ((i.z.toList.map toE).take R.tb) R.places[j].index).prod

theorem frontV_of (R : RowPlan) (tb : ℕ) (mask : Bool) (env : Environment (F P))
    (zv : Vector (Var Ext (F P)) R.B) (z : Vector (Ext (F P)) R.B) (hz : eval env zv = z)
    (v : Var Ext (F P))
    (h : toE (ProvableStruct.eval env v) = toE (ProvableStruct.eval env (frontStartR R mask zv.toList)) *
      (List.map toE (Vector.toList (eval env (frontFacsR R tb zv)))).prod) :
    toE (ProvableStruct.eval env v) = frontV R tb mask (z.toList.map toE) := by
  rw [h, toE_frontStart, eval_frontFacs, zsOf_eq env zv z hz, frontV]
  cases R.both <;> simp

theorem row_of (R : RowPlan) (env : Environment (F P)) (zv : Vector (Var Ext (F P)) R.B)
    (z : Vector (Ext (F P)) R.B) (hz : eval env zv = z) (bv : Var Ext (F P)) (b : Ext (F P))
    (hb : toE (ProvableStruct.eval env bv) = toE b) (vM vK : Var Ext (F P))
    (cv : Vector (Ext (F P)) R.n)
    (hM : toE (ProvableStruct.eval env vM) =
      toE (ProvableStruct.eval env (frontStartR R false zv.toList)) *
        (List.map toE (Vector.toList (eval env (frontFacsR R R.c.mainBits zv)))).prod)
    (hK : toE (ProvableStruct.eval env vK) =
      toE (ProvableStruct.eval env (frontStartR R true zv.toList)) *
        (List.map toE (Vector.toList (eval env (frontFacsR R R.c.maskBits zv)))).prod)
    (hU : ∀ j (hj : j < R.n), toE cv[j] =
      toE (ProvableStruct.eval env ((unitsR R ⟨zv, bv⟩ (if R.c.hasMask then vK else vM))[j])).beta *
        toE (ProvableStruct.eval env ((unitsR R ⟨zv, bv⟩ (if R.c.hasMask then vK else vM))[j])).w -
      toE (ProvableStruct.eval env ((unitsR R ⟨zv, bv⟩ (if R.c.hasMask then vK else vM))[j])).s *
        (List.map toE
          (ProvableStruct.eval env ((unitsR R ⟨zv, bv⟩ (if R.c.hasMask then vK else vM))[j])).f.toList).prod) :
    rowSpec R ⟨z, b⟩ ⟨ProvableStruct.eval env vM, ProvableStruct.eval env vK, cv⟩ := by
  refine ⟨frontV_of R _ false env zv z hz vM hM, frontV_of R _ true env zv z hz vK hK,
    fun j hj => ?_⟩
  rw [hU j hj, unitsR_get R _ _ j hj]
  simp only [circuit_norm]
  rw [hb, toE_constR, eval_eqFacs, zsOf_eq env zv z hz]
  split_ifs <;> rfl

theorem row_soundness (R : RowPlan) :
    Soundness (F P) (rowMain R) (fun _ => True) (rowSpec R) := by
  circuit_proof_start [rowMain, Prod1, prod1Spec, UnitE, unitSpec]
  obtain ⟨hM, hK, hU⟩ := h_holds
  refine row_of R env input_var_z input_z h_input.1
    ⟨input_var_beta_c0, input_var_beta_c1, input_var_beta_c2⟩
    ⟨input_beta_c0, input_beta_c1, input_beta_c2⟩ ?_ _ _ _ hM hK ?_
  · simp [circuit_norm, explicit_provable_type, h_input.2]
  · intro j hj
    have := hU ⟨j, hj⟩
    rw [← getElem_eval_vector, Vector.getElem_mapIdx]
    simp only [circuit_norm, explicit_provable_type]
    exact this

theorem row_completeness (R : RowPlan) : Completeness (F P) (rowMain R) (fun _ => True) := by
  circuit_proof_start [rowMain, Prod1, UnitE]


/-! ## The row gadget, sound and complete against `formMade` -/

/-- **One sample row from cells** (`rowMain`): two `Prod1` chains for the tensors' scalars
`front` (main, mask), then per pad place one `UnitE` (a `Prod1` chain for the entry and an `MAdd`
for the coefficient). Cells: `3 (nF_main + 1) + 3 (nF_mask + 1) + n (3 (k + 1) + 3)`. -/
def RowE (R : RowPlan) : FormalCircuit (F P) (SeedIn R.B) (RowOut R.n) where
  main := rowMain R
  Spec := rowSpec R
  soundness := row_soundness R
  completeness := row_completeness R

section Bridge
open OnBytes.Slice (readE readE_zero)

theorem eq_of_ite_none {α : Type} {c : Prop} [Decidable c] {x y : α}
    (h : (if c then none else some x) = some y) : x = y := by
  split at h
  · exact absurd h (by simp)
  · exact Option.some.inj h

theorem padMade_part (codes : OnBytes.Codes) (s : OnBytes.OracleShape)
    (places : List OnBytes.PadPlace)
    (h : VerifiableInference.Desc.Own.padMade codes s = some places) :
    ∀ p ∈ places, p.part =
      (if (OnBytes.Send.cube codes s).hasMask then OnBytes.Part.mask else OnBytes.Part.main) := by
  unfold VerifiableInference.Desc.Own.padMade at h
  dsimp only at h
  have h' := eq_of_ite_none h
  subst h'
  intro p hp
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
  obtain ⟨i, -, t, -, rfl⟩ := hp
  rfl

theorem getD_readE (z : List OnBytes.E) (t : ℕ) :
    (z.map readE).getD t 0 = readE (z.getD t OnBytes.zeroE) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases z[t]? <;> simp [readE_zero]

/-- `frontV` on the seed's values is `readE` of `front`. -/
theorem frontV_readE (R : RowPlan) (z : List OnBytes.E) (tb : ℕ) (mask : Bool) :
    frontV R tb mask (z.map readE) = readE (OnBytes.Send.front z R.c tb mask) := by
  rw [readE_front, frontV, RowPlan.both, getD_readE]
  cases R.c.hasMain && R.c.hasMask <;>
    simp [List.map_map, Function.comp_def]

/-- The two tensors of a sample row (`formMade`'s `onMain`, `onMask`). -/
def onMainOf (R : RowPlan) (seed : OnBytes.SampleSeed) : OnBytes.Tensor :=
  OnBytes.Tensor.eq (seed.z.take R.c.mainBits) (OnBytes.Send.front seed.z R.c R.c.mainBits false)
def onMaskOf (R : RowPlan) (seed : OnBytes.SampleSeed) : OnBytes.Tensor :=
  OnBytes.Tensor.eq (seed.z.take R.c.maskBits) (OnBytes.Send.front seed.z R.c R.c.maskBits true)

/-- A pad unit's coefficient in `formMade`, read in `Cb.Gl.E`. -/
theorem unit_readE (R : RowPlan) (o : ℕ) (seed : OnBytes.SampleSeed) (p : OnBytes.PadPlace)
    (hp : p.part = if R.c.hasMask then OnBytes.Part.mask else OnBytes.Part.main) :
    readE (unitOf o R.answer seed.beta (onMainOf R seed) (onMaskOf R seed) p).coeff =
      readE seed.beta * wOf R p -
        (if R.c.hasMask then readE (OnBytes.Send.front seed.z R.c R.c.maskBits true)
          else readE (OnBytes.Send.front seed.z R.c R.c.mainBits false)) *
        (eqFactors ((seed.z.map readE).take R.tb) p.index).prod := by
  simp only [unitOf]
  rw [readE_coeff]
  have hw : (if (p.answer == R.answer) = true then readE seed.beta * readE p.basis else 0) =
      readE seed.beta * wOf R p := by
    unfold wOf; split_ifs <;> simp
  rw [hw]
  congr 1
  cases hm : R.c.hasMask
  · have hpm : (p.part == OnBytes.Part.main) = true := by rw [hp, hm]; rfl
    simp only [hpm, ↓reduceIte, onMainOf, readE_eq_entry, RowPlan.tb, hm, Bool.false_eq_true,
      List.map_take]
  · have hpm : (p.part == OnBytes.Part.main) = false := by rw [hp, hm]; rfl
    simp only [hpm, Bool.false_eq_true, ↓reduceIte, onMaskOf, readE_eq_entry, RowPlan.tb, hm,
      List.map_take]

/-- **The row gadget's spec is `formMade`'s values:** at cells reading the seed (point and
factor), `RowE`'s spec holds exactly when its outputs are `readE` of the two `front` scalars and of
every pad unit's coefficient, in `padMade`'s order. Both directions, so the gadget is sound and
complete against `formMade` (with `formMade_units`). -/
theorem row_iff (R : RowPlan) (o : ℕ) (seed : OnBytes.SampleSeed) (i : SeedIn R.B (F P))
    (out : RowOut R.n (F P)) (hz : i.z.toList.map toE = seed.z.map readE)
    (hb : toE i.beta = readE seed.beta)
    (hpart : ∀ p ∈ R.places, p.part = if R.c.hasMask then OnBytes.Part.mask else OnBytes.Part.main) :
    rowSpec R i out ↔
      toE out.fMain = readE (OnBytes.Send.front seed.z R.c R.c.mainBits false) ∧
      toE out.fMask = readE (OnBytes.Send.front seed.z R.c R.c.maskBits true) ∧
      ∀ j (hj : j < R.n), toE out.c[j] =
        readE (unitOf o R.answer seed.beta (onMainOf R seed) (onMaskOf R seed) R.places[j]).coeff := by
  unfold rowSpec
  rw [hz, hb, frontV_readE, frontV_readE]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j hj => ?_⟩
    rw [h3 j hj, unit_readE R o seed _ (hpart _ (List.getElem_mem hj)), apply_ite toE, h1, h2]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j hj => ?_⟩
    rw [h3 j hj, unit_readE R o seed _ (hpart _ (List.getElem_mem hj)), apply_ite toE, h1, h2]

/-- The row plan of message `s`'s sample row for answer `a`, seed points of `B` coordinates. -/
def planOf (codes : OnBytes.Codes) (s : OnBytes.OracleShape) (a B : ℕ) : RowPlan :=
  ⟨OnBytes.Send.cube codes s, (VerifiableInference.Desc.Own.padMade codes s).getD [], a, B⟩

/-- **A whole sample row from cells:** if `formMade` makes the row `r` (the pad fits), then at
cells reading the seed, `RowE (planOf …)`'s spec gives: `r`'s units are `unitOf` at `padMade`'s
places in order (message, plan part and index), each coefficient read in `Cb.Gl.E` is the gadget's
coefficient cell; its terms are the two tensors at the seed's point (the input cells), whose scalars
read as the gadget's `fMain` / `fMask` cells. -/
theorem sampleRow_cells (codes : OnBytes.Codes) (s : OnBytes.OracleShape) (o a B : ℕ)
    (seed : OnBytes.SampleSeed) (r : OnBytes.Row)
    (h : VerifiableInference.Desc.Own.formMade codes s o seed a = some r)
    (i : SeedIn B (F P)) (out : RowOut (planOf codes s a B).n (F P))
    (hz : i.z.toList.map toE = seed.z.map readE) (hb : toE i.beta = readE seed.beta)
    (hspec : rowSpec (planOf codes s a B) i out) :
    r.units.toList = (planOf codes s a B).places.map (unitOf o a seed.beta
      (onMainOf (planOf codes s a B) seed) (onMaskOf (planOf codes s a B) seed)) ∧
    (∀ j (hj : j < (planOf codes s a B).n),
      readE (unitOf o a seed.beta (onMainOf (planOf codes s a B) seed)
        (onMaskOf (planOf codes s a B) seed) (planOf codes s a B).places[j]).coeff = toE out.c[j]) ∧
    r.terms.toList =
      (if (planOf codes s a B).c.hasMain then
        [⟨o, .main, onMainOf (planOf codes s a B) seed⟩] else []) ++
      (if (planOf codes s a B).c.hasMask then
        [⟨o, .mask, onMaskOf (planOf codes s a B) seed⟩] else []) ∧
    toE out.fMain = readE (OnBytes.Send.front seed.z (planOf codes s a B).c
      (planOf codes s a B).c.mainBits false) ∧
    toE out.fMask = readE (OnBytes.Send.front seed.z (planOf codes s a B).c
      (planOf codes s a B).c.maskBits true) := by
  obtain ⟨places, hp, hu, ht⟩ := formMade_units codes s o seed a r h
  have hpl : (planOf codes s a B).places = places := by simp [planOf, hp]
  have hpart := padMade_part codes s places hp
  obtain ⟨h1, h2, h3⟩ := (row_iff (planOf codes s a B) o seed i out hz hb
    (by rw [hpl]; exact hpart)).1 hspec
  exact ⟨by rw [hpl]; exact hu, fun j hj => (h3 j hj).symm, ht, h1, h2⟩

end Bridge

/-! ## All sample rows of one sending: `loopRows` -/

section Loop
open OnBytes Desc.Plain

theorem formMade_some (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed) (a : Nat)
    (hp : (VerifiableInference.Desc.Own.padMade codes s).isSome) :
    ∃ r, VerifiableInference.Desc.Own.formMade codes s o seed a = some r := by
  obtain ⟨places, hpl⟩ := Option.isSome_iff_exists.1 hp
  simp [VerifiableInference.Desc.Own.formMade, hpl]

theorem formsOf_some (codes : Codes) (s : OracleShape) (o : Nat) (seeds : List SampleSeed)
    (hp : (VerifiableInference.Desc.Own.padMade codes s).isSome) :
    ∀ (is : List Nat), (∀ i ∈ is, i < seeds.length) →
      ∃ forms, formsOf codes s o seeds is = some forms
  | [], _ => ⟨[], rfl⟩
  | i :: is, h => by
    obtain ⟨forms, hf⟩ := formsOf_some codes s o seeds hp is (fun j hj => h j (by simp [hj]))
    have hi : i < seeds.length := h i (by simp)
    obtain ⟨r, hr⟩ := formMade_some codes s o seeds[i] i hp
    refine ⟨r :: forms, ?_⟩
    simp only [formsOf, List.mapM_cons] at hf ⊢
    simp [List.getElem?_eq_getElem hi, hr, hf]

theorem formsOf_get (codes : Codes) (s : OracleShape) (o : Nat) (seeds : List SampleSeed) :
    ∀ (is : List Nat) (forms : List Row), formsOf codes s o seeds is = some forms →
      ∀ k (hk : k < forms.length) (hk' : k < is.length), ∃ seed, seeds[is[k]]? = some seed ∧
        VerifiableInference.Desc.Own.formMade codes s o seed is[k] = some forms[k]
  | [], forms, _, k, _, hk' => by simp at hk'
  | i :: is, forms, h, k, hk, hk' => by
    simp only [formsOf, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨r, hr, rs, hrs, rfl⟩ := h
    cases k with
    | zero => simpa [Option.bind_eq_some_iff] using hr
    | succ k =>
      exact formsOf_get codes s o seeds is rs hrs k (by simpa using hk) (by simpa using hk')

/-- **The rows are made, given the plan:** if every message's pad fits, has at most as many
answers as there are seeds, and there are `needL l` answers, `loopRows` succeeds with no answer
left (the row part of `Spec.loop`). -/
theorem loopRows_some (codes : Codes) (seeds : List SampleSeed) :
    ∀ (l : List (Nat × OracleShape)) (ys : List E),
      (∀ m ∈ l, (VerifiableInference.Desc.Own.padMade codes m.2).isSome ∧
        m.2.answers ≤ seeds.length) → needL l ≤ ys.length →
      ∃ ms, loopRows codes seeds l ys = some (ms, ys.drop (needL l))
  | [], ys, _, _ => ⟨[], by simp [loopRows, needL]⟩
  | (o, s) :: l, ys, hl, hn => by
    have h0 := hl (o, s) (by simp)
    have h02 : s.answers ≤ seeds.length := h0.2
    have hn0 : needL ((o, s) :: l) = s.answers + needL l := by simp [needL]
    rw [hn0] at hn
    rw [hn0]
    obtain ⟨forms, hf⟩ := formsOf_some codes s o seeds h0.1 (List.range s.answers)
      (fun i hi => by simp only [List.mem_range] at hi; omega)
    have hfl := formsOf_length hf
    have hr : rowsFor codes s o seeds (List.range s.answers) ys #[] =
        some ((targeted forms ys).toArray, ys.drop s.answers) :=
      (rowsFor_iff codes s o seeds _ _ _ _ _).2
        ⟨by simp only [List.length_range]; omega, forms, hf, by simp, by simp⟩
    obtain ⟨ms, hms⟩ := loopRows_some codes seeds l (ys.drop s.answers)
      (fun m hm => hl m (by simp [hm])) (by simp only [List.length_drop]; omega)
    refine ⟨(o, (targeted forms ys).toArray) :: ms, ?_⟩
    simp [loopRows, hr, hms, List.drop_drop]

/-- `Spec.loop`'s row part at the answers of a sending: no answer left. -/
theorem loopRows_all (codes : Codes) (seeds : List SampleSeed) (l : List (Nat × OracleShape))
    (an : List E)
    (hl : ∀ m ∈ l, (VerifiableInference.Desc.Own.padMade codes m.2).isSome ∧
      m.2.answers ≤ seeds.length) (hn : an.length = needL l) :
    ∃ ms, loopRows codes seeds l an = some (ms, []) := by
  obtain ⟨ms, h⟩ := loopRows_some codes seeds l an hl (by omega)
  exact ⟨ms, by rw [h, List.drop_eq_nil_of_le (by omega)]⟩

/-- **Every row `loopRows` makes is `formMade`'s row** for its message and answer number, at that
seed, with its target replaced (the targets are the answers in order: `loopRows_targets`). So each
row's left side is `RowE (planOf …)` (`sampleRow_cells`) and its target an answer cell
(`Target.circuit`). -/
theorem loopRows_forms (codes : Codes) (seeds : List SampleSeed) :
    ∀ (l : List (Nat × OracleShape)) (ys : List E) (ms : List (Nat × Array Row)) (z : List E),
      loopRows codes seeds l ys = some (ms, z) →
      List.Forall₂ (fun (m : Nat × OracleShape) (mr : Nat × Array Row) =>
        mr.1 = m.1 ∧ mr.2.size = m.2.answers ∧ ∀ i (hi : i < mr.2.size), ∃ seed form,
          seeds[i]? = some seed ∧
          VerifiableInference.Desc.Own.formMade codes m.2 m.1 seed i = some form ∧
          mr.2[i] = { form with target := mr.2[i].target }) l ms
  | [], ys, ms, z, h => by
    simp only [loopRows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact List.Forall₂.nil
  | (o, s) :: l, ys, ms, z, h => by
    simp only [loopRows, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨rows, ys'⟩, hr, ⟨ms', z'⟩, hl, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hlen, forms, hfo, hrows, rfl⟩ := (rowsFor_iff codes s o seeds _ _ _ _ _).1 hr
    have hfl := formsOf_length hfo
    simp only [List.length_range] at hlen hfl
    have hsz : rows.size = s.answers := by
      rw [← Array.length_toList, hrows]; simp [targeted, hfl]; omega
    refine List.Forall₂.cons ⟨rfl, hsz, fun i hi => ?_⟩
      (loopRows_forms codes seeds l _ ms' _ hl)
    have hi' : i < forms.length := by rw [hfl, ← hsz]; exact hi
    obtain ⟨seed, hs, hf⟩ := formsOf_get codes s o seeds _ forms hfo i hi'
      (by rw [List.length_range, ← hsz]; exact hi)
    simp only [List.getElem_range] at hs hf
    refine ⟨seed, forms[i], hs, hf, ?_⟩
    have hget : rows[i] = { forms[i] with target := ys[i]'(by omega) } := by
      simp only [← Array.getElem_toList, hrows, List.nil_append, targeted,
        List.getElem_zipWith]
    rw [hget]

end Loop

end FlashVerify.Lane.Enc.Send
