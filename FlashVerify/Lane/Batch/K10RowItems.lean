import FlashVerify.Lane.Batch.K10RowIn

/-!
# K10-C: the item circuits of a run row (`rowInB` / `closeOrdB`, chunk D)

The items of K10RowCheck.lean (which imports this file) as circuits, each a `GeneralFormalCircuit` with a proved spec, and
the tie from each spec to the item's value test on the shape view:

* `placeC m cv`: the wrapper of `K10RowIn.placeMain` (spec `PlaceSpec cv`).
* `place0C m cv`: the same at index 0 without the index test (`2 (m+1)` cells; spec `Place0Spec`).
* `tenC0`: `Tensor.ok` without dense variables (`vars < 64`, 6 cells).
* `tenCD m`: `Tensor.ok` with `m + 1` dense variables (the slice inside, the pairs' bits, distinct
  dense variables).
* `runC m`: a run (size `> 0`, step `≥ 1`, its last index placed); `run_val` (no wrap).
The ties from these specs to the items on the shape view (`place_item`, `place0_item`, `ten0_item`,
`tenD_item`, `run_item`) are in K10RowCheck.lean section 5.

Cell counts (CLean's `localLength`, proved): `place_length` `2 (m+1) + 96`, `place0_length` `2 (m+1)`,
`ten0_length` 6, `tenD_length` `103 + (m+1)^2`, `run_length` `2 (m+1) + 194`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10RowItems

open FlashVerify.Draw (P P_eq)
open FlashVerify.Transcript.Positions (pow_lt_P)
open FlashVerify.Lane.Batch.K10Cells
open FlashVerify.Lane.Batch.K10ShapeRow
open FlashVerify.Lane.Batch.K10RowIn
open FlashVerify.Lane.Enc.Rows (LtIn LtSpec)

/-! ## 1. The summand circuit `placeC m cv` -/

theorem sel_map {α β : Type} {m : ℕ} (f : α → β) (A B : Vector α (m + 1)) (k : Fin (2 * (m + 1))) :
    sel (A.map f) (B.map f) k = f (sel A B k) := by
  unfold sel; split_ifs <;> simp

theorem place_soundness (m : ℕ) (cv : Bool) :
    GeneralFormalCircuit.Soundness (Input := PlaceIn (m + 1)) (Output := unit) (F P)
      (placeMain m cv) (fun _ _ => 2 * (m + 1) < 2 ^ 32) (fun x _ _ => PlaceSpec cv x) := by
  circuit_proof_start [placeMain, hotCell, dotE, Lt63]
  obtain ⟨-, -, -, -, hids, hhm, hhk, htm, htk, hpm, hpk⟩ := h_input
  subst hids hhm hhk htm htk hpm hpk
  obtain ⟨hb, h1, h2, h3, h4, h5, h6⟩ := h_holds
  refine place_math h_assumptions (c := fun k => env.get (i₀ + k.val * 1)) hb ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [eval_sumE_fin, circuit_norm] using h1
  · simpa [eval_sumE_fin, circuit_norm] using h2
  · simpa [eval_sumE_fin, circuit_norm] using h3
  · simpa [eval_sumE_fin, circuit_norm, sel_map] using h4
  · simpa [eval_sumE_fin, circuit_norm, sel_map] using h5
  · simpa [eval_sumE_fin, circuit_norm, sel_map] using h6

/-- The prover's side of a summand: the spec, distinct member ids, tables of at most `2^63` rows. -/
def PlacePre {n : ℕ} (cv : Bool) (x : PlaceIn n (F P)) : Prop :=
  PlaceSpec cv x ∧ (∀ i j : Fin n, i ≠ j → x.ids[i] ≠ x.ids[j]) ∧
    ∀ j : Fin n, x.pwMain[j].val ≤ 2 ^ 63 ∧ x.pwMask[j].val ≤ 2 ^ 63

theorem place_completeness (m : ℕ) (cv : Bool) :
    GeneralFormalCircuit.Completeness (Input := PlaceIn (m + 1)) (Output := unit) (F P)
      (placeMain m cv) (fun x _ _ => PlacePre cv x) (fun x _ _ => PlaceSpec cv x) := by
  circuit_proof_start [placeMain, hotCell, dotE, Lt63, PlacePre]
  obtain ⟨-, -, -, -, hids, hhm, hhk, htm, htk, hpm, hpk⟩ := h_input
  subst hids hhm hhk htm htk hpm hpk
  obtain ⟨hs, hd, hw⟩ := h_assumptions
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := place_cmath (c := fun k => env.get (i₀ + k.val * 1))
    (fun k => by simpa using h_env.1 k) hd hs hw
  simp only [eval_sumE_fin, circuit_norm, sel_map] at c2 c3 c4 c5 c6 c7 c8 ⊢
  exact ⟨⟨c1, by simpa using c2, by simpa using c3, by simpa using c4, by simpa using c5,
    by simpa using c6, by simpa using c7, by simpa using c8⟩, hs⟩

/-- **A summand on the members' tables, as a circuit** (`2 (m+1) + 96` cells, `place_length`):
sound for any cells (at most `2^31 − 1` members), complete under `PlacePre`. -/
def placeC (m : ℕ) (cv : Bool) : GeneralFormalCircuit (F P) (PlaceIn (m + 1)) unit where
  main := placeMain m cv
  elaborated := placeElaborated m cv
  Assumptions _ _ := 2 * (m + 1) < 2 ^ 32
  Spec x _ _ := PlaceSpec cv x
  ProverAssumptions x _ _ := PlacePre cv x
  ProverSpec x _ _ := PlaceSpec cv x
  soundness := place_soundness m cv
  completeness := place_completeness m cv

/-! ## 2. A summand at index 0: `place0C m cv` (no index test) -/

/-- The summand row without the index test (for index `0`: `0 < 2 ^ bits` always). -/
def place0Main (m : ℕ) (cv : Bool) (x : Var (PlaceIn (m + 1)) (F P)) : Circuit (F P) Unit := do
  let e ← Circuit.mapFinRange (2 * (m + 1)) (hotCell x) ⟨1, fun k o => hot_length x k o⟩
  assertZero (dotE e (fun _ => 1) - 1)
  assertZero (dotE e (fun k => x.ids[mi k]) - x.o)
  assertZero (dotE e (fun k => Expression.const (pk k)) - x.p)
  assertZero (dotE e (fun k => sel x.hasMain x.hasMask k) - 1)
  assertZero (Expression.const (if cv then 1 else 0) *
    (x.vars - dotE e (fun k => sel x.tbMain x.tbMask k)))

instance place0Elaborated (m : ℕ) (cv : Bool) :
    ElaboratedCircuit (F P) (PlaceIn (m + 1)) unit (place0Main m cv) := by
  elaborate_circuit

/-- **Measured: a summand at index 0 costs `2 (m+1)` cells.** -/
theorem place0_length (m : ℕ) (cv : Bool) (x : Var (PlaceIn (m + 1)) (F P)) (i : ℕ) :
    (place0Main m cv x).localLength i = 2 * (m + 1) := by
  simp [place0Main, circuit_norm, hot_length]

/-- The spec at index 0: `PlaceSpec` without the index (`index`, `pwMain`, `pwMask` unread). -/
def Place0Spec {n : ℕ} (cv : Bool) (x : PlaceIn n (F P)) : Prop :=
  ∃ j : Fin n, x.ids[j] = x.o ∧
    ((x.p = 0 ∧ x.hasMain[j] = 1 ∧ (cv = true → x.vars = x.tbMain[j])) ∨
      (x.p = 1 ∧ x.hasMask[j] = 1 ∧ (cv = true → x.vars = x.tbMask[j])))

/-- The same cells with index `0` and one-row tables (so the index test always holds). -/
def at0 {n : ℕ} (x : PlaceIn n (F P)) : PlaceIn n (F P) :=
  { x with index := 0, pwMain := Vector.replicate n 1, pwMask := Vector.replicate n 1 }

theorem sel_rep {m : ℕ} (k : Fin (2 * (m + 1))) :
    sel (Vector.replicate (m + 1) (1 : F P)) (Vector.replicate (m + 1) 1) k = 1 := by
  unfold sel; split_ifs <;> simp

theorem lt01 : LtSpec ⟨(0 : F P), 1⟩ := by
  refine ⟨by simp, ?_⟩
  simp [val_one']

theorem place0_of {n : ℕ} {cv : Bool} {x : PlaceIn n (F P)} (h : PlaceSpec cv (at0 x)) :
    Place0Spec cv x := by
  obtain ⟨j, hj, h | h⟩ := h
  · exact ⟨j, hj, Or.inl ⟨h.1, h.2.1, h.2.2.1⟩⟩
  · exact ⟨j, hj, Or.inr ⟨h.1, h.2.1, h.2.2.1⟩⟩

theorem at0_of {n : ℕ} {cv : Bool} {x : PlaceIn n (F P)} (h : Place0Spec cv x) :
    PlaceSpec cv (at0 x) := by
  obtain ⟨j, hj, h | h⟩ := h
  · exact ⟨j, hj, Or.inl ⟨h.1, h.2.1, h.2.2, by simpa [at0] using lt01⟩⟩
  · exact ⟨j, hj, Or.inr ⟨h.1, h.2.1, h.2.2, by simpa [at0] using lt01⟩⟩

theorem place0_soundness (m : ℕ) (cv : Bool) :
    GeneralFormalCircuit.Soundness (Input := PlaceIn (m + 1)) (Output := unit) (F P)
      (place0Main m cv) (fun _ _ => 2 * (m + 1) < 2 ^ 32) (fun x _ _ => Place0Spec cv x) := by
  circuit_proof_start [place0Main, hotCell, dotE]
  obtain ⟨-, -, -, -, hids, hhm, hhk, htm, htk, -, -⟩ := h_input
  subst hids hhm hhk htm htk
  obtain ⟨hb, h1, h2, h3, h4, h5⟩ := h_holds
  have h1' : ∑ k : Fin (2 * (m + 1)), 1 * env.get (i₀ + k.val * 1) - 1 = 0 := by
    simpa [eval_sumE_fin, circuit_norm] using h1
  refine place0_of (place_math h_assumptions (c := fun k => env.get (i₀ + k.val * 1)) hb h1' ?_ ?_ ?_
    ?_ ?_)
  · simpa [at0, eval_sumE_fin, circuit_norm] using h2
  · simpa [at0, eval_sumE_fin, circuit_norm] using h3
  · simpa [at0, eval_sumE_fin, circuit_norm, sel_map] using h4
  · simpa [at0, eval_sumE_fin, circuit_norm, sel_map] using h5
  · have e : ∑ k : Fin (2 * (m + 1)), sel (Vector.replicate (m + 1) (1 : F P))
        (Vector.replicate (m + 1) 1) k * env.get (i₀ + k.val * 1) = 1 := by
      simp only [sel_rep, one_mul]
      simpa [sub_eq_zero] using h1'
    change LtSpec ⟨0, ∑ k : Fin (2 * (m + 1)), sel (Vector.replicate (m + 1) (1 : F P))
        (Vector.replicate (m + 1) 1) k * env.get (i₀ + k.val * 1)⟩
    rw [e]; exact lt01

/-- The prover's side at index 0. -/
def Place0Pre {n : ℕ} (cv : Bool) (x : PlaceIn n (F P)) : Prop :=
  Place0Spec cv x ∧ ∀ i j : Fin n, i ≠ j → x.ids[i] ≠ x.ids[j]

theorem place0_completeness (m : ℕ) (cv : Bool) :
    GeneralFormalCircuit.Completeness (Input := PlaceIn (m + 1)) (Output := unit) (F P)
      (place0Main m cv) (fun x _ _ => Place0Pre cv x) (fun x _ _ => Place0Spec cv x) := by
  circuit_proof_start [place0Main, hotCell, dotE, Place0Pre]
  obtain ⟨-, -, -, -, hids, hhm, hhk, htm, htk, -, -⟩ := h_input
  subst hids hhm hhk htm htk
  obtain ⟨hs, hd⟩ := h_assumptions
  obtain ⟨c1, c2, c3, c4, c5, c6, -, -⟩ := place_cmath (c := fun k => env.get (i₀ + k.val * 1))
    (x := at0 _) (fun k => by simpa [at0] using h_env k) hd (at0_of hs)
    (fun j => by simp [at0, val_one'])
  simp only [at0, eval_sumE_fin, circuit_norm, sel_map] at c2 c3 c4 c5 c6 ⊢
  exact ⟨⟨c1, by simpa using c2, by simpa using c3, by simpa using c4, by simpa using c5,
    by simpa using c6⟩, hs⟩

/-- **A summand at index 0, as a circuit** (`2 (m+1)` cells, `place0_length`). -/
def place0C (m : ℕ) (cv : Bool) : GeneralFormalCircuit (F P) (PlaceIn (m + 1)) unit where
  main := place0Main m cv
  elaborated := place0Elaborated m cv
  Assumptions _ _ := 2 * (m + 1) < 2 ^ 32
  Spec x _ _ := Place0Spec cv x
  ProverAssumptions x _ _ := Place0Pre cv x
  ProverSpec x _ _ := Place0Spec cv x
  soundness := place0_soundness m cv
  completeness := place0_completeness m cv

/-! ## 3. `Tensor.ok` without dense variables: `tenC0` -/

/-- A tensor's number of variables (no dense variables). -/
structure Ten0In (F : Type) where
  vars : F
deriving ProvableStruct

/-- `vars < 64` (6 cells). -/
def ten0Main (x : Var Ten0In (F P)) : Circuit (F P) Unit :=
  Gadgets.ToBits.rangeCheck 6 (pow_lt_P (by norm_num)) x.vars

instance ten0Elaborated : ElaboratedCircuit (F P) Ten0In unit ten0Main := by
  elaborate_circuit

theorem ten0_length (x : Var Ten0In (F P)) (i : ℕ) : (ten0Main x).localLength i = 6 := by
  simp [ten0Main, circuit_norm, Gadgets.ToBits.rangeCheck, Gadgets.toBits]

theorem ten0_soundness :
    GeneralFormalCircuit.Soundness (Input := Ten0In) (Output := unit) (F P) ten0Main
      (fun _ _ => True) (fun x _ _ => x.vars.val < 2 ^ 6) := by
  circuit_proof_start [ten0Main, Gadgets.ToBits.rangeCheck]
  exact h_holds

theorem ten0_completeness :
    GeneralFormalCircuit.Completeness (Input := Ten0In) (Output := unit) (F P) ten0Main
      (fun x _ _ => x.vars.val < 2 ^ 6) (fun x _ _ => x.vars.val < 2 ^ 6) := by
  circuit_proof_start [ten0Main, Gadgets.ToBits.rangeCheck]
  first | exact ⟨h_assumptions, h_assumptions⟩ | exact h_assumptions

/-- **`Tensor.ok` of a tensor without dense variables, as a circuit** (6 cells). -/
def tenC0 : GeneralFormalCircuit (F P) Ten0In unit where
  main := ten0Main
  elaborated := ten0Elaborated
  Assumptions _ _ := True
  Spec x _ _ := x.vars.val < 2 ^ 6
  ProverAssumptions x _ _ := x.vars.val < 2 ^ 6
  ProverSpec x _ _ := x.vars.val < 2 ^ 6
  soundness := ten0_soundness
  completeness := ten0_completeness

/-! ## 4. `Tensor.ok` with `m + 1` dense variables: `tenCD m` -/

/-- A tensor's cells: variables, slice start, vector size, the dense variables and their pairs'
bits. -/
structure TenIn (n : ℕ) (F : Type) where
  vars : F
  first : F
  vsize : F
  dense : Vector F n
  pairOk : Vector F n
deriving ProvableStruct

/-- One cell of the distinctness test of the dense variables. -/
def dCell {m : ℕ} (x : Var (TenIn (m + 1)) (F P)) (k : Fin ((m + 1) * (m + 1))) :
    Circuit (F P) (Expression (F P)) := do
  let inv : Expression (F P) ← witness (Witgen.FExpr.mul (Witgen.FExpr.const (cpair k))
    (Witgen.FExpr.inv (Witgen.FExpr.expr (x.dense[pi k] - x.dense[pj k]))) :
    field (Witgen.FExpr (F P)))
  assertZero ((x.dense[pi k] - x.dense[pj k]) * inv - Expression.const (cpair k))
  return inv

theorem dCell_length {m : ℕ} (x : Var (TenIn (m + 1)) (F P)) (k : Fin ((m + 1) * (m + 1)))
    (i : ℕ) : (dCell x k).localLength i = 1 := by
  simp [dCell, circuit_norm]

/-- **`Tensor.ok` with `m + 1` dense variables**: `vars < 64`; `first` a 32-bit number with
`first + 2^(m+1) ≤ vsize`; every pair bit `1`; the dense variables distinct. -/
def tenDMain (m : ℕ) (x : Var (TenIn (m + 1)) (F P)) : Circuit (F P) Unit := do
  let _ ← Circuit.mapFinRange ((m + 1) * (m + 1)) (dCell x) ⟨1, fun k o => dCell_length x k o⟩
  Gadgets.ToBits.rangeCheck 6 (pow_lt_P (by norm_num)) x.vars
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.first
  Le ⟨x.first + Expression.const ((2 ^ (m + 1) : ℕ) : F P), x.vsize⟩
  Circuit.forEach (Vector.finRange (m + 1)) fun i => assertZero (x.pairOk[i] - 1)

instance tenDElaborated (m : ℕ) : ElaboratedCircuit (F P) (TenIn (m + 1)) unit (tenDMain m) := by
  elaborate_circuit

/-- **Measured: `103 + (m+1)^2` cells.** -/
theorem tenD_length (m : ℕ) (x : Var (TenIn (m + 1)) (F P)) (i : ℕ) :
    (tenDMain m x).localLength i = 103 + (m + 1) * (m + 1) := by
  simp [tenDMain, Le, circuit_norm, Gadgets.ToBits.rangeCheck, Gadgets.toBits, dCell_length]
  omega

/-- The spec. -/
def TenDSpec {n : ℕ} (x : TenIn n (F P)) : Prop :=
  x.vars.val < 2 ^ 6 ∧ x.first.val < 2 ^ 32 ∧ x.first.val + 2 ^ n ≤ x.vsize.val ∧
    (∀ i : Fin n, x.pairOk[i] = 1) ∧ ((List.finRange n).map fun i => x.dense[i].val).Nodup

theorem add_pow_val {a : F P} {K : ℕ} (ha : a.val < 2 ^ 32) (hK : K < 32) :
    (a + (((2 ^ K : ℕ) : ℕ) : F P)).val = a.val + 2 ^ K := by
  have hP := P_eq
  have h2 : 2 ^ K < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hK
  rw [ZMod.val_add_of_lt, val_cast_lt (by omega)]
  rw [val_cast_lt (by omega)]
  omega

theorem tenD_soundness (m : ℕ) :
    GeneralFormalCircuit.Soundness (Input := TenIn (m + 1)) (Output := unit) (F P) (tenDMain m)
      (fun _ _ => m + 1 < 32) (fun x _ _ => TenDSpec x) := by
  circuit_proof_start [tenDMain, dCell, Le, Gadgets.ToBits.rangeCheck]
  obtain ⟨-, -, -, hd, hp⟩ := h_input
  subst hd hp
  obtain ⟨hdi, hv, hf, ⟨-, hle⟩, hpo⟩ := h_holds
  refine ⟨hv, hf, ?_, fun i => ?_, ?_⟩
  · rw [add_pow_val hf h_assumptions] at hle; exact hle
  · simpa using sub_eq_zero.1 (hpo i)
  · refine nodup_ids fun i j h => ?_
    exact ids_ne (inv := fun k => env.get (i₀ + k.val * 1)) (fun k => by simpa using hdi k) h

theorem tenD_completeness (m : ℕ) :
    GeneralFormalCircuit.Completeness (Input := TenIn (m + 1)) (Output := unit) (F P) (tenDMain m)
      (fun x _ _ => TenDSpec x ∧ x.vsize.val < 2 ^ 32 ∧ m + 1 < 32) (fun x _ _ => TenDSpec x) := by
  circuit_proof_start [tenDMain, dCell, Le, Gadgets.ToBits.rangeCheck]
  obtain ⟨-, -, -, hd, hp⟩ := h_input
  subst hd hp
  obtain ⟨⟨hv, hf, hle, hpo, hdi⟩, hs, hK⟩ := h_assumptions
  dsimp only at hv hf hle hpo hdi hs
  refine ⟨⟨fun k => ?_, hv, hf, ⟨⟨?_, ?_⟩, hs⟩, fun i => ?_⟩, hv, hf, hle, hpo, hdi⟩
  rotate_left
  · rw [add_pow_val hf hK]; omega
  · rw [add_pow_val hf hK]; exact hle
  · exact sub_eq_zero.2 (by simpa using hpo i)
  · rw [h_env.1 k]
    have hdi' : ((List.finRange (m + 1)).map fun i =>
        (Vector.map (Expression.eval env.toEnvironment) input_var_dense)[i].val).Nodup := hdi
    unfold cpair
    split_ifs with hlt
    · have hne : pi k ≠ pj k := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      have := ids_ne_of hdi' hne
      simp only [Fin.getElem_fin, Vector.getElem_map] at this
      rw [one_mul, mul_inv_cancel₀ this, sub_self]
    · simp

/-- **`Tensor.ok` with `m + 1` dense variables, as a circuit** (`103 + (m+1)^2` cells). -/
def tenCD (m : ℕ) : GeneralFormalCircuit (F P) (TenIn (m + 1)) unit where
  main := tenDMain m
  elaborated := tenDElaborated m
  Assumptions _ _ := m + 1 < 32
  Spec x _ _ := TenDSpec x
  ProverAssumptions x _ _ := TenDSpec x ∧ x.vsize.val < 2 ^ 32 ∧ m + 1 < 32
  ProverSpec x _ _ := TenDSpec x
  soundness := tenD_soundness m
  completeness := tenD_completeness m

/-! ## 5. A run: `runC m` -/

/-- A run's cells: oracle, part, first entry, step, number of coefficients, the members' tables. -/
structure RunIn (n : ℕ) (F : Type) where
  o : F
  p : F
  first : F
  step : F
  size : F
  ids : Vector F n
  hasMain : Vector F n
  hasMask : Vector F n
  tbMain : Vector F n
  tbMask : Vector F n
  pwMain : Vector F n
  pwMask : Vector F n
deriving ProvableStruct

/-- The run's last index as a summand. -/
def runPlace {n : ℕ} {F : Type} [Field F] (x : RunIn n F) : PlaceIn n F :=
  ⟨x.o, x.p, 0, x.first + x.step * (x.size - 1), x.ids, x.hasMain, x.hasMask, x.tbMain, x.tbMask,
    x.pwMain, x.pwMask⟩

/-- **A run**: `first`, `step`, `size` 32-bit numbers, `size ≠ 0`, `step ≠ 0` (inverses), and the
last index `first + step (size − 1)` placed on the oracle's table. -/
def runMain (m : ℕ) (x : Var (RunIn (m + 1)) (F P)) : Circuit (F P) Unit := do
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.first
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.step
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.size
  let a : Expression (F P) ← witness (Witgen.FExpr.inv (Witgen.FExpr.expr x.size) :
    field (Witgen.FExpr (F P)))
  assertZero (x.size * a - 1)
  let b : Expression (F P) ← witness (Witgen.FExpr.inv (Witgen.FExpr.expr x.step) :
    field (Witgen.FExpr (F P)))
  assertZero (x.step * b - 1)
  placeC m false ⟨x.o, x.p, 0, x.first + x.step * (x.size - 1), x.ids, x.hasMain, x.hasMask,
    x.tbMain, x.tbMask, x.pwMain, x.pwMask⟩

instance runElaborated (m : ℕ) : ElaboratedCircuit (F P) (RunIn (m + 1)) unit (runMain m) := by
  elaborate_circuit

/-- **Measured: a run costs `2 (m+1) + 194` cells.** -/
theorem run_length (m : ℕ) (x : Var (RunIn (m + 1)) (F P)) (i : ℕ) :
    (runMain m x).localLength i = 2 * (m + 1) + 194 := by
  simp [runMain, placeC, circuit_norm, Gadgets.ToBits.rangeCheck, Gadgets.toBits]
  omega

/-- The spec. -/
def RunSpec {n : ℕ} (x : RunIn n (F P)) : Prop :=
  x.first.val < 2 ^ 32 ∧ x.step.val < 2 ^ 32 ∧ x.size.val < 2 ^ 32 ∧ x.size ≠ 0 ∧ x.step ≠ 0 ∧
    PlaceSpec false (runPlace x)

theorem run_soundness (m : ℕ) :
    GeneralFormalCircuit.Soundness (Input := RunIn (m + 1)) (Output := unit) (F P) (runMain m)
      (fun _ _ => 2 * (m + 1) < 2 ^ 32) (fun x _ _ => RunSpec x) := by
  circuit_proof_start [runMain, placeC, Gadgets.ToBits.rangeCheck]
  obtain ⟨ho, hp, hf, hst, hsz, hids, hhm, hhk, htm, htk, hpm, hpk⟩ := h_input
  subst ho hp hf hst hsz hids hhm hhk htm htk hpm hpk
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_holds
  refine ⟨h1, h2, h3, fun e => ?_, fun e => ?_, ?_⟩
  · simp only at e; rw [e, zero_mul] at h4; exact zero_ne_one (sub_eq_zero.1 h4)
  · simp only at e; rw [e, zero_mul] at h5; exact zero_ne_one (sub_eq_zero.1 h5)
  · exact h6 h_assumptions

/-- The prover's side of a run. -/
def RunPre {n : ℕ} (x : RunIn n (F P)) : Prop :=
  RunSpec x ∧ (∀ i j : Fin n, i ≠ j → x.ids[i] ≠ x.ids[j]) ∧
    ∀ j : Fin n, x.pwMain[j].val ≤ 2 ^ 63 ∧ x.pwMask[j].val ≤ 2 ^ 63

theorem run_completeness (m : ℕ) :
    GeneralFormalCircuit.Completeness (Input := RunIn (m + 1)) (Output := unit) (F P) (runMain m)
      (fun x _ _ => RunPre x) (fun x _ _ => RunSpec x) := by
  circuit_proof_start [runMain, placeC, PlacePre, RunPre, Gadgets.ToBits.rangeCheck]
  obtain ⟨ho, hp, hf, hst, hsz, hids, hhm, hhk, htm, htk, hpm, hpk⟩ := h_input
  subst ho hp hf hst hsz hids hhm hhk htm htk hpm hpk
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hd, hw⟩ := h_assumptions
  refine ⟨⟨h1, h2, h3, ?_, ?_, h6, hd, hw⟩, h1, h2, h3, h4, h5, h6⟩
  · rw [h_env.1]; exact mul_inv_cancel₀ h4 ▸ sub_self _
  · rw [h_env.2.1]; exact mul_inv_cancel₀ h5 ▸ sub_self _

/-- **A run, as a circuit** (`2 (m+1) + 194` cells). -/
def runC (m : ℕ) : GeneralFormalCircuit (F P) (RunIn (m + 1)) unit where
  main := runMain m
  elaborated := runElaborated m
  Assumptions _ _ := 2 * (m + 1) < 2 ^ 32
  Spec x _ _ := RunSpec x
  ProverAssumptions x _ _ := RunPre x
  ProverSpec x _ _ := RunSpec x
  soundness := run_soundness m
  completeness := run_completeness m

/-- **The run's last index has no wrap**: with 32-bit `first`, `step`, `size` and `size ≠ 0`. -/
theorem run_val {a b c : F P} (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) (hc : c.val < 2 ^ 32)
    (h0 : c ≠ 0) : (a + b * (c - 1)).val = a.val + b.val * (c.val - 1) := by
  have hc1 : 1 ≤ c.val := Nat.one_le_iff_ne_zero.2 (fun e => h0 ((ZMod.val_eq_zero c).1 e))
  have hP := P_eq
  have hm : b.val * (c.val - 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : a + b * (c - 1) = ((a.val + b.val * (c.val - 1) : ℕ) : F P) := by
    push_cast [Nat.cast_sub hc1, ZMod.natCast_val, ZMod.cast_id', id]
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]

end FlashVerify.Lane.Batch.K10RowItems
