import FlashVerify.Lane.Batch.K10ShapeRow

/-!
# K10-C: `groupOkB` and `placeOk` (the summand test of `rowInB`) on chunk D's cells

The shape view (K10Cells.lean) carries, beside the members' oracle shapes at the begun statement,
each member's two tables at the statement itself (`TabV`: has rows, `tableBits`, `2 ^ tableBits`)
and the group's two codes. On it:

* **`groupOkB`** (upstream Johnson/Desc/Means/TestsB.lean): `groupOk_of_view` (the shape row's
  `ShapeOk` + `GroupRowOk` ⇒ upstream's `GroupOk`, so `groupOkB = true` by `groupOkB_iff`) and
  `groupRowOk_of` (the converse half completeness needs). The circuit `groupC m` asserts
  `GroupRowOk`: member ids pairwise distinct by an inverse per ordered pair (`(m+1)^2` cells), each
  member's codes the group's where it has such rows (no cell).
* **`placeOk`** (upstream OnBytes/Iop/Ground.lean, the summand test `rowInB` asks of every term,
  single entry, run and form): `placeOk_iff` (both ways, no premise beyond the group being there):
  `placeOk S G o part vars index = true ↔ PlaceV (shapeV r) o part vars index`. The circuit
  row `placeMain m cv` (on `PlaceIn`: the summand's cells beside the members' ids and tables) asserts
  it by a one-hot over (member, part) (`2 (m+1)` cells), `vars` against the selected `tableBits`
  (when `cv`), and `index < 2 ^ tableBits` by `Lt63` (96 cells). Proved on values: `place_math`
  (constraints ⇒ `PlaceSpec`) and `place_cmath` (`PlaceSpec`, distinct ids, `2^bits ≤ 2^63` ⇒ the
  witness meets every constraint).

**Not done:** the `GeneralFormalCircuit` wrapper of `placeMain` (`circuit_proof_start` glue to
`place_math` / `place_cmath`) and `PlaceSpec` ⇔ `PlaceV` on the cut's cells; the row codec and the
per-row gadget (terms, units, runs, forms through `placeMain`; `Tensor.ok` for `rowOrderB` and
`Form.fits`), hence `rowInB` / `closeOrdB` at the cut.

All cell counts are CLean's `localLength`, proved (`group_length`, `place_length`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10RowIn

open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open VerifiableInference.Desc.Ground.Sh
open FlashVerify.Draw (P P_eq)
open FlashVerify.Transcript.Positions (pow_lt_P)
open FlashVerify.Lane.Batch.K10Cells
open FlashVerify.Lane.Batch.K10Checks
open FlashVerify.Lane.Batch.K10ShapeRow
open FlashVerify.Lane.Enc.Rows (LtIn LtSpec)
open OnBytes.Means (GroupOk groupOkB_iff)

section Val
open OnBytes

/-! ## 1. The begun statement keeps every oracle's shape -/

theorem modAt_shape (l : List OrcSh) (i j : ℕ) :
    ((modAt l i shutS)[j]?).map (·.shape) = (l[j]?).map (·.shape) := by
  simp only [modAt, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases l[j]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Function.comp_apply]
    split <;> rfl

theorem fold_shape (ms : List ℕ) (l : List OrcSh) (j : ℕ) :
    ((ms.foldl (fun os o => modAt os o shutS) l)[j]?).map (·.shape) = (l[j]?).map (·.shape) := by
  induction ms generalizing l with
  | nil => rfl
  | cons o ms ih => rw [List.foldl_cons, ih, modAt_shape]

/-- The begun shape's oracles have the statement's oracle shapes. -/
theorem begun_shape (r : Rec) (o : ℕ) :
    ((begunOf r).oracles[o]?).map (·.shape) = (r.st.oracles[o]?).map (·.shape) := by
  show (((grpOf r).members.foldl (fun os o => modAt os o shutS) (stSh r.st).oracles)[o]?).map _ = _
  rw [fold_shape, orc_get, Option.map_map]
  rfl

theorem begun_field (r : Rec) (o : ℕ) (f : OracleShape → ℕ) :
    (((begunOf r).oracles[o]?).map fun x => f x.shape) = ((r.st.oracles[o]?).map fun x => f x.shape) := by
  have h := congrArg (Option.map f) (begun_shape r o)
  simpa only [Option.map_map] using h

/-! ## 2. The view at a group that is there -/

theorem grpOf_eq {r : Rec} {G : Group} (hG : r.st.groups[r.frame.group]? = some G) :
    grpOf r = grpSh G := by
  simp [grpOf, grp_get, hG]

theorem range_getD (l : List ℕ) :
    (List.range l.toArray.size).map (fun i => l.toArray.getD i noId) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact getD_toArray h2

/-- The view's members are the layout's. -/
theorem mems_eq (r : Rec) :
    (shapeV r).mems = (List.range (grpOf r).members.toArray.size).map
      (memV (begunOf r) (foldOf r).layout) := rfl

theorem tabs_eq (r : Rec) :
    (shapeV r).tabs = (List.range (grpOf r).members.toArray.size).map
      (tabV r.st (foldOf r).layout) := rfl

/-- The view's member ids are the group's members. -/
theorem mems_ids {r : Rec} {G : Group} (hG : r.st.groups[r.frame.group]? = some G) :
    (shapeV r).mems.map (·.id) = G.members.toList := by
  rw [mems_eq, List.map_map]
  have : ((fun x : MemV => x.id) ∘ memV (begunOf r) (foldOf r).layout) =
      fun i => (grpOf r).members.toArray.getD i noId := rfl
  rw [this, range_getD, grpOf_eq hG]
  rfl

/-- A member of the view, by its place. -/
theorem mem_at {r : Rec} {i : ℕ} (hi : i < (grpOf r).members.length) :
    memV (begunOf r) (foldOf r).layout i ∈ (shapeV r).mems := by
  rw [mems_eq]
  exact List.mem_map.2 ⟨i, List.mem_range.2 (by simpa using hi), rfl⟩

theorem layout_member (r : Rec) {i : ℕ} (hi : i < (grpOf r).members.length) :
    (foldOf r).layout.members.getD i noId = (grpOf r).members[i] := getD_toArray hi

/-! ## 3. `groupOkB` on the view -/

/-- **The group's clauses the shape row does not assert**: the member ids are distinct, and each
member's codes are the group's where it has such rows. -/
def GroupRowOk (v : ShapeV) : Prop :=
  (v.mems.map (·.id)).Nodup ∧
    ∀ w ∈ v.mems, (w.mainRows = 0 ∨ w.code = v.gCode) ∧ (w.maskRows = 0 ∨ w.maskCode = v.gMaskCode)

theorem mem_fields (r : Rec) (i : ℕ) :
    let o := (foldOf r).layout.members.getD i noId
    (memV (begunOf r) (foldOf r).layout i).mainRows = ((r.st.oracles[o]?).map (·.shape.mainRows)).getD 0 ∧
    (memV (begunOf r) (foldOf r).layout i).code = ((r.st.oracles[o]?).map (·.shape.code)).getD 0 ∧
    (memV (begunOf r) (foldOf r).layout i).maskRows = ((r.st.oracles[o]?).map (·.shape.maskRows)).getD 0 ∧
    (memV (begunOf r) (foldOf r).layout i).maskCode =
      ((r.st.oracles[o]?).map (·.shape.maskCode)).getD 0 := by
  intro o
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (((begunOf r).oracles[o]?).map fun x => x.shape.mainRows).getD 0 = _
    rw [begun_field r o (·.mainRows)]
  · show (((begunOf r).oracles[o]?).map fun x => x.shape.code).getD 0 = _
    rw [begun_field r o (·.code)]
  · show (((begunOf r).oracles[o]?).map fun x => x.shape.maskRows).getD 0 = _
    rw [begun_field r o (·.maskRows)]
  · show (((begunOf r).oracles[o]?).map fun x => x.shape.maskCode).getD 0 = _
    rw [begun_field r o (·.maskCode)]

theorem mem_of_members {r : Rec} {G : Group} (hG : r.st.groups[r.frame.group]? = some G) {o : ℕ}
    (ho : o ∈ G.members.toList) :
    ∃ i, ∃ hi : i < (grpOf r).members.length, (grpOf r).members[i] = o := by
  have : (grpOf r).members = G.members.toList := by rw [grpOf_eq hG]; rfl
  rw [← this] at ho
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem ho
  exact ⟨i, hi, e⟩

/-- **Soundness half**: the shape row's clauses with `GroupRowOk` give upstream's `GroupOk` at the
frame's group (so `groupOkB = true`, `groupOkB_iff`). -/
theorem groupOk_of_view {Q : Par} {r : Rec} {G : Group} (hG : r.st.groups[r.frame.group]? = some G)
    (hS : ShapeOk Q (shapeV r)) (hR : GroupRowOk (shapeV r)) : GroupOk r.st G := by
  obtain ⟨-, -, -, -, ⟨-, -, -, hid⟩, -, ⟨-, -, -, -, -, -, hkept, -⟩, -, -⟩ := hS
  have eg := grpOf_eq hG
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← mems_ids hG]; exact hR.1
  · intro o ho
    obtain ⟨i, hi, e⟩ := mem_of_members hG ho
    have h := hid _ (mem_at hi)
    have e' : (memV (begunOf r) (foldOf r).layout i).id = o := by
      rw [← e]; exact layout_member r hi
    rw [e'] at h
    have : (shapeV r).nOrc = r.st.oracles.size := orc_size r.st
    omega
  · have h1 : (shapeV r).keptSize = G.kept.size := by
      show (grpOf r).kept.toArray.size = _
      rw [eg]; simp [grpSh]
    have h2 : (shapeV r).nMem = G.members.size := by
      show (grpOf r).members.toArray.size = _
      rw [eg]; simp [grpSh]
    omega
  · intro o ho x hx
    obtain ⟨i, hi, e⟩ := mem_of_members hG ho
    have eo : (foldOf r).layout.members.getD i noId = o := (layout_member r hi).trans e
    obtain ⟨f1, f2, -, -⟩ := mem_fields r i
    have h := (hR.2 _ (mem_at hi)).1
    simp only [eo, hx, Option.map_some, Option.getD_some] at f1 f2
    rw [f1, f2] at h
    have : (shapeV r).gCode = G.code := by show (grpOf r).code = _; rw [eg]; rfl
    rw [this] at h
    exact h
  · intro o ho x hx
    obtain ⟨i, hi, e⟩ := mem_of_members hG ho
    have eo : (foldOf r).layout.members.getD i noId = o := (layout_member r hi).trans e
    obtain ⟨-, -, f3, f4⟩ := mem_fields r i
    have h := (hR.2 _ (mem_at hi)).2
    simp only [eo, hx, Option.map_some, Option.getD_some] at f3 f4
    rw [f3, f4] at h
    have : (shapeV r).gMaskCode = G.maskCode := by show (grpOf r).maskCode = _; rw [eg]; rfl
    rw [this] at h
    exact h

/-- **Completeness half**: upstream's `GroupOk` gives `GroupRowOk` on the view. -/
theorem groupRowOk_of {r : Rec} {G : Group} (hG : r.st.groups[r.frame.group]? = some G)
    (h : GroupOk r.st G) : GroupRowOk (shapeV r) := by
  have eg := grpOf_eq hG
  refine ⟨by rw [mems_ids hG]; exact h.nodup, ?_⟩
  intro w hw
  rw [mems_eq] at hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
  have hi' : i < (grpOf r).members.length := by simpa using hi
  have eo := layout_member r hi'
  have hmem : (grpOf r).members[i] ∈ G.members.toList := by
    have : (grpOf r).members = G.members.toList := by rw [eg]; rfl
    rw [← this]; exact List.getElem_mem hi'
  obtain ⟨f1, f2, f3, f4⟩ := mem_fields r i
  have gc : (shapeV r).gCode = G.code := by show (grpOf r).code = _; rw [eg]; rfl
  have gm : (shapeV r).gMaskCode = G.maskCode := by show (grpOf r).maskCode = _; rw [eg]; rfl
  rw [gc, gm, f1, f2, f3, f4, eo]
  cases hx : r.st.oracles[(grpOf r).members[i]]? with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.getD_some]
    exact ⟨h.mainCode _ hmem x hx, h.maskCode _ hmem x hx⟩

end Val

/-! ## 4. The group circuit `groupC m`: distinct ids, the group's codes -/

instance sqNeZero (m : ℕ) : NeZero ((m + 1) * (m + 1)) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩

/-- The pair cell `k` of the distinctness test reads: `k = i (m+1) + j`. -/
def pi {m : ℕ} (k : Fin ((m + 1) * (m + 1))) : Fin (m + 1) :=
  ⟨k.val / (m + 1), Nat.div_lt_of_lt_mul k.isLt⟩
def pj {m : ℕ} (k : Fin ((m + 1) * (m + 1))) : Fin (m + 1) :=
  ⟨k.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- `1` on the pairs `i < j`, `0` elsewhere. -/
def cpair {m : ℕ} (k : Fin ((m + 1) * (m + 1))) : F P := if (pi k).val < (pj k).val then 1 else 0

/-- One cell of the distinctness test: `(id_i − id_j) · inv = [i < j]`. -/
def distCell {m : ℕ} (x : Var (ShapeCells (m + 1)) (F P)) (k : Fin ((m + 1) * (m + 1))) :
    Circuit (F P) (Expression (F P)) := do
  let inv : Expression (F P) ← witness (Witgen.FExpr.mul (Witgen.FExpr.const (cpair k))
    (Witgen.FExpr.inv (Witgen.FExpr.expr (x.mems.id[pi k] - x.mems.id[pj k]))) :
    field (Witgen.FExpr (F P)))
  assertZero ((x.mems.id[pi k] - x.mems.id[pj k]) * inv - Expression.const (cpair k))
  return inv

theorem dist_length {m : ℕ} (x : Var (ShapeCells (m + 1)) (F P)) (k : Fin ((m + 1) * (m + 1)))
    (i : ℕ) : (distCell x k).localLength i = 1 := by
  simp [distCell, circuit_norm]

/-- A member's codes are the group's where it has such rows (no cell). -/
def codeCell {m : ℕ} (x : Var (ShapeCells (m + 1)) (F P)) (i : Fin (m + 1)) :
    Circuit (F P) Unit := do
  assertZero (x.mems.mainRows[i] * (x.mems.code[i] - x.tb.gCode))
  assertZero (x.mems.maskRows[i] * (x.mems.maskCode[i] - x.tb.gMaskCode))

/-- **The group row**: `GroupRowOk` on the shape cells. -/
def groupMain (m : ℕ) (x : Var (ShapeCells (m + 1)) (F P)) : Circuit (F P) Unit := do
  let _ ← Circuit.mapFinRange ((m + 1) * (m + 1)) (distCell x) ⟨1, fun k o => dist_length x k o⟩
  Circuit.forEach (Vector.finRange (m + 1)) (codeCell x)

instance groupElaborated (m : ℕ) :
    ElaboratedCircuit (F P) (ShapeCells (m + 1)) unit (groupMain m) := by
  elaborate_circuit

/-- **Measured: the group row costs `(m+1)^2` cells.** -/
theorem group_length (m : ℕ) (x : Var (ShapeCells (m + 1)) (F P)) (i : ℕ) :
    (groupMain m x).localLength i = (m + 1) * (m + 1) := by
  simp [groupMain, codeCell, circuit_norm, dist_length]

theorem pi_mk {m : ℕ} {i j : Fin (m + 1)} (h : i.val * (m + 1) + j.val < (m + 1) * (m + 1)) :
    pi ⟨i.val * (m + 1) + j.val, h⟩ = i ∧ pj ⟨i.val * (m + 1) + j.val, h⟩ = j := by
  constructor <;> ext <;> simp only [pi, pj]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos m), Nat.div_eq_of_lt j.isLt,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

theorem pair_lt {m : ℕ} (i j : Fin (m + 1)) : i.val * (m + 1) + j.val < (m + 1) * (m + 1) := by
  have := i.isLt; have := j.isLt; nlinarith

/-- Two different members' ids differ, from the cell at the ordered pair. -/
theorem ids_ne {m : ℕ} {ids : Vector (F P) (m + 1)} {inv : Fin ((m + 1) * (m + 1)) → F P}
    (hd : ∀ k, (ids[pi k] - ids[pj k]) * inv k - cpair k = 0) {i j : Fin (m + 1)}
    (hij : i.val < j.val) : ids[i] ≠ ids[j] := by
  intro e
  have h := hd ⟨_, pair_lt i j⟩
  obtain ⟨e1, e2⟩ := pi_mk (pair_lt i j)
  simp only [cpair, e1, e2, if_pos hij, e, sub_self, zero_mul] at h
  exact one_ne_zero (by linear_combination -h : (1 : F P) = 0)

theorem nodup_ids {m : ℕ} {ids : Vector (F P) (m + 1)} (hne : ∀ i j : Fin (m + 1), i.val < j.val → ids[i] ≠ ids[j]) :
    ((List.finRange (m + 1)).map fun i => ids[i].val).Nodup := by
  refine (List.nodup_finRange _).map fun i j e => ?_
  have e' : ids[i] = ids[j] := eq_of_val e
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact absurd e' (hne i j h)
  · exact Fin.ext h
  · exact absurd e'.symm (hne j i h)

/-- **The group row's soundness, on values.** -/
theorem group_math {m : ℕ} {x : ShapeCells (m + 1) (F P)} {inv : Fin ((m + 1) * (m + 1)) → F P}
    (hd : ∀ k, (x.mems.id[pi k] - x.mems.id[pj k]) * inv k - cpair k = 0)
    (hc : ∀ i : Fin (m + 1), x.mems.mainRows[i] * (x.mems.code[i] - x.tb.gCode) = 0 ∧
      x.mems.maskRows[i] * (x.mems.maskCode[i] - x.tb.gMaskCode) = 0) :
    GroupRowOk (absShape x) := by
  refine ⟨?_, forall_mems.2 fun i => ⟨?_, ?_⟩⟩
  · simp only [absShape, List.map_map]
    exact nodup_ids fun i j h => ids_ne hd h
  · rcases mul_eq_zero.1 (hc i).1 with h | h
    · exact Or.inl ((ZMod.val_eq_zero _).2 h)
    · exact Or.inr (val_eq_of h)
  · rcases mul_eq_zero.1 (hc i).2 with h | h
    · exact Or.inl ((ZMod.val_eq_zero _).2 h)
    · exact Or.inr (val_eq_of h)

theorem group_soundness (m : ℕ) :
    GeneralFormalCircuit.Soundness (Input := ShapeCells (m + 1)) (Output := unit) (F P)
      (groupMain m) (fun _ _ => True) (fun x _ _ => GroupRowOk (absShape x)) := by
  circuit_proof_start [groupMain, distCell, codeCell]
  obtain ⟨hd, hc⟩ := h_holds
  obtain ⟨-, -, ⟨hid, -, hmr, hkr, hco, hkc, -⟩, -, ⟨-, -, -, -, -, -, hg, hgm⟩⟩ := h_input
  subst hid hmr hkr hco hkc hg hgm
  refine group_math (inv := fun k => env.get (i₀ + k.val * 1)) ?_ ?_
  · intro k; simpa [Vector.getElem_map, Fin.getElem_fin] using hd k
  · intro i; simpa [Vector.getElem_map, Fin.getElem_fin] using hc i

theorem ids_ne_of {m : ℕ} {ids : Vector (F P) (m + 1)}
    (h : ((List.finRange (m + 1)).map fun i => ids[i].val).Nodup) {i j : Fin (m + 1)} (hij : i ≠ j) :
    ids[i] - ids[j] ≠ 0 := by
  intro e
  exact hij (List.inj_on_of_nodup_map h (List.mem_finRange i) (List.mem_finRange j)
    (by rw [sub_eq_zero.1 e]))

/-- **The group row's completeness, on values.** -/
theorem group_cmath {m : ℕ} {x : ShapeCells (m + 1) (F P)} (h : GroupRowOk (absShape x)) :
    (∀ k, (x.mems.id[pi k] - x.mems.id[pj k]) *
        (cpair k * (x.mems.id[pi k] - x.mems.id[pj k])⁻¹) - cpair k = 0) ∧
    ∀ i : Fin (m + 1), x.mems.mainRows[i] * (x.mems.code[i] - x.tb.gCode) = 0 ∧
      x.mems.maskRows[i] * (x.mems.maskCode[i] - x.tb.gMaskCode) = 0 := by
  obtain ⟨h1, h2⟩ := h
  have h1' : ((List.finRange (m + 1)).map fun i => x.mems.id[i].val).Nodup := by
    simpa [absShape, absMem, List.map_map, Function.comp_def] using h1
  refine ⟨fun k => ?_, fun i => ?_⟩
  · unfold cpair
    split_ifs with hlt
    · have hne : pi k ≠ pj k := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      rw [one_mul, mul_inv_cancel₀ (ids_ne_of h1' hne), sub_self]
    · simp
  · obtain ⟨c1, c2⟩ := (forall_mems.1 h2) i
    exact ⟨prod_of_or c1, prod_of_or c2⟩

theorem group_completeness (m : ℕ) :
    GeneralFormalCircuit.Completeness (Input := ShapeCells (m + 1)) (Output := unit) (F P)
      (groupMain m) (fun x _ _ => GroupRowOk (absShape x)) (fun x _ _ => GroupRowOk (absShape x)) := by
  circuit_proof_start [groupMain, distCell, codeCell]
  obtain ⟨-, -, ⟨hid, -, hmr, hkr, hco, hkc, -⟩, -, ⟨-, -, -, -, -, -, hg, hgm⟩⟩ := h_input
  subst hid hmr hkr hco hkc hg hgm
  obtain ⟨c1, c2⟩ := group_cmath h_assumptions
  refine ⟨⟨fun k => ?_, fun i => ?_⟩, h_assumptions⟩
  · rw [h_env.1 k]; simpa [Vector.getElem_map, Fin.getElem_fin] using c1 k
  · simpa [Vector.getElem_map, Fin.getElem_fin] using c2 i

/-- **The group row as a circuit**: sound for any cells, complete for cells meeting
`GroupRowOk`. -/
def groupC (m : ℕ) : GeneralFormalCircuit (F P) (ShapeCells (m + 1)) unit where
  main := groupMain m
  elaborated := groupElaborated m
  Assumptions _ _ := True
  Spec x _ _ := GroupRowOk (absShape x)
  ProverAssumptions x _ _ := GroupRowOk (absShape x)
  ProverSpec x _ _ := GroupRowOk (absShape x)
  soundness := group_soundness m
  completeness := group_completeness m

/-- **At chunk D's cut**: the cells related to a state, the shape row's spec and the group row's
constraints give upstream's `groupOkB` at the frame's group. -/
theorem group_row_sound (Q : Par) {m : ℕ} {x : (relShape (m + 1)).Cells (F P)} {s : First.S}
    (h : (relShape (m + 1)).rel.Rel x s) (hS : ShapeOk Q (absShape x.1))
    (hR : GroupRowOk (absShape x.1)) {G : OnBytes.Group}
    (hG : (K9.recOf s).st.groups[(K9.recOf s).frame.group]? = some G) :
    OnBytes.Means.groupOkB (K9.recOf s).st G = true := by
  rw [tie_of_rel h] at hS hR
  exact groupOkB_iff.2 (groupOk_of_view hG hS hR)

/-- **Completeness at the cut**: where `groupOkB` says yes, the cells meet the group row's
prover assumptions. -/
theorem group_row_complete {m : ℕ} {x : (relShape (m + 1)).Cells (F P)} {s : First.S}
    (h : (relShape (m + 1)).rel.Rel x s) {G : OnBytes.Group}
    (hG : (K9.recOf s).st.groups[(K9.recOf s).frame.group]? = some G)
    (hB : OnBytes.Means.groupOkB (K9.recOf s).st G = true) : GroupRowOk (absShape x.1) := by
  rw [tie_of_rel h]
  exact groupRowOk_of hG (groupOkB_iff.1 hB)

section Place
open OnBytes

/-! ## 5. `placeOk` on the view -/

/-- A part as a number: main `0`, mask `1`. -/
def partN : Part → ℕ
  | .main => 0
  | .mask => 1

/-- A summand on member table `t`: on its main table (`p = 0`) or its mask table (`p = 1`), which
the member has, with as many variables as the table has index bits, and within it. -/
def PlaceAt (t : TabV) (p vars index : ℕ) : Prop :=
  (p = 0 ∧ t.hasMain = 1 ∧ vars = t.tbMain ∧ index < t.pwMain) ∨
    (p = 1 ∧ t.hasMask = 1 ∧ vars = t.tbMask ∧ index < t.pwMask)

/-- **`placeOk` on the view**: some member is the summand's oracle and its table fits. -/
def PlaceV (v : ShapeV) (o p vars index : ℕ) : Prop :=
  ∃ (i : ℕ) (w : MemV) (t : TabV), v.mems[i]? = some w ∧ v.tabs[i]? = some t ∧ w.id = o ∧
    PlaceAt t p vars index

theorem placeAt_tab (S : Statement) (L : GroupLayout) (i : ℕ) (part : Part) (vars index : ℕ) :
    PlaceAt (tabV S L i) (partN part) vars index ↔
      (S.has (L.members.getD i noId) part = true ∧ vars = S.tableBits (L.members.getD i noId) part ∧
        index < 2 ^ S.tableBits (L.members.getD i noId) part) := by
  cases part <;> simp [PlaceAt, partN, tabV, bit_one_iff]

/-- **`placeOk` says yes just where the view's `PlaceV` holds** (at the frame's group). -/
theorem placeOk_iff {r : Rec} {G : Group} (hG : r.st.groups[r.frame.group]? = some G)
    (o : ℕ) (part : Part) (vars index : ℕ) :
    Blk.placeOk r.st G o part vars index = true ↔ PlaceV (shapeV r) o (partN part) vars index := by
  have eg : (grpOf r).members = G.members.toList := by rw [grpOf_eq hG]; rfl
  unfold Blk.placeOk PlaceV
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨hm, hh⟩, hv⟩, hi⟩
    obtain ⟨i, hi', e⟩ := mem_of_members hG (by simpa using hm)
    have eo : (foldOf r).layout.members.getD i noId = o := (layout_member r hi').trans e
    have hlt : i < (List.range (grpOf r).members.toArray.size).length := by simpa using hi'
    refine ⟨i, memV (begunOf r) (foldOf r).layout i, tabV r.st (foldOf r).layout i, ?_, ?_, eo, ?_⟩
    · rw [mems_eq, List.getElem?_map, List.getElem?_range (by simpa using hi')]; rfl
    · rw [tabs_eq, List.getElem?_map, List.getElem?_range (by simpa using hi')]; rfl
    · rw [placeAt_tab, eo]; exact ⟨hh, hv, hi⟩
  · rintro ⟨i, w, t, hw, ht, hid, hp⟩
    rw [mems_eq, List.getElem?_map] at hw
    rw [tabs_eq, List.getElem?_map] at ht
    have hi : i < (grpOf r).members.toArray.size := by
      by_contra c
      have e0 : (List.range (grpOf r).members.toArray.size)[i]? = none :=
        List.getElem?_eq_none (by simp only [List.length_range]; omega)
      rw [e0] at hw
      cases hw
    rw [List.getElem?_range hi] at hw ht
    simp only [Option.map_some, Option.some.injEq] at hw ht
    subst hw ht
    have hi' : i < (grpOf r).members.length := by simpa using hi
    have eo : (foldOf r).layout.members.getD i noId = o := hid
    rw [placeAt_tab, eo] at hp
    obtain ⟨hh, hv, hx⟩ := hp
    refine ⟨⟨⟨?_, hh⟩, hv⟩, hx⟩
    have : (grpOf r).members[i] ∈ G.members.toList := by rw [← eg]; exact List.getElem_mem hi'
    rw [← (layout_member r hi').symm.trans eo]
    simpa using this

end Place

/-! ## 6. The summand circuit `placeC m cv` -/

theorem pow63_lt_P : 2 ^ 63 < P := by rw [P_eq]; norm_num

/-- `a < b` with `b` up to `2^63`: range-check `a` (32 bits), witness `d = b − a − 1`, range-check
`d` (63 bits), assert `b − a − 1 − d = 0` (96 cells). -/
def lt63Main (x : Var LtIn (F P)) : Circuit (F P) Unit := do
  let d : Expression (F P) ← witness (Witgen.FExpr.expr (x.b - x.a - 1) : field (Witgen.FExpr (F P)))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.a
  Gadgets.ToBits.rangeCheck 63 pow63_lt_P d
  assertZero (x.b - x.a - 1 - d)

instance lt63Elaborated : ElaboratedCircuit (F P) LtIn unit lt63Main := by
  elaborate_circuit

theorem lt63_length (x : Var LtIn (F P)) (i : ℕ) : (lt63Main x).localLength i = 96 := by
  simp [lt63Main, circuit_norm, Gadgets.ToBits.rangeCheck, Gadgets.toBits]

theorem lt63_math {a b d : F P} (ha : a.val < 2 ^ 32) (hd : d.val < 2 ^ 63)
    (h : b - a - 1 - d = 0) : a.val < b.val := by
  have e : b = ((a.val + 1 + d.val : ℕ) : F P) := by
    have : b = a + 1 + d := by linear_combination h
    rw [this]; push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring
  have hP := P_eq
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem lt63_soundness :
    GeneralFormalCircuit.Soundness (Input := LtIn) (Output := unit) (F P) lt63Main
      (fun _ _ => True) (fun x _ _ => LtSpec x) := by
  circuit_proof_start [lt63Main, Gadgets.ToBits.rangeCheck]
  obtain ⟨ha, hd, h⟩ := h_holds
  exact ⟨ha, lt63_math ha hd h⟩

theorem lt63_cmath {a b : F P} (hab : a.val < b.val) (hb : b.val ≤ 2 ^ 63) :
    (b - a - 1).val < 2 ^ 63 := by
  have e : b - a - 1 = ((b.val - a.val - 1 : ℕ) : F P) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp [ZMod.natCast_val, ZMod.cast_id']
  have hP := P_eq
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem lt63_completeness :
    GeneralFormalCircuit.Completeness (Input := LtIn) (Output := unit) (F P) lt63Main
      (fun x _ _ => LtSpec x ∧ x.b.val ≤ 2 ^ 63) (fun x _ _ => LtSpec x) := by
  circuit_proof_start [lt63Main, Gadgets.ToBits.rangeCheck]
  obtain ⟨⟨ha, hab⟩, hb⟩ := h_assumptions
  rw [h_env]
  exact ⟨⟨ha, lt63_cmath hab hb, by ring⟩, ha, hab⟩

/-- **`a < b` on cells, `b ≤ 2^63`** (`a` below `2^32`). -/
def Lt63 : GeneralFormalCircuit (F P) LtIn unit where
  main := lt63Main
  elaborated := lt63Elaborated
  Assumptions _ _ := True
  Spec x _ _ := LtSpec x
  ProverAssumptions x _ _ := LtSpec x ∧ x.b.val ≤ 2 ^ 63
  ProverSpec x _ _ := LtSpec x
  soundness := lt63_soundness
  completeness := lt63_completeness

/-- A one-hot vector of Bools: exactly one is `1`. -/
theorem one_hot {N : ℕ} (hN : N < 2 ^ 32) {c : Fin N → F P} (hb : ∀ j, c j * (c j - 1) = 0)
    (h1 : ∑ j, c j - 1 = 0) : ∃ j0, c j0 = 1 ∧ ∀ j, j ≠ j0 → c j = 0 := by
  classical
  have hc : ∀ j, c j = ((if c j = 1 then 1 else 0 : ℕ) : F P) := by
    intro j
    rcases bool_of (hb j) with h | h <;> simp [h]
  have hsum : ∑ j, c j = (((Finset.univ.filter (fun j => c j = 1)).card : ℕ) : F P) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => hc j)
  have hcard : (Finset.univ.filter (fun j => c j = 1)).card = 1 := by
    have hle : (Finset.univ.filter (fun j => c j = 1)).card ≤ N :=
      (Finset.card_filter_le _ _).trans (by simp)
    have e : (((Finset.univ.filter (fun j => c j = 1)).card : ℕ) : F P) = ((1 : ℕ) : F P) := by
      rw [← hsum, sub_eq_zero.1 h1, Nat.cast_one]
    have := congrArg ZMod.val e
    rwa [val_cast_lt (by omega), val_cast_lt (by omega)] at this
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.1 hcard
  refine ⟨j0, ?_, fun j hj => ?_⟩
  · have : j0 ∈ Finset.univ.filter (fun j => c j = 1) := by rw [hj0]; simp
    simpa using this
  · rcases bool_of (hb j) with h | h
    · exact h
    · exfalso
      have : j ∈ Finset.univ.filter (fun j => c j = 1) := by simp [h]
      rw [hj0] at this
      exact hj (Finset.mem_singleton.1 this)

/-- A summand's cells (its oracle, part `0`/`1`, variables, index) and the members' ids and tables. -/
structure PlaceIn (n : ℕ) (F : Type) where
  o : F
  p : F
  vars : F
  index : F
  ids : Vector F n
  hasMain : Vector F n
  hasMask : Vector F n
  tbMain : Vector F n
  tbMask : Vector F n
  pwMain : Vector F n
  pwMask : Vector F n
deriving ProvableStruct

instance twoNeZero (m : ℕ) : NeZero (2 * (m + 1)) := ⟨by omega⟩

/-- Hot cell `k` names member `k mod (m+1)` and part `[k ≥ m+1]`. -/
def mi {m : ℕ} (k : Fin (2 * (m + 1))) : Fin (m + 1) := ⟨k.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
def pk {m : ℕ} (k : Fin (2 * (m + 1))) : F P := if k.val < m + 1 then 0 else 1
def sel {α : Type} {m : ℕ} (A B : Vector α (m + 1)) (k : Fin (2 * (m + 1))) : α :=
  if k.val < m + 1 then A[mi k] else B[mi k]

theorem mi_val {m : ℕ} (k : Fin (2 * (m + 1))) :
    (mi k).val = if k.val < m + 1 then k.val else k.val - (m + 1) := by
  simp only [mi]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := k.isLt; omega)]

/-- One hot cell: `[id = o ∧ p = part]` (witness), a Bool. -/
def hotCell {m : ℕ} (x : Var (PlaceIn (m + 1)) (F P)) (k : Fin (2 * (m + 1))) :
    Circuit (F P) (Expression (F P)) := do
  let c : Expression (F P) ← witness (Witgen.FExpr.ite
    (Witgen.BExpr.feq (Witgen.FExpr.expr x.ids[mi k]) (Witgen.FExpr.expr x.o))
    (Witgen.FExpr.ite (Witgen.BExpr.feq (Witgen.FExpr.expr x.p) (Witgen.FExpr.const (pk k)))
      (Witgen.FExpr.const 1) (Witgen.FExpr.const 0))
    (Witgen.FExpr.const 0) : field (Witgen.FExpr (F P)))
  assertZero (c * (c - 1))
  return c

theorem hot_length {m : ℕ} (x : Var (PlaceIn (m + 1)) (F P)) (k : Fin (2 * (m + 1))) (i : ℕ) :
    (hotCell x k).localLength i = 1 := by
  simp [hotCell, circuit_norm]

/-- `∑ f k · e k`. -/
def dotE {m : ℕ} (e : Vector (Expression (F P)) (2 * (m + 1)))
    (f : Fin (2 * (m + 1)) → Expression (F P)) : Expression (F P) :=
  sumE ((List.finRange (2 * (m + 1))).map fun k => f k * e[k])

/-- **The summand row** (`placeOk`): one hot (member, part); the oracle is that member, the part is
that part, the member has that table; when `cv`, `vars` is the table's bits; `index < 2^bits`. -/
def placeMain (m : ℕ) (cv : Bool) (x : Var (PlaceIn (m + 1)) (F P)) : Circuit (F P) Unit := do
  let e ← Circuit.mapFinRange (2 * (m + 1)) (hotCell x) ⟨1, fun k o => hot_length x k o⟩
  assertZero (dotE e (fun _ => 1) - 1)
  assertZero (dotE e (fun k => x.ids[mi k]) - x.o)
  assertZero (dotE e (fun k => Expression.const (pk k)) - x.p)
  assertZero (dotE e (fun k => sel x.hasMain x.hasMask k) - 1)
  assertZero (Expression.const (if cv then 1 else 0) *
    (x.vars - dotE e (fun k => sel x.tbMain x.tbMask k)))
  Lt63 ⟨x.index, dotE e (fun k => sel x.pwMain x.pwMask k)⟩

instance placeElaborated (m : ℕ) (cv : Bool) :
    ElaboratedCircuit (F P) (PlaceIn (m + 1)) unit (placeMain m cv) := by
  elaborate_circuit

/-- **Measured: a summand costs `2 (m+1) + 96` cells.** -/
theorem place_length (m : ℕ) (cv : Bool) (x : Var (PlaceIn (m + 1)) (F P)) (i : ℕ) :
    (placeMain m cv x).localLength i = 2 * (m + 1) + 96 := by
  simp [placeMain, Lt63, circuit_norm, hot_length]

/-- **The summand's spec**: some member `j` is the oracle; on part `0` its main table, on part `1`
its mask table: it has it, `vars` is its bits (when `cv`), the index is a 32-bit number below
`2 ^ bits`. -/
def PlaceSpec {n : ℕ} (cv : Bool) (x : PlaceIn n (F P)) : Prop :=
  ∃ j : Fin n, x.ids[j] = x.o ∧
    ((x.p = 0 ∧ x.hasMain[j] = 1 ∧ (cv = true → x.vars = x.tbMain[j]) ∧
        LtSpec ⟨x.index, x.pwMain[j]⟩) ∨
      (x.p = 1 ∧ x.hasMask[j] = 1 ∧ (cv = true → x.vars = x.tbMask[j]) ∧
        LtSpec ⟨x.index, x.pwMask[j]⟩))

theorem sum_one {N : ℕ} {c : Fin N → F P} {j0 : Fin N} (h1 : c j0 = 1)
    (hz : ∀ j, j ≠ j0 → c j = 0) (g : Fin N → F P) : ∑ j, g j * c j = g j0 := by
  rw [Finset.sum_eq_single j0 (fun j _ hj => by rw [hz j hj, mul_zero]) (by simp), h1, mul_one]

/-- **The summand row's soundness, on values.** -/
theorem place_math {m : ℕ} (hm : 2 * (m + 1) < 2 ^ 32) {cv : Bool} {x : PlaceIn (m + 1) (F P)}
    {c : Fin (2 * (m + 1)) → F P} (hb : ∀ k, c k * (c k - 1) = 0)
    (h1 : ∑ k, 1 * c k - 1 = 0) (h2 : ∑ k, x.ids[mi k] * c k - x.o = 0)
    (h3 : ∑ k, pk k * c k - x.p = 0) (h4 : ∑ k, sel x.hasMain x.hasMask k * c k - 1 = 0)
    (h5 : (if cv then (1 : F P) else 0) * (x.vars - ∑ k, sel x.tbMain x.tbMask k * c k) = 0)
    (h6 : LtSpec ⟨x.index, ∑ k, sel x.pwMain x.pwMask k * c k⟩) : PlaceSpec cv x := by
  obtain ⟨j0, hj1, hz⟩ := one_hot hm hb (by simpa only [one_mul] using h1)
  rw [sum_one hj1 hz (fun k => x.ids[mi k])] at h2
  rw [sum_one hj1 hz (fun k => pk k)] at h3
  rw [sum_one hj1 hz (fun k => sel x.hasMain x.hasMask k)] at h4
  rw [sum_one hj1 hz (fun k => sel x.tbMain x.tbMask k)] at h5
  rw [sum_one hj1 hz (fun k => sel x.pwMain x.pwMask k)] at h6
  refine ⟨mi j0, sub_eq_zero.1 h2, ?_⟩
  unfold pk at h3
  unfold sel at h4 h5 h6
  by_cases hk : j0.val < m + 1
  · simp only [if_pos hk] at h3 h4 h5 h6
    refine Or.inl ⟨by linear_combination -h3, sub_eq_zero.1 h4, fun hc => ?_, h6⟩
    simp only [hc, if_true, one_mul] at h5
    exact sub_eq_zero.1 h5
  · simp only [if_neg hk] at h3 h4 h5 h6
    refine Or.inr ⟨by linear_combination -h3, sub_eq_zero.1 h4, fun hc => ?_, h6⟩
    simp only [hc, if_true, one_mul] at h5
    exact sub_eq_zero.1 h5

/-- The witness is one hot where the ids are distinct. -/
theorem hot_single {m : ℕ} {x : PlaceIn (m + 1) (F P)} {c : Fin (2 * (m + 1)) → F P}
    (hc : ∀ k, c k = if x.ids[mi k] = x.o then (if x.p = pk k then 1 else 0) else 0)
    (hd : ∀ i j : Fin (m + 1), i ≠ j → x.ids[i] ≠ x.ids[j]) {j : Fin (m + 1)} (hj : x.ids[j] = x.o)
    {k0 : Fin (2 * (m + 1))} (hk0 : mi k0 = j) (hp : x.p = pk k0) :
    c k0 = 1 ∧ ∀ k, k ≠ k0 → c k = 0 := by
  subst hk0
  refine ⟨by rw [hc, if_pos hj, if_pos hp], fun k hk => ?_⟩
  rw [hc]
  split_ifs with h1 h2
  · exfalso
    have hm : mi k = mi k0 := by
      by_contra hne
      exact hd _ _ hne (h1.trans hj.symm)
    have hpk : pk k = pk k0 := h2.symm.trans hp
    apply hk
    have e1 := mi_val k
    have e2 := mi_val k0
    rw [hm] at e1
    have one_ne : (0 : F P) ≠ 1 := zero_ne_one
    unfold pk at hpk
    ext
    split_ifs at e1 e2 hpk with a b b <;> first | omega | exact absurd hpk one_ne | exact absurd hpk.symm one_ne
  · rfl
  · rfl

/-- **The summand row's completeness, on values.** -/
theorem place_cmath {m : ℕ} {cv : Bool} {x : PlaceIn (m + 1) (F P)} {c : Fin (2 * (m + 1)) → F P}
    (hc : ∀ k, c k = if x.ids[mi k] = x.o then (if x.p = pk k then 1 else 0) else 0)
    (hd : ∀ i j : Fin (m + 1), i ≠ j → x.ids[i] ≠ x.ids[j]) (hs : PlaceSpec cv x)
    (hw : ∀ j : Fin (m + 1), x.pwMain[j].val ≤ 2 ^ 63 ∧ x.pwMask[j].val ≤ 2 ^ 63) :
    (∀ k, c k * (c k - 1) = 0) ∧ ∑ k, 1 * c k - 1 = 0 ∧ ∑ k, x.ids[mi k] * c k - x.o = 0 ∧
      ∑ k, pk k * c k - x.p = 0 ∧ ∑ k, sel x.hasMain x.hasMask k * c k - 1 = 0 ∧
      (if cv then (1 : F P) else 0) * (x.vars - ∑ k, sel x.tbMain x.tbMask k * c k) = 0 ∧
      LtSpec ⟨x.index, ∑ k, sel x.pwMain x.pwMask k * c k⟩ ∧
      (∑ k, sel x.pwMain x.pwMask k * c k).val ≤ 2 ^ 63 := by
  have hb : ∀ k, c k * (c k - 1) = 0 := fun k => by rw [hc]; split_ifs <;> ring
  obtain ⟨j, hj, hcase⟩ := hs
  rcases hcase with ⟨hp, hh, hv, hl⟩ | ⟨hp, hh, hv, hl⟩
  · have hk : j.val < 2 * (m + 1) := by have := j.isLt; omega
    have hmi : mi ⟨j.val, hk⟩ = j := by
      ext; rw [mi_val, if_pos (show j.val < m + 1 from j.isLt)]
    have hpk : x.p = pk ⟨j.val, hk⟩ := by
      rw [hp]; unfold pk; rw [if_pos (show j.val < m + 1 from j.isLt)]
    obtain ⟨c1, cz⟩ := hot_single hc hd hj hmi hpk
    have hlt : (⟨j.val, hk⟩ : Fin (2 * (m + 1))).val < m + 1 := by show j.val < m + 1; exact j.isLt
    have s1 := sum_one c1 cz (fun _ => 1)
    have s2 := sum_one c1 cz (fun k => x.ids[mi k])
    have s3 := sum_one c1 cz (fun k => pk k)
    have s4 := sum_one c1 cz (fun k => sel x.hasMain x.hasMask k)
    have s5 := sum_one c1 cz (fun k => sel x.tbMain x.tbMask k)
    have s6 := sum_one c1 cz (fun k => sel x.pwMain x.pwMask k)
    have e4 : sel x.hasMain x.hasMask ⟨j.val, hk⟩ = x.hasMain[j] := by simp only [sel, if_pos hlt, hmi]
    have e5 : sel x.tbMain x.tbMask ⟨j.val, hk⟩ = x.tbMain[j] := by simp only [sel, if_pos hlt, hmi]
    have e6 : sel x.pwMain x.pwMask ⟨j.val, hk⟩ = x.pwMain[j] := by simp only [sel, if_pos hlt, hmi]
    rw [e4] at s4; rw [e5] at s5; rw [e6] at s6
    simp only [hmi] at s2
    refine ⟨hb, by rw [s1, sub_self], by rw [s2, hj, sub_self], by rw [s3, ← hpk, sub_self],
      by rw [s4, hh, sub_self], ?_, by rw [s6]; exact hl, by rw [s6]; exact (hw j).1⟩
    cases cv
    · simp
    · rw [s5, hv rfl]; simp
  · have hk : j.val + (m + 1) < 2 * (m + 1) := by have := j.isLt; omega
    have hmi : mi ⟨j.val + (m + 1), hk⟩ = j := by
      ext; rw [mi_val, if_neg (show ¬ (j.val + (m + 1) < m + 1) by omega)]; simp
    have hpk : x.p = pk ⟨j.val + (m + 1), hk⟩ := by
      rw [hp]; unfold pk; rw [if_neg (show ¬ (j.val + (m + 1) < m + 1) by omega)]
    obtain ⟨c1, cz⟩ := hot_single hc hd hj hmi hpk
    have hlt : ¬ (⟨j.val + (m + 1), hk⟩ : Fin (2 * (m + 1))).val < m + 1 := by
      show ¬ (j.val + (m + 1) < m + 1); omega
    have s1 := sum_one c1 cz (fun _ => 1)
    have s2 := sum_one c1 cz (fun k => x.ids[mi k])
    have s3 := sum_one c1 cz (fun k => pk k)
    have s4 := sum_one c1 cz (fun k => sel x.hasMain x.hasMask k)
    have s5 := sum_one c1 cz (fun k => sel x.tbMain x.tbMask k)
    have s6 := sum_one c1 cz (fun k => sel x.pwMain x.pwMask k)
    have e4 : sel x.hasMain x.hasMask ⟨j.val + (m + 1), hk⟩ = x.hasMask[j] := by
      simp only [sel, if_neg hlt, hmi]
    have e5 : sel x.tbMain x.tbMask ⟨j.val + (m + 1), hk⟩ = x.tbMask[j] := by
      simp only [sel, if_neg hlt, hmi]
    have e6 : sel x.pwMain x.pwMask ⟨j.val + (m + 1), hk⟩ = x.pwMask[j] := by
      simp only [sel, if_neg hlt, hmi]
    rw [e4] at s4; rw [e5] at s5; rw [e6] at s6
    simp only [hmi] at s2
    refine ⟨hb, by rw [s1, sub_self], by rw [s2, hj, sub_self], by rw [s3, ← hpk, sub_self],
      by rw [s4, hh, sub_self], ?_, by rw [s6]; exact hl, by rw [s6]; exact (hw j).2⟩
    cases cv
    · simp
    · rw [s5, hv rfl]; simp

end FlashVerify.Lane.Batch.K10RowIn
