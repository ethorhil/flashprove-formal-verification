import FlashVerify.Lane.Batch.K10Cells

/-!
# K10-C: chunk D's shape check `closeShapeB`, on the shape view (value level)

`closeShape_iff`: upstream's `closeShapeB P r` says yes **just if** the record's shape view
`shapeV r` (K10Cells.lean) meets `ShapeOk P`, a conjunction of number clauses in upstream's order
(`closeShapeB_eq`, `closeG`, `beginRunG`, `foldShapeFitsS`, `foldMaskFitsS`, `spendG`). Both ways, no
premise: the gadget's spec is exactly the Bool.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10Checks

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open VerifiableInference.Desc.Ground.Sh
open ProofFile.Honest.K10.YesFree (closeShapeB closeShapeB_eq closeG foldShapeFitsS foldMaskFitsS)
open FlashVerify.Lane.Batch.K10Cells
open FlashVerify.Pilot
open FlashVerify.Contract

/-! ## 1. The clauses on the view -/

/-- A member's clauses (`foldShapeFitsS`'s per-member test) at the fold's codes, with the two row
bounds `bk` (`= 2^k`) and `bh` (`= 2^h`) as numbers (the circuit reads `bh` from a cell). -/
def MemOkB (code maskCode bk bh : ℕ) (w : MemV) : Prop :=
  w.there = 1 ∧ (w.mainRows = 0 ∨ w.code = code) ∧ (w.maskRows = 0 ∨ w.maskCode = maskCode) ∧
  ((w.mfThere = 1 ∧ (0 < w.mainRows ∧ w.kept = 0) ∧ w.mf + w.mainRows ≤ bk) ∨
    (w.mfThere = 0 ∧ ¬(0 < w.mainRows ∧ w.kept = 0))) ∧
  ((w.kfThere = 1 ∧ 0 < w.maskRows ∧ w.kf + w.maskRows ≤ bh) ∨
    (w.kfThere = 0 ∧ w.maskRows = 0))

/-- A member's clauses at the fold's codes and `k`, `h`. -/
def MemOk (code maskCode k h : ℕ) (w : MemV) : Prop := MemOkB code maskCode (2 ^ k) (2 ^ h) w

/-- The frame's clauses. -/
def FrameOk (v : ShapeV) : Prop :=
  v.owedNone = 1 ∧ v.next = 1 ∧ v.moment = v.reqMom

/-- The beginning's clauses (`beginRunG`, the group there). -/
def BeginOk (v : ShapeV) : Prop :=
  v.grpThere = 1 ∧ v.inRun = 0 ∧ 0 < v.nMem ∧ ∀ w ∈ v.mems, w.id < v.nOrc

/-- The counts' clauses. -/
def CountOk (P : Par) (v : ShapeV) : Prop :=
  P.rows = v.runCount ∧ v.lk = v.gk ∧ v.lh = v.gh ∧ P.k = v.gk

/-- The fold's clauses (`foldShapeFitsS`). -/
def FoldOk (v : ShapeV) : Prop :=
  v.cThere = 1 ∧ v.zkThere = 1 ∧ 1 ≤ v.gk ∧ v.gh ≤ v.gk ∧ v.zkLogN ≤ v.cLogN ∧
  2 * v.gk + 1 - v.gh ≤ v.zkEll ∧ v.keptSize = v.nMem ∧ v.mfSize = v.nMem ∧ v.kfSize = v.nMem ∧
  (∀ w ∈ v.mems, MemOk v.code v.maskCode v.gk v.gh w) ∧
  ∃ w ∈ v.mems, w.there = 1 ∧ 0 < w.mainRows ∧ w.kept = 0

/-- The fresh mask's clauses (`foldMaskFitsS`). -/
def MaskOk (v : ShapeV) : Prop :=
  v.mThere = 1 ∧ v.mMain = 0 ∧ v.mMask = 2 ^ v.gh ∧ v.mMaskCode = v.maskCode ∧ v.mSampled = 0 ∧
  v.mAnswers = 0 ∧ ∀ w ∈ v.mems, w.id ≠ v.m

/-- The spending's clauses (`spendG`). -/
def SpendOk (v : ShapeV) : Prop :=
  v.mThere = 1 ∧ v.mSampled = 0 ∧ v.mAnswers = 0 ∧ v.mSpent = 0

/-- **The shape clauses**: the link, request group and mask named, then the blocks. -/
def ShapeOk (P : Par) (v : ShapeV) : Prop :=
  v.linkThere = 1 ∧ v.gqThere = 1 ∧ v.maskThere = 1 ∧ FrameOk v ∧ BeginOk v ∧ CountOk P v ∧
    FoldOk v ∧ MaskOk v ∧ SpendOk v

/-! ## 2. Each block is upstream's test -/

theorem bit_one_iff (b : Bool) : bit b = 1 ↔ b = true := by cases b <;> simp [bit]
theorem bit_zero_iff (b : Bool) : bit b = 0 ↔ b = false := by cases b <;> simp [bit]

theorem mem_mems {a : StSh} {L : GroupLayout} {p : MemV → Prop} :
    (∀ w ∈ (List.range L.members.size).map (memV a L), p w) ↔
      ∀ i ∈ List.range L.members.size, p (memV a L i) := by
  simp

/-- **One member**: upstream's per-member test is `MemOk`. -/
theorem memOk_iff (a : StSh) (F : FoldShape) (i : ℕ) :
    (match a.oracles[F.layout.members.getD i noId]? with
      | none => false
      | some x =>
        (x.shape.mainRows == 0 || x.shape.code == F.code) &&
        (x.shape.maskRows == 0 || x.shape.maskCode == F.maskCode) &&
        (match F.layout.mainFirst.getD i none with
          | some f => (decide (0 < x.shape.mainRows) && !F.layout.kept.getD i false) &&
              decide (f + x.shape.mainRows ≤ 2 ^ F.layout.k)
          | none => !(decide (0 < x.shape.mainRows) && !F.layout.kept.getD i false)) &&
        (match F.layout.maskFirst.getD i none with
          | some f => decide (0 < x.shape.maskRows) && decide (f + x.shape.maskRows ≤ 2 ^ F.layout.h)
          | none => x.shape.maskRows == 0)) = true ↔
    MemOk F.code F.maskCode F.layout.k F.layout.h (memV a F.layout i) := by
  unfold MemOk MemOkB memV
  cases hx : a.oracles[F.layout.members.getD i noId]? with
  | none => simp [bit]
  | some x =>
    cases hk : F.layout.kept.getD i false <;>
    cases hm : F.layout.mainFirst.getD i none <;>
    cases hf : F.layout.maskFirst.getD i none <;>
    simp [bit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] <;> omega

/-- The fold's members are the group's. -/
theorem fold_members (r : Rec) : (foldOf r).layout.members = (grpOf r).members.toArray := rfl

theorem getD_toArray {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.toArray.getD i noId = l[i] := by
  simp [Array.getD, hi]

/-- A list's members by index. -/
theorem all_getD {l : List ℕ} {p : ℕ → Prop} :
    (∀ o ∈ l, p o) ↔ ∀ i ∈ List.range l.toArray.size, p (l.toArray.getD i noId) := by
  simp only [List.mem_range, List.size_toArray]
  constructor
  · intro h i hi
    rw [getD_toArray hi]
    exact h _ (List.getElem_mem hi)
  · intro h o ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have := h i hi
    rwa [getD_toArray hi] at this

/-- **The beginning** (`beginRunG`) at a group that is there. -/
theorem begin_iff (r : Rec) {G : GrpSh} (hG : (stSh r.st).groups[r.frame.group]? = some G) :
    beginRunG (stSh r.st) r.frame.group = true ↔
      (shapeV r).inRun = 0 ∧ 0 < (shapeV r).nMem ∧ ∀ w ∈ (shapeV r).mems, w.id < (shapeV r).nOrc := by
  have hg : grpOf r = G := by simp [grpOf, hG]
  unfold beginRunG
  rw [hG]
  simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, List.isEmpty_eq_false_iff]
  simp only [shapeV, fold_members, hg, bit_zero_iff]
  rw [all_getD (p := fun o => o < (stSh r.st).oracles.length)]
  simp only [List.size_toArray, List.ne_nil_iff_length_pos, and_assoc, List.forall_mem_map, memV,
    fold_members, hg]

/-- A member that folds, as `foldShapeFitsS`'s `any` reads it. -/
theorem fold_any_iff (a : StSh) (L : GroupLayout) (i : ℕ) :
    (match a.oracles[L.members.getD i noId]? with
      | none => false
      | some x => decide (0 < x.shape.mainRows) && !L.kept.getD i false) = true ↔
    ((memV a L i).there = 1 ∧ 0 < (memV a L i).mainRows ∧ (memV a L i).kept = 0) := by
  unfold memV
  cases a.oracles[L.members.getD i noId]? <;> cases L.kept.getD i false <;> simp [bit]

/-- **The fold's test** (`foldShapeFitsS`) is `FoldOk`. -/
theorem fold_iff (r : Rec) : foldShapeFitsS (begunOf r) (foldOf r) = true ↔ FoldOk (shapeV r) := by
  unfold foldShapeFitsS FoldOk
  dsimp only
  cases hc : (begunOf r).codes.base[(foldOf r).code]? with
  | none =>
    have hc' : (begunOf r).codes.base[r.frame.shape.code]? = none := hc
    have : (shapeV r).cThere = 0 := by simp only [shapeV, hc', bit]; rfl
    simp [this]
  | some c =>
    have hc' : (begunOf r).codes.base[r.frame.shape.code]? = some c := hc
    cases hz : (begunOf r).codes.mask[(foldOf r).maskCode]? with
    | none =>
      have hz' : (begunOf r).codes.mask[r.frame.shape.maskCode]? = none := hz
      have : (shapeV r).zkThere = 0 := by simp only [shapeV, hz', bit]; rfl
      simp [this]
    | some zk =>
      have hz' : (begunOf r).codes.mask[r.frame.shape.maskCode]? = some zk := hz
      have e1 : (shapeV r).cThere = 1 := by simp only [shapeV, hc', bit]; rfl
      have e2 : (shapeV r).zkThere = 1 := by simp only [shapeV, hz', bit]; rfl
      have e3 : (shapeV r).cLogN = c.logN := by simp only [shapeV, hc']; rfl
      have e4 : (shapeV r).zkLogN = zk.logN := by simp only [shapeV, hz']; rfl
      have e5 : (shapeV r).zkEll = zk.ell := by simp only [shapeV, hz']; rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.any_eq_true,
        e1, e2, e3, e4, e5, true_and]
      constructor
      · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
        refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
        · intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
          exact (memOk_iff _ _ i).1 (h8 i hi)
        · obtain ⟨i, hi, hh⟩ := h9
          exact ⟨_, List.mem_map.2 ⟨i, hi, rfl⟩, (fold_any_iff _ _ i).1 hh⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩,
          fun i hi => (memOk_iff _ _ i).2 (h8 _ (List.mem_map.2 ⟨i, hi, rfl⟩))⟩, ?_⟩
        obtain ⟨w, hw, hh⟩ := h9
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
        exact ⟨i, hi, (fold_any_iff _ _ i).2 hh⟩

theorem contains_iff {A : Array ℕ} {m : ℕ} :
    A.contains m = false ↔ ∀ i ∈ List.range A.size, A.getD i noId ≠ m := by
  rw [Bool.eq_false_iff, Ne, Array.contains_iff_mem]
  simp only [List.mem_range, Array.mem_iff_getElem]
  constructor
  · intro h i hi e
    exact h ⟨i, hi, by simpa [Array.getD, hi] using e⟩
  · rintro h ⟨i, hi, e⟩
    exact h i hi (by simpa [Array.getD, hi] using e)

/-- **The fresh mask's test** (`foldMaskFitsS`) is `MaskOk`. -/
theorem mask_iff (r : Rec) : foldMaskFitsS (begunOf r) (foldOf r) (mOf r) = true ↔ MaskOk (shapeV r) := by
  unfold foldMaskFitsS MaskOk
  cases hx : (begunOf r).oracles[mOf r]? with
  | none =>
    have : (shapeV r).mThere = 0 := by simp only [shapeV, hx, bit]; rfl
    simp [this]
  | some x =>
    have e1 : (shapeV r).mThere = 1 := by simp only [shapeV, hx, bit]; rfl
    have e2 : (shapeV r).mMain = x.shape.mainRows := by simp only [shapeV, hx]; rfl
    have e3 : (shapeV r).mMask = x.shape.maskRows := by simp only [shapeV, hx]; rfl
    have e4 : (shapeV r).mMaskCode = x.shape.maskCode := by simp only [shapeV, hx]; rfl
    have e5 : (shapeV r).mSampled = bit x.sampled := by simp only [shapeV, hx]; rfl
    have e6 : (shapeV r).mAnswers = x.shape.answers := by simp only [shapeV, hx]; rfl
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', e1, e2, e3, e4, e5, e6, bit_zero_iff,
      contains_iff, true_and]
    simp only [List.forall_mem_map, shapeV, memV, and_assoc]
    rfl

/-- **The spending's test** (`spendG`) is `SpendOk`. -/
theorem spend_iff (r : Rec) : spendG (begunOf r) (mOf r) = true ↔ SpendOk (shapeV r) := by
  unfold spendG SpendOk
  cases hx : (begunOf r).oracles[mOf r]? with
  | none =>
    have : (shapeV r).mThere = 0 := by simp only [shapeV, hx, bit]; rfl
    simp [this]
  | some x =>
    have e1 : (shapeV r).mThere = 1 := by simp only [shapeV, hx, bit]; rfl
    have e5 : (shapeV r).mSampled = bit x.sampled := by simp only [shapeV, hx]; rfl
    have e6 : (shapeV r).mAnswers = x.shape.answers := by simp only [shapeV, hx]; rfl
    have e7 : (shapeV r).mSpent = bit x.spent := by simp only [shapeV, hx]; rfl
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', e1, e5, e6, e7,
      bit_zero_iff, true_and, and_assoc]

/-- `closeG` at a group that is there, on the record's own names. -/
theorem closeG_eq (P : Par) (r : Rec) {Gq : ReqGroup} {m : ℕ} {G : GrpSh}
    (hGq : r.frame.groups[r.frame.link]? = some Gq) (hm : r.frame.mask = some m)
    (hG : (stSh r.st).groups[r.frame.group]? = some G) :
    closeG P r.frame.shape.code r.frame.shape.maskCode Gq.k Gq.h r.frame.group m (stSh r.st) =
      (beginRunG (stSh r.st) r.frame.group &&
        (P.rows == (shapeV r).runCount && (shapeV r).lk == (shapeV r).gk &&
          (shapeV r).lh == (shapeV r).gh && P.k == (shapeV r).gk &&
          foldShapeFitsS (begunOf r) (foldOf r) && foldMaskFitsS (begunOf r) (foldOf r) (mOf r) &&
          spendG (begunOf r) (mOf r))) := by
  have hg : grpOf r = G := by simp [grpOf, hG]
  have e_k : gkOf r = Gq.k := by simp [gkOf, hGq]
  have e_h : ghOf r = Gq.h := by simp [ghOf, hGq]
  have e_m : mOf r = m := by simp [mOf, hm]
  unfold closeG
  rw [hG]
  simp only [shapeV, begunOf, foldOf, stageOf, hg, e_k, e_h, e_m]

/-- **`closeShapeB` says yes just if the shape view meets `ShapeOk`.** -/
theorem closeShape_iff (P : Par) (r : Rec) : closeShapeB P r = true ↔ ShapeOk P (shapeV r) := by
  rw [closeShapeB_eq]
  unfold ShapeOk
  cases hL : r.frame.shape.link[r.frame.link]? with
  | none =>
    have : (shapeV r).linkThere = 0 := by simp only [shapeV, hL, bit]; rfl
    simp [this]
  | some L =>
  cases hGq : r.frame.groups[r.frame.link]? with
  | none =>
    have : (shapeV r).gqThere = 0 := by simp only [shapeV, hGq, bit]; rfl
    simp [this]
  | some Gq =>
  cases hm : r.frame.mask with
  | none =>
    have : (shapeV r).maskThere = 0 := by simp only [shapeV, hm, bit]; rfl
    simp [this]
  | some m =>
  have a1 : (shapeV r).linkThere = 1 := by simp only [shapeV, hL, bit]; rfl
  have a2 : (shapeV r).gqThere = 1 := by simp only [shapeV, hGq, bit]; rfl
  have a3 : (shapeV r).maskThere = 1 := by simp only [shapeV, hm, bit]; rfl
  have a4 : (shapeV r).reqMom = reqMoments L := by simp only [shapeV, hL]; rfl
  have a5 : (shapeV r).owedNone = 1 ↔ r.owed.isNone = true := bit_one_iff _
  have a6 : (shapeV r).next = 1 ↔ decide (r.frame.next = .laterOrClose) = true := bit_one_iff _
  have a7 : (shapeV r).gk = Gq.k := by simp [shapeV, gkOf, hGq]
  have a8 : (shapeV r).gh = Gq.h := by simp [shapeV, ghOf, hGq]
  dsimp only
  cases hG : (stSh r.st).groups[r.frame.group]? with
  | none =>
    have : (shapeV r).grpThere = 0 := by simp only [shapeV, hG, bit]; rfl
    have hc : closeG P r.frame.shape.code r.frame.shape.maskCode Gq.k Gq.h r.frame.group m
        (stSh r.st) = false := by
      unfold closeG; rw [hG]; simp
    simp [hc, BeginOk, this]
  | some G =>
  have a9 : (shapeV r).grpThere = 1 := by simp only [shapeV, hG, bit]; rfl
  rw [closeG_eq P r hGq hm hG]
  simp only [Bool.and_eq_true, beq_iff_eq, a1, a2, a3, true_and, ← a5, ← a6, begin_iff r hG,
    fold_iff, mask_iff, spend_iff, FrameOk, BeginOk, CountOk, a9, a4, a7, a8, and_assoc]
  exact Iff.rfl

/-- **At chunk D's cut**: where the cells represent the state, `closeShapeB` at the state's record
says yes just if the cells' reading meets `ShapeOk` (`closeShape_iff` through the tie). -/
theorem closeShape_cells (Q : Par) {n : ℕ} {x : (relShape n).Cells (F P)} {s : First.S}
    (h : (relShape n).rel.Rel x s) :
    closeShapeB Q (K9.recOf s) = true ↔ ShapeOk Q (absShape x.1) := by
  rw [tie_of_rel h]
  exact closeShape_iff Q _

end FlashVerify.Lane.Batch.K10Checks
