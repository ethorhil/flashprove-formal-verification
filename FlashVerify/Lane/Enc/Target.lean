import Johnson.Top.H0.Tw.K2.TargetMeans
import FlashVerify.Transcript.Positions

/-!
# SW-4: the public test in front of a switch [G0] (`Tw.K2.targetOk`)

Upstream `Johnson/Top/H0/Tw/K2/Target.lean` `targetOk S old T`: eighteen clauses on the SIZES of
the carried rows `old`, of the plan's target `T` and of the statement's codes (`TargetMeans.lean`:
`TargetFits`). The clauses call only layouts (`switchKept`, `switchParts`, `SwitchPlaces.make`,
`ceilLog2`, code lookups); upstream's header says these cannot fail.

**No switch state.** `targetOk` reads none of SW-0's fragment (`Frag`/`FragW`: the group's rows,
the moment-0 tenants, the positions). It reads only shapes: `old.masks/code/maskCode/layout`, the
statement's code table and its oracles' shapes, and `T`. So this gadget does not use `SwitchState`.

**The view.** `view K S old T : TV K ℕ` is the numbers the clauses compare, with the layouts
evaluated (as `Positions` recomputes `all`): 24 scalars (`TS`) and, for each of the `K` kept members,
11 numbers of its old shape and of its copy's shape (`KV`). The parts `.main`/`.mask` are tags 0/1.

**The circuit** `circuit K hK` (`K < 2^32`; a `FormalAssertion` on `TV K`, one input cell per
number; 415 range-bit cells, plus 66 witness cells per kept member): 14 equalities (some under the
tag `restPart` as a selector), 12 range checks for `≤`/`<` (11 of 32 bits, one of 63
bits for the product `ellO ≤ ellG · 2^bits`), and per kept member 6 equalities, one is-zero witness
pair (`mainDeg = 3`) and two 32-bit range checks. Assumption (both ways): every cell is below 2^32.

* `targetOk_of_spec` (soundness against upstream): `Spec K (view K S old T)` and
  `(switchKept old).size = K` give `targetOk S old T = true`.
* `spec_of_targetOk` (completeness): the converse, for views whose old message length is below
  2^32.
* `targetOk_of_holds` / `holds_of_targetOk`: the circuit's constraints at cells whose values are the
  view give `targetOk`, and back (honest prover).

Not bound here: that the cells ARE the view (the caller's job: at the stored files every view
number is a plan constant: `T` is the request shape's group target, `old`'s sizes are the frame's,
the codes are the statement's).
-/

namespace FlashVerify.Lane.Enc.Target
open OnBytes
open FlashVerify.Draw (P P_eq)
open Tw.K2 (targetOk padFits keptFits blocksFill TargetFits KeptFits BlocksFill targetOk_means
  padFits_iff)

/-! ## The view -/

/-- The scalars that the clauses compare. -/
structure TS (F : Type) where
  masks : F
  oCode : F
  oMaskCode : F
  nBase : F
  nMask : F
  gCode : F
  gMainRows : F
  gMainDeg : F
  gMaskRows : F
  gMaskCode : F
  gAnswers : F
  gEllB : F
  gEllM : F
  ellO : F
  powEllO : F
  mainPart : F
  mainFirst : F
  powMain : F
  restPart : F
  restFirst : F
  powRest : F
  restLen : F
  restSize : F
  keptT : F
deriving ProvableStruct

/-- A kept member: its old shape and its copy's shape. -/
structure KV (F : Type) where
  oMaskRows : F
  oMainRows : F
  oMainDeg : F
  oAnswers : F
  oEll : F
  nMaskRows : F
  nCode : F
  nMainRows : F
  nMainDeg : F
  nAnswers : F
  nEll : F
deriving ProvableStruct, Inhabited

/-- The whole view: scalars and `K` kept members. -/
structure TV (K : ℕ) (F : Type) where
  s : TS F
  kept : Vector (KV F) K
deriving ProvableStruct

/-- `.main` ↦ 0, `.mask` ↦ 1. -/
def partTag : Part → ℕ
  | .main => 0
  | .mask => 1

/-- The view of a kept member (old shape `o`, copy's shape `n`). -/
def keptView (S : Statement) (o n : OracleShape) : KV ℕ :=
  ⟨o.maskRows, o.mainRows, o.mainDeg, o.answers, (S.codes.base.getD o.code default).ell,
    n.maskRows, n.code, n.mainRows, n.mainDeg, n.answers, (S.codes.base.getD n.code default).ell⟩

/-- The scalars of the view. -/
def scalView (S : Statement) (old : SingleRows) (T : SwitchTarget) : TS ℕ :=
  ⟨old.masks, old.code, old.maskCode, S.codes.base.size, S.codes.mask.size, T.shape.code,
    T.shape.mainRows, T.shape.mainDeg, T.shape.maskRows, T.shape.maskCode, T.shape.answers,
    (S.codes.base.getD T.shape.code default).ell, (S.codes.mask.getD T.shape.maskCode default).ell,
    (S.codes.base.getD old.code default).ell, 2 ^ ceilLog2 (S.codes.base.getD old.code default).ell,
    partTag T.main.part, T.main.firstRow, 2 ^ T.main.bits, partTag T.rest.part, T.rest.firstRow,
    2 ^ T.rest.bits, (switchParts S old).length, (SwitchPlaces.make S.codes T).size, T.kept.size⟩

/-- **The view** of `(S, old, T)` with `K` kept members. -/
def view (K : ℕ) (S : Statement) (old : SingleRows) (T : SwitchTarget) : TV K ℕ :=
  ⟨scalView S old T, Vector.ofFn fun i =>
    keptView S (S.oracles.getD ((switchKept old).getD i.val 0) default).shape
      (T.kept.getD i.val default).shape⟩

/-! ## What the circuit checks, on numbers -/

/-- The scalar clauses, in the circuit's form. -/
def SpecS (K : ℕ) (v : TS ℕ) : Prop :=
  v.masks = 2 ∧ v.oCode < v.nBase ∧ v.oMaskCode < v.nMask ∧ v.gCode < v.nBase ∧ 1 ≤ v.gMainRows ∧
    v.gMainDeg = 3 ∧ 1 ≤ v.gAnswers ∧ v.gAnswers ≤ (if v.restPart = 1 then v.gEllM else v.gEllB) ∧
    v.mainPart = 0 ∧ v.powEllO = v.ellO ∧ v.mainFirst = 0 ∧ v.powMain ≤ 2 ^ 31 ∧
    ((v.restPart = 1 ∧ v.gMaskCode < v.nMask ∧ v.powMain = v.gMainRows ∧ v.restFirst = 0 ∧
        v.powRest = v.gMaskRows) ∨
      (v.restPart = 0 ∧ v.gMaskRows = 0 ∧ v.restFirst = v.powMain ∧
        v.powMain + v.powRest = v.gMainRows ∧ v.powRest ≤ v.powMain)) ∧
    v.powMain ≤ v.ellO ∧ v.ellO ≤ v.gEllB * v.powMain ∧ v.restLen ≤ v.restSize ∧ v.keptT = K

/-- A kept member's clauses (`nBase`: the number of main codes). -/
def SpecK (nBase : ℕ) (k : KV ℕ) : Prop :=
  k.oMaskRows = 0 ∧ k.nMaskRows = 0 ∧ k.nCode < nBase ∧
    (if k.oMainDeg = 3 then 1 else 3) * k.oAnswers ≤ k.oEll ∧ k.nMainRows = k.oMainRows ∧
    k.nMainDeg = k.oMainDeg ∧ k.nAnswers = k.oAnswers ∧ k.nEll = k.oEll

/-- **What the circuit checks**, on the view's numbers. -/
def Spec (K : ℕ) (v : TV K ℕ) : Prop := SpecS K v.s ∧ ∀ i : Fin K, SpecK v.s.nBase v.kept[i]

/-! ## The bridge to upstream -/

theorem pow_pos' (b : ℕ) : 1 ≤ 2 ^ b := Nat.one_le_two_pow

theorem tag_eq_one {p : Part} (h : partTag p = 1) : p = .mask := by cases p <;> simp_all [partTag]
theorem tag_eq_zero {p : Part} (h : partTag p = 0) : p = .main := by cases p <;> simp_all [partTag]

theorem mem_zip_get {a : Array Nat} {b : Array KeptTarget} {q : Nat × KeptTarget}
    (h : q ∈ a.zip b) : ∃ i, ∃ hi : i < a.size, ∃ hj : i < b.size, q = (a[i], b[i]) := by
  obtain ⟨i, hi, e⟩ := Array.mem_iff_getElem.1 h
  have hi' : i < min a.size b.size := by simpa using hi
  refine ⟨i, by omega, by omega, ?_⟩
  rw [← e, Array.getElem_zip]

theorem keptFits_of {S : Statement} {o n : OracleShape} (h : SpecK S.codes.base.size (keptView S o n)) :
    KeptFits S.codes o n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [keptView] at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8⟩
  rw [padFits_iff]
  simp only [h1, Nat.lt_irrefl, false_or, if_false]
  exact h4

theorem spec_of_keptFits {S : Statement} {o n : OracleShape} (h : KeptFits S.codes o n) :
    SpecK S.codes.base.size (keptView S o n) := by
  have hp := (padFits_iff _ _).1 h.pad
  simp only [h.oldBare, Nat.lt_irrefl, false_or, if_false] at hp
  exact ⟨h.oldBare, h.newBare, h.code, hp, h.rows, h.degree, h.answers, h.length⟩

theorem getD_of_lt {α : Type} (a : Array α) (i : ℕ) (d : α) (h : i < a.size) : a.getD i d = a[i] := by
  simp [Array.getD, h]

theorem view_kept {K : ℕ} (S : Statement) (old : SingleRows) (T : SwitchTarget) (i : Fin K) :
    (view K S old T).kept[i] = keptView S (S.oracles.getD ((switchKept old).getD i.val 0) default).shape
      (T.kept.getD i.val default).shape := by
  simp only [view, Fin.getElem_fin, Vector.getElem_ofFn]

/-- **[G0] from the circuit's clauses** (soundness against upstream): at the view of `(S, old, T)`,
with `K` the number of kept members, `Spec` gives `targetOk S old T = true`. -/
theorem targetOk_of_spec {K : ℕ} {S : Statement} {old : SingleRows} {T : SwitchTarget}
    (hK : (switchKept old).size = K) (h : Spec K (view K S old T)) : targetOk S old T = true := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩, hk⟩ := h
  simp only [view, scalView] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  have hm := pow_pos' T.main.bits
  have hr := pow_pos' T.rest.bits
  rw [targetOk_means]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, tag_eq_zero h9, ⟨by omega, h10⟩, by rw [h11]; rfl,
    ?_, ?_, h14, h15, h16, by rw [h17, hK], ?_⟩
  · -- the pad
    rw [padFits_iff]
    simp only [h6, or_true, if_true, one_mul]
    rcases h13 with ⟨t, -, -, -, e⟩ | ⟨t, e, -, -, -⟩
    · rw [t, if_pos rfl] at h8
      rw [if_pos (by omega)]; exact h8
    · rw [t, if_neg (by omega)] at h8
      rw [if_neg (by omega)]; exact h8
  · -- the rest block is aligned
    rcases h13 with ⟨-, -, -, e, -⟩ | ⟨-, -, e, -, le⟩
    · rw [e]; rfl
    · rw [e]
      exact Nat.mod_eq_zero_of_dvd
        (Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).1 le))
  · -- the blocks fill g
    unfold BlocksFill
    rcases h13 with ⟨t, a, b, c, d⟩ | ⟨t, a, b, c, -⟩
    · rw [tag_eq_one t]; exact ⟨a, h11, b, c, d⟩
    · rw [tag_eq_zero t]; exact ⟨a, h11, b, c⟩
  · -- the kept members
    intro q hq
    obtain ⟨i, hi, hj, rfl⟩ := mem_zip_get hq
    have := hk ⟨i, by omega⟩
    rw [view_kept, getD_of_lt (switchKept old) i 0 hi, getD_of_lt T.kept i default hj] at this
    exact keptFits_of this

/-- **The circuit's clauses from [G0]** (completeness): if `targetOk S old T` and the old message
length is below 2^32, the view satisfies `Spec`. -/
theorem spec_of_targetOk {K : ℕ} {S : Statement} {old : SingleRows} {T : SwitchTarget}
    (hK : (switchKept old).size = K) (hell : (S.codes.base.getD old.code default).ell < 2 ^ 32)
    (h : targetOk S old T = true) : Spec K (view K S old T) := by
  have F := (targetOk_means S old T).1 h
  have hm := pow_pos' T.main.bits
  have hr := pow_pos' T.rest.bits
  have h31 : 2 ^ T.main.bits ≤ 2 ^ 31 := by
    have : 2 ^ T.main.bits < 2 ^ 32 := lt_of_le_of_lt F.mainSmall hell
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpad := (padFits_iff _ _).1 F.pad
  simp only [F.degree, or_true, if_true, one_mul] at hpad
  have hfill := F.fill
  unfold BlocksFill at hfill
  refine ⟨⟨F.masks, F.oldCode, F.oldMaskCode, F.code, F.rows, F.degree, F.sampled, ?_,
    ?_, F.power.2, ?_, h31, ?_, F.mainSmall, F.mainRoom, F.restRoom, ?_⟩, ?_⟩
  · simp only [view, scalView]
    revert hfill
    cases T.rest.part <;> intro hfill
    · rw [if_neg (by simp [partTag])]
      rw [if_neg (by omega)] at hpad; exact hpad
    · rw [if_pos (by simp [partTag])]
      rw [if_pos (by omega)] at hpad; exact hpad
  · simp only [view, scalView]; rw [F.mainPart]; rfl
  · simp only [view, scalView]
    revert hfill; cases T.rest.part <;> intro hfill <;> exact hfill.2.1
  · simp only [view, scalView]
    have hra := F.restAligned
    revert hfill hra; cases T.rest.part <;> intro hfill hra
    · obtain ⟨a, -, b, c⟩ := hfill
      refine Or.inr ⟨rfl, a, b, c, ?_⟩
      rw [b] at hra
      by_contra hn
      have hlt := Nat.lt_of_not_le hn
      rw [Nat.mod_eq_of_lt hlt] at hra
      omega
    · obtain ⟨a, -, b, c, d⟩ := hfill
      exact Or.inl ⟨rfl, a, b, c, d⟩
  · simp only [view, scalView]; rw [F.keptCount, hK]
  · intro i
    have hi : i.val < (switchKept old).size := by omega
    have hj : i.val < T.kept.size := by rw [F.keptCount]; omega
    rw [view_kept, getD_of_lt (switchKept old) i.val 0 hi, getD_of_lt T.kept i.val default hj]
    apply spec_of_keptFits
    refine F.keptShapes ((switchKept old)[i.val], T.kept[i.val]) ?_
    rw [Array.mem_iff_getElem]
    exact ⟨i.val, by simp [hi, hj], by rw [Array.getElem_zip]⟩

/-! ## Field facts -/

instance : Fact (P > 2) := FlashVerify.Transcript.Positions.factP2
instance fact1 : Fact (1 < P) := ⟨by rw [P_eq]; norm_num⟩

theorem P_num : P = 18446744069414584321 := by rw [P_eq]; norm_num

theorem h32 : 2 ^ 32 < P := FlashVerify.Transcript.Positions.pow_lt_P le_rfl
theorem h63 : 2 ^ 63 < P := by rw [P_num]; norm_num

/-- A range check on `b − a` gives `a ≤ b` when `a + B ≤ P`. -/
theorem le_of_r {a b : F P} {B : ℕ} (h : (b - a).val < B) (hab : a.val + B ≤ P) :
    a.val ≤ b.val := by
  by_contra hn
  have hlt := Nat.lt_of_not_le hn
  have e1 : (a - b).val = a.val - b.val := ZMod.val_sub hlt.le
  have hne : a - b ≠ 0 := by
    intro h0; rw [h0, ZMod.val_zero] at e1; omega
  have e2 : b - a = -(a - b) := by ring
  rw [e2, ZMod.neg_val, if_neg hne, e1] at h
  omega

/-- `b − a` is small when `a ≤ b` and `b` is small. -/
theorem r_of_le {a b : F P} {B : ℕ} (h : a.val ≤ b.val) (hb : b.val < B) : (b - a).val < B := by
  rw [ZMod.val_sub h]; omega

theorem val_one' : (1 : F P).val = 1 := ZMod.val_one P

theorem val_add1 {a : F P} (ha : a.val < 2 ^ 32) : (a + 1).val = a.val + 1 := by
  have := h32
  rw [ZMod.val_add_of_lt (by rw [val_one']; omega), val_one']

theorem lt_of_r {a b : F P} (ha : a.val < 2 ^ 32) (h : (b - a - 1).val < 2 ^ 32) :
    a.val < b.val := by
  have e : b - a - 1 = b - (a + 1) := by ring
  rw [e] at h
  have hP := P_num
  have := le_of_r h (by rw [val_add1 ha]; omega)
  rw [val_add1 ha] at this; omega

theorem r_of_lt {a b : F P} (ha : a.val < 2 ^ 32) (h : a.val < b.val) (hb : b.val < 2 ^ 32) :
    (b - a - 1).val < 2 ^ 32 := by
  have e : b - a - 1 = b - (a + 1) := by ring
  rw [e]; exact r_of_le (by rw [val_add1 ha]; omega) hb

theorem eq_of_sub {a b : F P} (h : a - b = 0) : a.val = b.val := by rw [sub_eq_zero.1 h]

theorem sub_of_eq {a b : F P} (h : a.val = b.val) : a - b = 0 := by
  rw [ZMod.val_injective P h, sub_self]

theorem val_lit {n : ℕ} (h : n < 2 ^ 32) : ((n : ℕ) : F P).val = n :=
  ZMod.val_natCast_of_lt (lt_trans h h32)

theorem val_two : (2 : F P).val = 2 := by
  have := val_lit (n := 2) (by norm_num); exact_mod_cast this

theorem val_three : (3 : F P).val = 3 := by
  have := val_lit (n := 3) (by norm_num); exact_mod_cast this

theorem val_2p31 : (2147483648 : F P).val = 2147483648 := by
  have := val_lit (n := 2147483648) (by norm_num); exact_mod_cast this

/-- A 0/1 cell. -/
theorem bool_of {s : F P} (h : s * (s - 1) = 0) : s = 0 ∨ s = 1 := by
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

theorem val_eq_one {s : F P} (h : s.val = 1) : s = 1 := ZMod.val_injective P (by rw [h, val_one'])

/-! ## Cells -/

/-- The numbers of the scalar cells. -/
def natS (v : TS (F P)) : TS ℕ :=
  ⟨v.masks.val, v.oCode.val, v.oMaskCode.val, v.nBase.val, v.nMask.val, v.gCode.val,
    v.gMainRows.val, v.gMainDeg.val, v.gMaskRows.val, v.gMaskCode.val, v.gAnswers.val, v.gEllB.val,
    v.gEllM.val, v.ellO.val, v.powEllO.val, v.mainPart.val, v.mainFirst.val, v.powMain.val,
    v.restPart.val, v.restFirst.val, v.powRest.val, v.restLen.val, v.restSize.val, v.keptT.val⟩

/-- The numbers of a kept member's cells. -/
def natK (k : KV (F P)) : KV ℕ :=
  ⟨k.oMaskRows.val, k.oMainRows.val, k.oMainDeg.val, k.oAnswers.val, k.oEll.val, k.nMaskRows.val,
    k.nCode.val, k.nMainRows.val, k.nMainDeg.val, k.nAnswers.val, k.nEll.val⟩

/-- The numbers of the cells. -/
def natV {K : ℕ} (v : TV K (F P)) : TV K ℕ := ⟨natS v.s, v.kept.map natK⟩

/-- Every scalar cell is below 2^32. -/
def SmallS (v : TS (F P)) : Prop :=
  v.masks.val < 2 ^ 32 ∧ v.oCode.val < 2 ^ 32 ∧ v.oMaskCode.val < 2 ^ 32 ∧ v.nBase.val < 2 ^ 32 ∧
    v.nMask.val < 2 ^ 32 ∧ v.gCode.val < 2 ^ 32 ∧ v.gMainRows.val < 2 ^ 32 ∧
    v.gMainDeg.val < 2 ^ 32 ∧ v.gMaskRows.val < 2 ^ 32 ∧ v.gMaskCode.val < 2 ^ 32 ∧
    v.gAnswers.val < 2 ^ 32 ∧ v.gEllB.val < 2 ^ 32 ∧ v.gEllM.val < 2 ^ 32 ∧ v.ellO.val < 2 ^ 32 ∧
    v.powEllO.val < 2 ^ 32 ∧ v.mainPart.val < 2 ^ 32 ∧ v.mainFirst.val < 2 ^ 32 ∧
    v.powMain.val < 2 ^ 32 ∧ v.restPart.val < 2 ^ 32 ∧ v.restFirst.val < 2 ^ 32 ∧
    v.powRest.val < 2 ^ 32 ∧ v.restLen.val < 2 ^ 32 ∧ v.restSize.val < 2 ^ 32 ∧ v.keptT.val < 2 ^ 32

/-- Every cell of a kept member is below 2^32. -/
def SmallK (k : KV (F P)) : Prop :=
  k.oMaskRows.val < 2 ^ 32 ∧ k.oMainRows.val < 2 ^ 32 ∧ k.oMainDeg.val < 2 ^ 32 ∧
    k.oAnswers.val < 2 ^ 32 ∧ k.oEll.val < 2 ^ 32 ∧ k.nMaskRows.val < 2 ^ 32 ∧
    k.nCode.val < 2 ^ 32 ∧ k.nMainRows.val < 2 ^ 32 ∧ k.nMainDeg.val < 2 ^ 32 ∧
    k.nAnswers.val < 2 ^ 32 ∧ k.nEll.val < 2 ^ 32

/-- Every cell is below 2^32. -/
def Small {K : ℕ} (v : TV K (F P)) : Prop := SmallS v.s ∧ ∀ i : Fin K, SmallK v.kept[i]

/-! ## The scalar circuit -/

@[reducible] def r32 (e : Expression (F P)) : Circuit (F P) Unit := Gadgets.ToBits.rangeCheck 32 h32 e
@[reducible] def r63 (e : Expression (F P)) : Circuit (F P) Unit := Gadgets.ToBits.rangeCheck 63 h63 e

@[circuit_norm] theorem rc_req (n : ℕ) (h : 2 ^ n < P) :
    (Gadgets.ToBits.rangeCheck n h).channelsWithRequirements = [] := rfl

def mainS (K : ℕ) (v : Var TS (F P)) : Circuit (F P) Unit := do
  assertZero (v.masks - 2)
  r32 (v.nBase - v.oCode - 1)
  r32 (v.nMask - v.oMaskCode - 1)
  r32 (v.nBase - v.gCode - 1)
  r32 (v.gMainRows - 1)
  assertZero (v.gMainDeg - 3)
  r32 (v.gAnswers - 1)
  r32 (v.restPart * v.gEllM + (1 - v.restPart) * v.gEllB - v.gAnswers)
  assertZero v.mainPart
  assertZero (v.powEllO - v.ellO)
  assertZero v.mainFirst
  r32 (2147483648 - v.powMain)
  assertZero (v.restPart * (v.restPart - 1))
  r32 (v.restPart * (v.nMask - v.gMaskCode - 1))
  assertZero (v.restPart * (v.powMain - v.gMainRows))
  assertZero (v.restPart * v.restFirst)
  assertZero (v.restPart * (v.powRest - v.gMaskRows))
  assertZero ((1 - v.restPart) * v.gMaskRows)
  assertZero ((1 - v.restPart) * (v.restFirst - v.powMain))
  assertZero ((1 - v.restPart) * (v.powMain + v.powRest - v.gMainRows))
  r32 ((1 - v.restPart) * (v.powMain - v.powRest))
  r32 (v.ellO - v.powMain)
  r63 (v.gEllB * v.powMain - v.ellO)
  r32 (v.restSize - v.restLen)
  assertZero (v.keptT - Expression.const (K : F P))

instance elaboratedS (K : ℕ) : ElaboratedCircuit (F P) TS unit (mainS K) := by
  elaborate_circuit

/-- The constraints of `mainS`, on values. -/
def HoldsS (K : ℕ) (v : TS (F P)) : Prop :=
  v.masks - 2 = 0 ∧ (v.nBase - v.oCode - 1).val < 2 ^ 32 ∧ (v.nMask - v.oMaskCode - 1).val < 2 ^ 32 ∧
    (v.nBase - v.gCode - 1).val < 2 ^ 32 ∧ (v.gMainRows - 1).val < 2 ^ 32 ∧ v.gMainDeg - 3 = 0 ∧
    (v.gAnswers - 1).val < 2 ^ 32 ∧
    (v.restPart * v.gEllM + (1 - v.restPart) * v.gEllB - v.gAnswers).val < 2 ^ 32 ∧
    v.mainPart = 0 ∧ v.powEllO - v.ellO = 0 ∧ v.mainFirst = 0 ∧ (2147483648 - v.powMain).val < 2 ^ 32 ∧
    v.restPart * (v.restPart - 1) = 0 ∧ (v.restPart * (v.nMask - v.gMaskCode - 1)).val < 2 ^ 32 ∧
    v.restPart * (v.powMain - v.gMainRows) = 0 ∧ v.restPart * v.restFirst = 0 ∧
    v.restPart * (v.powRest - v.gMaskRows) = 0 ∧ (1 - v.restPart) * v.gMaskRows = 0 ∧
    (1 - v.restPart) * (v.restFirst - v.powMain) = 0 ∧
    (1 - v.restPart) * (v.powMain + v.powRest - v.gMainRows) = 0 ∧
    ((1 - v.restPart) * (v.powMain - v.powRest)).val < 2 ^ 32 ∧ (v.ellO - v.powMain).val < 2 ^ 32 ∧
    (v.gEllB * v.powMain - v.ellO).val < 2 ^ 63 ∧ (v.restSize - v.restLen).val < 2 ^ 32 ∧
    v.keptT - ((K : ℕ) : F P) = 0

/-- The scalar constraints give the scalar clauses. -/
theorem specS_of {K : ℕ} (hK : K < 2 ^ 32) (v : TS (F P)) (hs : SmallS v) (h : HoldsS K v) :
    SpecS K (natS v) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    s20, s21, s22, s23, s24⟩ := hs
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25⟩ := h
  have hP := P_num
  have one32 : (1 : F P).val + 2 ^ 32 ≤ P := by rw [val_one']; omega
  simp only [SpecS, natS]
  refine ⟨by rw [eq_of_sub c1, val_two], lt_of_r s2 c2, lt_of_r s3 c3, lt_of_r s6 c4,
    by have := le_of_r c5 one32; rwa [val_one'] at this,
    by rw [eq_of_sub c6, val_three],
    by have := le_of_r c7 one32; rwa [val_one'] at this, ?_,
    by rw [c9, ZMod.val_zero], eq_of_sub c10, by rw [c11, ZMod.val_zero],
    by have := le_of_r c12 (by omega); rwa [val_2p31] at this, ?_,
    le_of_r c22 (by omega), ?_, le_of_r c24 (by omega),
    by rw [eq_of_sub c25, val_lit hK]⟩
  · -- the pad: the selector picks the mask or the main code's length
    rcases bool_of c13 with e | e <;> rw [e] at c8
    · rw [if_neg (by rw [e, ZMod.val_zero]; omega)]
      simp only [zero_mul, sub_zero, one_mul, zero_add] at c8
      exact le_of_r c8 (by omega)
    · rw [if_pos (by rw [e, val_one'])]
      simp only [one_mul, sub_self, zero_mul, add_zero] at c8
      exact le_of_r c8 (by omega)
  · -- the two blocks
    rcases bool_of c13 with e | e <;> rw [e] at c14 c15 c16 c17 c18 c19 c20 c21
    · simp only [sub_zero, one_mul] at c18 c19 c20 c21
      have hs' : (v.powMain + v.powRest).val = v.powMain.val + v.powRest.val :=
        ZMod.val_add_of_lt (by omega)
      refine Or.inr ⟨by rw [e, ZMod.val_zero], by rw [c18, ZMod.val_zero], eq_of_sub c19, ?_,
        le_of_r c21 (by omega)⟩
      rw [← hs']; exact eq_of_sub c20
    · simp only [one_mul] at c14 c15 c16 c17
      exact Or.inl ⟨by rw [e, val_one'], lt_of_r s10 c14, eq_of_sub c15,
        by rw [c16, ZMod.val_zero], eq_of_sub c17⟩
  · -- the old message fits into the main block
    by_cases hp : v.gEllB.val * v.powMain.val < P
    · rw [← ZMod.val_mul_of_lt hp]; exact le_of_r c23 (by omega)
    · omega

/-- The scalar clauses give the scalar constraints. -/
theorem holdsS_of {K : ℕ} (hK : K < 2 ^ 32) (v : TS (F P)) (hs : SmallS v)
    (h : SpecS K (natS v)) : HoldsS K v := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    s20, s21, s22, s23, s24⟩ := hs
  simp only [SpecS, natS] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := h
  have hP := P_num
  have e9 : v.mainPart = 0 := (ZMod.val_eq_zero _).1 c9
  have e11 : v.mainFirst = 0 := (ZMod.val_eq_zero _).1 c11
  have hb : v.restPart = 0 ∨ v.restPart = 1 := by
    rcases c13 with ⟨t, -⟩ | ⟨t, -⟩
    · exact Or.inr (val_eq_one t)
    · exact Or.inl ((ZMod.val_eq_zero _).1 t)
  have hprod : (v.gEllB * v.powMain).val = v.gEllB.val * v.powMain.val :=
    ZMod.val_mul_of_lt (by
      calc v.gEllB.val * v.powMain.val ≤ v.gEllB.val * 2 ^ 31 := Nat.mul_le_mul_left _ c12
        _ < P := by omega)
  have br : v.restPart * (v.restPart - 1) = 0 ∧
      (v.restPart * (v.nMask - v.gMaskCode - 1)).val < 2 ^ 32 ∧
      v.restPart * (v.powMain - v.gMainRows) = 0 ∧ v.restPart * v.restFirst = 0 ∧
      v.restPart * (v.powRest - v.gMaskRows) = 0 ∧ (1 - v.restPart) * v.gMaskRows = 0 ∧
      (1 - v.restPart) * (v.restFirst - v.powMain) = 0 ∧
      (1 - v.restPart) * (v.powMain + v.powRest - v.gMainRows) = 0 ∧
      ((1 - v.restPart) * (v.powMain - v.powRest)).val < 2 ^ 32 := by
    rcases c13 with ⟨t, a, b, c, d⟩ | ⟨t, a, b, c, d⟩
    · rw [val_eq_one t]
      refine ⟨by ring, by rw [one_mul]; exact r_of_lt s10 a s5, by rw [one_mul]; exact sub_of_eq b,
        by rw [one_mul]; exact (ZMod.val_eq_zero _).1 c, by rw [one_mul]; exact sub_of_eq d,
        by ring, by ring, by ring, by rw [sub_self, zero_mul, ZMod.val_zero]; norm_num⟩
    · rw [(ZMod.val_eq_zero _).1 t]
      have hs' : (v.powMain + v.powRest).val = v.powMain.val + v.powRest.val :=
        ZMod.val_add_of_lt (by omega)
      refine ⟨by ring, by rw [zero_mul, ZMod.val_zero]; norm_num, by ring, by ring, by ring,
        by rw [sub_zero, one_mul]; exact (ZMod.val_eq_zero _).1 a,
        by rw [sub_zero, one_mul]; exact sub_of_eq b,
        by rw [sub_zero, one_mul]; exact sub_of_eq (by rw [hs']; exact c),
        by rw [sub_zero, one_mul]; exact r_of_le d s18⟩
  obtain ⟨b13, b14, b15, b16, b17, b18, b19, b20, b21⟩ := br
  refine ⟨sub_of_eq (by rw [c1, val_two]), r_of_lt s2 c2 s4, r_of_lt s3 c3 s5, r_of_lt s6 c4 s4,
    r_of_le (by rw [val_one']; exact c5) s7, sub_of_eq (by rw [c6, val_three]),
    r_of_le (by rw [val_one']; exact c7) s11, ?_, e9, sub_of_eq c10, e11,
    r_of_le (by rw [val_2p31]; omega) (by rw [val_2p31]; omega), b13, b14, b15, b16, b17, b18, b19,
    b20, b21, r_of_le c14 s14, ?_, r_of_le c16 s23, sub_of_eq (by rw [c17, val_lit hK])⟩
  · rcases hb with e | e <;> rw [e]
    · rw [if_neg (by rw [e, ZMod.val_zero]; omega)] at c8
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      exact r_of_le c8 s12
    · rw [if_pos (by rw [e, val_one'])] at c8
      simp only [one_mul, sub_self, zero_mul, add_zero]
      exact r_of_le c8 s13
  · exact r_of_le (by rw [hprod]; exact c15) (by
      rw [hprod]
      calc v.gEllB.val * v.powMain.val ≤ v.gEllB.val * 2 ^ 31 := Nat.mul_le_mul_left _ c12
        _ < 2 ^ 63 := by omega)

theorem soundnessS (K : ℕ) (hK : K < 2 ^ 32) :
    FormalAssertion.Soundness (F P) (mainS K) SmallS (fun v => SpecS K (natS v)) := by
  circuit_proof_start [mainS, r32, r63, Gadgets.ToBits.rangeCheck]
  exact specS_of hK _ h_assumptions h_holds

theorem completenessS (K : ℕ) (hK : K < 2 ^ 32) :
    FormalAssertion.Completeness (F P) (mainS K) SmallS (fun v => SpecS K (natS v)) := by
  circuit_proof_start [mainS, r32, r63, Gadgets.ToBits.rangeCheck]
  exact holdsS_of hK _ h_assumptions h_spec

set_option maxHeartbeats 2000000 in
/-- **The scalar clauses** (`K < 2^32` kept members). -/
def ScalA (K : ℕ) (hK : K < 2 ^ 32) : FormalAssertion (F P) TS where
  main := mainS K
  Assumptions := SmallS
  Spec v := SpecS K (natS v)
  soundness := soundnessS K hK
  completeness := completenessS K hK

/-! ## A kept member's circuit -/

/-- A kept member and the number of main codes. -/
structure KIn (F : Type) where
  k : KV F
  nBase : F
deriving ProvableStruct

def mainK (i : Var KIn (F P)) : Circuit (F P) Unit := do
  assertZero i.k.oMaskRows
  assertZero i.k.nMaskRows
  r32 (i.nBase - i.k.nCode - 1)
  let d := i.k.oMainDeg - 3
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr d) : field (Witgen.FExpr (F P)))
  let b : Expression (F P) ← witness
    (Witgen.FExpr.sub (.const 1) (.mul (.expr d) (.expr z)) : field (Witgen.FExpr (F P)))
  assertZero (b - (1 - d * z))
  assertZero (d * b)
  r32 (i.k.oEll - (3 - (b + b)) * i.k.oAnswers)
  assertZero (i.k.nMainRows - i.k.oMainRows)
  assertZero (i.k.nMainDeg - i.k.oMainDeg)
  assertZero (i.k.nAnswers - i.k.oAnswers)
  assertZero (i.k.nEll - i.k.oEll)

instance elaboratedK : ElaboratedCircuit (F P) KIn unit mainK := by
  elaborate_circuit

/-- The constraints of `mainK`, on values (`z`, `b`: the two witnesses). -/
def HoldsK (k : KV (F P)) (nBase z b : F P) : Prop :=
  k.oMaskRows = 0 ∧ k.nMaskRows = 0 ∧ (nBase - k.nCode - 1).val < 2 ^ 32 ∧
    b - (1 - (k.oMainDeg - 3) * z) = 0 ∧ (k.oMainDeg - 3) * b = 0 ∧
    (k.oEll - (3 - (b + b)) * k.oAnswers).val < 2 ^ 32 ∧ k.nMainRows - k.oMainRows = 0 ∧
    k.nMainDeg - k.oMainDeg = 0 ∧ k.nAnswers - k.oAnswers = 0 ∧ k.nEll - k.oEll = 0

theorem specK_of (k : KV (F P)) (nBase z b : F P) (hs : SmallK k) (h : HoldsK k nBase z b) :
    SpecK nBase.val (natK k) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := hs
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := h
  have hP := P_num
  simp only [SpecK, natK]
  refine ⟨by rw [c1, ZMod.val_zero], by rw [c2, ZMod.val_zero], lt_of_r s7 c3, ?_, eq_of_sub c7,
    eq_of_sub c8, eq_of_sub c9, eq_of_sub c10⟩
  by_cases hd : k.oMainDeg = 3
  · have hb : b = 1 := by
      rw [hd, sub_self, zero_mul, sub_zero] at c4; exact sub_eq_zero.1 c4
    rw [if_pos (by rw [hd, val_three])]
    rw [hb, show (3 : F P) - (1 + 1) = 1 by ring, one_mul] at c6
    rw [one_mul]; exact le_of_r c6 (by omega)
  · have hb : b = 0 := by
      rcases mul_eq_zero.1 c5 with h | h
      · exact absurd (sub_eq_zero.1 h) hd
      · exact h
    have hd' : k.oMainDeg.val ≠ 3 := fun e => hd (ZMod.val_injective P (by rw [e, val_three]))
    rw [if_neg hd']
    rw [hb, show (3 : F P) - (0 + 0) = 3 by ring] at c6
    have h3 : ((3 : F P) * k.oAnswers).val = 3 * k.oAnswers.val := by
      rw [ZMod.val_mul_of_lt (by rw [val_three]; omega), val_three]
    rw [← h3]; exact le_of_r c6 (by rw [h3]; omega)

theorem holdsK_of (k : KV (F P)) (nBase z b : F P) (hs : SmallK k) (hn : nBase.val < 2 ^ 32)
    (hz : z = (k.oMainDeg - 3)⁻¹) (hb : b = 1 - (k.oMainDeg - 3) * z)
    (h : SpecK nBase.val (natK k)) : HoldsK k nBase z b := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := hs
  simp only [SpecK, natK] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
  have hP := P_num
  refine ⟨(ZMod.val_eq_zero _).1 c1, (ZMod.val_eq_zero _).1 c2, r_of_lt s7 c3 hn,
    by rw [hb, sub_self], ?_, ?_, sub_of_eq c5, sub_of_eq c6, sub_of_eq c7, sub_of_eq c8⟩
  · rw [hb, hz]
    by_cases hd : k.oMainDeg - 3 = 0
    · rw [hd, zero_mul]
    · rw [mul_inv_cancel₀ hd, sub_self, mul_zero]
  · by_cases hd : k.oMainDeg = 3
    · have hb1 : b = 1 := by rw [hb, hd, sub_self, zero_mul, sub_zero]
      rw [if_pos (by rw [hd, val_three]), one_mul] at c4
      rw [hb1, show (3 : F P) - (1 + 1) = 1 by ring, one_mul]
      exact r_of_le c4 s5
    · have hd0 : k.oMainDeg - 3 ≠ 0 := fun e => hd (sub_eq_zero.1 e)
      have hb0 : b = 0 := by rw [hb, hz, mul_inv_cancel₀ hd0, sub_self]
      have hd' : k.oMainDeg.val ≠ 3 := fun e => hd (ZMod.val_injective P (by rw [e, val_three]))
      rw [if_neg hd'] at c4
      have h3 : ((3 : F P) * k.oAnswers).val = 3 * k.oAnswers.val := by
        rw [ZMod.val_mul_of_lt (by rw [val_three]; omega), val_three]
      rw [hb0, show (3 : F P) - (0 + 0) = 3 by ring]
      exact r_of_le (by rw [h3]; exact c4) s5

theorem soundnessK :
    FormalAssertion.Soundness (F P) mainK (fun i => SmallK i.k ∧ i.nBase.val < 2 ^ 32)
      (fun i => SpecK i.nBase.val (natK i.k)) := by
  circuit_proof_start [mainK, r32, Gadgets.ToBits.rangeCheck]
  exact specK_of _ _ _ _ h_assumptions.1 h_holds

theorem completenessK :
    FormalAssertion.Completeness (F P) mainK (fun i => SmallK i.k ∧ i.nBase.val < 2 ^ 32)
      (fun i => SpecK i.nBase.val (natK i.k)) := by
  circuit_proof_start [mainK, r32, Gadgets.ToBits.rangeCheck]
  exact holdsK_of _ _ _ _ h_assumptions.1 h_assumptions.2 h_env.1 h_env.2 h_spec

set_option maxHeartbeats 2000000 in
/-- **A kept member's clauses.** -/
def KeptA : FormalAssertion (F P) KIn where
  main := mainK
  Assumptions i := SmallK i.k ∧ i.nBase.val < 2 ^ 32
  Spec i := SpecK i.nBase.val (natK i.k)
  soundness := soundnessK
  completeness := completenessK

/-! ## The gadget -/

def main (K : ℕ) (hK : K < 2 ^ 32) (v : Var (TV K) (F P)) : Circuit (F P) Unit := do
  ScalA K hK v.s
  Circuit.forEach v.kept fun k => KeptA ⟨k, v.s.nBase⟩

instance elaborated (K : ℕ) (hK : K < 2 ^ 32) : ElaboratedCircuit (F P) (TV K) unit (main K hK) := by
  elaborate_circuit

theorem eval_kept {m : ℕ} (env : Environment (F P)) (v : Var (ProvableVector KV m) (F P))
    (x : ProvableVector KV m (F P)) (h : eval env v = x) (i : Fin m) :
    ProvableStruct.eval env v[i.val] = x[i.val] := by
  rw [← h, eval_vector]; simp [ProvableStruct.eval_eq_eval]

theorem soundness (K : ℕ) (hK : K < 2 ^ 32) :
    FormalAssertion.Soundness (F P) (main K hK) Small (fun v => Spec K (natV v)) := by
  circuit_proof_start [main, ScalA, KeptA]
  obtain ⟨hS, hKs⟩ := h_assumptions
  obtain ⟨h1, h2⟩ := h_holds
  refine ⟨h1 hS, fun i => ?_⟩
  have := h2 i
  rw [eval_kept env input_var_kept input_kept h_input.2 i] at this
  have := this ⟨hKs i, hS.2.2.2.1⟩
  simp only [natV, Vector.getElem_map]
  exact this

theorem completeness (K : ℕ) (hK : K < 2 ^ 32) :
    FormalAssertion.Completeness (F P) (main K hK) Small (fun v => Spec K (natV v)) := by
  circuit_proof_start [main, ScalA, KeptA]
  obtain ⟨hS, hKs⟩ := h_assumptions
  obtain ⟨sp1, sp2⟩ := h_spec
  refine ⟨⟨hS, sp1⟩, fun i => ?_⟩
  rw [eval_kept env.toEnvironment input_var_kept input_kept h_input.2 i]
  have := sp2 i
  simp only [natV, Vector.getElem_map] at this
  exact ⟨⟨hKs i, hS.2.2.2.1⟩, this⟩

/-- **The [G0] gadget** for `K < 2^32` kept members: on cells below 2^32, its constraints hold iff
the cells' numbers satisfy `Spec K` (no output). -/
def circuit (K : ℕ) (hK : K < 2 ^ 32) : FormalAssertion (F P) (TV K) where
  main := main K hK
  Assumptions := Small
  Spec v := Spec K (natV v)
  soundness := soundness K hK
  completeness := completeness K hK

/-- **Soundness against upstream**: if the gadget's constraints hold on cells below 2^32 whose
numbers are the view of `(S, old, T)` (with `K` kept members), then `targetOk S old T = true`. -/
theorem targetOk_of_holds {K : ℕ} (hK : K < 2 ^ 32) {S : Statement} {old : SingleRows}
    {T : SwitchTarget} (hk : (switchKept old).size = K) (offset : ℕ) (env : Environment (F P))
    (v_var : Var (TV K) (F P)) (v : TV K (F P)) (he : eval env v_var = v) (hs : Small v)
    (hv : natV v = view K S old T)
    (h : ConstraintsHold.Soundness env ((main K hK v_var).operations offset)) :
    targetOk S old T = true :=
  targetOk_of_spec hk (hv ▸ (soundness K hK offset env v_var v he hs h).1)

/-- **Completeness against upstream**: if `targetOk S old T` holds, the old message length is below
2^32, and the cells (below 2^32) carry the view, the honest prover satisfies the constraints. -/
theorem holds_of_targetOk {K : ℕ} (hK : K < 2 ^ 32) {S : Statement} {old : SingleRows}
    {T : SwitchTarget} (hk : (switchKept old).size = K)
    (hell : (S.codes.base.getD old.code default).ell < 2 ^ 32) (offset : ℕ)
    (env : ProverEnvironment (F P)) (v_var : Var (TV K) (F P))
    (hw : env.UsesLocalWitnessesCompleteness offset ((main K hK v_var).operations offset))
    (v : TV K (F P)) (he : eval env v_var = v) (hs : Small v) (hv : natV v = view K S old T)
    (h : targetOk S old T = true) :
    ConstraintsHold.Completeness env ((main K hK v_var).operations offset) :=
  completeness K hK offset env v_var hw v he hs (by
    show Spec K (natV v); rw [hv]; exact spec_of_targetOk hk hell h)

end FlashVerify.Lane.Enc.Target
