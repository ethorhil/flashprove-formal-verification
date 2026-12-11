import FlashVerify.Lane.Head.MerkleGrid.Facts
import FlashVerify.Slice.Ensemble

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2, stage 2a: the slot row's circuit, on values

Card RC-2 stage 2a (Head lane). The per-slot constraints of the sorted-neighbour slot row and what
they mean, at the level of values (the circuits are in `MerkleGrid/RowCircuit.lean`).

Per slot (`SIn`: the slot `x`, its predecessor `y`, the links, the tree selector, `en` and the gate
`g`, which is `0` for slot 0 (no predecessor: no cursor since 2b) and `1` otherwise), per height
`h < a` and level `t < d`:
* **bits**: each position bit is a bit;
* **link** (IsZero pair on the places' difference `D h`): `g·link·D = 0`, `g·(D·inv − (1 − link)) = 0`,
  so `link = 1` iff the two slots share the place at height `h`;
* **order**: `g·(link(h+1) − link h)·y.b[h] = 0` (`link a = 1`): where the places first part, the
  predecessor's bit is 0, so the predecessor is not after the slot (`pair_of_slotOK`.le);
* **copy**: `g·link t·(node − y.node) = 0`, `g·link t·(sib − y.sib) = 0` (32 each);
* **cross**: `g·(link(t+1) − link t)·(node − y.sib) = 0`, `g·(link(t+1) − link t)·(sib − y.node) = 0`;
* **vertex**: a `vertex` pull gated by `en` of `(cfg, l, r, par[t])` with `l = node + b[t]·(sib − node)`,
  `r = sib + b[t]·(node − sib)` (degree-2 expressions, no cells);
* **tree**: `en·(Σ sel − 1) = 0`, `sel` bits, `sel[i]·(place_d − i) = 0`, `sel[i]·(top − R[i]) = 0`.

`slot_meaning` gives the slot's part of `Live` (`Slot.Hashed`, `Slot.Rooted`, `PairOK`);
`rowOK_of` assembles `RowOK`; `slotOK_of_honest` is the completeness side (an honest slot's cells
meet the constraints).
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open FlashVerify.Merkle.GridRow (plN plF posN BitsN plF_eq posN_lt castN_inj plN_sub low_eq)
open FlashVerify.Merkle.Proto (bool_of bit_val bit_cast vec_ext)

theorem P_eq' : P = 18446744069414584321 := Code.pGold_eq

instance factP16' : Fact (P > 2 ^ 16 + 2 ^ 8) := ⟨by rw [P_eq']; norm_num⟩

/-! ## Cells -/

/-- The node cells at height `t`: the leaf at `0`, the parent `par[t-1]` above (the leaf past `d`). -/
def nodeV {F : Type} {d : ℕ} (lf : Vector F 32) (par : ProvableVector (fields 32) d F) (t : ℕ) :
    Vector F 32 :=
  if t = 0 then lf else if h : t - 1 < d then par[t - 1] else lf

/-- The link flag at height `j` (constant `1` from height `a` on: every position is below `2^a`). -/
def linkV {F : Type} [One F] {a : ℕ} (link : Vector F a) (j : ℕ) : F :=
  if h : j < a then link[j] else 1

/-- The position bit `t` (`0` past `a`). -/
def bitV {F : Type} [Zero F] {a : ℕ} (b : Vector F a) (t : ℕ) : F := if h : t < a then b[t] else 0

/-- The vertex's left input: the node if the bit is 0, the sibling if it is 1. -/
def lV {F : Type} [Add F] [Mul F] [Sub F] (node sib : Vector F 32) (bt : F) : Vector F 32 :=
  Vector.ofFn fun q => node[q] + bt * (sib[q] - node[q])

/-- The vertex's right input. -/
def rV {F : Type} [Add F] [Mul F] [Sub F] (node sib : Vector F 32) (bt : F) : Vector F 32 :=
  Vector.ofFn fun q => sib[q] + bt * (node[q] - sib[q])

/-- **One slot's cells** as its constraints read them: configuration, roots, the slot (bits, leaf,
siblings, parents), its predecessor's (`y…`), the slot's links and inverses, tree selector, the row's
enable bit, and the gate `g` (`0` for slot 0, else `1`). -/
structure SIn (a T d : ℕ) (F : Type) where
  cfg : Vector F 32
  R : ProvableVector (fields 32) T F
  b : Vector F a
  lf : Vector F 32
  sib : ProvableVector (fields 32) d F
  par : ProvableVector (fields 32) d F
  yb : Vector F a
  ylf : Vector F 32
  ysib : ProvableVector (fields 32) d F
  ypar : ProvableVector (fields 32) d F
  link : Vector F a
  inv : Vector F a
  sel : Vector F T
  en : F
  g : F
deriving ProvableStruct

variable {a T d : ℕ}

/-- The slot itself. -/
def slotX {F : Type} (x : SIn a T d F) : Slot a d F := ⟨x.b, x.lf, x.sib, x.par⟩

/-- Its predecessor. -/
def slotY {F : Type} (x : SIn a T d F) : Slot a d F := ⟨x.yb, x.ylf, x.ysib, x.ypar⟩

/-- The vertex message of level `t`. -/
def vMsg {F : Type} [Add F] [Mul F] [Sub F] [Zero F] (x : SIn a T d F) (t : Fin d) : Slice.Msg F :=
  ⟨x.cfg, lV (nodeV x.lf x.par t) x.sib[t] (bitV x.b t), rV (nodeV x.lf x.par t) x.sib[t] (bitV x.b t),
    x.par[t]⟩

/-- **The slot's constraints, on values** (and the vertex facts its pulls give). -/
structure SlotOK (x : SIn a T d (F P)) : Prop where
  en : x.en * (x.en - 1) = 0
  bits : ∀ h : Fin a, x.b[h] * (x.b[h] - 1) = 0
  l1 : ∀ h : Fin a, x.g * (x.link[h] * (plF x.b (a - h) h - plF x.yb (a - h) h)) = 0
  l2 : ∀ h : Fin a,
    x.g * ((plF x.b (a - h) h - plF x.yb (a - h) h) * x.inv[h] - (1 - x.link[h])) = 0
  ord : ∀ h : Fin a, x.g * ((linkV x.link (h.val + 1) - x.link[h]) * x.yb[h]) = 0
  cpn : ∀ (t : Fin d) (q : Fin 32), x.g * (linkV x.link t *
    ((nodeV x.lf x.par t)[q] - (nodeV x.ylf x.ypar t)[q])) = 0
  cps : ∀ (t : Fin d) (q : Fin 32), x.g * (linkV x.link t * (x.sib[t][q] - x.ysib[t][q])) = 0
  cr1 : ∀ (t : Fin d) (q : Fin 32), x.g * ((linkV x.link (t.val + 1) - linkV x.link t) *
    ((nodeV x.lf x.par t)[q] - x.ysib[t][q])) = 0
  cr2 : ∀ (t : Fin d) (q : Fin 32), x.g * ((linkV x.link (t.val + 1) - linkV x.link t) *
    (x.sib[t][q] - (nodeV x.ylf x.ypar t)[q])) = 0
  vtx : ∀ t : Fin d, x.en = 1 → Slice.VertexOK (vMsg x t)
  s1 : x.en * (∑ i : Fin T, x.sel[i] - 1) = 0
  s2 : ∀ i : Fin T, x.sel[i] * (x.sel[i] - 1) = 0
  s3 : ∀ i : Fin T, x.sel[i] * (plF x.b (a - d) d - ((i.val : ℕ) : F P)) = 0
  s4 : ∀ (i : Fin T) (q : Fin 32), x.sel[i] * ((nodeV x.lf x.par d)[q] - x.R[i][q]) = 0

/-! ## Value lemmas -/

theorem bits_of {b : Vector (F P) a} (h : ∀ i : Fin a, b[i] * (b[i] - 1) = 0) : BitsN b :=
  fun i => bool_of (h i)

theorem nodeAt_eq (s : Slot a d (F P)) {t : ℕ} (ht : t ≤ d) :
    s.nodeAt t = digestOf (nodeV s.lf s.par t) := by
  unfold Slot.nodeAt nodeV
  by_cases h0 : t = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0, dif_pos (by omega : t - 1 < d), dif_pos (by omega : t - 1 < d)]

theorem sibAt_eq (s : Slot a d (F P)) {t : ℕ} (ht : t < d) : s.sibAt t = digestOf s.sib[t] := by
  unfold Slot.sibAt; rw [dif_pos ht]

theorem nodeV_succ {F : Type} (lf : Vector F 32) (par : ProvableVector (fields 32) d F) {t : ℕ}
    (ht : t < d) : nodeV lf par (t + 1) = par[t] := by
  simp [nodeV, ht]

theorem place_lt (ha : 2 ^ a < P) {b : Vector (F P) a} (hb : BitsN b) (t : ℕ) : posN b / 2 ^ t < P :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (posN_lt hb) ha)

theorem plF_place {b : Vector (F P) a} (hb : BitsN b) {t : ℕ} (ht : t ≤ a) :
    plF b (a - t) t = ((posN b / 2 ^ t : ℕ) : F P) := by
  rw [plF_eq hb, plN_sub hb t ht]

theorem place_eq_iff (ha : 2 ^ a < P) {b c : Vector (F P) a} (hb : BitsN b) (hc : BitsN c) {t : ℕ}
    (ht : t ≤ a) : plF b (a - t) t - plF c (a - t) t = 0 ↔ posN c / 2 ^ t = posN b / 2 ^ t := by
  rw [sub_eq_zero, plF_place hb ht, plF_place hc ht, castN_inj (place_lt ha hb t) (place_lt ha hc t)]
  exact eq_comm

theorem place_top {b : Vector (F P) a} (hb : BitsN b) : posN b / 2 ^ a = 0 :=
  Nat.div_eq_of_lt (posN_lt hb)

theorem link_cases {D l i : F P} (h1 : l * D = 0) (h2 : D * i - (1 - l) = 0) :
    (l = 1 ∧ D = 0) ∨ (l = 0 ∧ D ≠ 0) := by
  by_cases hD : D = 0
  · left
    rw [hD, zero_mul, zero_sub, neg_eq_zero, sub_eq_zero] at h2
    exact ⟨h2.symm, hD⟩
  · exact Or.inr ⟨(mul_eq_zero.1 h1).resolve_right hD, hD⟩

/-- **The link means "same place"**, at every height up to `a`. -/
theorem linkV_iff (ha : 2 ^ a < P) {x : SIn a T d (F P)} (hs : SlotOK x) (hg : x.g = 1)
    (hyb : BitsN x.yb) {j : ℕ} (hj : j ≤ a) :
    (linkV x.link j = 1 ∧ posN x.yb / 2 ^ j = posN x.b / 2 ^ j) ∨
      (linkV x.link j = 0 ∧ posN x.yb / 2 ^ j ≠ posN x.b / 2 ^ j) := by
  have hb := bits_of hs.bits
  rcases Nat.lt_or_eq_of_le hj with h | rfl
  · have h1 := hs.l1 ⟨j, h⟩
    have h2 := hs.l2 ⟨j, h⟩
    rw [hg, one_mul] at h1 h2
    have hL : linkV x.link j = x.link[j] := by simp [linkV, h]
    rw [hL]
    rcases link_cases h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨e1, (place_eq_iff ha hb hyb h.le).1 e2⟩
    · exact Or.inr ⟨e1, fun he => e2 ((place_eq_iff ha hb hyb h.le).2 he)⟩
  · left
    refine ⟨by simp [linkV], ?_⟩
    rw [place_top hb, place_top hyb]

theorem vertex_digest {cfg l r o : Vector (F P) 32} (h : Slice.VertexOK ⟨cfg, l, r, o⟩) :
    digestOf o = vtx (digestOf cfg) (digestOf l) (digestOf r) := by
  obtain ⟨-, -, -, -, h⟩ := h
  show digestOf o = Merkle.GridRowT.vhT (digestOf cfg) (digestOf l) (digestOf r)
  rw [Merkle.GridRowT.vhT_eq (size_digestOf l) (size_digestOf r)]
  exact h

/-! ## What one slot's constraints mean -/

theorem hashed_of_slotOK (hd : d ≤ a) {x : SIn a T d (F P)} (hs : SlotOK x) (he : x.en = 1) :
    (slotX x).Hashed (digestOf x.cfg) := by
  have hb := bits_of hs.bits
  intro t ht
  have hv := vertex_digest (hs.vtx ⟨t, ht⟩ he)
  rw [nodeAt_eq _ (by omega : t + 1 ≤ d), nodeAt_eq _ ht.le, sibAt_eq _ ht]
  simp only [slotX]
  rw [nodeV_succ _ _ ht]
  have hlow : posN x.b / 2 ^ t % 2 = (x.b[t]'(by omega)).val := low_eq hb (by omega)
  have hbit : bitV x.b t = x.b[t]'(by omega) := by simp [bitV, show t < a by omega]
  show digestOf x.par[t] = if posN x.b / 2 ^ t % 2 = 0 then _ else _
  simp only [hbit, Fin.getElem_fin] at hv
  rcases hb ⟨t, by omega⟩ with h0 | h1
  · have h0' : x.b[t]'(by omega) = 0 := h0
    have hl : lV (nodeV x.lf x.par t) x.sib[t] (0 : F P) = nodeV x.lf x.par t :=
      vec_ext fun q => by simp [lV]
    have hr : rV (nodeV x.lf x.par t) x.sib[t] (0 : F P) = x.sib[t] :=
      vec_ext fun q => by simp [rV]
    rw [h0', hl, hr] at hv
    rw [hlow, h0', ZMod.val_zero, if_pos rfl]
    exact hv
  · have h1' : x.b[t]'(by omega) = 1 := h1
    have hl : lV (nodeV x.lf x.par t) x.sib[t] (1 : F P) = x.sib[t] :=
      vec_ext fun q => by simp [lV]
    have hr : rV (nodeV x.lf x.par t) x.sib[t] (1 : F P) = nodeV x.lf x.par t :=
      vec_ext fun q => by simp [rV]
    rw [h1', hl, hr] at hv
    rw [hlow, h1', ZMod.val_one, if_neg (by norm_num)]
    exact hv

theorem rooted_of_slotOK (ha : 2 ^ a < P) (hT : T < P) (hd : d ≤ a) {x : SIn a T d (F P)}
    (hs : SlotOK x) (he : x.en = 1) : (slotX x).Rooted (fun t => digestOf x.R[t]) := by
  have hb := bits_of hs.bits
  have hex : ∃ i : Fin T, x.sel[i] = 1 := by
    by_contra hne
    push Not at hne
    have h0 : ∀ i : Fin T, x.sel[i] = 0 := fun i => (bool_of (hs.s2 i)).resolve_right (hne i)
    have := hs.s1
    rw [he, one_mul, Finset.sum_eq_zero (fun i _ => h0 i), zero_sub, neg_eq_zero] at this
    exact one_ne_zero this
  obtain ⟨i, hi⟩ := hex
  have hpl : posN x.b / 2 ^ d = i.val := by
    have := hs.s3 i
    rw [hi, one_mul, sub_eq_zero, plF_place hb hd] at this
    exact (castN_inj (place_lt ha hb d) (lt_trans i.isLt hT)).1 this
  have hnode : nodeV x.lf x.par d = x.R[i] := vec_ext fun q => by
    have := hs.s4 i q
    rw [hi, one_mul, sub_eq_zero] at this
    exact this
  have key : ∀ j : Fin T, j.val = posN x.b / 2 ^ d →
      digestOf (nodeV x.lf x.par d) = digestOf x.R[j] := by
    intro j hj
    rw [hnode, show j = i from Fin.ext (hj.trans hpl)]
  refine ⟨by show posN x.b / 2 ^ d < T; rw [hpl]; exact i.isLt, ?_⟩
  rw [nodeAt_eq _ le_rfl]
  exact key _ rfl

theorem pair_of_slotOK (ha : 2 ^ a < P) (hd : d ≤ a) {x : SIn a T d (F P)} (hs : SlotOK x)
    (hg : x.g = 1) (hyb : BitsN x.yb) : PairOK (slotY x) (slotX x) := by
  have hb := bits_of hs.bits
  have hL := fun {j : ℕ} (hj : j ≤ a) => linkV_iff ha hs hg hyb hj
  refine ⟨?_, fun t ht he => ?_, fun t ht hne he => ?_⟩
  · -- the order, from the top down
    have key : ∀ n, n ≤ a → posN x.yb / 2 ^ (a - n) ≤ posN x.b / 2 ^ (a - n) := by
      intro n
      induction n with
      | zero => intro _; rw [Nat.sub_zero, place_top hb, place_top hyb]
      | succ n ih =>
        intro hn
        have ih := ih (by omega)
        have e : a - n = (a - (n + 1)) + 1 := by omega
        rw [e] at ih
        generalize hh : a - (n + 1) = h at ih ⊢
        have hha : h < a := by omega
        rw [div_succ, div_succ] at ih
        rcases Nat.lt_or_eq_of_le ih with hl | heq
        · omega
        · have hL1 : linkV x.link (h + 1) = 1 := by
            rcases hL (show h + 1 ≤ a by omega) with ⟨e1, -⟩ | ⟨-, e2⟩
            · exact e1
            · exact absurd (by rw [div_succ, div_succ, heq]) e2
          have ho := hs.ord ⟨h, hha⟩
          simp only [Fin.getElem_fin] at ho
          rw [hg, one_mul, hL1] at ho
          rcases hL hha.le with ⟨-, e2⟩ | ⟨e1, -⟩
          · omega
          · have hlk : x.link[h] = 0 := by simpa [linkV, hha] using e1
            rw [hlk, sub_zero, one_mul] at ho
            have hlow := low_eq hyb hha
            rw [ho, ZMod.val_zero] at hlow
            omega
    have := key a le_rfl
    simpa using this
  · -- copy
    rcases hL (show t ≤ a by omega) with ⟨e1, -⟩ | ⟨-, e2⟩
    · rw [nodeAt_eq _ ht.le, nodeAt_eq _ ht.le, sibAt_eq _ ht, sibAt_eq _ ht]
      simp only [slotX, slotY]
      constructor
      · refine congrArg digestOf (vec_ext fun q => ?_)
        have := hs.cpn ⟨t, ht⟩ q
        simp only [Fin.getElem_fin] at this
        rw [hg, one_mul, e1, one_mul, sub_eq_zero] at this
        exact this.symm
      · refine congrArg digestOf (vec_ext fun q => ?_)
        have := hs.cps ⟨t, ht⟩ q
        simp only [Fin.getElem_fin] at this
        rw [hg, one_mul, e1, one_mul, sub_eq_zero] at this
        exact this.symm
    · exact absurd he e2
  · -- cross
    have l0 : linkV x.link t = 0 := by
      rcases hL (show t ≤ a by omega) with ⟨-, e2⟩ | ⟨e1, -⟩
      · exact absurd e2 hne
      · exact e1
    have l1 : linkV x.link (t + 1) = 1 := by
      rcases hL (show t + 1 ≤ a by omega) with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact e1
      · exact absurd he e2
    rw [nodeAt_eq _ ht.le, nodeAt_eq _ ht.le, sibAt_eq _ ht, sibAt_eq _ ht]
    simp only [slotX, slotY]
    constructor
    · refine congrArg digestOf (vec_ext fun q => ?_)
      have := hs.cr2 ⟨t, ht⟩ q
      simp only [Fin.getElem_fin] at this
      rw [hg, one_mul, l1, l0, sub_zero, one_mul, sub_eq_zero] at this
      exact this.symm
    · refine congrArg digestOf (vec_ext fun q => ?_)
      have := hs.cr1 ⟨t, ht⟩ q
      simp only [Fin.getElem_fin] at this
      rw [hg, one_mul, l1, l0, sub_zero, one_mul, sub_eq_zero] at this
      exact this.symm

/-! ## The row on values -/

/-- Slot `k`'s predecessor: slot `k - 1` (for slot 0 the slot itself; its gate is off). -/
def predOf {N : ℕ} {F : Type} (r : SlotRow N a T d F) (k : Fin N) : Slot a d F :=
  if h : k.val = 0 then r.s[k] else r.s[k.val - 1]

/-- Slot `k`'s gate: `0` for slot 0 (no predecessor), else `1`. -/
def gateOf {N : ℕ} {F : Type} [Zero F] [One F] (_r : SlotRow N a T d F) (k : Fin N) : F :=
  if k.val = 0 then 0 else 1

/-- Slot `k`'s cells. -/
def slotIn {N : ℕ} {F : Type} [Zero F] [One F] (r : SlotRow N a T d F) (k : Fin N) : SIn a T d F :=
  ⟨r.cfg, r.R, (r.s[k]).b, (r.s[k]).lf, (r.s[k]).sib, (r.s[k]).par, (predOf r k).b, (predOf r k).lf,
    (predOf r k).sib, (predOf r k).par, r.link[k], r.inv[k], r.sel[k], r.en, gateOf r k⟩

theorem slotX_slotIn {N : ℕ} {F : Type} [Zero F] [One F] (r : SlotRow N a T d F) (k : Fin N) :
    slotX (slotIn r k) = r.s[k] := rfl

theorem slotY_slotIn {N : ℕ} {F : Type} [Zero F] [One F] (r : SlotRow N a T d F) (k : Fin N) :
    slotY (slotIn r k) = predOf r k := rfl

/-- **The row's constraints give `RowOK`.** The row's own flags (`en` a bit, no push on a padding
row) and every slot's `SlotOK`. -/
theorem rowOK_of {N : ℕ} (ha : 2 ^ a < P) (hT : T < P) (hd : d ≤ a) (r : SlotRow N a T d (F P))
    (hen : r.en * (r.en - 1) = 0)
    (hm : r.mult * (1 - r.en) = 0) (hms : ∀ k : Fin N, r.mults[k] * (1 - r.en) = 0)
    (hs : ∀ k : Fin N, SlotOK (slotIn r k)) :
    RowOK r := by
  have one_en : ∀ {m : F P}, m * (1 - r.en) = 0 → m ≠ 0 → r.en = 1 := fun h hne => by
    have := (mul_eq_zero.1 h).resolve_left hne
    rw [sub_eq_zero] at this
    exact this.symm
  refine ⟨bool_of hen, one_en hm, fun k => one_en (hms k), fun he => ?_⟩
  refine ⟨fun k => bits_of (hs k).bits, fun k => hashed_of_slotOK hd (hs k) he,
    fun k => rooted_of_slotOK ha hT hd (hs k) he, fun k hk => ?_⟩
  · have h := pair_of_slotOK ha hd (hs ⟨k + 1, hk⟩) (by simp [slotIn, gateOf])
      (by simpa [slotIn, predOf] using bits_of (hs ⟨k, by omega⟩).bits)
    rw [slotX_slotIn, slotY_slotIn] at h
    simpa [predOf] using h

/-! ## Completeness: an honest slot meets the constraints -/

/-- **The neighbour link on cells** (what an honest prover's slots satisfy): sorted; where the two
slots share the place at height `t` their node and sibling cells agree; where they are siblings,
each one's sibling cells are the other's node cells. -/
structure PairCells (y x : Slot a d (F P)) : Prop where
  le : y.pos ≤ x.pos
  copy : ∀ (t : ℕ) (ht : t < d), place y t = place x t →
    nodeV y.lf y.par t = nodeV x.lf x.par t ∧ y.sib[t] = x.sib[t]
  cross : ∀ (t : ℕ) (ht : t < d), place y t ≠ place x t → place y (t + 1) = place x (t + 1) →
    nodeV x.lf x.par t = y.sib[t] ∧ x.sib[t] = nodeV y.lf y.par t

/-- **An honest slot's cells**: bits; where the gate is on, the predecessor's bits, the links and
inverses computed from the places, and the cell-level neighbour link; on a live row, true vertex
facts (the vertex table's rows), the tree selector at the slot's tree and the top node its root. -/
structure SlotHonest (x : SIn a T d (F P)) : Prop where
  en : x.en = 0 ∨ x.en = 1
  bits : BitsN x.b
  g : x.g = 0 ∨ x.g = 1
  ybits : x.g = 1 → BitsN x.yb
  link : x.g = 1 → ∀ h : Fin a,
    x.link[h] = if posN x.yb / 2 ^ h.val = posN x.b / 2 ^ h.val then 1 else 0
  inv : x.g = 1 → ∀ h : Fin a, x.inv[h] = (plF x.b (a - h) h - plF x.yb (a - h) h)⁻¹
  pair : x.g = 1 → PairCells (slotY x) (slotX x)
  vtx : x.en = 1 → ∀ t : Fin d, Slice.VertexOK (vMsg x t)
  sel : ∀ i : Fin T, x.sel[i] = if x.en = 1 ∧ posN x.b / 2 ^ d = i.val then 1 else 0
  top : x.en = 1 → ∃ h : posN x.b / 2 ^ d < T, nodeV x.lf x.par d = x.R[(⟨_, h⟩ : Fin T)]

theorem linkV_hon {x : SIn a T d (F P)} (hon : SlotHonest x) (hg : x.g = 1) {j : ℕ} (hj : j ≤ a) :
    linkV x.link j = if posN x.yb / 2 ^ j = posN x.b / 2 ^ j then 1 else 0 := by
  rcases Nat.lt_or_eq_of_le hj with h | rfl
  · have := hon.link hg ⟨j, h⟩
    simp only at this
    simp only [linkV, h, dif_pos]
    exact this
  · rw [if_pos (by rw [place_top hon.bits, place_top (hon.ybits hg)])]
    simp [linkV]

theorem slotOK_of_honest (ha : 2 ^ a < P) (hd : d ≤ a) {x : SIn a T d (F P)} (hon : SlotHonest x) :
    SlotOK x := by
  have G : ∀ {e : F P}, (x.g = 1 → e = 0) → x.g * e = 0 := fun h' => by
    rcases hon.g with hg | hg
    · rw [hg, zero_mul]
    · rw [hg, one_mul]; exact h' hg
  have hb := hon.bits
  have bool0 : ∀ {v : F P}, v = 0 ∨ v = 1 → v * (v - 1) = 0 := fun h => by
    rcases h with h | h <;> rw [h] <;> ring
  refine ⟨bool0 hon.en, fun h => bool0 (hb h), fun h => G fun hg => ?_, fun h => G fun hg => ?_,
    fun h => G fun hg => ?_, fun t q => G fun hg => ?_, fun t q => G fun hg => ?_,
    fun t q => G fun hg => ?_, fun t q => G fun hg => ?_, fun t he => hon.vtx he t, ?_,
    fun i => ?_, fun i => ?_, fun i q => ?_⟩
  · -- l1
    have hyb := hon.ybits hg
    rw [hon.link hg h]
    split_ifs with he
    · rw [(place_eq_iff ha hb hyb (by omega)).2 he, mul_zero]
    · rw [zero_mul]
  · -- l2
    have hyb := hon.ybits hg
    rw [hon.link hg h, hon.inv hg h]
    split_ifs with he
    · rw [(place_eq_iff ha hb hyb (by omega)).2 he]; ring
    · have hne : plF x.b (a - h) h - plF x.yb (a - h) h ≠ 0 :=
        fun h0 => he ((place_eq_iff ha hb hyb (by omega)).1 h0)
      rw [mul_inv_cancel₀ hne]; ring
  · -- order
    have hyb := hon.ybits hg
    have hh : h.val < a := h.isLt
    rw [linkV_hon hon hg (show h.val + 1 ≤ a by omega), hon.link hg h]
    by_cases e0 : posN x.yb / 2 ^ h.val = posN x.b / 2 ^ h.val
    · rw [if_pos e0, if_pos (div_up (by omega) e0)]; ring
    · rw [if_neg e0]
      by_cases e1 : posN x.yb / 2 ^ (h.val + 1) = posN x.b / 2 ^ (h.val + 1)
      · rw [if_pos e1, sub_zero, one_mul]
        have hle : posN x.yb / 2 ^ h.val ≤ posN x.b / 2 ^ h.val :=
          Nat.div_le_div_right (hon.pair hg).le
        have hlow := low_eq hyb hh
        rw [div_succ, div_succ] at e1
        have h0 : (x.yb[h.val]'hh).val = 0 := by omega
        rcases hyb h with hz | hz
        · exact hz
        · have : (x.yb[h.val]'hh) = 1 := hz
          rw [this, ZMod.val_one] at h0
          exact absurd h0 one_ne_zero
      · rw [if_neg e1]; ring
  · -- copy, nodes
    have hyb := hon.ybits hg
    rw [linkV_hon hon hg (show t.val ≤ a by omega)]
    split_ifs with he
    · have := ((hon.pair hg).copy t t.isLt he).1
      simp only [slotX, slotY] at this
      simp only [this, sub_self, mul_zero]
    · rw [zero_mul]
  · -- copy, siblings
    simp only [Fin.getElem_fin]
    rw [linkV_hon hon hg (show t.val ≤ a by omega)]
    split_ifs with he
    · have := ((hon.pair hg).copy t t.isLt he).2
      simp only [slotX, slotY] at this
      simp only [this, sub_self, mul_zero]
    · rw [zero_mul]
  · -- cross, nodes
    simp only [Fin.getElem_fin]
    rw [linkV_hon hon hg (show t.val + 1 ≤ a by omega), linkV_hon hon hg (show t.val ≤ a by omega)]
    by_cases e0 : posN x.yb / 2 ^ t.val = posN x.b / 2 ^ t.val
    · rw [if_pos e0, if_pos (div_up (by omega) e0)]; ring
    · rw [if_neg e0]
      by_cases e1 : posN x.yb / 2 ^ (t.val + 1) = posN x.b / 2 ^ (t.val + 1)
      · have := ((hon.pair hg).cross t t.isLt e0 e1).1
        simp only [slotX, slotY] at this
        rw [if_pos e1]; simp only [this, sub_self, mul_zero]
      · rw [if_neg e1]; ring
  · -- cross, siblings
    simp only [Fin.getElem_fin]
    rw [linkV_hon hon hg (show t.val + 1 ≤ a by omega), linkV_hon hon hg (show t.val ≤ a by omega)]
    by_cases e0 : posN x.yb / 2 ^ t.val = posN x.b / 2 ^ t.val
    · rw [if_pos e0, if_pos (div_up (by omega) e0)]; ring
    · rw [if_neg e0]
      by_cases e1 : posN x.yb / 2 ^ (t.val + 1) = posN x.b / 2 ^ (t.val + 1)
      · have := ((hon.pair hg).cross t t.isLt e0 e1).2
        simp only [slotX, slotY] at this
        rw [if_pos e1]; simp only [this, sub_self, mul_zero]
      · rw [if_neg e1]; ring
  · -- s1
    rcases hon.en with he | he
    · rw [he, zero_mul]
    · obtain ⟨hlt, -⟩ := hon.top he
      have hsum : ∑ i : Fin T, x.sel[i] = 1 := by
        rw [Finset.sum_eq_single (⟨_, hlt⟩ : Fin T)]
        · rw [hon.sel]; simp [he]
        · intro i _ hi
          rw [hon.sel, if_neg]
          rintro ⟨-, h2⟩
          exact hi (Fin.ext h2.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, sub_self, mul_zero]
  · -- s2
    rw [hon.sel i]; split_ifs <;> ring
  · -- s3
    rw [hon.sel i]
    split_ifs with h
    · rw [plF_place hb hd, h.2, sub_self, mul_zero]
    · rw [zero_mul]
  · -- s4
    rw [hon.sel i]
    split_ifs with h
    · obtain ⟨hlt, ht⟩ := hon.top h.1
      simp only [ht, Fin.getElem_fin, h.2, sub_self, mul_zero]
    · rw [zero_mul]

/-- **An honest row** (completeness side): flags, no push on a padding row, and every slot
honest. -/
structure RowHonest {N : ℕ} (r : SlotRow N a T d (F P)) : Prop where
  en : r.en = 0 ∨ r.en = 1
  mult : r.mult ≠ 0 → r.en = 1
  mults : ∀ k : Fin N, r.mults[k] ≠ 0 → r.en = 1
  slots : ∀ k : Fin N, SlotHonest (slotIn r k)

theorem flag_mul {m e : F P} (h : m ≠ 0 → e = 1) : m * (1 - e) = 0 := by
  by_cases hm : m = 0
  · rw [hm, zero_mul]
  · rw [h hm, sub_self, mul_zero]

end FlashVerify.Lane.Head.MerkleGrid
