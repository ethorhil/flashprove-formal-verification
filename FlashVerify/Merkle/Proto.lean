/-
FlashVerify/Merkle/Proto.lean: a prototype of one level row of the ancestor grid
(docs/merkle-design.md), for N = 2 slots and depth a = 3, as a CLean component with real channel
guarantees.

The `walk t` channel carries one opening's state at level t: the configuration digest, the slots'
positions as bits, the slots' leaf digests and the slots' values at level t. Its guarantee
`WalkG t` is `WalkOK` of FlashVerify/Merkle/Grid.lean (an existential valuation; no prover data).
A level row pulls `walk t`, pulls the proved `vertex` channel for each first slot of a place, and
pushes `walk (t + 1)`; its soundness proves the push's guarantee by `walkOK_succ`.
-/
import FlashVerify.Merkle.Grid
import FlashVerify.Slice.Ensemble

namespace FlashVerify.Merkle.Proto
open FlashVerify.Merkle FlashVerify.Bytes Octopus

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

/-! ### Values -/

/-- Two values as a function on the two slots. -/
def sl {α : Type} (x y : α) : Fin 2 → α := fun k => if k.val = 0 then x else y

/-- Three field elements that are bits. -/
def Bits (b : Vector (F p) 3) : Prop := ∀ i : Fin 3, b[i] = 0 ∨ b[i] = 1

/-- The position spelled by three bits, low first. -/
def bitsVal (b : Vector (F p) 3) : ℕ := b[0].val + 2 * b[1].val + 4 * b[2].val

/-- The place at level t, from the bits (as field values). -/
def placeV (b : Vector (F p) 3) : ℕ → F p
  | 0 => b[0] + 2 * b[1] + 4 * b[2]
  | 1 => b[1] + 2 * b[2]
  | 2 => b[2]
  | _ => 0

/-- The low bit of the place at level t. -/
def lowV (b : Vector (F p) 3) : ℕ → F p
  | 0 => b[0]
  | 1 => b[1]
  | 2 => b[2]
  | _ => 0

/-- The vertex hash with the configuration digest c. -/
def vh (c : ByteArray) : ByteArray → ByteArray → ByteArray := fun l r => Fmt.formatHash 166 0 0 c (l ++ r)

omit p_large_enough in
theorem bit_val {x : F p} (h : x = 0 ∨ x = 1) : x.val = 0 ∨ x.val = 1 := by
  rcases h with rfl | rfl
  · exact Or.inl (ZMod.val_zero)
  · exact Or.inr (ZMod.val_one p)

omit p_large_enough in
theorem bit_cast {x : F p} (h : x = 0 ∨ x = 1) : x = ((x.val : ℕ) : F p) := by
  rcases h with rfl | rfl <;> simp

omit p_large_enough in
theorem placeV_eq {b : Vector (F p) 3} (hb : Bits b) {t : ℕ} (ht : t < 3) :
    placeV b t = ((bitsVal b / 2 ^ t : ℕ) : F p) ∧ lowV b t = ((bitsVal b / 2 ^ t % 2 : ℕ) : F p) := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  simp only [Fin.isValue, Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
  rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
    simp [placeV, lowV, bitsVal, e0, e1, e2, ZMod.val_one] <;> norm_num

omit p_large_enough in
theorem bitsVal_lt {b : Vector (F p) 3} (hb : Bits b) : bitsVal b < 8 := by
  have h0 := bit_val (hb 0); have h1 := bit_val (hb 1); have h2 := bit_val (hb 2)
  simp only [Fin.isValue, Fin.getElem_fin, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  unfold bitsVal; omega

theorem cast_inj {n m : ℕ} (hn : n < 2 ^ 16) (hm : m < 2 ^ 16) :
    ((n : ℕ) : F p) = (m : F p) ↔ n = m := by
  have hp : 2 ^ 16 < p := by have := p_large_enough.out; omega
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
  · rintro rfl; rfl

omit p_large_enough in
theorem sib_cast (pl : ℕ) :
    ((pl : ℕ) : F p) + 1 - 2 * ((pl % 2 : ℕ) : F p) = ((sibOf pl : ℕ) : F p) := by
  unfold sibOf
  split
  · rename_i h; rw [h]; push_cast; ring
  · rename_i h
    rw [show pl % 2 = 1 by omega, Nat.cast_sub (by omega)]; push_cast; ring

omit p_large_enough in
theorem bool_of {x : F p} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

omit [Fact p.Prime] p_large_enough in
theorem vec_ext {n : ℕ} {x y : Vector (F p) n} (h : ∀ i : Fin n, x[i] = y[i]) : x = y :=
  Vector.ext fun i hi => by simpa using h ⟨i, hi⟩

/-- One first slot of a place: its sibling value and its parent value. -/
theorem slot_ok {c : ByteArray} {pl q : ℕ} (hpl : pl < 8) (hq : q < 8)
    {v w s l r P : Vector (F p) 32} {pr n low : F p}
    (hlow : low = ((pl % 2 : ℕ) : F p)) (hp : pr * (pr - 1) = 0)
    (hs : pr * ((q : F p) - (sibOf pl : F p)) = 0)
    (ha : ((q : F p) - (sibOf pl : F p)) * n = 1 - pr)
    (hc : ∀ i : Fin 32, pr * (s[i] - w[i]) = 0)
    (hl : ∀ i : Fin 32, l[i] = v[i] + low * (s[i] - v[i]))
    (hr : ∀ i : Fin 32, r[i] = s[i] + low * (v[i] - s[i]))
    (hv : toBA P = vh c (toBA l) (toBA r)) :
    ∃ σ, ((q = sibOf pl ∧ σ = toBA w) ∨ q ≠ sibOf pl) ∧
      toBA P = loneF (vh c) pl (toBA v) σ := by
  have hsib : sibOf pl < 9 := by unfold sibOf; split <;> omega
  refine ⟨toBA s, ?_, ?_⟩
  · rcases bool_of hp with rfl | rfl
    · right
      intro he
      rw [he, sub_self, zero_mul] at ha
      exact zero_ne_one (ha.trans (sub_zero 1))
    · left
      rw [one_mul, sub_eq_zero] at hs
      refine ⟨(cast_inj (by omega) (by omega)).1 hs, congrArg toBA (vec_ext fun i => ?_)⟩
      have := hc i; rw [one_mul, sub_eq_zero] at this; exact this
  · rw [hv]
    unfold loneF
    by_cases h2 : pl % 2 = 0
    · rw [if_pos h2]
      rw [h2, Nat.cast_zero] at hlow
      congr 1
      · exact congrArg toBA (vec_ext fun i => by rw [hl i, hlow]; ring)
      · exact congrArg toBA (vec_ext fun i => by rw [hr i, hlow]; ring)
    · rw [if_neg h2]
      rw [show pl % 2 = 1 by omega, Nat.cast_one] at hlow
      congr 1
      · exact congrArg toBA (vec_ext fun i => by rw [hl i, hlow]; ring)
      · exact congrArg toBA (vec_ext fun i => by rw [hr i, hlow]; ring)

omit p_large_enough in
theorem sl_zero {α : Type} (x y : α) (k : Fin 2) (h : k.val = 0) : sl x y k = x := by simp [sl, h]
omit p_large_enough in
theorem sl_one {α : Type} (x y : α) (k : Fin 2) (h : k.val = 1) : sl x y k = y := by simp [sl, h]

/-- **The level row on values (N = 2).** The constraints of one level row, evaluated, give
`LevelRel` for the two slots. -/
theorem levelRel_two {t : ℕ} (ht : t < 3) {c : ByteArray} {b0 b1 : Vector (F p) 3}
    (hb0 : Bits b0) (hb1 : Bits b1)
    {v0 v1 P0 P1 s0 s1 l0 r0 l1 r1 : Vector (F p) 32} {pr0 pr1 n0 n1 e1 i1 : F p}
    (hd1 : (placeV b1 t - placeV b0 t) * i1 = 1 - e1)
    (hd2 : (placeV b1 t - placeV b0 t) * e1 = 0)
    (hcp : ∀ i : Fin 32, e1 * (P1[i] - P0[i]) = 0)
    (hp0 : pr0 * (pr0 - 1) = 0) (hp1 : pr1 * (pr1 - 1) = 0)
    (hs0 : pr0 * (placeV b1 t - (placeV b0 t + 1 - 2 * lowV b0 t)) = 0)
    (ha0 : (placeV b1 t - (placeV b0 t + 1 - 2 * lowV b0 t)) * n0 = 1 - pr0)
    (hs1 : pr1 * (placeV b0 t - (placeV b1 t + 1 - 2 * lowV b1 t)) = 0)
    (ha1 : (placeV b0 t - (placeV b1 t + 1 - 2 * lowV b1 t)) * n1 = 1 - pr1)
    (hc0 : ∀ i : Fin 32, pr0 * (s0[i] - v1[i]) = 0)
    (hc1 : ∀ i : Fin 32, pr1 * (s1[i] - v0[i]) = 0)
    (hl0 : ∀ i : Fin 32, l0[i] = v0[i] + lowV b0 t * (s0[i] - v0[i]))
    (hr0 : ∀ i : Fin 32, r0[i] = s0[i] + lowV b0 t * (v0[i] - s0[i]))
    (hl1 : ∀ i : Fin 32, l1[i] = v1[i] + lowV b1 t * (s1[i] - v1[i]))
    (hr1 : ∀ i : Fin 32, r1[i] = s1[i] + lowV b1 t * (v1[i] - s1[i]))
    (hv0 : toBA P0 = vh c (toBA l0) (toBA r0))
    (hv1 : 1 - e1 = 1 → toBA P1 = vh c (toBA l1) (toBA r1)) :
    LevelRel (vh c) t (sl (bitsVal b0) (bitsVal b1)) (sl (toBA v0) (toBA v1))
      (sl (toBA P0) (toBA P1)) := by
  obtain ⟨q0, w0⟩ := placeV_eq hb0 ht
  obtain ⟨q1, w1⟩ := placeV_eq hb1 ht
  have hl0' : bitsVal b0 / 2 ^ t < 8 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (bitsVal_lt hb0)
  have hl1' : bitsVal b1 / 2 ^ t < 8 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (bitsVal_lt hb1)
  rw [q0, q1, w0] at hs0 ha0
  rw [q0, q1, w1] at hs1 ha1
  rw [sib_cast] at hs0 ha0 hs1 ha1
  rw [q0, q1] at hd1 hd2
  set pl0 := bitsVal b0 / 2 ^ t
  set pl1 := bitsVal b1 / 2 ^ t
  have hpl : ∀ k : Fin 2, sl (bitsVal b0) (bitsVal b1) k / 2 ^ t = sl pl0 pl1 k := fun k => by
    unfold sl; split <;> rfl
  refine ⟨fun j k hjk heq => ?_, fun k hrep => ?_⟩
  · have hj : j.val = 0 := by omega
    have hk : k.val = 1 := by omega
    rw [hpl, hpl, sl_zero _ _ _ hj, sl_one _ _ _ hk] at heq
    rw [sl_zero _ _ _ hj, sl_one _ _ _ hk]
    rw [heq, sub_self, zero_mul] at hd1
    have he : e1 = 1 := by rw [eq_comm, sub_eq_zero] at hd1; exact hd1.symm
    refine congrArg toBA (vec_ext fun i => ?_)
    have := hcp i; rw [he, one_mul, sub_eq_zero] at this; exact this
  · rw [hpl]
    have hpj : ∀ j : Fin 2, sl (bitsVal b0) (bitsVal b1) j / 2 ^ t = sl pl0 pl1 j := hpl
    simp only [hpj]
    rcases (show k.val = 0 ∨ k.val = 1 by omega) with hk | hk
    · obtain ⟨σ, hσ, hP⟩ := slot_ok (c := c) hl0' hl1' w0 hp0 hs0 ha0 hc0 hl0 hr0 hv0
      refine ⟨σ, ?_, by rw [sl_zero _ _ _ hk, sl_zero _ _ _ hk, sl_zero _ _ _ hk]; exact hP⟩
      rw [sl_zero _ _ _ hk]
      rcases hσ with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨1, by rw [sl_one _ _ _ rfl]; exact h1, by rw [sl_one _ _ _ rfl]; exact h2⟩
      · refine Or.inr fun j => ?_
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj | hj
        · rw [sl_zero _ _ _ hj]; exact (Run.WalkTie.sibOf_ne pl0).symm
        · rw [sl_one _ _ _ hj]; exact h1
    · have hne : pl0 ≠ pl1 := by
        have := hrep ⟨0, by omega⟩ (by simp [hk])
        rwa [hpl, hpl, sl_zero _ _ _ rfl, sl_one _ _ _ hk] at this
      have he : e1 = 0 := by
        rcases mul_eq_zero.1 hd2 with h | h
        · exact absurd ((cast_inj (by omega) (by omega)).1 (sub_eq_zero.1 h)).symm hne
        · exact h
      obtain ⟨σ, hσ, hP⟩ := slot_ok (c := c) hl1' hl0' w1 hp1 hs1 ha1 hc1 hl1 hr1
        (hv1 (by rw [he, sub_zero]))
      refine ⟨σ, ?_, by rw [sl_one _ _ _ hk, sl_one _ _ _ hk, sl_one _ _ _ hk]; exact hP⟩
      rw [sl_one _ _ _ hk]
      rcases hσ with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨0, by rw [sl_zero _ _ _ rfl]; exact h1, by rw [sl_zero _ _ _ rfl]; exact h2⟩
      · refine Or.inr fun j => ?_
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj | hj
        · rw [sl_zero _ _ _ hj]; exact h1
        · rw [sl_one _ _ _ hj]; exact (Run.WalkTie.sibOf_ne pl1).symm

/-! ### The walk channel and one level row as a CLean circuit -/

open Air.Flat

/-- A `walk` message: one opening's state at a level (two slots, depth 3). -/
structure WMsg (F : Type) where
  cfg : Vector F 32
  b0 : Vector F 3
  b1 : Vector F 3
  lf0 : Vector F 32
  lf1 : Vector F 32
  v0 : Vector F 32
  v1 : Vector F 32
deriving ProvableStruct

/-- **The walk channel's guarantee at level t**: the positions are bits and sorted, and `WalkOK`
holds for FlashProve's vertex hash under `cfg` (`Fmt.formatHash 166 0 0 cfg (l ++ r)`). -/
def WalkG (t : ℕ) (m : WMsg (F p)) : Prop :=
  Bits m.b0 ∧ Bits m.b1 ∧ bitsVal m.b0 ≤ bitsVal m.b1 ∧
    WalkOK (vh (toBA m.cfg)) 3 t (sl (bitsVal m.b0) (bitsVal m.b1)) (sl (toBA m.lf0) (toBA m.lf1))
      (sl (toBA m.v0) (toBA m.v1))

def walkChannel (t : ℕ) : Channel (F p) WMsg where
  name := "walk" ++ toString t
  Guarantees m _ := WalkG t m

/-- A level row's cells: the pulled state, the parents' values, the sibling values, the children
as hashed, and the flags with their inverses. -/
structure LRow (F : Type) where
  w : WMsg F
  P0 : Vector F 32
  P1 : Vector F 32
  s0 : Vector F 32
  s1 : Vector F 32
  l0 : Vector F 32
  r0 : Vector F 32
  l1 : Vector F 32
  r1 : Vector F 32
  pr0 : F
  pr1 : F
  n0 : F
  n1 : F
  e1 : F
  i1 : F
deriving ProvableStruct

def placeE (b : Vector (Expression (F p)) 3) : ℕ → Expression (F p)
  | 0 => b[0] + (2 : Expression (F p)) * b[1] + (4 : Expression (F p)) * b[2]
  | 1 => b[1] + (2 : Expression (F p)) * b[2]
  | 2 => b[2]
  | _ => 0

def lowE (b : Vector (Expression (F p)) 3) : ℕ → Expression (F p)
  | 0 => b[0]
  | 1 => b[1]
  | 2 => b[2]
  | _ => 0

def rowMain (t : ℕ) (r : Var LRow (F p)) : Circuit (F p) Unit := do
  (walkChannel t).pull r.w
  assertZero ((placeE r.w.b1 t - placeE r.w.b0 t) * r.i1 - (1 - r.e1))
  assertZero ((placeE r.w.b1 t - placeE r.w.b0 t) * r.e1)
  Circuit.forEach (Vector.ofFn fun i : Fin 32 => r.e1 * (r.P1[i] - r.P0[i])) assertZero
  assertZero (r.pr0 * (r.pr0 - 1))
  assertZero (r.pr1 * (r.pr1 - 1))
  assertZero (r.pr0 * (placeE r.w.b1 t - (placeE r.w.b0 t + 1 - 2 * lowE r.w.b0 t)))
  assertZero ((placeE r.w.b1 t - (placeE r.w.b0 t + 1 - 2 * lowE r.w.b0 t)) * r.n0 - (1 - r.pr0))
  assertZero (r.pr1 * (placeE r.w.b0 t - (placeE r.w.b1 t + 1 - 2 * lowE r.w.b1 t)))
  assertZero ((placeE r.w.b0 t - (placeE r.w.b1 t + 1 - 2 * lowE r.w.b1 t)) * r.n1 - (1 - r.pr1))
  Circuit.forEach (Vector.ofFn fun i : Fin 32 => r.pr0 * (r.s0[i] - r.w.v1[i])) assertZero
  Circuit.forEach (Vector.ofFn fun i : Fin 32 => r.pr1 * (r.s1[i] - r.w.v0[i])) assertZero
  Circuit.forEach (Vector.ofFn fun i : Fin 32 =>
    r.l0[i] - (r.w.v0[i] + lowE r.w.b0 t * (r.s0[i] - r.w.v0[i]))) assertZero
  Circuit.forEach (Vector.ofFn fun i : Fin 32 =>
    r.r0[i] - (r.s0[i] + lowE r.w.b0 t * (r.w.v0[i] - r.s0[i]))) assertZero
  Circuit.forEach (Vector.ofFn fun i : Fin 32 =>
    r.l1[i] - (r.w.v1[i] + lowE r.w.b1 t * (r.s1[i] - r.w.v1[i]))) assertZero
  Circuit.forEach (Vector.ofFn fun i : Fin 32 =>
    r.r1[i] - (r.s1[i] + lowE r.w.b1 t * (r.w.v1[i] - r.s1[i]))) assertZero
  Slice.vertexChannel.pull ⟨r.w.cfg, r.l0, r.r0, r.P0⟩
  Slice.vertexChannel.pullIf (1 - r.e1) ⟨r.w.cfg, r.l1, r.r1, r.P1⟩
  (walkChannel (t + 1)).push ⟨r.w.cfg, r.w.b0, r.w.b1, r.w.lf0, r.w.lf1, r.P0, r.P1⟩

instance rowElaborated (t : ℕ) : ElaboratedCircuit (F p) LRow unit (rowMain t) := by
  elaborate_circuit

omit p_large_enough in
theorem eval_placeE (env : Environment (F p)) (b : Vector (Expression (F p)) 3) (t : ℕ) :
    Expression.eval env (placeE b t) = placeV (b.map (Expression.eval env)) t := by
  rcases t with _ | _ | _ | t <;> simp [placeE, placeV, circuit_norm]

omit p_large_enough in
theorem eval_lowE (env : Environment (F p)) (b : Vector (Expression (F p)) 3) (t : ℕ) :
    Expression.eval env (lowE b t) = lowV (b.map (Expression.eval env)) t := by
  rcases t with _ | _ | _ | t <;> simp [lowE, lowV, circuit_norm]

omit p_large_enough in
theorem flag_bool {d i e : F p} (h1 : d * i - (1 - e) = 0) (h2 : d * e = 0) :
    1 - e = 0 ∨ 1 - e = 1 := by
  by_cases hd : d = 0
  · rw [hd, zero_mul, zero_sub, neg_eq_zero] at h1; exact Or.inl h1
  · rw [(mul_eq_zero.1 h2).resolve_left hd, sub_zero]; exact Or.inr rfl

omit [Fact p.Prime] p_large_enough in
theorem mono_sl {x y : ℕ} (h : x ≤ y) : Monotone (sl x y) := by
  intro j k hjk
  have : j.val ≤ k.val := hjk
  unfold sl
  split <;> split <;> omega

/-- What an honest prover's row satisfies: the pulled state's guarantee, every constraint, and the
vertex hashes (the assumption of completeness). -/
def RowOK (t : ℕ) (r : LRow (F p)) : Prop :=
  WalkG t r.w ∧
  (placeV r.w.b1 t - placeV r.w.b0 t) * r.i1 - (1 - r.e1) = 0 ∧
  (placeV r.w.b1 t - placeV r.w.b0 t) * r.e1 = 0 ∧
  (∀ i : Fin 32, r.e1 * (r.P1[i] - r.P0[i]) = 0) ∧
  r.pr0 * (r.pr0 - 1) = 0 ∧ r.pr1 * (r.pr1 - 1) = 0 ∧
  r.pr0 * (placeV r.w.b1 t - (placeV r.w.b0 t + 1 - 2 * lowV r.w.b0 t)) = 0 ∧
  (placeV r.w.b1 t - (placeV r.w.b0 t + 1 - 2 * lowV r.w.b0 t)) * r.n0 - (1 - r.pr0) = 0 ∧
  r.pr1 * (placeV r.w.b0 t - (placeV r.w.b1 t + 1 - 2 * lowV r.w.b1 t)) = 0 ∧
  (placeV r.w.b0 t - (placeV r.w.b1 t + 1 - 2 * lowV r.w.b1 t)) * r.n1 - (1 - r.pr1) = 0 ∧
  (∀ i : Fin 32, r.pr0 * (r.s0[i] - r.w.v1[i]) = 0) ∧
  (∀ i : Fin 32, r.pr1 * (r.s1[i] - r.w.v0[i]) = 0) ∧
  (∀ i : Fin 32, r.l0[i] - (r.w.v0[i] + lowV r.w.b0 t * (r.s0[i] - r.w.v0[i])) = 0) ∧
  (∀ i : Fin 32, r.r0[i] - (r.s0[i] + lowV r.w.b0 t * (r.w.v0[i] - r.s0[i])) = 0) ∧
  (∀ i : Fin 32, r.l1[i] - (r.w.v1[i] + lowV r.w.b1 t * (r.s1[i] - r.w.v1[i])) = 0) ∧
  (∀ i : Fin 32, r.r1[i] - (r.s1[i] + lowV r.w.b1 t * (r.w.v1[i] - r.s1[i])) = 0) ∧
  Slice.VertexOK ⟨r.w.cfg, r.l0, r.r0, r.P0⟩ ∧
  (1 - r.e1 = 1 → Slice.VertexOK ⟨r.w.cfg, r.l1, r.r1, r.P1⟩)

/-- **One level row.** It pulls `walk t`, hashes through the proved `vertex` channel, and pushes
`walk (t + 1)`. Sound for any witness: every push carries a message that satisfies `WalkG (t + 1)`. -/
def row (t : ℕ) (ht : t < 3) : GeneralFormalCircuit (F p) LRow unit where
  name := "level" ++ toString t
  main := rowMain t
  elaborated := rowElaborated t
  ProverAssumptions r _ _ := RowOK t r
  Spec _ _ _ := True
  channelsWithRequirements := [(walkChannel (t + 1)).toRaw]
  requirementsChannelsLawful := by
    intro input offset
    simp only [rowMain, circuit_norm, seval]
    intro env h
    exact flag_bool h.1 h.2.1
  soundness := by
    circuit_proof_start [rowMain, Slice.vertexChannel, walkChannel]
    obtain ⟨⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6⟩, hP0, hP1, hs0, hs1, hl0, hr0, hl1, hr1,
      hpr0, hpr1, hn0, hn1, he1, hi1⟩ := h_input
    subst hw0 hw1 hw2 hw3 hw4 hw5 hw6 hP0 hP1 hs0 hs1 hl0 hr0 hl1 hr1 hpr0 hpr1 hn0 hn1 he1 hi1
    simp only [eval_placeE, eval_lowE] at h_holds
    obtain ⟨hW, hd1, hd2, hcp, hp0, hp1, hsb0, ha0, hsb1, ha1, hc0, hc1, hl0, hr0, hl1, hr1,
      hv0, hv1⟩ := h_holds
    refine ⟨flag_bool hd1 hd2, ?_⟩
    obtain ⟨hb0, hb1, hle, hwk⟩ := hW
    refine ⟨hb0, hb1, hle, walkOK_succ _ _ ht (mono_sl hle) hwk ?_⟩
    exact levelRel_two (s0 := input_var_s0.map (Expression.eval env))
      (s1 := input_var_s1.map (Expression.eval env)) ht hb0 hb1 (sub_eq_zero.1 hd1) hd2
      (fun i => by simpa using hcp i) hp0 hp1 hsb0 (sub_eq_zero.1 ha0) hsb1 (sub_eq_zero.1 ha1)
      (fun i => by simpa using hc0 i) (fun i => by simpa using hc1 i)
      (fun i => by simpa [sub_eq_zero] using hl0 i) (fun i => by simpa [sub_eq_zero] using hr0 i)
      (fun i => by simpa [sub_eq_zero] using hl1 i) (fun i => by simpa [sub_eq_zero] using hr1 i)
      hv0.2.2.2.2 (fun h => (hv1 h).2.2.2.2)
  completeness := by
    circuit_proof_start [rowMain, Slice.vertexChannel, walkChannel]
    obtain ⟨⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6⟩, hP0, hP1, hs0, hs1, hl0, hr0, hl1, hr1,
      hpr0, hpr1, hn0, hn1, he1, hi1⟩ := h_input
    subst hw0 hw1 hw2 hw3 hw4 hw5 hw6 hP0 hP1 hs0 hs1 hl0 hr0 hl1 hr1 hpr0 hpr1 hn0 hn1 he1 hi1
    simp only [eval_placeE, eval_lowE]
    simpa [RowOK, Vector.getElem_map] using h_assumptions

end FlashVerify.Merkle.Proto
