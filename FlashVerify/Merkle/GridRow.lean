/-
FlashVerify/Merkle/GridRow.lean: the level row of the ancestor grid for any number N of slots and
any depth a (docs/merkle-design.md, sections 2 and 5). Proto.lean has it for N = 2, a = 3.

Positions are a bits per slot, low first. At level t the place of slot k is its bits from t up; the
low bit of the place is bit t. The row, per slot k:
- equality flag `e k` with the previous slot's place (an IsZero pair; `e 0 = 0`), and copies
  `e k (P k - P (k-1)) = 0`;
- a selector `sel k j` (bits) for a slot j that holds the sibling's place, with the sibling value
  `s k = v j` where selected, and inverses `n k j` showing that no slot holds the sibling when none
  is selected;
- the children `l k`, `r k` from the value and the sibling by the low bit, and a pull of the proved
  `vertex` channel for the first slot of each place (`pullIf (1 - e k)`).
The row's sibling search costs N² cells (`sel`, `n`); see section 5 for the sorted-neighbour form.

This file: the values (`plN`, `plF`, bit facts) and `levelRel_gen`: the evaluated constraints give
`LevelRel` (Grid.lean), so `walkOK_succ` carries the walk channel's guarantee one level up.
-/
import FlashVerify.Merkle.Proto

namespace FlashVerify.Merkle

/-- A sum of expressions (as `FlashVerify/Field/DotConst.lean`'s `exprSum`, over any prime). -/
def exprSumL {p : ℕ} : List (Expression (F p)) → Expression (F p)
  | [] => 0
  | x :: l => x + exprSumL l

theorem eval_exprSumL {p : ℕ} [Fact p.Prime] (env : Environment (F p)) :
    ∀ l : List (Expression (F p)), Expression.eval env (exprSumL l) = (l.map (Expression.eval env)).sum
  | [] => by simp [exprSumL, circuit_norm]
  | x :: l => by simp [exprSumL, circuit_norm, eval_exprSumL env l]

end FlashVerify.Merkle

namespace FlashVerify.Merkle.GridRow
open FlashVerify.Merkle FlashVerify.Bytes Octopus Proto

variable {p : ℕ} [Fact p.Prime]

/-! ### Places from bits -/

section
variable {a : ℕ}

/-- `plN b n t`: the number spelled by the n bits of b from bit t up (low first). -/
def plN (b : Vector (F p) a) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, t => (if h : t < a then b[t].val else 0) + 2 * plN b n (t + 1)

/-- The same in the field. -/
def plF (b : Vector (F p) a) : ℕ → ℕ → F p
  | 0, _ => 0
  | n + 1, t => (if h : t < a then b[t] else 0) + 2 * plF b n (t + 1)

/-- a field elements that are bits. -/
def BitsN (b : Vector (F p) a) : Prop := ∀ i : Fin a, b[i] = 0 ∨ b[i] = 1

/-- The position spelled by the bits. -/
def posN (b : Vector (F p) a) : ℕ := plN b a 0

theorem bitsN_val {b : Vector (F p) a} (hb : BitsN b) {t : ℕ} (ht : t < a) :
    b[t].val = 0 ∨ b[t].val = 1 := bit_val (hb ⟨t, ht⟩)

theorem plF_eq {b : Vector (F p) a} (hb : BitsN b) :
    ∀ n t, plF b n t = ((plN b n t : ℕ) : F p)
  | 0, _ => by simp [plF, plN]
  | n + 1, t => by
    simp only [plF, plN]
    rw [plF_eq hb n (t + 1)]
    by_cases ht : t < a
    · have hc : b[t] = ((b[t].val : ℕ) : F p) := bit_cast (by simpa using hb ⟨t, ht⟩)
      rw [dif_pos ht, dif_pos ht]
      nth_rewrite 1 [hc]
      push_cast; ring
    · rw [dif_neg ht, dif_neg ht]; push_cast; ring

theorem plN_lt {b : Vector (F p) a} (hb : BitsN b) : ∀ n t, plN b n t < 2 ^ n
  | 0, _ => by simp [plN]
  | n + 1, t => by
    have ih := plN_lt hb n (t + 1)
    have h1 : (if h : t < a then b[t].val else 0) ≤ 1 := by
      split
      · rename_i ht; rcases bitsN_val hb ht with h | h <;> omega
      · omega
    simp only [plN, pow_succ]
    omega

theorem plN_div {b : Vector (F p) a} (hb : BitsN b) {t : ℕ} (ht : t < a) (n : ℕ) :
    plN b (n + 1) t / 2 = plN b n (t + 1) ∧ plN b (n + 1) t % 2 = b[t].val := by
  simp only [plN, dif_pos ht]
  rcases bitsN_val hb ht with h | h <;> rw [h] <;> omega

/-- The place at level t is the position divided by 2^t. -/
theorem plN_sub {b : Vector (F p) a} (hb : BitsN b) :
    ∀ t, t ≤ a → plN b (a - t) t = posN b / 2 ^ t
  | 0, _ => by simp [posN]
  | t + 1, ht => by
    have ih := plN_sub hb t (by omega)
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← ih,
      show a - t = (a - (t + 1)) + 1 by omega, (plN_div hb (by omega) _).1]

/-- The low bit of the place at level t is bit t. -/
theorem low_eq {b : Vector (F p) a} (hb : BitsN b) {t : ℕ} (ht : t < a) :
    posN b / 2 ^ t % 2 = b[t].val := by
  rw [← plN_sub hb t ht.le, show a - t = (a - (t + 1)) + 1 by omega, (plN_div hb ht _).2]

theorem posN_lt {b : Vector (F p) a} (hb : BitsN b) : posN b < 2 ^ a := plN_lt hb a 0

end

/-- Casting is injective below p. -/
theorem castN_inj {n m : ℕ} (hn : n < p) (hm : m < p) : ((n : ℕ) : F p) = (m : F p) ↔ n = m := by
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this
  · rintro rfl; rfl

/-! ### The level row on values -/

/-- The previous slot. -/
def prev {N : ℕ} (k : Fin N) : Fin N := ⟨k.val - 1, by omega⟩

/-- The parent of a first slot of a place, from its value, its sibling value and the low bit. -/
theorem lone_of {c : ByteArray} {pl : ℕ} {v s l r P : Vector (F p) 32} {low : F p}
    (hlow : low = ((pl % 2 : ℕ) : F p))
    (hl : ∀ i : Fin 32, l[i] = v[i] + low * (s[i] - v[i]))
    (hr : ∀ i : Fin 32, r[i] = s[i] + low * (v[i] - s[i]))
    (hv : toBA P = vh c (toBA l) (toBA r)) :
    toBA P = loneF (vh c) pl (toBA v) (toBA s) := by
  rw [hv]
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

/-- **The level row on values, any N.** With the places `pl k = ys k / 2^t` below 2^a < p, the
evaluated constraints of the row give `LevelRel`. -/
theorem levelRel_gen {N a t : ℕ} (hp : 2 ^ a < p) {c : ByteArray} {ys : Fin N → ℕ}
    (hpl : ∀ k, ys k / 2 ^ t < 2 ^ a)
    {v P s l r : Fin N → Vector (F p) 32} {e i : Fin N → F p} {sel n : Fin N → Fin N → F p}
    (hd1 : ∀ k : Fin N, 0 < k.val →
      (((ys k / 2 ^ t : ℕ) : F p) - ((ys (prev k) / 2 ^ t : ℕ) : F p)) * i k = 1 - e k)
    (hd2 : ∀ k : Fin N, 0 < k.val →
      (((ys k / 2 ^ t : ℕ) : F p) - ((ys (prev k) / 2 ^ t : ℕ) : F p)) * e k = 0)
    (hcp : ∀ k : Fin N, 0 < k.val → ∀ q : Fin 32, e k * ((P k)[q] - (P (prev k))[q]) = 0)
    (he0 : ∀ k : Fin N, k.val = 0 → e k = 0)
    (hsb : ∀ k j, sel k j * (sel k j - 1) = 0)
    (hsp : ∀ k j, sel k j * (((ys j / 2 ^ t : ℕ) : F p) - ((sibOf (ys k / 2 ^ t) : ℕ) : F p)) = 0)
    (hsv : ∀ k j (q : Fin 32), sel k j * ((s k)[q] - (v j)[q]) = 0)
    (hn : ∀ k j, (((ys j / 2 ^ t : ℕ) : F p) - ((sibOf (ys k / 2 ^ t) : ℕ) : F p)) * n k j =
      1 - ∑ j', sel k j')
    (hl : ∀ k (q : Fin 32), (l k)[q] = (v k)[q] + ((ys k / 2 ^ t % 2 : ℕ) : F p) * ((s k)[q] - (v k)[q]))
    (hr : ∀ k (q : Fin 32), (r k)[q] = (s k)[q] + ((ys k / 2 ^ t % 2 : ℕ) : F p) * ((v k)[q] - (s k)[q]))
    (hv : ∀ k, 1 - e k = 1 → toBA (P k) = vh c (toBA (l k)) (toBA (r k))) :
    LevelRel (vh c) t ys (fun k => toBA (v k)) (fun k => toBA (P k)) := by
  have hsib : ∀ k, sibOf (ys k / 2 ^ t) < p := fun k => by
    have h1 := hpl k
    generalize ys k / 2 ^ t = x at h1 ⊢
    have h2 : sibOf x ≤ x + 1 := by unfold sibOf; split <;> omega
    omega
  have hplp : ∀ k, ys k / 2 ^ t < p := fun k => lt_trans (hpl k) hp
  refine ⟨fun j k hjk heq => ?_, fun k hrep => ?_⟩
  · have hk : 0 < k.val := by omega
    have hj : prev k = j := Fin.ext (by simp [prev]; omega)
    have h1 := hd1 k hk
    rw [hj, heq, sub_self, zero_mul, eq_comm, sub_eq_zero] at h1
    refine congrArg toBA (vec_ext fun q => ?_)
    have := hcp k hk q
    rw [← h1, one_mul, sub_eq_zero, hj] at this
    exact this
  · -- a first slot: no copy, the vertex pull is active
    have he : e k = 0 := by
      by_cases hk : k.val = 0
      · exact he0 k hk
      · have hne : ys (prev k) / 2 ^ t ≠ ys k / 2 ^ t :=
          hrep (prev k) (by simp [prev]; omega)
        rcases mul_eq_zero.1 (hd2 k (by omega)) with h | h
        · exact absurd ((castN_inj (hplp k) (hplp _)).1 (sub_eq_zero.1 h)).symm hne
        · exact h
    have hP := lone_of rfl (hl k) (hr k) (hv k (by rw [he, sub_zero]))
    refine ⟨toBA (s k), ?_, hP⟩
    by_cases hs : ∃ j, sel k j = 1
    · obtain ⟨j, hj⟩ := hs
      left
      refine ⟨j, ?_, congrArg toBA (vec_ext fun q => ?_)⟩
      · have := hsp k j
        rw [hj, one_mul, sub_eq_zero] at this
        exact (castN_inj (hplp j) (hsib k)).1 this
      · have := hsv k j q
        rw [hj, one_mul, sub_eq_zero] at this
        exact this
    · right
      have h0 : ∀ j, sel k j = 0 := fun j =>
        (bool_of (hsb k j)).resolve_right fun h => hs ⟨j, h⟩
      intro j hj
      have := hn k j
      rw [Finset.sum_eq_zero (fun j' _ => h0 j'), sub_zero, hj, sub_self, zero_mul] at this
      exact zero_ne_one this

/-! ### The walk channel, any N and a -/

open Air.Flat

/-- A walk message: configuration digest, each slot's position as a bits, leaf digest and value. -/
structure WMsgN (N a : ℕ) (F : Type) where
  cfg : Vector F 32
  b : ProvableVector (fields a) N F
  lf : ProvableVector (fields 32) N F
  v : ProvableVector (fields 32) N F
deriving ProvableStruct

variable {N a : ℕ}

/-- **The walk channel's guarantee at level t** (any N, a): the positions are bits and sorted, and
`WalkOK` holds for FlashProve's vertex hash under `cfg`. -/
def WalkGN (t : ℕ) (m : WMsgN N a (F p)) : Prop :=
  (∀ k : Fin N, BitsN m.b[k]) ∧ Monotone (fun k : Fin N => posN m.b[k]) ∧
    WalkOK (vh (toBA m.cfg)) a t (fun k => posN m.b[k]) (fun k => toBA m.lf[k])
      (fun k => toBA m.v[k])

def walkChannelN (N a t : ℕ) : Channel (F p) (WMsgN N a) where
  name := "walkN" ++ toString t
  Guarantees m _ := WalkGN t m

/-- A level row's cells, any N. -/
structure LRowN (N a : ℕ) (F : Type) where
  w : WMsgN N a F
  P : ProvableVector (fields 32) N F
  s : ProvableVector (fields 32) N F
  l : ProvableVector (fields 32) N F
  r : ProvableVector (fields 32) N F
  e : Vector F N
  i : Vector F N
  sel : ProvableVector (fields N) N F
  n : ProvableVector (fields N) N F
deriving ProvableStruct

/-- `plE b n t`: the place spelled by n bits from bit t up, as an expression. -/
def plE (b : Vector (Expression (F p)) a) : ℕ → ℕ → Expression (F p)
  | 0, _ => 0
  | n + 1, t => (if h : t < a then b[t] else 0) + (2 : Expression (F p)) * plE b n (t + 1)

/-- The place at level t. -/
def placeE (t : ℕ) (b : Vector (Expression (F p)) a) : Expression (F p) := plE b (a - t) t

/-- The low bit of the place at level t. -/
def lowE (t : ℕ) (b : Vector (Expression (F p)) a) : Expression (F p) :=
  if h : t < a then b[t] else 0

/-- The sibling's place at level t. -/
def sibE (t : ℕ) (b : Vector (Expression (F p)) a) : Expression (F p) :=
  placeE t b + 1 - (2 : Expression (F p)) * lowE t b

/-! ### One slot's step, as a sub-circuit -/

/-- What one slot's step reads: the configuration, whether it is the first slot, its bits and the
previous slot's, all slots' bits and values (for the sibling search), and its own cells. -/
structure SIn (N a : ℕ) (F : Type) where
  cfg : Vector F 32
  first : F
  bk : Vector F a
  bq : Vector F a
  B : ProvableVector (fields a) N F
  V : ProvableVector (fields 32) N F
  vk : Vector F 32
  Pk : Vector F 32
  Pq : Vector F 32
  sk : Vector F 32
  lk : Vector F 32
  rk : Vector F 32
  e : F
  i : F
  sel : Vector F N
  n : Vector F N
deriving ProvableStruct

/-- The pair (j, q) of a flat index below N * 32. -/
def jq (x : Fin (N * 32)) : Fin N × Fin 32 := finProdFinEquiv.symm x

def stepMain (t : ℕ) (x : Var (SIn N a) (F p)) : Circuit (F p) Unit := do
  assertZero (x.first * x.e)
  assertZero ((1 - x.first) * ((placeE t x.bk - placeE t x.bq) * x.i - (1 - x.e)))
  assertZero ((1 - x.first) * ((placeE t x.bk - placeE t x.bq) * x.e))
  Circuit.forEach (Vector.ofFn fun q : Fin 32 => x.e * (x.Pk[q] - x.Pq[q])) assertZero
  Circuit.forEach (Vector.ofFn fun j : Fin N => x.sel[j] * (x.sel[j] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun j : Fin N => x.sel[j] * (placeE t x.B[j] - sibE t x.bk))
    assertZero
  Circuit.forEach (Vector.ofFn fun j : Fin N => (placeE t x.B[j] - sibE t x.bk) * x.n[j] -
    (1 - exprSumL (List.ofFn fun j' : Fin N => x.sel[j']))) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * 32) =>
    x.sel[(jq y).1] * (x.sk[(jq y).2] - x.V[(jq y).1][(jq y).2])) assertZero
  Circuit.forEach (Vector.ofFn fun q : Fin 32 =>
    x.lk[q] - (x.vk[q] + lowE t x.bk * (x.sk[q] - x.vk[q]))) assertZero
  Circuit.forEach (Vector.ofFn fun q : Fin 32 =>
    x.rk[q] - (x.sk[q] + lowE t x.bk * (x.vk[q] - x.sk[q]))) assertZero
  Slice.vertexChannel.pullIf (1 - x.e) ⟨x.cfg, x.lk, x.rk, x.Pk⟩

instance stepElaborated (t : ℕ) : ElaboratedCircuit (F p) (SIn N a) unit (stepMain t) := by
  elaborate_circuit

/-- The low bit at level t, in the field. -/
def lowV (t : ℕ) (b : Vector (F p) a) : F p := if h : t < a then b[t] else 0

/-- The sibling's place at level t, in the field. -/
def sibV (t : ℕ) (b : Vector (F p) a) : F p := plF b (a - t) t + 1 - 2 * lowV t b

theorem eval_plE (env : Environment (F p)) (b : Vector (Expression (F p)) a) :
    ∀ n t, Expression.eval env (plE b n t) = plF (b.map (Expression.eval env)) n t
  | 0, _ => by simp [plE, plF, circuit_norm]
  | n + 1, t => by
    simp only [plE, plF]
    rw [← eval_plE env b n (t + 1)]
    by_cases ht : t < a
    · simp [ht, circuit_norm]
    · simp [ht, circuit_norm]

theorem eval_placeE (env : Environment (F p)) (t : ℕ) (b : Vector (Expression (F p)) a) :
    Expression.eval env (placeE t b) = plF (b.map (Expression.eval env)) (a - t) t :=
  eval_plE env b _ _

theorem eval_lowE (env : Environment (F p)) (t : ℕ) (b : Vector (Expression (F p)) a) :
    Expression.eval env (lowE t b) = lowV t (b.map (Expression.eval env)) := by
  unfold lowE lowV
  by_cases ht : t < a
  · simp [ht]
  · simp [ht, circuit_norm]

theorem eval_sibE (env : Environment (F p)) (t : ℕ) (b : Vector (Expression (F p)) a) :
    Expression.eval env (sibE t b) = sibV t (b.map (Expression.eval env)) := by
  simp only [sibE, sibV, circuit_norm, eval_placeE, eval_lowE]

/-- What one slot's step gives (and what an honest prover's step satisfies): its constraints, on
values, and the vertex hash of the first slot of a place. -/
def StepOK (t : ℕ) (x : SIn N a (F p)) : Prop :=
  x.first * x.e = 0 ∧
  (1 - x.first) * ((plF x.bk (a - t) t - plF x.bq (a - t) t) * x.i - (1 - x.e)) = 0 ∧
  (1 - x.first) * ((plF x.bk (a - t) t - plF x.bq (a - t) t) * x.e) = 0 ∧
  (∀ q : Fin 32, x.e * (x.Pk[q] - x.Pq[q]) = 0) ∧
  (∀ j : Fin N, x.sel[j] * (x.sel[j] - 1) = 0) ∧
  (∀ j : Fin N, x.sel[j] * (plF x.B[j] (a - t) t - sibV t x.bk) = 0) ∧
  (∀ j : Fin N, (plF x.B[j] (a - t) t - sibV t x.bk) * x.n[j] - (1 - ∑ j' : Fin N, x.sel[j']) = 0) ∧
  (∀ y : Fin (N * 32), x.sel[(jq y).1] * (x.sk[(jq y).2] - x.V[(jq y).1][(jq y).2]) = 0) ∧
  (∀ q : Fin 32, x.lk[q] - (x.vk[q] + lowV t x.bk * (x.sk[q] - x.vk[q])) = 0) ∧
  (∀ q : Fin 32, x.rk[q] - (x.sk[q] + lowV t x.bk * (x.vk[q] - x.sk[q])) = 0) ∧
  (1 - x.e = 1 → Slice.VertexOK ⟨x.cfg, x.lk, x.rk, x.Pk⟩)

theorem flag_step {f e d i : F p} (h0 : f * e = 0) (h1 : (1 - f) * (d * i - (1 - e)) = 0)
    (h2 : (1 - f) * (d * e) = 0) : 1 - e = 0 ∨ 1 - e = 1 := by
  rcases mul_eq_zero.1 h0 with hf | he
  · rw [hf, sub_zero, one_mul] at h1 h2
    exact flag_bool h1 h2
  · right; rw [he, sub_zero]

variable [p_large_enough : Fact (p > 2^16 + 2^8)]

/-- **One slot's step.** Sound for any witness: its constraints and, for a first slot, the vertex
hash (`StepOK`). -/
def step (t : ℕ) : GeneralFormalCircuit (F p) (SIn N a) unit where
  name := "step"
  main := stepMain t
  elaborated := stepElaborated t
  ProverAssumptions x _ _ := StepOK t x
  Spec x _ _ := StepOK t x
  channelsWithRequirements := []
  requirementsChannelsLawful := by
    intro input offset
    simp only [stepMain, circuit_norm, seval]
    intro env h
    exact flag_step h.1 h.2.1 h.2.2.1
  soundness := by
    circuit_proof_start [stepMain, Slice.vertexChannel]
    obtain ⟨hcfg, hf, hbk, hbq, hB, hV, hvk, hPk, hPq, hsk, hlk, hrk, he, hi, hsel, hn⟩ := h_input
    subst hcfg hf hbk hbq hB hV hvk hPk hPq hsk hlk hrk he hi hsel hn
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h_holds
    have eB : ∀ (j : ℕ) (hj : j < N),
        (eval env input_var_B)[j] = input_var_B[j].map (Expression.eval env) :=
      fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    have eV : ∀ (j : ℕ) (hj : j < N),
        (eval env input_var_V)[j] = input_var_V[j].map (Expression.eval env) :=
      fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    simp only [eval_placeE, eval_lowE, eval_sibE, eval_exprSumL, List.map_ofFn, List.sum_ofFn]
      at h1 h2 h5 h6 h8 h9
    refine ⟨?_, flag_step h0 h1 h2⟩
    refine ⟨h0, h1, h2, fun q => by simpa using h3 q, fun j => by simpa using h4 j,
      fun j => by simpa [eB] using h5 j, fun j => by simpa [eB] using h6 j,
      fun y => by simpa [eV] using h7 y, fun q => by simpa using h8 q, fun q => by simpa using h9 q,
      h10⟩
  completeness := by
    circuit_proof_start [stepMain, Slice.vertexChannel]
    obtain ⟨hcfg, hf, hbk, hbq, hB, hV, hvk, hPk, hPq, hsk, hlk, hrk, he, hi, hsel, hn⟩ := h_input
    subst hcfg hf hbk hbq hB hV hvk hPk hPq hsk hlk hrk he hi hsel hn
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h_assumptions
    have eB : ∀ (j : ℕ) (hj : j < N),
        (eval env.toEnvironment input_var_B)[j] = input_var_B[j].map (Expression.eval env.toEnvironment) :=
      fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    have eV : ∀ (j : ℕ) (hj : j < N),
        (eval env.toEnvironment input_var_V)[j] = input_var_V[j].map (Expression.eval env.toEnvironment) :=
      fun j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    simp only [eval_placeE, eval_lowE, eval_sibE, eval_exprSumL, List.map_ofFn, List.sum_ofFn]
    refine ⟨h0, h1, h2, fun q => by simpa using h3 q, fun j => by simpa using h4 j,
      fun j => by simpa [eB] using h5 j, fun j => by simpa [eB] using h6 j,
      fun y => by simpa [eV] using h7 y, fun q => by simpa using h8 q, fun q => by simpa using h9 q,
      h10⟩

/-! ### The level row, any N and a -/

/-- Slot k's step input, from the row's cells. -/
def stepIn {F : Type} [Zero F] [One F] (r : LRowN N a F) (k : Fin N) : SIn N a F :=
  ⟨r.w.cfg, if k.val = 0 then 1 else 0, r.w.b[k], r.w.b[prev k], r.w.b, r.w.v, r.w.v[k], r.P[k],
    r.P[prev k], r.s[k], r.l[k], r.r[k], r.e[k], r.i[k], r.sel[k], r.n[k]⟩

omit p_large_enough in
theorem eval_stepIn (env : Environment (F p)) (r : Var (LRowN N a) (F p)) (k : Fin N) :
    ProvableStruct.eval env (stepIn r k) = stepIn (ProvableStruct.eval env r) k := by
  obtain ⟨⟨cfg, b, lf, v⟩, P, s, l, r, e, i, sel, n⟩ := r
  by_cases hk : k.val = 0
  · simp [stepIn, hk, circuit_norm, eval_vector]
  · simp [stepIn, hk, circuit_norm, eval_vector]

omit p_large_enough in
/-- **The level row on values, any N.** The pulled guarantee at level t and every slot's step give
the pushed guarantee at level t + 1. -/
theorem rowSound {t : ℕ} (ht : t < a) (hp : 2 ^ a < p) (x : LRowN N a (F p))
    (hw : WalkGN t x.w) (hs : ∀ k, StepOK t (stepIn x k)) :
    WalkGN (t + 1) (⟨x.w.cfg, x.w.b, x.w.lf, x.P⟩ : WMsgN N a (F p)) := by
  obtain ⟨hb, hm, hwk⟩ := hw
  refine ⟨hb, hm, walkOK_succ _ _ ht hm hwk ?_⟩
  have hpl : ∀ k : Fin N, posN x.w.b[k] / 2 ^ t < 2 ^ a := fun k =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (posN_lt (hb k))
  have hplace : ∀ k : Fin N, plF x.w.b[k] (a - t) t = ((posN x.w.b[k] / 2 ^ t : ℕ) : F p) :=
    fun k => by rw [plF_eq (hb k), plN_sub (hb k) t ht.le]
  have hlow : ∀ k : Fin N, lowV t x.w.b[k] = ((posN x.w.b[k] / 2 ^ t % 2 : ℕ) : F p) := fun k => by
    unfold lowV; rw [dif_pos ht, low_eq (hb k) ht]; exact bit_cast (by simpa using hb k ⟨t, ht⟩)
  have hsibV : ∀ k : Fin N, sibV t x.w.b[k] = ((sibOf (posN x.w.b[k] / 2 ^ t) : ℕ) : F p) :=
    fun k => by unfold sibV; rw [hplace, hlow, sib_cast]
  have hS : ∀ k : Fin N, StepOK t (stepIn x k) := hs
  refine levelRel_gen (s := fun k => x.s[k]) (l := fun k => x.l[k]) (r := fun k => x.r[k])
    (e := fun k => x.e[k]) (i := fun k => x.i[k]) (sel := fun k j => x.sel[k][j])
    (n := fun k j => x.n[k][j]) hp hpl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨-, h1, -⟩ := hS k
    have hk0 : ¬ k.val = 0 := by omega
    simp only [stepIn, hk0, if_false, sub_zero, one_mul] at h1
    rw [hplace, hplace] at h1
    exact sub_eq_zero.1 h1
  · intro k hk
    obtain ⟨-, -, h2, -⟩ := hS k
    have hk0 : ¬ k.val = 0 := by omega
    simp only [stepIn, hk0, if_false, sub_zero, one_mul] at h2
    rw [hplace, hplace] at h2
    exact h2
  · intro k _ q
    exact (hS k).2.2.2.1 q
  · intro k hk
    have h0 := (hS k).1
    simp only [stepIn, hk, if_true, one_mul] at h0
    exact h0
  · intro k j
    exact (hS k).2.2.2.2.1 j
  · intro k j
    have h := (hS k).2.2.2.2.2.1 j
    simp only [stepIn] at h
    rw [hplace, hsibV] at h
    exact h
  · intro k j q
    have h := (hS k).2.2.2.2.2.2.2.1 (finProdFinEquiv (j, q))
    simp only [stepIn, jq, Equiv.symm_apply_apply] at h
    exact h
  · intro k j
    have h := (hS k).2.2.2.2.2.2.1 j
    simp only [stepIn] at h
    rw [hplace, hsibV] at h
    exact sub_eq_zero.1 h
  · intro k q
    have h := (hS k).2.2.2.2.2.2.2.2.1 q
    simp only [stepIn] at h
    rw [hlow] at h
    exact sub_eq_zero.1 h
  · intro k q
    have h := (hS k).2.2.2.2.2.2.2.2.2.1 q
    simp only [stepIn] at h
    rw [hlow] at h
    exact sub_eq_zero.1 h
  · intro k hk
    exact ((hS k).2.2.2.2.2.2.2.2.2.2 hk).2.2.2.2

variable [NeZero N]

def rowMainN (t : ℕ) (r : Var (LRowN N a) (F p)) : Circuit (F p) Unit := do
  (walkChannelN N a t).pull r.w
  Circuit.forEach (Vector.finRange N) fun k => step t (stepIn r k)
  (walkChannelN N a (t + 1)).push ⟨r.w.cfg, r.w.b, r.w.lf, r.P⟩

instance rowElaboratedN (t : ℕ) : ElaboratedCircuit (F p) (LRowN N a) unit (rowMainN t) := by
  elaborate_circuit

/-- **The level row, any N and a.** It pulls `walk t`, runs each slot's step (with the vertex
hashes), and pushes `walk (t + 1)`. Sound for any witness. -/
def rowN (t : ℕ) (ht : t < a) (hp : 2 ^ a < p) : GeneralFormalCircuit (F p) (LRowN N a) unit where
  name := "levelN" ++ toString t
  main := rowMainN t
  elaborated := rowElaboratedN t
  ProverAssumptions x _ _ := WalkGN t x.w ∧ ∀ k, StepOK t (stepIn x k)
  Spec _ _ _ := True
  channelsWithRequirements := [(walkChannelN N a (t + 1)).toRaw]
  soundness := by
    circuit_proof_start [rowMainN, step, walkChannelN]
    obtain ⟨⟨hc, hb, hlf, hv⟩, hP, hs, hl, hr, he, hi, hsel, hn⟩ := h_input
    subst hc hb hlf hv hP hs hl hr he hi hsel hn
    obtain ⟨hW, hS⟩ := h_holds
    have h2 := rowSound (x := ProvableStruct.eval env
      (⟨⟨input_var_w_cfg, input_var_w_b, input_var_w_lf, input_var_w_v⟩, input_var_P, input_var_s,
        input_var_l, input_var_r, input_var_e, input_var_i, input_var_sel, input_var_n⟩ :
        Var (LRowN N a) (F p))) ht hp (by simpa [circuit_norm] using hW)
      (fun k => by rw [← eval_stepIn]; simpa only [Fin.eta] using hS k)
    simpa [circuit_norm] using h2
  completeness := by
    circuit_proof_start [rowMainN, step, walkChannelN]
    obtain ⟨⟨hc, hb, hlf, hv⟩, hP, hs, hl, hr, he, hi, hsel, hn⟩ := h_input
    subst hc hb hlf hv hP hs hl hr he hi hsel hn
    obtain ⟨hW, hS⟩ := h_assumptions
    refine ⟨hW, fun k => ?_⟩
    rw [Fin.eta, eval_stepIn]
    simpa [circuit_norm] using hS k

/-! ### The slot row, any N and a -/

/-- The pair (k, i) of a flat index below N * m. -/
def jqm (m : ℕ) (y : Fin (N * m)) : Fin N × Fin m := finProdFinEquiv.symm y

/-- The slot row's cells: configuration, positions as bits, leaf digests, the bits of each
position's difference to the previous one, the equality flags with their inverses. -/
structure SRowN (N a : ℕ) (F : Type) where
  cfg : Vector F 32
  b : ProvableVector (fields a) N F
  lf : ProvableVector (fields 32) N F
  c : ProvableVector (fields a) N F
  e : Vector F N
  i : Vector F N
deriving ProvableStruct

def slotMainN (r : Var (SRowN N a) (F p)) : Circuit (F p) Unit := do
  Circuit.forEach (Vector.ofFn fun y : Fin (N * a) =>
    r.b[(jqm a y).1][(jqm a y).2] * (r.b[(jqm a y).1][(jqm a y).2] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * a) =>
    r.c[(jqm a y).1][(jqm a y).2] * (r.c[(jqm a y).1][(jqm a y).2] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin N => if k.val = 0 then 0 else
    placeE 0 r.b[k] - placeE 0 r.b[prev k] - placeE 0 r.c[k]) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin N => if k.val = 0 then 0 else
    (placeE 0 r.b[k] - placeE 0 r.b[prev k]) * r.i[k] - (1 - r.e[k])) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * 32) => if (jqm 32 y).1.val = 0 then 0 else
    r.e[(jqm 32 y).1] * (r.lf[(jqm 32 y).1][(jqm 32 y).2] - r.lf[prev (jqm 32 y).1][(jqm 32 y).2]))
    assertZero
  (walkChannelN N a 0).push ⟨r.cfg, r.b, r.lf, r.lf⟩

instance slotElaboratedN : ElaboratedCircuit (F p) (SRowN N a) unit slotMainN := by
  elaborate_circuit

/-- What an honest prover's slot row satisfies: every constraint, on values. -/
def SlotOKN (r : SRowN N a (F p)) : Prop :=
  (∀ y : Fin (N * a), r.b[(jqm a y).1][(jqm a y).2] * (r.b[(jqm a y).1][(jqm a y).2] - 1) = 0) ∧
  (∀ y : Fin (N * a), r.c[(jqm a y).1][(jqm a y).2] * (r.c[(jqm a y).1][(jqm a y).2] - 1) = 0) ∧
  (∀ k : Fin N, 0 < k.val →
    plF r.b[k] (a - 0) 0 - plF r.b[prev k] (a - 0) 0 - plF r.c[k] (a - 0) 0 = 0) ∧
  (∀ k : Fin N, 0 < k.val →
    (plF r.b[k] (a - 0) 0 - plF r.b[prev k] (a - 0) 0) * r.i[k] - (1 - r.e[k]) = 0) ∧
  ∀ k : Fin N, 0 < k.val → ∀ q : Fin 32, r.e[k] * (r.lf[k][q] - r.lf[prev k][q]) = 0

omit [Fact p.Prime] [NeZero N] in
/-- Sorted from neighbours. -/
theorem mono_of_prev {ys : Fin N → ℕ} (h : ∀ k : Fin N, 0 < k.val → ys (prev k) ≤ ys k) :
    Monotone ys := by
  have : ∀ (d : ℕ) (j k : Fin N), k.val = j.val + d → ys j ≤ ys k := by
    intro d
    induction d with
    | zero => intro j k hk; rw [show k = j from Fin.ext (by omega)]
    | succ d ih =>
      intro j k hk
      have h1 := h k (by omega)
      have h2 := ih j (prev k) (by simp [prev]; omega)
      omega
  intro j k hjk
  exact this (k.val - j.val) j k (by have : j.val ≤ k.val := hjk; omega)

omit p_large_enough in
theorem posN_eq_cast {b : Vector (F p) a} (hb : BitsN b) :
    plF b (a - 0) 0 = ((posN b : ℕ) : F p) := by
  rw [plF_eq hb]; rfl

omit p_large_enough [NeZero N] in
/-- **The slot row on values, any N.** -/
theorem slotSound (hp : 2 ^ (a + 1) < p) (r : SRowN N a (F p)) (h : SlotOKN r) :
    WalkGN 0 (⟨r.cfg, r.b, r.lf, r.lf⟩ : WMsgN N a (F p)) := by
  obtain ⟨hB, hC, hd, hi, hcp⟩ := h
  have bits : ∀ (x : ProvableVector (fields a) N (F p)),
      (∀ y : Fin (N * a), x[(jqm a y).1][(jqm a y).2] * (x[(jqm a y).1][(jqm a y).2] - 1) = 0) →
      ∀ k : Fin N, BitsN x[k] := fun x hx k i => by
    have := hx (finProdFinEquiv (k, i))
    simp only [jqm, Equiv.symm_apply_apply] at this
    exact bool_of this
  have hb := bits r.b hB
  have hc := bits r.c hC
  have ha : 2 ^ a < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hp
  have hsum : ∀ k : Fin N, 0 < k.val → posN r.b[k] = posN r.b[prev k] + posN r.c[k] := by
    intro k hk
    have h := hd k hk
    rw [posN_eq_cast (hb k), posN_eq_cast (hb _), posN_eq_cast (hc k), sub_sub, sub_eq_zero,
      ← Nat.cast_add] at h
    have l1 := posN_lt (hb k)
    have l2 := posN_lt (hb (prev k))
    have l3 := posN_lt (hc k)
    have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    exact (castN_inj (by omega) (by omega)).1 h
  have hm : Monotone fun k : Fin N => posN r.b[k] :=
    mono_of_prev fun k hk => by rw [hsum k hk]; omega
  refine ⟨hb, hm, walkOK_zero _ _ _ _ fun k k' hkk => ?_⟩
  have hcopy : ∀ j k : Fin N, j.val + 1 = k.val → posN r.b[j] = posN r.b[k] →
      toBA r.lf[k] = toBA r.lf[j] := by
    intro j k hjk heq
    have hk : 0 < k.val := by omega
    have hj : prev k = j := Fin.ext (by simp [prev]; omega)
    subst hj
    have h1 := hi k hk
    rw [posN_eq_cast (hb k), posN_eq_cast (hb _), heq, sub_self, zero_mul, zero_sub,
      neg_eq_zero, sub_eq_zero] at h1
    refine congrArg toBA (vec_ext fun q => ?_)
    have := hcp k hk q
    rw [← h1, one_mul, sub_eq_zero] at this
    exact this
  have chain := copy_chain (fun k : Fin N => posN r.b[k]) (fun k => toBA r.lf[k]) hm hcopy
  rcases le_total k k' with hle | hle
  · exact (chain (k'.val - k.val) k k' (by have : k.val ≤ k'.val := hle; omega) hkk).symm
  · exact chain (k.val - k'.val) k' k (by have : k'.val ≤ k.val := hle; omega) hkk.symm

/-- **The slot row, any N and a.** Sound for any witness: its push carries `WalkGN 0`. -/
def slotN (hp : 2 ^ (a + 1) < p) : GeneralFormalCircuit (F p) (SRowN N a) unit where
  name := "slotN"
  main := slotMainN
  elaborated := slotElaboratedN
  ProverAssumptions r _ _ := SlotOKN r
  Spec _ _ _ := True
  channelsWithRequirements := [(walkChannelN N a 0).toRaw]
  soundness := by
    circuit_proof_start [slotMainN, walkChannelN]
    obtain ⟨hcfg, hb, hlf, hc, he, hi⟩ := h_input
    subst hcfg hb hlf hc he hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := h_holds
    have eV : ∀ {m : ℕ} (x : ProvableVector (fields m) N (Expression (F p))) (j : ℕ) (hj : j < N),
        (eval env x)[j] = x[j].map (Expression.eval env) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine slotSound hp ⟨input_var_cfg.map (Expression.eval env), eval env input_var_b,
      eval env input_var_lf, eval env input_var_c, input_var_e.map (Expression.eval env),
      input_var_i.map (Expression.eval env)⟩ ⟨fun y => by simpa [eV] using h1 y, fun y => by simpa [eV] using h2 y,
      fun k hk => ?_, fun k hk => ?_, fun k hk q => ?_⟩
    · have := h3 k
      simp only [show ¬ k.val = 0 by omega, circuit_norm, eval_placeE] at this
      simpa [eV] using this
    · have := h4 k
      simp only [show ¬ k.val = 0 by omega, circuit_norm, eval_placeE] at this
      simpa [eV] using this
    · have := h5 (finProdFinEquiv (k, q))
      simp only [jqm, Equiv.symm_apply_apply, Fin.eta, show ¬ k.val = 0 by omega, 
        circuit_norm] at this
      simpa [eV] using this
  completeness := by
    circuit_proof_start [slotMainN, walkChannelN]
    obtain ⟨hcfg, hb, hlf, hc, he, hi⟩ := h_input
    subst hcfg hb hlf hc he hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := h_assumptions
    have eV : ∀ {m : ℕ} (x : ProvableVector (fields m) N (Expression (F p))) (j : ℕ) (hj : j < N),
        (eval env.toEnvironment x)[j] = x[j].map (Expression.eval env.toEnvironment) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine ⟨fun y => by simpa [eV] using h1 y, fun y => by simpa [eV] using h2 y,
      fun k => ?_, fun k => ?_, fun y => ?_⟩
    · by_cases hk : k.val = 0
      · simp [hk, circuit_norm]
      · have := h3 k (by omega)
        simp only [hk, circuit_norm, eval_placeE]
        simpa [eV] using this
    · by_cases hk : k.val = 0
      · simp [hk, circuit_norm]
      · have := h4 k (by omega)
        simp only [hk, circuit_norm, eval_placeE]
        simpa [eV] using this
    · by_cases hk : (jqm 32 y).1.val = 0
      · simp [Fin.eta, hk, circuit_norm]
      · have := h5 (jqm 32 y).1 (by omega) (jqm 32 y).2
        simp only [Fin.eta, hk, circuit_norm]
        simpa [eV] using this

/-! ### The root row, any N and a -/

/-- One opening's public result: configuration digest, positions as bits, leaf digests, root. -/
structure OMsgN (N a : ℕ) (F : Type) where
  cfg : Vector F 32
  b : ProvableVector (fields a) N F
  lf : ProvableVector (fields 32) N F
  root : Vector F 32
deriving ProvableStruct

/-- The walk message at the root level that an opening result stands for: every value the root. -/
def OMsgN.toW {F : Type} (m : OMsgN N a F) : WMsgN N a F :=
  ⟨m.cfg, m.b, m.lf, Vector.replicate N m.root⟩

/-- **The open channel's guarantee**: the walk guarantee at the root level, every value the root. -/
def OpenGN (m : OMsgN N a (F p)) : Prop := WalkGN a m.toW

def openChannelN (N a : ℕ) : Channel (F p) (OMsgN N a) where
  name := "openN"
  Guarantees m _ := OpenGN m

omit p_large_enough [NeZero N] in
theorem eval_toWN (env : Environment (F p)) (m : Var (OMsgN N a) (F p)) :
    ProvableStruct.eval env m.toW = (ProvableStruct.eval env m).toW := by
  obtain ⟨cfg, b, lf, root⟩ := m
  simp [OMsgN.toW, circuit_norm, eval_vector]

def rootMainN (r : Var (OMsgN N a) (F p)) : Circuit (F p) Unit := do
  (walkChannelN N a a).pull r.toW
  (openChannelN N a).push r

instance rootElaboratedN : ElaboratedCircuit (F p) (OMsgN N a) unit rootMainN := by
  elaborate_circuit

/-- **The root row, any N and a.** It pulls `walk a` with every value the root and pushes `open`. -/
def rootRowN : GeneralFormalCircuit (F p) (OMsgN N a) unit where
  name := "rootN"
  main := rootMainN
  elaborated := rootElaboratedN
  ProverAssumptions r _ _ := OpenGN r
  Spec _ _ _ := True
  channelsWithRequirements := [(openChannelN N a).toRaw]
  soundness := by
    circuit_proof_start [rootMainN, walkChannelN, openChannelN]
    obtain ⟨hcfg, hb, hl, hr⟩ := h_input
    subst hcfg hb hl hr
    rw [eval_toWN] at h_holds
    simpa [OpenGN, circuit_norm] using h_holds
  completeness := by
    circuit_proof_start [rootMainN, walkChannelN, openChannelN]
    obtain ⟨hcfg, hb, hl, hr⟩ := h_input
    subst hcfg hb hl hr
    rw [eval_toWN]
    simpa [OpenGN, circuit_norm] using h_assumptions

omit p_large_enough in
/-- **A public opening against FlashProve's reader, any N and a.** Under `OpenGN` (what the root
row's `open` push guarantees), let `l` be the drawn positions, whose members are the slots'
positions, and `col` columns whose leaf hashes (the reader's own, at FlashProve's `formatHash`) are
the public leaf digests. Then there is a given list of `need` digests such that, wherever the bytes
read as these columns and digests, FlashProve's `Fmt.readOpening` returns these columns and salts,
that given list and the public root. -/
theorem readOpening_of_openGN {pub : OMsgN N a (F p)} (hG : OpenGN pub) (f : Fmt.Fld) (salt : ℕ)
    (sh : Fmt.Shape) (ha : sh.a = a) (start : ByteArray) (hsl : Fmt.saltLenOK salt = true)
    (l : List ℕ) (hl : ∀ x, (∃ k : Fin N, posN pub.b[k] = x) ↔ x ∈ l)
    (col : ℕ → List UInt64 × ByteArray)
    (hlf : ∀ k : Fin N,
      toBA pub.lf[k] = leafHash Fmt.formatHash sh start (posN pub.b[k]) (col (posN pub.b[k]))) :
    ∃ given : List ByteArray, given.length = need sh.a (Fmt.listOf l) ∧
      ∀ (b : ByteArray) (i next : ℕ),
        Fmt.rdOpening f salt sh (Fmt.listOf l) b i = some (((Fmt.listOf l).map col, given), next) →
        ∃ seen, Fmt.readOpening (toBA pub.cfg) f salt sh start (Fmt.listOf l) b i =
          some ⟨((Fmt.listOf l).map col).map (·.1), ((Fmt.listOf l).map col).map (·.2), given,
            toBA pub.root, seen, next⟩ := by
  subst ha
  obtain ⟨hb, hm, hw⟩ := hG
  have hxs : Fmt.listOf l = (List.ofFn fun k : Fin N => posN pub.b[k]).destutter (· ≠ ·) := by
    refine listOf_eq_of_mem (pairwise_ofFn_mono hm) fun x => ?_
    rw [List.mem_ofFn, ← hl x]
  have hlt : ∀ k : Fin N, posN pub.b[k] < 2 ^ sh.a := fun k => posN_lt (hb k)
  have := readOpeningW_of_walkOK Fmt.formatHash (toBA pub.cfg) f salt sh start hsl _
    (Nat.pos_of_ne_zero (NeZero.ne N)) hm hlt col _ _ (toBA pub.root) hw hlf
    (fun k => by simp [OMsgN.toW])
  rw [hxs]
  exact this

end FlashVerify.Merkle.GridRow
