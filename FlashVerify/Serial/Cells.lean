import FlashVerify.Serial.Base
import FlashVerify.Compose.StateBytes

/-!
# A serialized value as field cells, one to one with no range condition (4.7)

`Ser.enc` gives unbounded numbers (a `UInt64` word is already above `P`). The cell form writes each
number as its base-2³² limbs, each plus one, then a `0` that ends the number: every cell is at most
2³² < `P`, and the terminator makes the form prefix-free. So `cellsOf` is injective on **every**
value; a side log can hold any state.

* `limbs`, `natCells`, `natCells_append_inj` (prefix-free), `flatCells_inj`;
* `cellsOf : α → List (F P)` for `[Ser α]`, **`cellsOf_inj`**.
-/

namespace FlashVerify.Serial
open FlashVerify.Pilot
open FlashVerify.Contract

/-- Base-2³² limbs, least significant first; `[]` for `0`. -/
def limbs (n : ℕ) : List ℕ :=
  if n = 0 then [] else n % 2 ^ 32 :: limbs (n / 2 ^ 32)
termination_by n
decreasing_by omega

theorem limbs_lt (n : ℕ) : ∀ x ∈ limbs n, x < 2 ^ 32 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    rw [limbs] at hx
    split at hx
    · simp at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.mod_lt _ (by norm_num)
      · exact ih _ (by omega) x hx

/-- The limbs give the number back. -/
def ofLimbs : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 2 ^ 32 * ofLimbs l

theorem ofLimbs_limbs (n : ℕ) : ofLimbs (limbs n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [limbs]
    split
    · simp [ofLimbs, *]
    · simp only [ofLimbs]
      rw [ih _ (by omega)]
      omega

/-- One number's cells: limbs plus one, then the terminator `0`. -/
def natCells (n : ℕ) : List ℕ := (limbs n).map (· + 1) ++ [0]

theorem natCells_le (n : ℕ) : ∀ x ∈ natCells n, x ≤ 2 ^ 32 := by
  intro x hx
  simp only [natCells, List.mem_append, List.mem_map, List.mem_singleton] at hx
  rcases hx with ⟨y, hy, rfl⟩ | rfl
  · have := limbs_lt n y hy; omega
  · omega

/-- Lists of positive numbers followed by a `0`: prefix-free. -/
theorem pos_term_inj : ∀ (a b : List ℕ) (r q : List ℕ), (∀ x ∈ a, 0 < x) → (∀ x ∈ b, 0 < x) →
    a ++ 0 :: r = b ++ 0 :: q → a = b ∧ r = q
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: b, _, _, _, hb, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (Nat.ne_of_gt (hb y (by simp)))
  | x :: a, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (Nat.ne_of_gt (ha x (by simp)))
  | x :: a, y :: b, r, q, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e, h⟩ := h
    have := pos_term_inj a b r q (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) h
    exact ⟨by rw [e, this.1], this.2⟩

theorem natCells_append_inj {m n : ℕ} {r q : List ℕ} (h : natCells m ++ r = natCells n ++ q) :
    m = n ∧ r = q := by
  simp only [natCells, List.append_assoc, List.singleton_append] at h
  obtain ⟨e, hr⟩ := pos_term_inj _ _ r q (by simp) (by simp) h
  refine ⟨?_, hr⟩
  have e' : limbs m = limbs n := List.map_injective_iff.2 (fun a b h => by simpa using h) e
  rw [← ofLimbs_limbs m, ← ofLimbs_limbs n, e']

/-- Many numbers' cells, one to one. -/
theorem flatCells_inj : ∀ (l l' : List ℕ), l.flatMap natCells = l'.flatMap natCells → l = l'
  | [], [], _ => rfl
  | [], n :: _, h => by simp [natCells] at h
  | n :: _, [], h => by simp [natCells] at h
  | m :: l, n :: l', h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨e, h'⟩ := natCells_append_inj h
    rw [e, flatCells_inj l l' h']

theorem two32_lt_P : 2 ^ 32 < P := by
  show 2 ^ 32 < Code.pGold
  rw [Code.pGold_eq]; norm_num

/-- **A value as field cells**: its serialization, each number as `natCells`. -/
def cellsOf {α : Type} [Ser α] (a : α) : List (F P) :=
  ((Ser.enc a).flatMap natCells).map fun n => (n : F P)

theorem cast_small {a b : ℕ} (ha : a ≤ 2 ^ 32) (hb : b ≤ 2 ^ 32) (h : (a : F P) = (b : F P)) :
    a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (by have := two32_lt_P; omega),
    ZMod.val_natCast_of_lt (by have := two32_lt_P; omega)] at this

theorem cast_small_inj : ∀ (l l' : List ℕ), (∀ x ∈ l, x ≤ 2 ^ 32) → (∀ x ∈ l', x ≤ 2 ^ 32) →
    l.map (fun n => (n : F P)) = l'.map (fun n => (n : F P)) → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l, b :: l', hl, hl', h => by
    have hc : ((a : F P) :: l.map (fun n => (n : F P))) = ((b : F P) :: l'.map (fun n => (n : F P))) := h
    obtain ⟨h1, h2⟩ := List.cons.inj hc
    rw [cast_small (hl a (by simp)) (hl' b (by simp)) h1,
      cast_small_inj l l' (fun x hx => hl x (by simp [hx])) (fun x hx => hl' x (by simp [hx])) h2]

theorem flatCells_le (l : List ℕ) : ∀ x ∈ l.flatMap natCells, x ≤ 2 ^ 32 := by
  intro x hx
  obtain ⟨n, _, hn⟩ := List.mem_flatMap.1 hx
  exact natCells_le n x hn

/-- **The cell form is one to one** on every value. -/
theorem cellsOf_inj {α : Type} [Ser α] : Function.Injective (cellsOf (α := α)) := by
  intro a b h
  exact Ser.enc_inj (flatCells_inj _ _ (cast_small_inj _ _ (flatCells_le _) (flatCells_le _) h))

end FlashVerify.Serial
