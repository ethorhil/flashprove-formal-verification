import FlashVerify.Lane.Enc.Send

/-!
# K1-1b: the seed cut (`Spec.seeds_eq`)

`seedsMade bits n sd` cuts the drawn elements into `n` seeds of `bits + 1` elements: the first
`bits` are the point `z`, the last is the factor `beta`. At plan-fixed sizes this is pure wiring:
seed `k` is the cells `k (bits + 1) .. k (bits + 1) + bits`. No constraint is needed; the only test
is the length, which is `Counts.circuit`'s `sd = (bits + 1) · ans`.

* `cut`: the seeds at fixed places.
* `seedsMade_eq_some_iff`: `seedsMade bits n l = some seeds ↔ l.length = (bits + 1) n ∧ seeds = cut`.
* `cut_getElem`: seed `k` read off its places.
* `seeds_eq_iff`: the `Spec` field in these terms.
* `answers_iff`: `Spec.answers` = the first `need` items are answers, `an` their elements.
-/

namespace FlashVerify.Lane.Enc.Send
open OnBytes Desc.Plain

/-- The seeds at fixed places: `bits` elements of point, then the factor. -/
def cut (bits : Nat) : Nat → List E → List SampleSeed
  | 0, _ => []
  | n + 1, l => ⟨l.take bits, (l.drop bits).headD default⟩ :: cut bits n (l.drop (bits + 1))

theorem length_cut (bits n : Nat) (l : List E) : (cut bits n l).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp [cut, ih]

/-- **The seed cut, sound and complete:** `seedsMade` succeeds exactly when there are
`(bits + 1) n` elements, and its seeds are then the fixed-place `cut`. -/
theorem seedsMade_eq_some_iff (bits n : Nat) (l : List E) (seeds : List SampleSeed) :
    VerifiableInference.Desc.Own.seedsMade bits n l = some seeds ↔
      l.length = (bits + 1) * n ∧ seeds = cut bits n l := by
  induction n generalizing l seeds with
  | zero =>
    cases l <;> simp [VerifiableInference.Desc.Own.seedsMade, cut, eq_comm]
  | succ n ih =>
    simp only [VerifiableInference.Desc.Own.seedsMade]
    split
    · rename_i h
      simp only [reduceCtorEq, false_iff, not_and]
      intro hl
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      rw [Nat.mul_succ] at hl; omega
    · rename_i beta rest h
      have hd : l.drop (bits + 1) = rest := by
        rw [← List.drop_drop, h]; rfl
      have hlen : l.length = bits + 1 + rest.length := by
        have := congrArg List.length h
        simp only [List.length_drop, List.length_cons] at this
        omega
      simp only [Option.map_eq_some_iff, ih, cut, hd, h, List.headD_cons]
      constructor
      · rintro ⟨t, ⟨h1, rfl⟩, rfl⟩
        exact ⟨by rw [hlen, h1, Nat.mul_succ]; omega, rfl⟩
      · rintro ⟨h1, rfl⟩
        exact ⟨_, ⟨by rw [hlen, Nat.mul_succ] at h1; omega, rfl⟩, rfl⟩

/-- Seed `k` is read off its fixed places. -/
theorem cut_getElem (bits n : Nat) (l : List E) (k : Nat) (hk : k < n) :
    (cut bits n l)[k]'(by rw [length_cut]; exact hk) =
      ⟨(l.drop (k * (bits + 1))).take bits, (l.drop (k * (bits + 1) + bits)).headD default⟩ := by
  induction n generalizing l k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [cut]
    | succ k =>
      simp only [cut, List.getElem_cons_succ]
      rw [ih _ _ (by omega), List.drop_drop, List.drop_drop]
      congr 3 <;> ring

/-- **`Spec.seeds_eq` in fixed-place terms:** the seed cut holds exactly when the drawn elements
number `(bits + 1) · ans` (the `Counts` test) and the seeds are `cut`. -/
theorem seeds_eq_iff (S : Statement) (shapes : List OracleShape) (r₁ : Fmt.RoundView)
    (seeds : List SampleSeed) :
    VerifiableInference.Desc.Own.seedsMade (bitsOf S shapes) (answersN shapes)
        (r₁.drawn.elems.map E.ofTriple) = some seeds ↔
      r₁.drawn.elems.length = (bitsOf S shapes + 1) * answersN shapes ∧
        seeds = cut (bitsOf S shapes) (answersN shapes) (r₁.drawn.elems.map E.ofTriple) := by
  rw [seedsMade_eq_some_iff, List.length_map]

/-! ## The answers (`Spec.answers`) -/

theorem mapM_answer_iff : ∀ (vs : List Fmt.ItemValue) (an : List E),
    (vs.mapM fun
      | .answer x => some (E.ofTriple x)
      | _ => none) = some an ↔
      ∃ xs : List (UInt64 × UInt64 × UInt64), vs = xs.map .answer ∧ an = xs.map E.ofTriple
  | [], an => by simp [eq_comm]
  | v :: vs, an => by
    have ih := mapM_answer_iff vs
    cases v <;> simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, reduceCtorEq, false_and, exists_false, false_iff,
      not_exists, not_and] <;> try (intro xs h; cases xs <;> simp at h)
    rename_i x
    constructor
    · rintro ⟨_, rfl, rs, hrs, rfl⟩
      obtain ⟨xs, rfl, rfl⟩ := (ih rs).1 hrs
      exact ⟨x :: xs, rfl, rfl⟩
    · rintro ⟨xs, hv, rfl⟩
      cases xs with
      | nil => simp at hv
      | cons y xs =>
        simp only [List.map_cons, List.cons.injEq, Fmt.ItemValue.answer.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        exact ⟨_, rfl, _, (ih _).2 ⟨xs, rfl, rfl⟩, rfl⟩

/-- **`Spec.answers` in plain terms:** the first `need` items of the second round are all answers,
and `an` is their elements, in order. At plan-fixed `need` each answer is a fixed item cell. -/
theorem answers_iff (r₂ : Fmt.RoundView) (need : Nat) (an : List E) :
    answersOf { r₂ with vals := r₂.vals.take need } = some an ↔
      ∃ xs : List (UInt64 × UInt64 × UInt64), r₂.vals.take need = xs.map .answer ∧
        an = xs.map E.ofTriple :=
  mapM_answer_iff _ _

end FlashVerify.Lane.Enc.Send
