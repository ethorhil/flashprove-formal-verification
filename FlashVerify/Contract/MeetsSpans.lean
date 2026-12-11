import FlashVerify.Contract.LaneBnd

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `Meets` from per-duty span equations (ruling 166)

The plan of record for `mainB`'s join table (ruling 166, accepting the draft in
`docs/lane-notes/composition-k3-probe.md` on `composition/mainb-map`): at the run's `Q` there is
**one duty per position `1 … fin`, each spanning `k … k + 1`**, and the front ends at `k₀ = 1`. Then
`Meets` is index arithmetic, and the leaf `meets` reduces to one pair of span equations per duty,
each discharged by that duty's own `pos0`/`posM`.

This file is the generic half, provable now: `Meets.ofSpans`. The run-specific half (`joinTable`,
`meets_run`) waits until `Layout` and `Q` are on `main` (ruling 166); it will read
`joinTable y dAt := (List.range' 1 (y.total - 1)).map dAt` and apply `Meets.ofSpans dAt (y.total - 1) 1`.

**State the layer:** this is a fact about the `Meets` predicate of `LaneBnd.lean`, i.e. equations of
symbolic block indices. It proves nothing about any duty's chunks; it only says a list of duties
whose spans tile `a … a + n` one position at a time meets from `a` to `a + n`. The plan is never
evaluated: the proof is by induction on `n`.
-/

namespace FlashVerify.Contract.JoinB

variable {nP nO : ℕ} {Q : SeqSpec} {B : BFrame nP nO Q} {Fs : Facts Q}

/-- **The join table from span equations.** If the duty at each position `k` with `a ≤ k < a + n`
spans `k … k + 1`, the duties at positions `a, a + 1, …, a + n - 1`, in that order, meet from `a` to
`a + n`. -/
theorem Meets.ofSpans (dAt : ℕ → DutyAt B Fs) :
    ∀ (n a : ℕ), (∀ k, a ≤ k → k < a + n → (dAt k).k = k ∧ (dAt k).k' = k + 1) →
      Meets a ((List.range' a n).map dAt) (a + n)
  | 0, a, _ => by
    simp [Meets]
  | n + 1, a, h => by
    rw [List.range'_succ, List.map_cons]
    obtain ⟨h1, h2⟩ := h a le_rfl (by omega)
    refine ⟨h1, ?_⟩
    show Meets (dAt a).k' ((List.range' (a + 1) n).map dAt) (a + (n + 1))
    rw [h2, show a + (n + 1) = a + 1 + n by omega]
    exact Meets.ofSpans dAt n (a + 1) (fun k hk hk' => h k (by omega) (by omega))

end FlashVerify.Contract.JoinB
