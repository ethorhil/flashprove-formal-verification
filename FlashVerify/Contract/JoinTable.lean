import FlashVerify.Contract.MeetsSpans
import FlashVerify.Contract.Q

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The run's join table: `Meets.ofBreaks`, `joinTable`, `meets_run` (rulings 166, 230; Composition (4), 15 Nov 2026)

`mainStatementB_ofList` (`LaneBnd.lean`) takes `hm : Meets k₀ l Q.len`. Ruling 166 fixed the plan: the front ends at
`k₀ = 1` and the duties tile `1 … Q.len`. Ruling 230: a duty may span SEVERAL positions (Lookup's door chunk C spans
K9's batching block and `Link.runBehind`), so the table is indexed by DUTIES with breakpoints `b`, not by positions.
`Meets.ofSpans` (`MeetsSpans.lean`) is the case `b i = a + i`.

* **`Meets.ofBreaksFrom` / `Meets.ofBreaks`**: duties `i < n` with spans `b i … b (i + 1)` meet from `b 0` to `b n`.
* **`joinTable dAt n`**: the duties `0 … n - 1`, in order.
* **`meets_run`**: at the run's `Q`, breakpoints with `b 0 = 1` and `b n = y.total` give exactly `hm`.
* `meets_run_unit`: the one-position plan (`b i = 1 + i`, `n = y.total - 1`).

**Layer.** Equations of block indices only (the `Meets` predicate): nothing about any duty's chunks. The proofs are by
induction; no plan is evaluated. **First caller:** MainB's assembly (`mainStatementB_ofList`'s `hm`), not yet on main;
until then PROVED, NOT WIRED.

**Location note:** `MeetsSpans.lean:15-17` and `QBoundary.lean:30` name `MeetsSpans.lean` as the planned home of
`joinTable` / `meets_run`; they live HERE instead, so that file and its importers stay unchanged.
-/

namespace FlashVerify.Contract.JoinB

variable {nP nO : ℕ} {Q : SeqSpec} {B : BFrame nP nO Q} {Fs : Facts Q}

/-- **Duties between breakpoints meet**, from position `a` on: the duty at each `i` with `a ≤ i < a + n` spans
`b i … b (i + 1)`. -/
theorem Meets.ofBreaksFrom (dAt : ℕ → DutyAt B Fs) (b : ℕ → ℕ) :
    ∀ (n a : ℕ), (∀ i, a ≤ i → i < a + n → (dAt i).k = b i ∧ (dAt i).k' = b (i + 1)) →
      Meets (b a) ((List.range' a n).map dAt) (b (a + n))
  | 0, a, _ => by
    simp [Meets]
  | n + 1, a, h => by
    rw [List.range'_succ, List.map_cons]
    obtain ⟨h1, h2⟩ := h a le_rfl (by omega)
    refine ⟨h1, ?_⟩
    show Meets (dAt a).k' ((List.range' (a + 1) n).map dAt) (b (a + (n + 1)))
    rw [h2, show a + (n + 1) = a + 1 + n by omega]
    exact Meets.ofBreaksFrom dAt b n (a + 1) (fun i hi hi' => h i (by omega) (by omega))

/-- **`Meets.ofBreaks`** (ruling 230): duties `0 … n - 1` with spans `b i … b (i + 1)` meet from `b 0` to `b n`. -/
theorem Meets.ofBreaks (dAt : ℕ → DutyAt B Fs) (b : ℕ → ℕ) (n : ℕ)
    (h : ∀ i, i < n → (dAt i).k = b i ∧ (dAt i).k' = b (i + 1)) :
    Meets (b 0) ((List.range n).map dAt) (b n) := by
  have hm := Meets.ofBreaksFrom dAt b n 0 (fun i _ hi => h i (by omega))
  rw [Nat.zero_add, ← List.range_eq_range'] at hm
  exact hm

/-- **The join table**: the duties `0 … n - 1`, in order. -/
def joinTable (dAt : ℕ → DutyAt B Fs) (n : ℕ) : List (DutyAt B Fs) := (List.range n).map dAt

end FlashVerify.Contract.JoinB

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract
open FlashVerify.Contract.JoinB (DutyAt Meets joinTable)

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}

/-- **`meets_run`**: at the run's `Q`, duties between breakpoints from `1` to `y.total` give `mainStatementB_ofList`'s
`hm : Meets 1 l Q.len` for `l = joinTable dAt n`. -/
theorem meets_run {B : JoinB.BFrame nP nO (Q y BW inhB St)} {Fs : JoinB.Facts (Q y BW inhB St)}
    (dAt : ℕ → DutyAt B Fs) (b : ℕ → ℕ) (n : ℕ) (hb0 : b 0 = 1) (hbn : b n = y.total)
    (h : ∀ i, i < n → (dAt i).k = b i ∧ (dAt i).k' = b (i + 1)) :
    Meets 1 (joinTable dAt n) (Q y BW inhB St).len := by
  have hm := JoinB.Meets.ofBreaks dAt b n h
  rw [hb0, hbn] at hm
  exact hm

/-- **The one-position plan** (ruling 166): duty `i` spans `1 + i … 2 + i`, for `i < y.total - 1`. -/
theorem meets_run_unit {B : JoinB.BFrame nP nO (Q y BW inhB St)} {Fs : JoinB.Facts (Q y BW inhB St)}
    (dAt : ℕ → DutyAt B Fs) (h : ∀ i, i < y.total - 1 → (dAt i).k = 1 + i ∧ (dAt i).k' = 1 + (i + 1)) :
    Meets 1 (joinTable dAt (y.total - 1)) (Q y BW inhB St).len := by
  have ho := y.boundary_order
  exact meets_run dAt (fun i => 1 + i) (y.total - 1) rfl (by show 1 + (y.total - 1) = y.total; omega) h

end FlashVerify.Front.RunSt
