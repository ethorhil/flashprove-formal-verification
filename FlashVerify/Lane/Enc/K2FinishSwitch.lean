import FlashVerify.Lane.Enc.K2Common

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-5: `decideWith` at the finish (`finishSwitchEW`), from rows

Upstream `K2C/Kind.lean:139 decideWith`, branch `.finish, .fin a`: G34 `inRange`, G35
`rightGroup`, B4 (the last group's record is laid), `finishSwitchEW` (`switchAloneEW`: S1,
`switchE` at the front `finFrontOf`: one notice, the fresh mask's), B1 `allTaken`.

* `decide_of_rows`: `FinRows` with the round fit and G34 give `decideWith sendByL8 = .ok` with the
  record behind (through upstream `finish_of`); `step_of_rows` at `Block.step`'s call.
* `rows_of_decide`: back, through upstream `finish_inv` and K2-1's `rows_of_switchE`.

Discharged: S3, `plan1` (the fresh mask's notice has no answers, so the equation reads the target's
notices alone), `fits` and G34 (`roundsFit`). Left: `settled` (`noneWaits`), B4 (`a.G = some G`, a
record fact) and `switchBehind … = .ok w` (K2-2) inside `Rest`.
-/

namespace FlashVerify.Lane.Enc.K2FinishSwitch
open OnBytes OnBytes.Model
open Tw.K2 (SwOut switchNotices sendByL8 switchBehind)
open VerifiableInference.Desc (roundsFit noDigest)
open VerifiableInference.Desc.First (S FinOwn)
open VerifiableInference.Desc.First.K2 (P2 par9 rounds flat decideWith finish_of finish_inv
  finFrontOf)

/-- The switch step's state at the finish. -/
abbrev s9 (s : S) (a : FinOwn) : Tw.K2.S9 := ⟨s.st, s.book, s.roots, a.fr, [], s.noneWaits⟩

/-- The record behind the switch at the finish. -/
abbrev finOut (s : S) (a : FinOwn) (w : SwOut) (roots : Nat) : S :=
  { s with st := w.st, book := w.book, roots := roots, rowsOwed := none,
           here := .fin { a with sw := w.out } }

/-- **The rows of the switch at the finish.** -/
structure FinRows (p : P2) (s : S) (r₁ r₂ : Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (a : FinOwn) (G : ReqGroup) (w : SwOut) (roots : Nat) (K : ℕ) where
  stands : p.stands = .finish
  here : s.here = .fin a
  grp : a.fr.group = p.grp
  laid : a.G = some G
  settled : s.noneWaits = true
  nz : p.nonZero = Desc.Plain.answersMax (switchNotices G.target #[])
  rest : K2Common.Rest (par9 p) (s9 s a) (finFrontOf s a G) r₁ r₂ (flat p gs) w roots K
  taken : w.opened = []
  groups : gs.length = p.read.length

theorem answersMax_fin (s : S) (a : FinOwn) (G : ReqGroup) :
    Desc.Plain.answersMax (switchNotices (finFrontOf s a G).T (finFrontOf s a G).others) =
      Desc.Plain.answersMax (switchNotices G.target #[]) := by
  have h := K2Common.answersMax_switch_mask G.target #[] (a.fr.foldShape a.fr.link {})
  rw [Array.empty_append] at h
  exact h

/-- **Rows ⇒ decide, at the finish.** -/
theorem decide_of_rows {p : P2} {s : S} {r₁ r₂ : Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} {a : FinOwn} {G : ReqGroup} {w : SwOut} {roots : Nat}
    {K : ℕ} (hf : Desc.Plain.fits (par9 p).eSeed r₁ = true)
    (hr : ∀ q ∈ r₂.drawn.poss, q < 2 ^ p.logN) (r : FinRows p s r₁ r₂ gs a G w roots K) :
    decideWith sendByL8 p s [r₁, r₂] gs = .ok (finOut s a w roots) :=
  finish_of r.stands ⟨hr, r.here, r.grp, r.laid,
    K2Common.switchE_of_rest (s := s9 s a) r.settled (r.nz.trans (answersMax_fin s a G).symm) hf
      r.rest,
    ⟨r.taken, r.groups⟩, rfl⟩

/-- **Rows ⇒ decide, at `Block.step`'s call.** -/
theorem step_of_rows {p : P2} {s : S} {r₁ r₂ : Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} {a : FinOwn} {G : ReqGroup} {w : SwOut} {roots : Nat}
    {K : ℕ} (hfit : roundsFit (rounds p) [r₁, r₂] = true)
    (r : FinRows p s (noDigest r₁) (noDigest r₂) gs a G w roots K) :
    decideWith sendByL8 p s ([r₁, r₂].map noDigest) gs = .ok (finOut s a w roots) :=
  decide_of_rows (K2Common.shape_noDigest hfit).1 (K2Common.shape_noDigest hfit).2 r

/-- **Back: decide ⇒ rows, at the finish.** -/
theorem rows_of_decide {p : P2} {s s' : S} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} (hp : p.stands = .finish)
    (h : decideWith sendByL8 p s rs gs = .ok s') :
    ∃ r₁ r₂ a G w roots, rs = [r₁, r₂] ∧ s' = finOut s a w roots ∧
      (∀ q ∈ r₂.drawn.poss, q < 2 ^ p.logN) ∧
      ∀ K, (switchKept a.fr.rows).size = K →
        (s.st.codes.base.getD a.fr.rows.code default).ell < 2 ^ 32 →
        Desc.Plain.fits (par9 p).eSeed r₁ = true ∧ Nonempty (FinRows p s r₁ r₂ gs a G w roots K) := by
  obtain ⟨r₁, r₂, a, G, w, roots, e, k⟩ := finish_inv hp h
  refine ⟨r₁, r₂, a, G, w, roots, e, k.hOut, k.hRange, fun K hK hell => ?_⟩
  obtain ⟨hs, hnz, hf, ⟨rest⟩⟩ :=
    K2Common.rest_of_switchE (s := s9 s a) (x := finFrontOf s a G) hK hell k.hSwitch
  exact ⟨hf, ⟨⟨hp, k.hHere, k.hGrp, k.hLaid, hs, hnz.trans (answersMax_fin s a G), rest,
    k.hTaken.1, k.hTaken.2⟩⟩⟩

end FlashVerify.Lane.Enc.K2FinishSwitch
