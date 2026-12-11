import FlashVerify.Lane.Enc.K2Common

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-4: `decideWith` at the head's link (`headSwitchEW`), from rows

Upstream `K2C/Kind.lean:139 decideWith`, branch `.head, .head a`: G34 `inRange`, G35
`rightGroup` (the head's frame's group), `headSwitchEW` (F3: the group's record for the link;
`switchAloneEW`: S1, `switchE` at the front `headFrontOf`), B1 `allTaken`.

* `decide_of_rows`: `HeadRows` with the round fit and G34 give `decideWith sendByL8 = .ok` with the
  record behind (through upstream `head_of`); `step_of_rows` at `Block.step`'s call.
* `rows_of_decide`: back, through upstream `head_inv` and K2-1's `rows_of_switchE`.

Discharged: S3, `plan1` (stated on the record's own notices; the fresh mask's notice drops out,
`answersMax_switch_mask`), `fits` and G34 (`roundsFit`). Left: `settled` (`noneWaits`), F3 (the
group's record, a record fact) and `switchBehind … = .ok w` (K2-2) inside `Rest`.
-/

namespace FlashVerify.Lane.Enc.K2HeadSwitch
open OnBytes OnBytes.Model
open Tw.K2 (SwOut switchNotices sendByL8 switchBehind)
open VerifiableInference.Desc (roundsFit noDigest)
open VerifiableInference.Desc.First (S HeadOwn)
open VerifiableInference.Desc.First.K2 (P2 par9 rounds flat decideWith head_of head_inv
  headFrontOf)

/-- The switch step's state at the head's link. -/
abbrev s9 (s : S) (a : HeadOwn) : Tw.K2.S9 := ⟨s.st, s.book, s.roots, a.fr, [], s.noneWaits⟩

/-- The record behind the switch at the head's link. -/
abbrev headOut (s : S) (a : HeadOwn) (w : SwOut) (roots : Nat) : S :=
  { s with st := w.st, book := w.book, roots := roots, rowsOwed := none,
           here := .head { a with kept := w.out.kept, ids := w.out.others } }

/-- The head's own notices (the link's moment 0), without the fresh mask's. -/
abbrev headNotices (s : S) : Array OracleNotice := ReqFrame.notices (s.check.frame.atMoment 0)

/-- **The rows of the switch at the head's link.** -/
structure HeadRows (p : P2) (s : S) (r₁ r₂ : Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (a : HeadOwn) (G : ReqGroup) (w : SwOut) (roots : Nat) (K : ℕ) where
  stands : p.stands = .head
  here : s.here = .head a
  grp : a.fr.group = p.grp
  group : s.check.frame.groups[s.check.frame.link]? = some G
  settled : s.noneWaits = true
  nz : p.nonZero = Desc.Plain.answersMax (switchNotices G.target (headNotices s))
  rest : K2Common.Rest (par9 p) (s9 s a) (headFrontOf s a G.target) r₁ r₂ (flat p gs) w roots K
  taken : w.opened = []
  groups : gs.length = p.read.length

theorem nz_front {p : P2} {s : S} {a : HeadOwn} {G : ReqGroup}
    (h : p.nonZero = Desc.Plain.answersMax (switchNotices G.target (headNotices s))) :
    p.nonZero = Desc.Plain.answersMax
      (switchNotices (headFrontOf s a G.target).T (headFrontOf s a G.target).others) :=
  h.trans (K2Common.answersMax_switch_mask _ _ _).symm

/-- **Rows ⇒ decide, at the head's link.** -/
theorem decide_of_rows {p : P2} {s : S} {r₁ r₂ : Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} {a : HeadOwn} {G : ReqGroup} {w : SwOut} {roots : Nat}
    {K : ℕ} (hf : Desc.Plain.fits (par9 p).eSeed r₁ = true)
    (hr : ∀ q ∈ r₂.drawn.poss, q < 2 ^ p.logN) (r : HeadRows p s r₁ r₂ gs a G w roots K) :
    decideWith sendByL8 p s [r₁, r₂] gs = .ok (headOut s a w roots) :=
  head_of r.stands ⟨hr, r.here, r.grp, r.group,
    K2Common.switchE_of_rest (s := s9 s a) r.settled (nz_front r.nz) hf r.rest,
    ⟨r.taken, r.groups⟩, rfl⟩

/-- **Rows ⇒ decide, at `Block.step`'s call.** -/
theorem step_of_rows {p : P2} {s : S} {r₁ r₂ : Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} {a : HeadOwn} {G : ReqGroup} {w : SwOut} {roots : Nat}
    {K : ℕ} (hfit : roundsFit (rounds p) [r₁, r₂] = true)
    (r : HeadRows p s (noDigest r₁) (noDigest r₂) gs a G w roots K) :
    decideWith sendByL8 p s ([r₁, r₂].map noDigest) gs = .ok (headOut s a w roots) :=
  decide_of_rows (K2Common.shape_noDigest hfit).1 (K2Common.shape_noDigest hfit).2 r

/-- **Back: decide ⇒ rows, at the head's link.** -/
theorem rows_of_decide {p : P2} {s s' : S} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} (hp : p.stands = .head)
    (h : decideWith sendByL8 p s rs gs = .ok s') :
    ∃ r₁ r₂ a G w roots, rs = [r₁, r₂] ∧ s' = headOut s a w roots ∧
      (∀ q ∈ r₂.drawn.poss, q < 2 ^ p.logN) ∧
      ∀ K, (switchKept a.fr.rows).size = K →
        (s.st.codes.base.getD a.fr.rows.code default).ell < 2 ^ 32 →
        Desc.Plain.fits (par9 p).eSeed r₁ = true ∧ Nonempty (HeadRows p s r₁ r₂ gs a G w roots K) := by
  obtain ⟨r₁, r₂, a, G, w, roots, e, k⟩ := head_inv hp h
  refine ⟨r₁, r₂, a, G, w, roots, e, k.hOut, k.hRange, fun K hK hell => ?_⟩
  obtain ⟨hs, hnz, hf, ⟨rest⟩⟩ :=
    K2Common.rest_of_switchE (s := s9 s a) (x := headFrontOf s a G.target) hK hell k.hSwitch
  exact ⟨hf, ⟨⟨hp, k.hHere, k.hGrp, k.hGroup, hs,
    hnz.trans (K2Common.answersMax_switch_mask _ _ _), rest, k.hTaken.1, k.hTaken.2⟩⟩⟩

end FlashVerify.Lane.Enc.K2HeadSwitch
