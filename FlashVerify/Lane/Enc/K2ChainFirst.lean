import FlashVerify.Lane.Enc.K2Common

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-3: `decideWith` at a link (`chainFirstEW`), from rows

Upstream `K2C/Kind.lean:139 decideWith`, branch `.link, .between`: G34 `inRange`, then
`chainFirstEW` (W0 `firstDue`, `firstEW`: S1, `firstFront` F0–F6, S2, `switchE`, `firstBehind`
F7–F9 and the joins), B1 `allTaken`, G35 `rightGroup`.

* `decide_of_rows`: `LinkRows` (K2-1's rows through `K2Common.Rest`, plus the link's own checks)
  with the round fit and G34 give `decideWith sendByL8 = .ok` with the record behind, field by field
  (through upstream `link_of`).
* `step_of_rows`: the same at `Block.step`'s call, where the round fit and G34 come from
  `roundsFit (rounds p)` and `decide` is shown `noDigest` views.
* `rows_of_decide`: back, through upstream `link_inv` and K2-1's `rows_of_switchE`.

Discharged here: S3 `locRows` (plan constant), `plan1` (one equation on `answersMax` of the
record's notices), `fits` and G34 (from `roundsFit`). Left as hypotheses: `settled` (the record's
`noneWaits`), `firstFront`/`firstBehind` (upstream form), `x.plain = 0` (the shape's link), and
`switchBehind … = .ok w` (K2-2) inside `Rest`.
-/

namespace FlashVerify.Lane.Enc.K2ChainFirst
open OnBytes OnBytes.Model
open Tw.K2 (Front SwOut switchNotices sendByL8 switchBehind firstFront firstBehind)
open VerifiableInference.Desc (roundsFit noDigest)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.First.K2 (P2 par9 rounds flat decideWith link_of link_inv)
open Johnson.Desc.First.Walk (firstDue firstKept)

/-- The switch step's state at a link. -/
abbrev s9 (s : S) : Tw.K2.S9 := ⟨s.st, s.book, s.roots, s.check.frame, [], s.noneWaits⟩

/-- The record behind the switch at a link. -/
abbrev linkOut (s : S) (S' : Statement) (w : SwOut) (roots : Nat) (f : ReqFrame) : S :=
  { s with st := S', book := w.book, roots := roots, check := firstKept s.check f f.own,
           rowsOwed := none }

/-- **The rows of the switch at a link.** `rest`: K2-1's rows less the discharged fields; the others
are the link's own checks (stands, W0, F0–F6 front, S2 no plain scalar, F7–F9 behind, B1, G35). -/
structure LinkRows (p : P2) (s : S) (r₁ r₂ : Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (x : Front) (w : SwOut) (roots : Nat) (S' : Statement) (f : ReqFrame) (mine : Array Nat)
    (K : ℕ) where
  stands : p.stands = .link
  here : s.here = .between
  due : firstDue s.check = true
  front : firstFront s.st s.check.frame = .ok x
  plain : x.plain = 0
  settled : s.noneWaits = true
  nz : p.nonZero = Desc.Plain.answersMax (switchNotices x.T x.others)
  rest : K2Common.Rest (par9 p) (s9 s) x r₁ r₂ (flat p gs) w roots K
  behindF : firstBehind w.st x w.out [] = .ok (S', f, mine)
  taken : w.opened = []
  groups : gs.length = p.read.length
  grp : f.group = p.grp

/-- **Rows ⇒ decide, at a link.** -/
theorem decide_of_rows {p : P2} {s : S} {r₁ r₂ : Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} {x : Front} {w : SwOut} {roots : Nat} {S' : Statement}
    {f : ReqFrame} {mine : Array Nat} {K : ℕ}
    (hf : Desc.Plain.fits (par9 p).eSeed r₁ = true) (hr : ∀ q ∈ r₂.drawn.poss, q < 2 ^ p.logN)
    (r : LinkRows p s r₁ r₂ gs x w roots S' f mine K) :
    decideWith sendByL8 p s [r₁, r₂] gs = .ok (linkOut s S' w roots f) :=
  link_of r.stands ⟨hr, r.here, r.due, r.front, r.plain,
    K2Common.switchE_of_rest r.settled r.nz hf r.rest, r.behindF, ⟨r.taken, r.groups⟩, r.grp, rfl⟩

/-- **Rows ⇒ decide, at `Block.step`'s call**: the round fit and G34 from `roundsFit`. -/
theorem step_of_rows {p : P2} {s : S} {r₁ r₂ : Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} {x : Front} {w : SwOut} {roots : Nat} {S' : Statement}
    {f : ReqFrame} {mine : Array Nat} {K : ℕ} (hfit : roundsFit (rounds p) [r₁, r₂] = true)
    (r : LinkRows p s (noDigest r₁) (noDigest r₂) gs x w roots S' f mine K) :
    decideWith sendByL8 p s ([r₁, r₂].map noDigest) gs = .ok (linkOut s S' w roots f) :=
  decide_of_rows (K2Common.shape_noDigest hfit).1 (K2Common.shape_noDigest hfit).2 r

/-- **Back: decide ⇒ rows, at a link** (kept count `K`, old message length below 2^32). -/
theorem rows_of_decide {p : P2} {s s' : S} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} (hp : p.stands = .link)
    (h : decideWith sendByL8 p s rs gs = .ok s') :
    ∃ r₁ r₂ x w roots S' f mine, rs = [r₁, r₂] ∧ s' = linkOut s S' w roots f ∧
      (∀ q ∈ r₂.drawn.poss, q < 2 ^ p.logN) ∧
      ∀ K, (switchKept x.f.rows).size = K →
        (x.st.codes.base.getD x.f.rows.code default).ell < 2 ^ 32 →
        Desc.Plain.fits (par9 p).eSeed r₁ = true ∧
          Nonempty (LinkRows p s r₁ r₂ gs x w roots S' f mine K) := by
  obtain ⟨r₁, r₂, x, w, roots, S', f, mine, e, k⟩ := link_inv hp h
  refine ⟨r₁, r₂, x, w, roots, S', f, mine, e, k.hOut, k.hRange, fun K hK hell => ?_⟩
  obtain ⟨hs, hnz, hf, ⟨rest⟩⟩ := K2Common.rest_of_switchE (s := s9 s) hK hell k.hSwitch
  exact ⟨hf, ⟨⟨hp, k.hHere, k.hDue, k.hFront, k.hPlain, hs, hnz, rest, k.hBehind, k.hTaken.1,
    k.hTaken.2, k.hGrp⟩⟩⟩

end FlashVerify.Lane.Enc.K2ChainFirst
