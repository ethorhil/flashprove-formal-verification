import FlashVerify.Lane.Enc.K2ChunkClose
import Johnson.Desc.K12.FrameLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 5b: the WHOLE place «F:1» (353), not just its switch

`K2ChunkClose.close_finish` steps only the MIDDLE of `finishPlace`
(`Johnson/Top/H0/Tw/K2C/Finish.lean:49-53`), which is three steps: front (`:28-40`), the code
switch, behind (`:42-46`). K12's `enterFinish` (`Desc/K12/AtFinish.lean:35-41`) consumes outputs of
all three — `o.mask` is set by the behind step alone — and re-runs none of the place's rejecting
checks. A place that can reject and that no chunk steps is unsound, whatever reads its output. This
file closes that: the chunk's close position steps `finishPlace p`, so the front's and behind's
refusals are performed, not assumed.

* `rounds_finishPlace` / `openings_finishPlace`: the two added steps are `roundlessBlock`s, so the
  place declares the SAME rounds and the SAME openings as the switch alone. The chunk's rounds, its
  column test and its cut schedule are therefore unchanged — this costs no round and no opening.
* `place_yes`: upstream's `fin_yes` (`AtFullSide/K2/KeepsCore.lean:95-110`) at a general `Cl`
  instead of `Unit`. Same proof; upstream's is stated at `Block S Unit` only, and the chain's blocks
  are at `ProofFile.Cl`. (Worth sending upstream — `docs/upstream-candidates.md`.)
* `FrontRows` / `front_of_rows`: the front step's refusals as DECIDABLE rows — B0 (`here` stands
  between), the marked-record refusal of `enterFin?` (`failed = none`), W8 (`finishDue`), F10's own
  half, F3 (the group is there), F4-F6 (`newGroupG`, three clauses on the public code tables).
  B3 is unreachable: `enterFin` lays `.fin` wherever B0 holds.
* `BehindRows` / `behind_of_rows`: F11, one array lookup.
* `close_place` / `close_finish_place`: the close position of the place's sequence, with K2-5's
  `FinRows` for the middle — taken at the FRONT'S OUTPUT `s₁`, not at `s`. That is the whole
  correction: `close_finish` reads the middle at the chunk's entry record.

No honest-run fact is used: place-step definitions, `Block.step_ok` and `andThen_ok` only.
-/

namespace FlashVerify.Lane.Enc.K2FinishPlace

open OnBytes OnBytes.Model
open VerifiableInference.Desc (Block roundlessBlock roundsFit noDigest groupsOf regroup)
open VerifiableInference.Desc.First (S FinOwn)
open VerifiableInference.Desc.First.K2 (P2 rounds decideWith codeSwitchKind finishPlace finishFrontQ
  finishBehindQ)
open Tw.K2 (sendByL8)
open FlashVerify.Contract
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkClose (ColsOk)

/-! ## 1 The place declares the switch's rounds and openings

Both added steps are `roundlessBlock`s (`rounds := []`), and `Block.andThen` concatenates the
rounds, so the place's list is `([] ++ rounds p) ++ []`. -/

section Shape

variable {Cl : Type}

theorem rounds_finishPlace (p : P2) : (finishPlace (Cl := Cl) p).rounds = rounds p := by
  show (([] ++ (codeSwitchKind (Cl := Cl) p).rounds) ++ []) = rounds p
  rw [List.nil_append, List.append_nil]
  rfl

/-- The switch's own openings, as upstream's `k2_openings` — proved here so that nothing in this
file imports the honest thread. -/
theorem openings_codeSwitchKind (p : P2) :
    (codeSwitchKind (Cl := Cl) p).openings = p.read.length := by
  show (rounds p).foldl (fun n r => n + r.stored.length + r.opens.length) 0 = p.read.length
  simp [rounds]

theorem openings_finishPlace (p : P2) : (finishPlace (Cl := Cl) p).openings = p.read.length := by
  unfold Block.openings
  rw [rounds_finishPlace (Cl := Cl) p]
  exact openings_codeSwitchKind (Cl := Cl) p

end Shape

/-! ## 2 A yes of the place from a yes of its three steps, at a general `Cl` -/

/-- **Upstream's `fin_yes`, with `Cl` left general.** The block of the finish says yes where its
three steps do. -/
theorem place_yes {Cl : Type} {p : P2} {s t s₁ u : S} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (e1 : finishFrontQ s = .ok s₁)
    (e2 : decideWith sendByL8 p s₁ (rs.take 2) (gs.take p.read.length) = .ok u)
    (e3 : finishBehindQ u = .ok t) :
    (finishPlace (Cl := Cl) p).decide s rs gs = .ok t := by
  have hO : (Block.andThen p.name
      (roundlessBlock (p.name ++ ": front") p.place.chain p.place.link p.place.piece
        finishFrontQ : Block S Cl)
      (codeSwitchKind (Cl := Cl) p)).openings = p.read.length :=
    openings_codeSwitchKind (Cl := Cl) p
  show (Block.andThen p.name (Block.andThen p.name
      (roundlessBlock (p.name ++ ": front") p.place.chain p.place.link p.place.piece
        finishFrontQ : Block S Cl)
      (codeSwitchKind (Cl := Cl) p))
      (roundlessBlock (p.name ++ ": behind") p.place.chain p.place.link p.place.piece
        finishBehindQ)).decide s rs gs = .ok t
  refine (VerifiableInference.Desc.K12.andThen_ok _ _ _ _ _ _ _).2 ⟨u, ?_, e3⟩
  rw [hO]
  exact (VerifiableInference.Desc.K12.andThen_ok _ _ _ _ _ _ _).2 ⟨s₁, e1, e2⟩

/-! ## 3 The front step: its refusals as rows

Costs: no hashed cell, no Merkle opening, no Fiat–Shamir compression. B0 and `due` are tests on
`here` and on the walk's counters; F10's second half IS `due`'s, and the inner F3 IS the outer one;
F4-F6 read the public code tables alone (`newGroupL = groupL S.codes code maskCode`); the only
write into the statement is one group pushed with no member and no row
(`Desc/First/Base/Ground.lean:109-117`). -/

/-- **The front step's checks.** -/
structure FrontRows (s : S) (G : ReqGroup) (S' : Statement) (g : Nat) where
  /-- B0: the record stands between the links. -/
  between : s.here = .between
  /-- The refusal `enterFin?` performs: a record that comes in marked is refused under its mark. -/
  clean : s.failed = none
  /-- W8: the finish is due (`!inLink`, and every link is behind). -/
  due : Johnson.Desc.First.Walk.finishDue s.check = true
  /-- F10's own half; its link half is `due`'s second clause. -/
  first : s.check.frame.next = .first
  /-- F3: the groups' list has the last test's. -/
  grp : s.check.frame.groups[s.check.frame.link]? = some G
  /-- F4-F6: the new group, by the plain ground's `newGroupP` on the public code tables. -/
  made : Tw.K2.newGroupG s.st s.check.frame.shape.code s.check.frame.shape.maskCode = .ok (S', g)

/-- The record the front step leaves: the statement with the new group, and the finish entered with
the group's record and the frame behind the new group. -/
abbrev frontOwn (f : ReqFrame) (G : ReqGroup) (g : Nat) : FinOwn :=
  { G := some G,
    fr := { f with group := g, moment := 1, own := #[] },
    sw := default,
    row := default,
    L := default,
    mask := none,
    st := default }

abbrev frontOut (s : S) (G : ReqGroup) (S' : Statement) (g : Nat) : S :=
  { s with
    st := S',
    here := .fin (frontOwn s.check.frame G g) }

/-- W8's second clause. -/
theorem link_of_due {s : S} (h : Johnson.Desc.First.Walk.finishDue s.check = true) :
    s.check.frame.link = s.check.frame.shape.link.length := by
  unfold Johnson.Desc.First.Walk.finishDue at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- **`Tw.K2.finishFront` says yes**, and what it hands on in the two fields the place's front step
reads. Its other four fields (`own`, `others`, `T`, `plain`) are DISCARDED by `finishFrontQ`
(`Finish.lean:37`), so nothing here has to cover `foldMaskNotice`, `foldShape` or `G.target`. -/
theorem finishFront_proj {S₀ : Statement} {f : ReqFrame} {G : ReqGroup} {S' : Statement} {g : Nat}
    (hnext : f.next = .first) (hlink : f.link = f.shape.link.length)
    (hgrp : f.groups[f.link]? = some G)
    (hmade : Tw.K2.newGroupG S₀ f.shape.code f.shape.maskCode = .ok (S', g)) :
    ∃ x : Tw.K2.Front, Tw.K2.finishFront S₀ f = .ok x ∧ x.st = S' ∧
      x.f = { f with group := g, moment := 1, own := #[] } := by
  unfold Tw.K2.finishFront
  rw [show (f.next == .first && f.link == f.shape.link.length) = true by
    rw [hnext, hlink]; simp]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rw [hgrp, hmade]
  exact ⟨_, rfl, rfl, rfl⟩

/-- `enterFin?` at a clean record that stands between the links. -/
theorem enterFin_of_rows {s : S} (hb : s.here = .between) (hc : s.failed = none) :
    s.enterFin? = .ok { s with here := .fin { fr := s.check.frame, sw := default, row := default,
                                              L := default, mask := none, st := default } } := by
  unfold VerifiableInference.Desc.First.S.enterFin? VerifiableInference.Desc.First.S.enterFin
    VerifiableInference.Desc.First.S.unmarked
  rw [show s.atBetween = true by
    unfold VerifiableInference.Desc.First.S.atBetween; rw [hb]]
  simp only [if_true]
  simp [hc]

/-- **Rows ⇒ the front step.** -/
theorem front_of_rows {s : S} {G : ReqGroup} {S' : Statement} {g : Nat}
    (r : FrontRows s G S' g) : finishFrontQ s = .ok (frontOut s G S' g) := by
  obtain ⟨x, hx, hst, hf⟩ :=
    finishFront_proj (S₀ := s.st) r.first (link_of_due r.due) r.grp r.made
  have hb : s.atBetween = true := by
    unfold VerifiableInference.Desc.First.S.atBetween; rw [r.between]
  simp only [finishFrontQ, hb, r.due, Bool.not_true, Bool.false_eq_true, if_false, r.grp, hx,
    enterFin_of_rows r.between r.clean, Except.bind, hst, hf, frontOut, frontOwn]

/-! ## 4 The behind step: F11, one lookup -/

/-- **The behind step's check.** F11: the switch returned the fresh mask's number. -/
structure BehindRows (u : S) (a : FinOwn) (mk : Nat) where
  here : u.here = .fin a
  mask : a.sw.others[0]? = some mk

/-- The record the behind step leaves: the fresh mask's number kept for the last test. -/
abbrev behindOut (u : S) (a : FinOwn) (mk : Nat) : S :=
  { u with here := .fin { a with mask := some mk } }

/-- **Rows ⇒ the behind step.** -/
theorem behind_of_rows {u : S} {a : FinOwn} {mk : Nat} (r : BehindRows u a mk) :
    finishBehindQ u = .ok (behindOut u a mk) := by
  simp only [finishBehindQ, r.here, Tw.K2.finishBehind, r.mask, Except.map, behindOut]

/-! ## 5 The close position of the place's sequence -/

/-- **The place's sequence**: `K2ChunkSeq.seq` at the WHOLE place instead of the switch alone. The
generic sequence is already parametric in the block, so this instance is free. -/
abbrev finPlaceSeq {Cl : Type} (ft : Nat) (p : P2) (lay : List K2ChunkSeq.Slot) (m : Nat) : SeqSpec :=
  K2ChunkSeq.seq ft (finishPlace (Cl := Cl) p) lay m

/-- **The close from the three steps.** Same premises as `K2ChunkClose.close_of_decide` — the round
fit, the column test, the regrouped columns — plus a yes of each of the place's three steps. -/
theorem close_place {Cl : Type} {ft : Nat} {p : P2} {lay : List K2ChunkSeq.Slot} {m : Nat} {s s₁ u t : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))} {gs : List (List (Nat × List UInt64))}
    (hfit : roundsFit (rounds p) [r₁, r₂] = true) (hcols : ColsOk ft p [r₁, r₂] lay acc)
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (hlen : gs.length = p.read.length)
    (e1 : finishFrontQ s = .ok s₁)
    (e2 : decideWith sendByL8 p s₁ ([r₁, r₂].map noDigest) gs = .ok u)
    (e3 : finishBehindQ u = .ok t)
    (hwd : FlashVerify.Arm.wordsOK [r₁, r₂] (colsOf lay acc) = true)
    (wit : List Fmt.RoundView × List (F P)) :
    (finPlaceSeq (Cl := Cl) ft p lay m).step (m + 1) (.opened s [r₁, r₂] acc) wit =
      some (.post t) := by
  rw [step_close _ _ _ _ rfl _ _ _ _ hwd]
  have hr : (finishPlace (Cl := Cl) p).rounds = rounds p := rounds_finishPlace (Cl := Cl) p
  have hcl : (colsOf lay acc).length =
      ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).flatMap id).length := by
    rw [← hcols, List.length_map]
  have hstep : (finishPlace (Cl := Cl) p).step ft s [r₁, r₂] (colsOf lay acc) =
      .ok (t, (colsOf lay acc).length) := by
    refine Block.step_ok.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [hr]; exact hfit
    · rw [List.take_length, hr]; exact hcols
    · rw [List.take_length, hr, hgs]
      refine place_yes e1 ?_ e3
      rw [show ([r₁, r₂].map noDigest).take 2 = [r₁, r₂].map noDigest by simp,
        show gs.take p.read.length = gs by rw [← hlen, List.take_length]]
      exact e2
    · rw [hr]; exact hcl
  unfold blockStep
  rw [hstep]
  simp

/-- **The close at the finish, the whole place.** K2-5's `FinRows` for the middle step — AT THE
FRONT'S OUTPUT `frontOut s G S' g`, which is the correction over `K2ChunkClose.close_finish`, where
the middle is read at the chunk's entry record — and the front's and behind's rows for the two steps
nobody stepped. -/
theorem close_finish_place {Cl : Type} {ft : Nat} {p : P2} {lay : List K2ChunkSeq.Slot} {m : Nat} {s : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))} {gs : List (List (Nat × List UInt64))}
    {G : ReqGroup} {S' : Statement} {g : Nat} {a : FinOwn} {Gm : ReqGroup} {w : Tw.K2.SwOut}
    {roots : Nat} {K : Nat} {mk : Nat}
    (hfit : roundsFit (rounds p) [r₁, r₂] = true) (hcols : ColsOk ft p [r₁, r₂] lay acc)
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (front : FrontRows s G S' g)
    (mid : K2FinishSwitch.FinRows p (frontOut s G S' g) (noDigest r₁) (noDigest r₂) gs a Gm w roots K)
    (behind : BehindRows (K2FinishSwitch.finOut (frontOut s G S' g) a w roots)
      { a with sw := w.out } mk)
    (hwd : FlashVerify.Arm.wordsOK [r₁, r₂] (colsOf lay acc) = true)
    (wit : List Fmt.RoundView × List (F P)) :
    (finPlaceSeq (Cl := Cl) ft p lay m).step (m + 1) (.opened s [r₁, r₂] acc) wit =
      some (.post (behindOut (K2FinishSwitch.finOut (frontOut s G S' g) a w roots)
        { a with sw := w.out } mk)) :=
  close_place hfit hcols hgs mid.groups (front_of_rows front)
    (K2FinishSwitch.step_of_rows hfit mid) (behind_of_rows behind) hwd wit

end FlashVerify.Lane.Enc.K2FinishPlace
