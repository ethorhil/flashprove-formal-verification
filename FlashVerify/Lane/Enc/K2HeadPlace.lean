import FlashVerify.Lane.Enc.K2ChunkClose
import FlashVerify.Lane.Enc.K2FinishPlace
import Johnson.Desc.K12.FrameLaws
import Johnson.Top.H0.Tw.K2C.Asks
import Johnson.Top.H0.Tw.K2C.Yard
import Johnson.Top.H0.Walk.FrameProps
import Johnson.Desc.First.Walk.Quiet

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 4b: the WHOLE head place «H:2» (339), not just its switch

`K2ChunkClose.close_head` steps only `codeSwitchKind`. The head's place is TWO steps —
the switch, then `headOpened` (`Johnson/Top/H0/Tw/K2C/Head.lean:143`), which runs `headOpenQ`
(`:104`): it sets `opened := true` and lays the ledger `F`. **Nobody steps the second one**, so a
prover can supply a state its checks (Q0, Q1, F7-F9, W1-W2, Y0, Y1, C1, C0, B2) would have rejected.
This file makes the whole place steppable.

**Where this differs from the finish (353), and it is in our favour.** At the finish the uncovered
step comes BEFORE the switch, so `close_finish` read the middle at the wrong state and
`close_finish_place` had to take `FinRows` at the front's output. Here the switch comes FIRST, so
`close_head`'s `HeadRows p s …` at the chunk's entry record is CORRECT as far as it goes — it simply
stops before the second step. Nothing about `close_head` needs correcting.

* `head_place_yes`: upstream's `head_yes` (`AtFullSide/K2/KeepsCore.lean:88-94`) at a general `Cl`
  instead of `Unit`, since the chain's blocks are at `ProofFile.Cl`.
* `rounds_headPlace` / `openings_headPlace`: `headOpened` is a `roundlessBlock`, so the place
  declares the switch's rounds and openings unchanged — no extra round, no extra opening.
* `openHead_of_rows`: `openHead?` at a fresh, unmarked head record. `openHead` marks exactly when
  `a.opened`, which `fresh` excludes, so this reduces to `s.failed = none` — the `enterFin?` pattern.
* `covered_of_rows`: `S.covered` (`Desc/First/State.lean:952` over `coveredAt:923`) from its four
  decidable tests, with the array construction explicit.
* `headOpen_of_asks`: the second step, through upstream's `headOpenQ_iff`
  (`Tw/K2C/Asks.lean:427`), which is a FULL characterisation — so this direction is `.mpr`.
* `close_head_place`: the close position of the place's sequence, from K2-4's `HeadRows` for the
  switch and the open step's asks for the second.

**Left for the follow-on, and stated so nobody reads it as done:** three of `HeadOpenAsks`'s twelve
fields are still upstream function calls rather than circuit rows — `behind`, `front` and `sized`.
Upstream has an iff for each (`firstBehind_iff` `Asks.lean:103`, `front_iff`
`Walk/FrameProps.lean:161`, `sizedOk_iff` `Yard.lean:27`), so decomposing them is mechanical, but it
is not done here. The block's `planOk` (`headPlanOk`, P1-P3) is already proved at the stored files by
this lane (`K2Plan.lean:215,224`), and the exit guarantee is Lookup's `open_first`/`open_ns`
(`Lane/Lookup/K3HeadPlan.lean:96,106`), which consume a `headOpenQ … = .ok` that this file produces.

No honest-run fact is used: place-step definitions, `Block.step_ok`, `andThen_ok` and
`headOpenQ_iff` only.
-/

namespace FlashVerify.Lane.Enc.K2HeadPlace

open OnBytes OnBytes.Model
open VerifiableInference.Desc (Block roundlessBlock roundsFit noDigest groupsOf regroup)
open VerifiableInference.Desc.First (S HeadOwn)
open VerifiableInference.Desc.First.K2 (P2 rounds decideWith codeSwitchKind HeadPar headOpened
  headOpenQ headPlanOk HeadOpenAsks headOpenQ_iff)
open Tw.K2 (sendByL8)
open FlashVerify.Contract
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkClose (ColsOk)

/-! ## 1 The place declares the switch's rounds and openings

`headOpened` is a `roundlessBlock` with `planOk` replaced, so `Block.andThen` gives
`rounds p ++ []`. -/

section Shape

variable {Cl : Type}

/-- The head's place, as upstream writes it inline (there is no named `headPlace`). -/
abbrev headPlace (nm : String) (pl : VerifiableInference.Desc.Place) (p : P2) (HP : HeadPar) :
    Block S Cl :=
  (codeSwitchKind (Cl := Cl) p).andThen nm (headOpened nm pl HP)

theorem rounds_headPlace (nm : String) (pl : VerifiableInference.Desc.Place) (p : P2)
    (HP : HeadPar) : (headPlace (Cl := Cl) nm pl p HP).rounds = rounds p := by
  show (codeSwitchKind (Cl := Cl) p).rounds ++ [] = rounds p
  rw [List.append_nil]
  rfl

theorem openings_headPlace (nm : String) (pl : VerifiableInference.Desc.Place) (p : P2)
    (HP : HeadPar) : (headPlace (Cl := Cl) nm pl p HP).openings = p.read.length := by
  unfold Block.openings
  rw [rounds_headPlace (Cl := Cl) nm pl p HP]
  exact K2FinishPlace.openings_codeSwitchKind (Cl := Cl) p

end Shape

/-! ## 2 A yes of the place from a yes of its two steps, at a general `Cl` -/

/-- **Upstream's `head_yes`, with `Cl` left general.** -/
theorem head_place_yes {Cl : Type} {nm : String} {pl : VerifiableInference.Desc.Place} {p : P2}
    {HP : HeadPar} {s t u : S} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (e : decideWith sendByL8 p s (rs.take 2) (gs.take p.read.length) = .ok u)
    (h : headOpenQ HP u = .ok t) :
    (headPlace (Cl := Cl) nm pl p HP).decide s rs gs = .ok t := by
  refine (VerifiableInference.Desc.K12.andThen_ok _ _ _ _ _ _ _).2 ⟨u, ?_, h⟩
  rw [K2FinishPlace.openings_codeSwitchKind (Cl := Cl) p]
  exact e

/-! ## 3 `openHead?` at a fresh, unmarked head record -/

/-- **The open step's record check.** `openHead` marks exactly where the link counts as opened
already, so `fresh` is what makes `openHead?` return rather than refuse; `clean` is the refusal it
performs on a record that comes in marked. -/
structure OpenHeadRows (s : S) (a : HeadOwn) : Prop where
  /-- B2: the record stands in the head's link. -/
  here : s.here = .head a
  /-- Q0: the link is not opened yet. -/
  fresh : a.opened = false
  /-- The refusal `openHead?` performs on a marked record. -/
  clean : s.failed = none

/-- The record `openHead` leaves: the link opened, with the walk's state carried into `L`. -/
abbrev openHeadOut (s : S) (a : HeadOwn) : S :=
  { s with here := .head { a with opened := true, L := { a.L with check := s.check } } }

theorem openHead_of_rows {s : S} {a : HeadOwn} (r : OpenHeadRows s a) :
    s.openHead? = .ok (openHeadOut s a) := by
  simp only [VerifiableInference.Desc.First.S.openHead?,
    VerifiableInference.Desc.First.S.openHead, r.here, r.fresh, Bool.false_eq_true, if_false,
    VerifiableInference.Desc.First.S.unmarked, r.clean, openHeadOut]

/-! ## 4 `S.covered` from its four decidable tests -/

/-- **The covered positions' checks** (`coveredAt`, `Desc/First/State.lean:923`): the heard reply is
a token's number, it is an entry of the vocabulary, the words are `T + 2`, every token is an entry,
and `r < e ≤ T`. All decidable on `s.req` and `s.out.reply`. -/
structure CoveredRows (s : S) (T V y : Nat) : Prop where
  tok : s.replyTok? = some y
  /-- Each row is stated as the `if` condition itself, so the proof needs no arithmetic. -/
  range : decide (y < V) = true
  length : (s.req.size == T + 2) = true
  toks : ((s.req.extract 0 T).map (·.toNat)).all (fun v => decide (v < V)) = true
  window : (decide ((s.req.getD T 0).toNat ≥ (s.req.getD (T + 1) 0).toNat) ||
    decide ((s.req.getD (T + 1) 0).toNat > T)) = false

/-- What `coveredAt` builds: tokens, the window's mask, its next-token values, the carry mask and
the carry count. -/
abbrev coveredOut (s : S) (T y : Nat) : Head.Covered :=
  let tokv := (s.req.extract 0 T).map (·.toNat)
  let r := (s.req.getD T 0).toNat
  let e := (s.req.getD (T + 1) 0).toNat
  let on := fun t => decide (r ≤ t) && decide (t < e)
  { tokv := tokv
    hOn := (Array.range T).map on
    hWin := (Array.range T).map fun t =>
      if on t then (if t + 1 < T then tokv.getD (t + 1) 0 else y) else 0
    hOnC := (Array.range T).map fun t => on t && decide (t + 1 < T)
    hRC := ((List.range T).filter fun t => on t && decide (t + 1 < T)).length }

theorem covered_of_rows {s : S} {T V y : Nat} (r : CoveredRows s T V y) :
    s.covered T V = .ok (coveredOut s T y) := by
  simp only [VerifiableInference.Desc.First.S.covered, r.tok,
    VerifiableInference.Desc.First.S.coveredAt, r.range, r.length, r.toks, r.window,
    Bool.not_true, Bool.false_eq_true, if_false, coveredOut]

/-! ## 5 The second step, through upstream's characterisation -/

/-- **The open step from its asks.** Upstream's `headOpenQ_iff` is a full characterisation, so this
is its `.mpr` and needs no new reasoning. -/
theorem headOpen_of_asks {P : HeadPar} {s s' : S} {a : HeadOwn} {st : Statement} {f : ReqFrame}
    {mine : Array Nat} {L : Model.LinkCtx} {out : Proof.LinksResult} {y : E} {cov : Head.Covered}
    {s₁ : S} {b : HeadOwn}
    (asks : HeadOpenAsks P s s' a st f mine L out y cov s₁ b) : headOpenQ P s = .ok s' :=
  (headOpenQ_iff P s s').2 ⟨a, st, f, mine, L, out, y, cov, s₁, b, asks⟩

/-! ## 6 The close position of the place's sequence -/

/-- **The head place's sequence**: `K2ChunkSeq.seq` at the WHOLE place instead of the switch alone.
-/
abbrev headPlaceSeq {Cl : Type} (ft : Nat) (nm : String) (pl : VerifiableInference.Desc.Place)
    (p : P2) (HP : HeadPar) (lay : List K2ChunkSeq.Slot) (m : Nat) : SeqSpec :=
  K2ChunkSeq.seq ft (headPlace (Cl := Cl) nm pl p HP) lay m

/-- **The close from the two steps.** Same premises as `K2ChunkClose.close_of_decide` — the round
fit, the column test, the regrouped columns — plus a yes of each of the place's two steps. -/
theorem close_head_two {Cl : Type} {ft : Nat} {nm : String} {pl : VerifiableInference.Desc.Place}
    {p : P2} {HP : HeadPar} {lay : List K2ChunkSeq.Slot} {m : Nat} {s u t : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))} {gs : List (List (Nat × List UInt64))}
    (hfit : roundsFit (rounds p) [r₁, r₂] = true) (hcols : ColsOk ft p [r₁, r₂] lay acc)
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (hlen : gs.length = p.read.length)
    (e : decideWith sendByL8 p s ([r₁, r₂].map noDigest) gs = .ok u)
    (h : headOpenQ HP u = .ok t)
    (hwd : FlashVerify.Arm.wordsOK [r₁, r₂] (colsOf lay acc) = true)
    (wit : List Fmt.RoundView × List (F P)) :
    (headPlaceSeq (Cl := Cl) ft nm pl p HP lay m).step (m + 1) (.opened s [r₁, r₂] acc) wit =
      some (.post t) := by
  rw [step_close _ _ _ _ rfl _ _ _ _ hwd]
  have hr : (headPlace (Cl := Cl) nm pl p HP).rounds = rounds p :=
    rounds_headPlace (Cl := Cl) nm pl p HP
  have hcl : (colsOf lay acc).length =
      ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).flatMap id).length := by
    rw [← hcols, List.length_map]
  have hstep : (headPlace (Cl := Cl) nm pl p HP).step ft s [r₁, r₂] (colsOf lay acc) =
      .ok (t, (colsOf lay acc).length) := by
    refine Block.step_ok.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [hr]; exact hfit
    · rw [List.take_length, hr]; exact hcols
    · rw [List.take_length, hr, hgs]
      refine head_place_yes ?_ h
      rw [show ([r₁, r₂].map noDigest).take 2 = [r₁, r₂].map noDigest by simp,
        show gs.take p.read.length = gs by rw [← hlen, List.take_length]]
      exact e
    · rw [hr]; exact hcl
  unfold blockStep
  rw [hstep]
  simp

/-- **The close at the head, the whole place.** K2-4's `HeadRows` for the switch — at the chunk's
ENTRY record, which is where `close_head` already reads it and is correct here because the switch
comes first — and the open step's asks at the switch's output. -/
theorem close_head_place {Cl : Type} {ft : Nat} {nm : String} {pl : VerifiableInference.Desc.Place}
    {p : P2} {HP : HeadPar} {lay : List K2ChunkSeq.Slot} {m : Nat} {s t : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))} {gs : List (List (Nat × List UInt64))}
    {a : HeadOwn} {G : ReqGroup} {w : Tw.K2.SwOut} {roots : Nat} {K : Nat}
    {a' : HeadOwn} {st : Statement} {f : ReqFrame} {mine : Array Nat} {L : Model.LinkCtx}
    {out : Proof.LinksResult} {y : E} {cov : Head.Covered} {s₁ : S} {b : HeadOwn}
    (hfit : roundsFit (rounds p) [r₁, r₂] = true) (hcols : ColsOk ft p [r₁, r₂] lay acc)
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (switch : K2HeadSwitch.HeadRows p s (noDigest r₁) (noDigest r₂) gs a G w roots K)
    (asks : HeadOpenAsks HP (K2HeadSwitch.headOut s a w roots) t a' st f mine L out y cov s₁ b)
    (hwd : FlashVerify.Arm.wordsOK [r₁, r₂] (colsOf lay acc) = true)
    (wit : List Fmt.RoundView × List (F P)) :
    (headPlaceSeq (Cl := Cl) ft nm pl p HP lay m).step (m + 1) (.opened s [r₁, r₂] acc) wit =
      some (.post t) :=
  close_head_two hfit hcols hgs switch.groups (K2HeadSwitch.step_of_rows hfit switch)
    (headOpen_of_asks asks) hwd wit

/-! ## 7 The three substantive asks as circuit rows

`HeadOpenAsks`'s `behind`, `front` and `sized` are upstream FUNCTION CALLS, not checks, so a chunk
cannot discharge them directly. Upstream has an iff for each, so each becomes rows. These are the
`.mpr` directions and nothing more; stating them here is what lets a chunk supply rows where the
structure wants a call. -/

/-- **[F7-F9] from rows**, by `Tw.K2.firstBehind_iff`. The caller supplies `firstBehind`'s own asks
(the fresh mask's number is existential, as upstream states it). -/
theorem behind_of_asks {S₀ : Statement} {x : Tw.K2.Front} {sw : Switched} {plain : List E}
    {st : Statement} {f : ReqFrame} {mine : Array Nat}
    (h : ∃ mask, Tw.K2.BehindAsks S₀ x sw plain st f mine mask) :
    Tw.K2.firstBehind S₀ x sw plain = .ok (st, f, mine) :=
  (Tw.K2.firstBehind_iff S₀ x sw plain st f mine).2 h

/-- **[W1 W2] from rows**, by `front_iff`. **This `Front` is `Walk.Props.Front`, a PREDICATE — not
`Tw.K2.Front`, the structure used above.** The two are a namespace apart and an unqualified `Front`
is ambiguous once both are in scope. -/
theorem front_of_pred {X : Johnson.Desc.First.Walk.LinkPub} {l : Nat} {check : Model.ChainCheck}
    {out o : Proof.LinksResult} {L : Model.LinkCtx}
    (h : Johnson.Desc.First.Walk.Props.Front X l check out L o) :
    Johnson.Desc.First.Walk.front X l check out = .ok (L, o) :=
  Johnson.Desc.First.Walk.Props.front_iff.2 h

/-- **[C0] from rows**, by `sizedOk_iff`: the four covered arrays have the length `T`. -/
theorem sized_of_sizes {cov : Head.Covered} {T : Nat} (tokv : cov.tokv.size = T)
    (hOn : cov.hOn.size = T) (hWin : cov.hWin.size = T) (hOnC : cov.hOnC.size = T) :
    VerifiableInference.Desc.First.K2.sizedOk cov T = true :=
  (VerifiableInference.Desc.First.K2.sizedOk_iff cov T).2 ⟨tokv, hOn, hWin, hOnC⟩

end FlashVerify.Lane.Enc.K2HeadPlace
