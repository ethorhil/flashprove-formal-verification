import FlashVerify.Lane.Head.HeadFront
import FlashVerify.Lane.Head.K7Tie
import Johnson.Top.H0.Tw.K2C.HeadLink
import Johnson.Top.H0.Tw.K2C.HeadUnheard
import Johnson.Desc.Ok.PlanWritten.SizedLit
import Johnson.Top.H0.Walk.FrameLot

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The head front's tie to `First.S`: the chunk's step is `headFrontQ`

Design: `docs/lanes/head/enterHead-survey.md` ("Design").

* `hfGet`: the lens of the part `HFP` on the record: `bt` (between, unmarked), `ent` (K7's `entS`),
  `inL`, `link`, `fr` (`FrameOk`: the frame's plan facts), `co` (the codes are the stored ones).
* `stored_groupL`, `stored_links`: the stored-file facts, by the kernel.
* `firstFront_ok`: F0–F6 pass, from the frame and code facts.
* **`tie_front`**: a ready part of `s` (the circuit's test) gives `headFrontQ tl s = .ok s'` with
  `hfGet s' = (hfGet s).front`, `entS s' = true`, `HeadUnheard tl s'`, `s'.lookHeard? = none`.
* **`front_sound`** (root): the chunk's `ChunkSpecR` (its circuit) and the entry cut's cells reading
  the record (`absP x = hfGet s`, the earlier chunk's guarantee) give the same about the true record,
  with `s'` behind the exit cut; or a `HashCollision`.
* 337 (link 24's laid frame, `layFront l`, three `need`s, state unchanged) is covered by the same
  chunk: `lay_ok` (the step's test makes the `need`s pass), `head_lay_ok`, `laid_ok` (the block).
* `Hand336`: what Layers' 336 (l23:p13, link 23's cleared frame) hands across the entry cut: the
  cells read the record on `bt inL link fr co` (not `ent`). Docs: `docs/lanes/head/frames-head.md`.
* `front_first`: the accept's `between`, `firstDue`, `firstFront … = .ok x` (`K2ChainFirst.LinkRows`'
  `here`, `due`, `front` shape) and `s'.st = x.st`.

No honest-run or completeness lemma; nothing cites `AtMgA`.
-/

namespace FlashVerify.Lane.Head.HeadFrontTie

open OnBytes
open OnBytes.Model (HTailF2)
open VerifiableInference.Desc.Ground (ok groupL newGroupL newGroupP withGroup)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.First.K2 (headFrontQ HeadUnheard front_unheard headFrontQ_fr
  headFrontQ_groups)
open VerifiableInference.PlanWritten (proofSizedFull)
open Johnson.Desc.First.Walk (firstDue layFront)
open Johnson.Desc.First.Walk.Seat (headFrame headFrame_lay)
open VerifiableInference.Desc (roundlessBlock need)
open FlashVerify.Contract
open FlashVerify.Lane.Head.HeadFront
open FlashVerify.Lane.Head.K7Tie (entS)

/-- The frame's plan facts the front reads: the first message is due, the shape's link count,
code and mask code are the stored request's, and the group list is longer than the link list. -/
def FrameOk (f : ReqFrame) : Bool :=
  (f.next == .first) && f.shape.link.length == proofSizedFull.request.link.length &&
    f.shape.code == proofSizedFull.request.code &&
    f.shape.maskCode == proofSizedFull.request.maskCode &&
    decide (f.shape.link.length < f.groups.size)

/-- **The lens**: the head front's part of the record. -/
def hfGet (s : S) : HFP :=
  ⟨s.atBetween && s.failed.isNone, entS s, s.check.inLink, s.check.frame.link,
    FrameOk s.check.frame, decide (s.st.codes = proofSizedFull.codes)⟩

/-! ## Stored-file facts (kernel) -/

/-- (c) The stored codes pass the new group's test at the stored request's codes. -/
theorem stored_groupL :
    ok (groupL proofSizedFull.codes proofSizedFull.request.code proofSizedFull.request.maskCode)
      = true := by decide +kernel

/-- (c) The stored request has 25 links. -/
theorem stored_links : proofSizedFull.request.link.length = 25 := by decide +kernel

/-! ## F0–F6 pass -/

theorem firstFront_ok {St : Statement} {f : ReqFrame} (h1 : (f.next == .first) = true)
    (h0 : f.link ≠ 0) (h2 : f.link < f.shape.link.length) (h3 : f.link < f.groups.size)
    (hg : ok (groupL St.codes f.shape.code f.shape.maskCode) = true) :
    ∃ x, _root_.Tw.K2.firstFront St f = .ok x := by
  unfold _root_.Tw.K2.firstFront _root_.Tw.K2.newGroupG
  have hn : (f.next != .first) = false := by simp [bne, h1]
  have hz : (f.link == 0) = false := by simpa using h0
  rw [if_neg (by simp [hn]), if_neg (by simp [hz]), Array.getElem?_eq_getElem h3,
    List.getElem?_eq_getElem h2]
  simp only [newGroupP, newGroupL, _root_.Tw.K2.dOf, hg, if_true]
  exact ⟨_, rfl⟩

/-! ## The tie -/

variable (l : ℕ)

/-- **The tie**: at a record `s` whose part passes the step's test (`l` a link number of the stored
request, not 0), the real step `headFrontQ tl` accepts, and the part behind is the part's front. -/
theorem tie_front (tl : HTailF2) (hl0 : l ≠ 0) (hl : l < proofSizedFull.request.link.length)
    {s : S} (hr : (hfGet s).ready l) :
    ∃ s', headFrontQ tl s = .ok s' ∧ hfGet s' = (hfGet s).front ∧ entS s' = true ∧
      HeadUnheard tl s' ∧ s'.lookHeard? = none := by
  obtain ⟨hbt, hinL, hlink, hfr, hco⟩ := hr
  simp only [hfGet, Bool.and_eq_true, Option.isNone_iff_eq_none] at hbt hinL hlink hfr hco
  simp only [FrameOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfr
  obtain ⟨⟨⟨⟨hnext, hlen⟩, hcode⟩, hmask⟩, hgr⟩ := hfr
  obtain ⟨hat, hfail⟩ := hbt
  have hco' : s.st.codes = proofSizedFull.codes := of_decide_eq_true hco
  have h2 : s.check.frame.link < s.check.frame.shape.link.length := by rw [hlink, hlen]; exact hl
  obtain ⟨x, hx⟩ := firstFront_ok (St := s.st) (f := s.check.frame) (by simpa using hnext)
    (by rw [hlink]; exact hl0) h2 (by omega)
    (by rw [hco', hcode, hmask]; exact stored_groupL)
  have hdue : firstDue s.check = true := by simp [firstDue, hinL, h2]
  have hacc : ∃ s', headFrontQ tl s = .ok s' := by
    unfold headFrontQ
    rw [if_neg (by simp [hat]), if_neg (by simp [hdue]), hx]
    simp only [Except.bind, S.enterHead?, S.enterHead, if_pos hat, S.unmarked, hfail]
    exact ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ := hacc
  obtain ⟨a, ha, hop, htl, hlh⟩ := front_unheard hs'
  obtain ⟨_, _, _, _, _, _, _, hchk⟩ := headFrontQ_fr hs'
  have hcodes := (headFrontQ_groups hs').1
  refine ⟨s', hs', ?_, ?_, ⟨a, ha, hop, htl, hlh⟩, ?_⟩
  · simp only [hfGet, HFP.front, S.atBetween, ha, hchk, hcodes, entS, hop]
    rfl
  · simp [entS, ha, hop]
  · simp [S.lookHeard?, ha, hop]

/-- **Bridge to `K2ChainFirst`**: an accept of `headFrontQ` has `between`, `firstDue` and an accept
of `firstFront` on the record's statement and frame, whose statement is the one behind. -/
theorem front_first {tl : HTailF2} {s s' : S} (h : headFrontQ tl s = .ok s') :
    s.here = .between ∧ firstDue s.check = true ∧
      ∃ x, _root_.Tw.K2.firstFront s.st s.check.frame = .ok x ∧ s'.st = x.st := by
  obtain ⟨x, s₁, a, k⟩ := (VerifiableInference.Desc.First.K2.headFrontQ_iff tl s s').1 h
  refine ⟨?_, k.due, x, k.front, by rw [k.out]⟩
  have hb := k.between
  unfold S.atBetween at hb
  split at hb <;> simp_all

/-! ## 337: link `l`'s laid frame, tested by the same cells -/

/-- **337's step passes**: at a record whose part passes the step's test, link `l`'s laid frame
`layFront l` passes its three `need`s (between; `firstDue`; the frame stands at `l`) and hands the
record on unchanged. -/
theorem lay_ok (hl : l < proofSizedFull.request.link.length) {s : S} (hr : (hfGet s).ready l) :
    layFront l s = .ok s := by
  obtain ⟨hbt, hinL, hlink, hfr, _⟩ := hr
  simp only [hfGet, Bool.and_eq_true] at hbt hinL hlink hfr
  simp only [FrameOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfr
  obtain ⟨⟨⟨⟨_, hlen⟩, _⟩, _⟩, _⟩ := hfr
  have hdue : firstDue s.check = true := by simp [firstDue, hinL, hlink, hlen, hl]
  simp [layFront, need, hbt.1, hdue, hlink]
  rfl

/-- The head frame's `lay` (the stored lot's laid block at the head's link) is `layFront l`: it
passes and hands the record on. -/
theorem head_lay_ok (X first W) (hl : l < proofSizedFull.request.link.length) {s : S}
    (hr : (hfGet s).ready l) : (headFrame X l first W).lay s = .ok s := by
  rw [headFrame_lay]; exact lay_ok l hl hr

/-- The laid block itself (`roundlessBlock … (headFrame …).lay`, the shape of `frameBlocks`' and
`Link.blocksInOrder`'s laid block): its decision passes and hands the record on. -/
theorem laid_ok {Cl : Type} (nm : String) (ch : ℕ) (lk : Option ℕ) (pc : ℕ) (X first W)
    (hl : l < proofSizedFull.request.link.length) {s : S} (hr : (hfGet s).ready l) (rs os) :
    (roundlessBlock (Cl := Cl) nm ch lk pc (headFrame X l first W).lay).decide s rs os = .ok s :=
  head_lay_ok l X first W hl hr

/-! ## What Layers' 336 hands across the entry cut -/

/-- **336's hand-over** (owner Layers; 336 = l23:p13, link 23's cleared frame, the chunk before the
entry cut): the entry cut's cells `x` read the record `s` on the five fields the head front tests:
`bt` (between and unmarked), `inL`, `link`, `fr` (`FrameOk`), `co` (the codes are the stored ones).
Only cell reads, no fact: each fact is tested here (337's `need`s and the step's test). `ent` is not
read: the step sets it. -/
structure Hand336 (x : HFCells (F P)) (s : S) : Prop where
  bt : (absP x).bt = (hfGet s).bt
  inL : (absP x).inL = (hfGet s).inL
  link : (absP x).link = (hfGet s).link
  fr : (absP x).fr = (hfGet s).fr
  co : (absP x).co = (hfGet s).co

/-- The full read gives the hand-over. -/
theorem Hand336.of_read {x : HFCells (F P)} {s : S} (h : absP x = hfGet s) : Hand336 x s :=
  ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩

theorem Hand336.ready {x : HFCells (F P)} {s : S} (h : Hand336 x s) (hr : (absP x).ready l) :
    (hfGet s).ready l := by
  obtain ⟨a, b, c, d, e⟩ := hr
  exact ⟨h.bt ▸ a, h.inL ▸ b, h.link ▸ c, h.fr ▸ d, h.co ▸ e⟩

theorem Hand336.front {x : HFCells (F P)} {s : S} (h : Hand336 x s) :
    (absP x).front = (hfGet s).front := by
  simp only [HFP.front, h.inL, h.link, h.fr, h.co]

/-! ## The root: the chunk's guarantee about the true record -/

variable (nP nO : ℕ) (hlP : l < P)

/-- **337 + the head front, sound at their cuts** (root). For an accepted public tuple `c` of the
chunk's ensemble and a record `s` whose entry cells `x` carry 336's hand-over (`Hand336 x s`, owner
Layers), link `l`'s laid frame `layFront l` passes at `s` (337, state unchanged) and the real step
`headFrontQ tl` accepts at `s` with `s'` (338's front), `s'` read by cells `x'` behind the exit cut,
entered and unopened, its head unheard; or there is a hash collision. -/
theorem front_sound_laid (tl : HTailF2) (hl0 : l ≠ 0) (hl : l < proofSizedFull.request.link.length)
    {c : ChunkPub nP nO (F P)}
    (hc : ChunkSpecR RHF.toR (cutsHF l) sbHF (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) c)
    {x : HFCells (F P)} {s : S} (hdin : digestOf c.digIn = stateHash (sbHF.enc x))
    (hand : Hand336 x s) :
    (∃ x' s', digestOf c.digOut = stateHash (sbHF.enc x') ∧ absP x' = hfGet s' ∧
      layFront l s = .ok s ∧ headFrontQ tl s = .ok s' ∧ entS s' = true ∧ HeadUnheard tl s' ∧
      s'.lookHeard? = none) ∨ HashCollision := by
  rcases hc.2 x (absP x) hdin rfl with ⟨x', p', hdout, hrel, hseg, _⟩ | hcol
  · obtain ⟨ws, hrun⟩ := hseg
    have hstep : (qHF l).step 0 (absP x) (ws 0) = some p' := by
      have h' : ((qHF l).step 0 (absP x) (ws 0)).bind some = some p' := hrun
      simpa using h'
    simp only [qHF] at hstep
    split_ifs at hstep with hrd
    have hr := hand.ready l hrd.2
    obtain ⟨s', hs', hget, hent, hun, hlh⟩ := tie_front l tl hl0 hl hr
    refine Or.inl ⟨x', s', hdout, ?_, lay_ok l hl hr, hs', hent, hun, hlh⟩
    rw [hget, ← hand.front, Option.some_inj.mp hstep]
    exact hrel.symm
  · exact Or.inr hcol

/-- **The head front's soundness at its cuts** (root, the form `K7FromFront.front_sound_k7` reads):
`front_sound_laid` without 337's conjunct. Entry premise: 336's hand-over `Hand336 x s` only. -/
theorem front_sound (tl : HTailF2) (hl0 : l ≠ 0) (hl : l < proofSizedFull.request.link.length)
    {c : ChunkPub nP nO (F P)}
    (hc : ChunkSpecR RHF.toR (cutsHF l) sbHF (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) c)
    {x : HFCells (F P)} {s : S} (hdin : digestOf c.digIn = stateHash (sbHF.enc x))
    (hand : Hand336 x s) :
    (∃ x' s', digestOf c.digOut = stateHash (sbHF.enc x') ∧ absP x' = hfGet s' ∧
      headFrontQ tl s = .ok s' ∧ entS s' = true ∧ HeadUnheard tl s' ∧ s'.lookHeard? = none) ∨
      HashCollision := by
  rcases front_sound_laid l nP nO tl hl0 hl hc hdin hand with
    ⟨x', s', h1, h2, _, h3, h4, h5, h6⟩ | hcol
  · exact Or.inl ⟨x', s', h1, h2, h3, h4, h5, h6⟩
  · exact Or.inr hcol

/-! ## A built instance: link 24 -/

theorem p24 : (24 : ℕ) < P := by
  rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num

/-- The chunk kind at link 24: its `ChunkSoundR` (the circuit's guarantee). -/
theorem chunkSoundR24 (b : Balance (F P)) :
    Ledger.ChunkSoundR RHF.toR (fun _ => (ensemble 24 nP nO p24 b).ensemble) (cutsHF 24) sbHF
      (fun _ _ => True) (fun _ _ => True) :=
  chunkSoundR 24 nP nO p24 b

/-- **The root at link 24** (337 = link 24's laid frame, 338's front): a tuple meeting the link-24
chunk's `ChunkSpecR` (what `chunkSoundR24` gives at each accepted balance check) and entry cells
carrying 336's hand-over give `layFront 24 s = .ok s` and `headFrontQ tl s = .ok s'` behind the exit
cut, or a hash collision. -/
theorem front_sound24 (tl : HTailF2) {c : ChunkPub nP nO (F P)}
    (hc : ChunkSpecR RHF.toR (cutsHF 24) sbHF (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) c)
    {x : HFCells (F P)} {s : S} (hdin : digestOf c.digIn = stateHash (sbHF.enc x))
    (hand : Hand336 x s) :
    (∃ x' s', digestOf c.digOut = stateHash (sbHF.enc x') ∧ absP x' = hfGet s' ∧
      layFront 24 s = .ok s ∧ headFrontQ tl s = .ok s' ∧ entS s' = true ∧ HeadUnheard tl s' ∧
      s'.lookHeard? = none) ∨ HashCollision :=
  front_sound_laid 24 nP nO tl (by decide) (by rw [stored_links]; decide) hc hdin hand

end FlashVerify.Lane.Head.HeadFrontTie
