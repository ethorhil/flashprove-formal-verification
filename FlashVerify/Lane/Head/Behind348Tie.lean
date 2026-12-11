import FlashVerify.Lane.Head.Behind348
import FlashVerify.Lane.Batch.K9Sums
import FlashVerify.Lane.Lookup.K8Claims
import Johnson.Desc.ProofFile.Lot.K9
import Johnson.Desc.First.K8.Whole

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Place 348, half A: the tie to `First.S` (`k9Tests 24`, then `K8.lsTail`)

Design: `docs/lanes/head/frame348-survey.md`; cuts: `docs/lanes/head/frame348-cuts.md`.

* `baGet n`: the lens of half A's part on the record (`.head a`, opened): `ls j = readV a.F.LS j`
  (`j < n`), `merge = a.wo.map (·.sFv)` (`mergeOf`), `hd` (the head is open), `nc = a.F.nClaim`,
  `fd = a.tl.foldDrawn`, `gr = a.tl.groupsRun`, `th = K9.tablesHeld s`, `lt` (the tail is laid).
* `lsRec`: `K8.whole`'s `K8.lsTail` run at the record (`whole_lsTail`: the block's own entry).
* `tests_ok`: a ready part gives `k9Tests Z 24 = some f`, `f s = .ok ()` (Batch's
  `K9Sums.freeSlot_read_iff` for the free slot).
* `lsTail_ok`: on an open head, `lsRec s = .ok s'` with `s'` the record whose `tl.lsTail` is
  `F.LS.extract tl.slotA tl.slotB` (Lookup's `K8Claims.lsTail_run`), nothing else changed.
* `Hand347`: what the cut before 348 hands over (cell reads only), and `behindA_sound` (root).

Premises: `Hand347` (cell reads, the writer of the entry cut), `LsOk` (b: the slots' words are
canonical, Batch's adding writes them), `HeadAt24` (c: the public plan puts the head at
segment 24). No honest-run or completeness lemma; nothing cites `AtMgA`.
-/

namespace FlashVerify.Lane.Head.Behind348Tie

open OnBytes
open OnBytes.Model (HTailF2 Fork)
open OnBytes.Slice (readV)
open VerifiableInference.Desc.First (S Here)
open VerifiableInference.Desc.First.TailClaims (k8LsTail k8PartP K8Part)
open FlashVerify.Contract
open FlashVerify.Lane.Head.Behind348

/-! ## The lens -/

open Classical in
/-- **The lens**: half A's part of the record (at an open head; elsewhere a part that is never
ready). -/
noncomputable def baGet (n : ℕ) (s : S) : BAP n :=
  match s.here with
  | .head a =>
    ⟨fun j => readV a.F.LS j, a.wo.map (·.sFv), a.opened, a.F.nClaim, a.tl.foldDrawn,
      a.tl.groupsRun, VerifiableInference.Desc.K9.tablesHeld s,
      decide (a.tl.lsTail = a.F.LS.extract a.tl.slotA a.tl.slotB)⟩
  | _ => ⟨fun _ => 0, none, false, 0, 0, 0, false, false⟩

/-- `K8.whole`'s `K8.lsTail` run, at the record. -/
def lsRec (s : S) : Except String S :=
  (VerifiableInference.Desc.First.K8.atRecord
    (fun q => (k8LsTail.2 q).map fun q' => ((), q')) s).map (·.2)

/-- The `K8.lsTail` entry of every whole K8 block is `lsRec`. -/
theorem whole_lsTail (p : VerifiableInference.Desc.First.K8.ParW) :
    (VerifiableInference.Desc.First.K8.whole p).after.lookup "K8.lsTail" = some lsRec := by
  simp only [VerifiableInference.Desc.First.K8.whole, k8LsTail, List.map, List.lookup]
  rfl

/-! ## Premises -/

/-- (b) The first `n` slot words are canonical (Batch: every sum the adding writes is,
`Codec.lean`'s `canonE_addE`). -/
def LsOk (n : ℕ) (s : S) : Prop :=
  ∀ F, s.fork? = some F → ∀ j < n, okE (F.LS.getD j zeroE) = true

/-- (c) The public plan puts the head at segment 24. -/
def HeadAt24 (X : OnBytes.Model.Verify.Public) : Prop := (if X.p4 then 2 else 1) * X.NGr = 24

theorem testsWhere24 {X : OnBytes.Model.Verify.Public} (h : HeadAt24 X) :
    VerifiableInference.Desc.K9.testsWhere X 24 0 =
      some (.head, X.H.nLin, ⟨1, 24, 0, X.H.nMsg, X.H.nU⟩) := by
  unfold HeadAt24 at h
  unfold VerifiableInference.Desc.K9.testsWhere
  have hb : (24 == (if X.p4 then 2 else 1) * X.NGr) = true := by rw [h]; rfl
  dsimp only
  rw [if_pos hb]

/-! ## The head is open -/

theorem head_of_hd {n : ℕ} {s : S} (h : (baGet n s).hd = true) :
    ∃ a, s.here = .head a ∧ a.opened = true := by
  unfold baGet at h
  split at h
  · rename_i a ha; exact ⟨a, ha, h⟩
  · simp at h

/-! ## `k9Tests 24` passes -/

open VerifiableInference.Desc.K9 in
/-- **The tests behind the adding pass** (`k9Tests Z 24`): the free slot (Batch's
`freeSlot_read_iff`) and the head's four counts, from a ready part. -/
theorem tests_ok (Z : ProofFile.Pub) (h24 : HeadAt24 Z.p.X) {pl : Pl}
    (hn : pl.n = Z.p.X.H.nMsg) (hl : pl.nLin = Z.p.X.H.nLin) {s : S} (hok : LsOk pl.n s)
    (hr : (baGet pl.n s).ready pl) :
    ∃ f, ProofFile.k9Tests Z 24 = some f ∧ f s = .ok () := by
  obtain ⟨a, ha, hop⟩ := head_of_hd hr.2.2.1
  obtain ⟨hls, hm, -, hnc, hfd, hgr, hth⟩ := hr
  simp only [baGet, ha] at hls hm hnc hfd hgr hth
  have hF : s.fork? = some a.F := by simp [S.fork?, ha, hop]
  have hT : s.tl? = some a.tl := by simp [S.tl?, ha, hop]
  have hM : mergeOf s = a.wo.map (·.sFv) := by simp [mergeOf, ha]
  have hfree : freeSlot Z.p.X.H.nMsg (a.wo.map (·.sFv)) a.F = .ok () := by
    rw [FlashVerify.Lane.Batch.K9Sums.freeSlot_read_iff _ _ _ (hn ▸ hok a.F hF)]
    intro j hj
    rw [hm]
    exact hls ⟨j, hn ▸ hj⟩
  refine ⟨_, by unfold ProofFile.k9Tests; rw [testsWhere24 h24]; rfl, ?_⟩
  simp only [tAtS, hF, hT, hM, there, bind, Except.bind, Option.bind, pure, Except.pure, hfree]
  simp [countsHold, countsAt, claimsCounted, VerifiableInference.Desc.need, hF, hT, hnc, hl,
    hfd, hgr, hth]
  rfl

/-! ## `K8.lsTail` lays the tail -/

/-- The head with its tail laid: `tl.lsTail := F.LS.extract tl.slotA tl.slotB`. -/
def laid (a : VerifiableInference.Desc.First.HeadOwn) : VerifiableInference.Desc.First.HeadOwn :=
  { a with tl := { a.tl with lsTail := a.F.LS.extract a.tl.slotA a.tl.slotB } }

open VerifiableInference.Desc in
/-- **`K8.lsTail` at an open head** (Lookup's `K8Claims.lsTail_run` on the part): the run returns
the record whose head has its tail laid; nothing else changes. -/
theorem lsTail_ok {s : S} {a : VerifiableInference.Desc.First.HeadOwn} (ha : s.here = .head a)
    (hop : a.opened = true) (hfun : (S.funs? s).isSome) :
    lsRec s = .ok { s with here := .head (laid a) } := by
  obtain ⟨funs, hf⟩ := Option.isSome_iff_exists.mp hfun
  have hg : k8PartP.get? s = some ⟨a.tl, funs, a.F⟩ := by
    simp [k8PartP, First.tlForkP, Part.pair, First.tlP, First.forkP, S.tl?, S.fork?, ha, hop, hf]
  unfold lsRec First.K8.atRecord
  rw [hg]
  have hrun := FlashVerify.Lane.Lookup.K8Claims.lsTail_run ⟨a.tl, funs, a.F⟩
  simp only [hrun, Except.map, FlashVerify.Lane.Lookup.K8Claims.layTail]
  obtain ⟨st, book, roots, rowsOwed, failed, check, out, here⟩ := s
  subst ha
  simp [k8PartP, First.tlForkP, Part.pair, First.tlP, First.forkP, S.putTl, S.putFork, hop, laid]

/-- The lens behind the run: the tail is laid, all else as before. -/
theorem baGet_laid (n : ℕ) {s : S} {a : VerifiableInference.Desc.First.HeadOwn}
    (ha : s.here = .head a) :
    baGet n { s with here := .head (laid a) } = (baGet n s).front := by
  have hth : VerifiableInference.Desc.K9.tablesHeld { s with here := .head (laid a) } =
      VerifiableInference.Desc.K9.tablesHeld s := by
    simp only [VerifiableInference.Desc.K9.tablesHeld, S.tl?, S.funs?, ha, laid]
    cases a.opened <;> cases a.t <;> simp [VerifiableInference.Desc.K9.closedList]
  simp only [baGet, ha, hth, BAP.front]
  simp [laid, HTailF2.groupsRun]

/-! ## What the cut before 348 hands over -/

/-- **347's hand-over** (the cut before 348; 347 = l24:p10, K9 Batch's adding at the head): the
entry cells `x` read the record `s` on the seven fields half A tests: `ls` (the first `n` slot
coefficients of `F.LS`), `merge` (`mergeOf`), `hd` (the head is open), `nc` (`F.nClaim`), `fd`
(`tl.foldDrawn`), `gr` (`tl.groupsRun`), `th` (`tablesHeld`). Cell reads only; `lt` is not read
(the step sets it). -/
structure Hand347 {n : ℕ} (x : BACells n (F P)) (s : S) : Prop where
  ls : (absP x).ls = (baGet n s).ls
  merge : (absP x).merge = (baGet n s).merge
  hd : (absP x).hd = (baGet n s).hd
  nc : (absP x).nc = (baGet n s).nc
  fd : (absP x).fd = (baGet n s).fd
  gr : (absP x).gr = (baGet n s).gr
  th : (absP x).th = (baGet n s).th

theorem Hand347.of_read {n : ℕ} {x : BACells n (F P)} {s : S} (h : absP x = baGet n s) :
    Hand347 x s :=
  ⟨by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h], by rw [h]⟩

theorem Hand347.ready {pl : Pl} {x : BACells pl.n (F P)} {s : S} (h : Hand347 x s)
    (hr : (absP x).ready pl) : (baGet pl.n s).ready pl := by
  obtain ⟨a, b, c, d, e, f, g⟩ := hr
  exact ⟨fun j => h.ls ▸ a j, h.merge ▸ b, h.hd ▸ c, h.nc ▸ d, h.fd ▸ e, h.gr ▸ f, h.th ▸ g⟩

theorem Hand347.front {n : ℕ} {x : BACells n (F P)} {s : S} (h : Hand347 x s) :
    (absP x).front = (baGet n s).front := by
  simp only [BAP.front, h.ls, h.merge, h.hd, h.nc, h.fd, h.gr, h.th]

/-! ## The root -/

variable (nP nO : ℕ)

/-- **Place 348, half A, sound at its cuts** (root). For a public tuple `c` meeting half A's
`ChunkSpecR` and a record `s` whose entry cells `x` carry 347's hand-over, link 24's tests behind
the adding pass at `s` (`k9Tests Z 24 = some f`, `f s = .ok ()`), and `K8.lsTail` (`lsRec`, the
whole K8 block's entry, `whole_lsTail`) returns `s'`: the open head `a` with its tail laid,
`s'` read by cells `x'` behind the exit cut; or there is a hash collision.
Premises: `Hand347` (cell reads), `LsOk` (b, Batch), `HeadAt24` (c), `pl` the plan's numbers. -/
theorem behindA_sound (Z : ProofFile.Pub) (h24 : HeadAt24 Z.p.X) {pl : Pl}
    (hn : pl.n = Z.p.X.H.nMsg) (hl : pl.nLin = Z.p.X.H.nLin) {c : ChunkPub nP nO (F P)}
    (hc : ChunkSpecR (RBA pl.n).toR (cutsBA pl) (sbBA pl.n) (fun _ _ => True) (fun _ _ => True)
      (0 : Fin 1) c)
    {x : BACells pl.n (F P)} {s : S} (hdin : digestOf c.digIn = stateHash ((sbBA pl.n).enc x))
    (hand : Hand347 x s) (hok : LsOk pl.n s) :
    (∃ x' s' f a, digestOf c.digOut = stateHash ((sbBA pl.n).enc x') ∧ absP x' = baGet pl.n s' ∧
      ProofFile.k9Tests Z 24 = some f ∧ f s = .ok () ∧ lsRec s = .ok s' ∧
      s.here = .head a ∧ s' = { s with here := .head (laid a) }) ∨ HashCollision := by
  rcases hc.2 x (absP x) hdin rfl with ⟨x', p', hdout, hrel, hseg, _⟩ | hcol
  · obtain ⟨ws, hrun⟩ := hseg
    have hstep : (qBA pl).step 0 (absP x) (ws 0) = some p' := by
      have h' : ((qBA pl).step 0 (absP x) (ws 0)).bind some = some p' := hrun
      simpa using h'
    simp only [qBA] at hstep
    split_ifs at hstep with hrd
    have hr := hand.ready hrd.2
    obtain ⟨f, hf, hfs⟩ := tests_ok Z h24 hn hl hok hr
    obtain ⟨a, ha, hop⟩ := head_of_hd hr.2.2.1
    have hfun : (S.funs? s).isSome := by
      have hth := hr.2.2.2.2.2.2
      simp only [baGet, ha, VerifiableInference.Desc.K9.tablesHeld] at hth
      split at hth
      · rename_i _ funs _ hfs'; simp [hfs']
      · simp at hth
    refine Or.inl ⟨x', _, f, a, hdout, ?_, hf, hfs, lsTail_ok ha hop hfun, ha, rfl⟩
    rw [baGet_laid _ ha, ← hand.front, Option.some_inj.mp hstep]
    exact hrel.symm
  · exact Or.inr hcol

/-! ## A built instance -/

/-- A small plan: two slots, the merge at slot 0, one claim. -/
def plEx : Pl := ⟨2, some 0, 1⟩

theorem plEx_fits : plEx.Fits := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; decide
  · simp only [plEx, Option.some.injEq] at hk
    subst hk
    rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num

/-- The kind at the small plan: its `ChunkSoundR` (the circuit's guarantee). -/
theorem chunkSoundREx (b : Balance (F P)) :
    Ledger.ChunkSoundR (RBA plEx.n).toR (fun _ => (ensemble plEx nP nO plEx_fits (by decide) b).ensemble)
      (cutsBA plEx) (sbBA plEx.n) (fun _ _ => True) (fun _ _ => True) :=
  chunkSoundR plEx nP nO plEx_fits (by decide) b

end FlashVerify.Lane.Head.Behind348Tie
