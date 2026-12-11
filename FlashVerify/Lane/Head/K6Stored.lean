import FlashVerify.Lane.Head.K6Front
import FlashVerify.Lane.Head.K6Guard
import Johnson.Stored.HeadSeatAt
import FlashVerify.Lane.Head.InvFKeep

/-!
# K6-C3: K6's chunk root at the stored block (`hb` names no wrapper)

* `k6Block_stored`: `K6Step.K6Block` (what K6's chunk uses of the block at its index) at the block
  the stored first chain holds at K6's index, `({ guardMark (tested ok st ms (kindWithJoin …)) with
  name := n }).guarded sameReply but`, at entry records where the start test `st` passes. Closed,
  class (c): the guard by `K6Guard.guardK6_stored` (upstream `kindJoinAt_outer`), the lot's
  `guardMark` by `k6_decide_unmarked` (K6's decision at the stored seat leaves no mark), upstream's
  `tested` by the entry test (`k6Block_tested`).
* `chunkSoundR_wired6S`: `K6Pre.chunkSoundP` at the stored block, `hB` closed by `k6Block_stored`,
  the row at the entry test `FromK3Lay6 ∧ st` (`K6RowP.mono`). Its `hb` is the position fact only.
* `chunkSoundR_wired6C`: `chunkSoundR_wired6S` at the stored first chain's list
  (`bs := c.blocksInOrder`), `hf` discharged by `K6Front.frontNotK6_firstChain`. Head's top K6 exit.
* `hb_storedB`: `K6Front.hb_stored` for any block `B` the driver lays at the place.
* `hb_at_link`: `hb` in the chain's flat list at `off + (k + 1)`, given the flat list at that position
  is the guarded link's block `k + 1` (`hoff`). `hoff` is 4.4's `ChainSeq.blocks_at_link hD`
  (`off = (chainPre c).length + linkOff linkOf j`, `linkOf j = Lk.guarded H.same hearsReply`), which
  rests on `BlocksDecomp` (`hD`): (b/c) owned by 4.4, UNPROVED, and ChainSeq is not on lane/head, so
  it is carried here as the premise `hoff`. Reduced, not closed.
* `tested_rounds`, `tested_claims`, `tested_place`, `tested_decide_ok`: what upstream's `tested`
  (Johnson/Stored/HeadSeatAt.lean:177) keeps of a block.

The entry test: upstream's `tested` refuses in front of K6's decision where `startOk W` fails
(the record's request test), and neither K6's hearing nor `FromK3Lay6` checks it, so the stored
root's precondition is `FromK3Lay6 ∧ st` ((b), the incoming cut must hand `st`). `chainBy`
(Frames1.lean:166) merges a `.behind` frame INTO the block it is behind (`Block.andThen`, same index,
no shift); no frame is behind K6's block (the head's only `.behind` candidate is "opened", behind
K7). At the stored files `H.same = ProofFile.sameReply` by definition (`fill`'s `same := fr.same`,
`road.same := T.same`, `PureSeat.same := sameReply`).
-/

namespace FlashVerify.Lane.Head.K6Stored

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.K11Chunk (Rounds SH)
open FlashVerify.Lane.Head.K6Chunk (K6Cells rel6 readSeq sb6 hi0_of_pos)
open FlashVerify.Lane.Head.K6Pre (kindP FwdPre pre6)
open FlashVerify.Lane.Head.K6Hear (TapeLink6 RecOpen6 Lay6 FromK3Lay6 dec row step)
open FlashVerify.Lane.Head.K6Wire (wired6 tapeW6 kind_rounds6 chunkSoundR_wired6)
open FlashVerify.Lane.Head.K6Front (FrontNotK6 hi0_of_front chunkSoundR_wired6F guarded_hear_at
  getElem?_of_mapM frontNotK6_firstChain)
open VerifiableInference.Desc.Kinds.Head (kindWithJoin)

section Front
variable {S Cl : Type}

/-- **`hb` at the stored list for any block the driver lays at the place** (`K6Front.hb_stored`
with the block left open). -/
theorem hb_storedB (H : First.Blocks S Cl) (l : ℕ) (sub : First.ModelPart) (Lk : Link S Cl)
    (hL : First.linkAt H l sub = some Lk) {k : ℕ} {a : Place}
    (ha : (First.addresses (some l) (First.kindsBeforeBatching sub (l == 0)))[k]? = some a)
    {B : Block S Cl} (hk : First.blockAt H a = some B) :
    (Lk.guarded H.same First.hearsReply).blocksInOrder[k + 1]? =
      some (B.guarded H.same First.hearsReply) := by
  unfold First.linkAt at hL
  simp only [Option.bind_eq_bind, Option.pure_def] at hL
  obtain ⟨hear, hh, hL⟩ := Option.bind_eq_some_iff.1 hL
  obtain ⟨bt, -, hL⟩ := Option.bind_eq_some_iff.1 hL
  obtain ⟨cl, -, hL⟩ := Option.bind_eq_some_iff.1 hL
  cases hL
  exact guarded_hear_at _ _ _ ((getElem?_of_mapM _ _ _ k a hh ha).trans hk)

/-- **`hb` in the chain's flat list** at `off + (k + 1)`. `hoff` is 4.4's `blocks_at_link hD` at
link `j` (`off = (chainPre c).length + linkOff linkOf j`): (b/c) owned by 4.4, `BlocksDecomp`
unproved. -/
theorem hb_at_link (H : First.Blocks S Cl) (l : ℕ) (sub : First.ModelPart) (Lk : Link S Cl)
    (hL : First.linkAt H l sub = some Lk) {k : ℕ} {a : Place}
    (ha : (First.addresses (some l) (First.kindsBeforeBatching sub (l == 0)))[k]? = some a)
    {B : Block S Cl} (hk : First.blockAt H a = some B) {bs : List (Block S Cl)} {off : ℕ}
    (hoff : bs[off + (k + 1)]? = (Lk.guarded H.same First.hearsReply).blocksInOrder[k + 1]?) :
    bs[off + (k + 1)]? = some (B.guarded H.same First.hearsReply) :=
  hoff.trans (hb_storedB H l sub Lk hL ha hk)

end Front

/-! ### What upstream's `tested` keeps -/

section Tested
open VerifiableInference.Desc.First (S)
variable {Cl : Type} (ok : Bool) (st : S → Bool) (ms : List (ℕ × ℕ)) (b : Block S Cl)

theorem tested_rounds : (Kinds.Head.tested ok st ms b).rounds = b.rounds := rfl
theorem tested_claims : (Kinds.Head.tested ok st ms b).claims = b.claims := rfl
theorem tested_place : (Kinds.Head.tested ok st ms b).place = b.place := rfl

/-- The tested decision returns only where the block's own returns, with the same state. -/
theorem tested_decide_ok {s s' : S} {rs : List Fmt.RoundView} {gs : List (List (ℕ × List UInt64))}
    (h : (Kinds.Head.tested ok st ms b).decide s rs gs = .ok s') :
    b.decide s rs gs = .ok s' ∧ st s = true := by
  have h' : (if st s then b.decide s rs gs else .error "the request: rows and tokens") = .ok s' := h
  cases hs : st s with
  | true => rw [hs, if_pos rfl] at h'; exact ⟨h', rfl⟩
  | false => rw [hs] at h'; cases h'

end Tested

/-! ### `K6Block` at the stored block (class (c))

At its index in the stored first chain K6's block is
`({ guardMark (tested ok (startOk W) ms (kindWithJoin …)) with name := n }).guarded sameReply hearsReply`:
the lot's block `Head.seatedClaims` (upstream `tested`), seated by `partsAt` with `guardMark` and the
spot's name (Johnson/Desc/ProofFile/OnlineDescriptionFromBlockTables.lean:162), behind the chain's
guard (`firstChain` = `Chain.guarded H.same hearsReply`). -/

section StoredBlock
open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Head.K6Step (K6Block k6Block_bare)
local notation "Cl" => ProofFile.Cl
variable {look : K3.Seat S Cl} {L : Kinds.Head.Seat S} {link piece : ℕ}
  {p : VerifiableInference.Desc.Kinds.Head.Par} {Pre : S → Prop} {B : Block S Cl}

/-- **Behind upstream's `tested`**: at entry records where the start test passes. -/
theorem k6Block_tested (ok : Bool) {st : S → Bool} (ms : List (ℕ × ℕ))
    (hst : ∀ s, Pre s → st s = true) (hB : K6Block Pre B look L link piece p) :
    K6Block Pre (Kinds.Head.tested ok st ms B) look L link piece p where
  rounds := hB.rounds
  place := hB.place
  runs := hB.runs
  decide := fun s rs gs s' hp hd => by
    show (if st s then B.decide s rs gs else .error "the request: rows and tokens") = _
    rw [if_pos (hst s hp)]
    exact hB.decide s rs gs s' hp hd

/-- **Behind the lot's `guardMark`** (any name): where K6's decision leaves no mark. -/
theorem k6Block_mark (n : String)
    (hmk : ∀ s rs gs s', Pre s → (kindWithJoin look L link piece p).decide s rs gs = .ok s' →
      s'.failed = none)
    (hB : K6Block Pre B look L link piece p) :
    K6Block Pre { ProofFile.guardMark B with name := n } look L link piece p where
  rounds := hB.rounds
  place := hB.place
  runs := hB.runs
  decide := fun s rs gs s' hp hd => by
    show (B.decide s rs gs).bind (fun t => match t.failed with
      | none => .ok t
      | some m => .error ("marked: " ++ m)) = _
    rw [hB.decide s rs gs s' hp hd]
    show (match s'.failed with
      | none => (.ok s' : Except String S)
      | some m => .error ("marked: " ++ m)) = _
    rw [hmk s rs gs s' hp hd]

/-- **K6's decision at the stored seat leaves no mark** (class (c)): the ledger is put by
`putFork?`, which returns only an unmarked record; `setHeard` writes the head's slot only;
`setWeightClaim` is the identity. -/
theorem k6_decide_unmarked (claim : OnBytes.Model.Aff → Cl) (h : OnBytes.Model.Head.Shape)
    (iU3 link piece : ℕ) (p : VerifiableInference.Desc.Kinds.Head.Par) {s s' : S}
    {rs : List Fmt.RoundView} {gs : List (List (ℕ × List UInt64))}
    (hd : (kindWithJoin (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p).decide s rs gs
      = .ok s') : s'.failed = none := by
  obtain ⟨g, y, H, F, left, s1, s2, -, -, -, -, h1, h2, he⟩ :=
    (K6Step.k6_decide (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p s s' rs).mp hd
  have k1 : s1.failed = none := by
    change (if s.fork?.isSome then (s.putFork F).unmarked else Except.error "state-put-fork") =
      Except.ok s1 at h1
    split at h1
    · change (match (s.putFork F).failed with
        | none => (Except.ok (s.putFork F) : Except String S)
        | some m => Except.error m) = Except.ok s1 at h1
      split at h1
      · cases h1; assumption
      · cases h1
    · cases h1
  have k2 : s2.failed = s1.failed := by
    dsimp only [Kinds.Head.seatAt] at h2
    split at h2
    · split at h2
      · cases h2; rfl
      · cases h2
    · cases h2
  rw [he]
  exact k2.trans k1

/-- **(iii) `K6Block` at the stored block**, at entry records where the start test passes. Closed:
guard by `K6Guard.guardK6_stored`, mark by `k6_decide_unmarked`, `tested` by `hst`. -/
theorem k6Block_stored (claim : OnBytes.Model.Aff → Cl) (h : OnBytes.Model.Head.Shape)
    (iU3 link piece : ℕ) (p : VerifiableInference.Desc.Kinds.Head.Par) (ok : Bool) {st : S → Bool}
    (ms : List (ℕ × ℕ)) (n : String) (but : VerifiableInference.Desc.Place → Bool)
    (hst : ∀ s, Pre s → st s = true) :
    K6Block Pre
      (({ ProofFile.guardMark (Kinds.Head.tested ok st ms
          (kindWithJoin (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p)) with
          name := n } : Block S Cl).guarded ProofFile.sameReply but)
      (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p :=
  (k6Block_mark n (fun _ _ _ _ _ hd => k6_decide_unmarked claim h iU3 link piece p hd)
    (k6Block_tested ok ms hst (k6Block_bare Pre _ _ link piece p))).guard but
    (K6Guard.guardK6_stored claim h iU3 link piece p)

end StoredBlock

/-! ## The root at the stored block, `hB` closed -/

section RestKept

/-! ### K6's decision keeps the rest at the stored seat (head-6, 15 Nov)

The first chain's record form (`K6Chunk.recH6First`, `firstRelHS`) asks a step to keep the rest
`(book, roots, out, req)`. At the stored seat `Kinds.Head.seatAt h iU3` (upstream
`Johnson/Stored/HeadSeatAt.lean:80`) K6's three writers write only `here`: `setLedger` is
`putFork?` (`State.lean:426`, `putFork` at `:417` writes `here`, `unmarked` returns the state or
refuses), `setHeard` writes `here` (`HeadSeatAt.lean:109-118`), `setWeightClaim` is the identity
(`:119`). So the rest half of `KeptBy6` is proved here; only `Inv` stays a named hypothesis. -/

open VerifiableInference.Desc.First (S)

variable (h : OnBytes.Model.Head.Shape) (iU3 : ℕ)

theorem rest_setLedger {s s1 : S} {F : OnBytes.Model.Fork}
    (e : (Kinds.Head.seatAt h iU3).setLedger s F = .ok s1) :
    FlashVerify.Serial.firstRest s1 = FlashVerify.Serial.firstRest s := by
  change s.putFork? F = .ok s1 at e
  unfold S.putFork? at e
  split at e
  · obtain ⟨rfl, -⟩ := (S.unmarked_ok _ _).mp e
    unfold S.putFork
    split <;> (try split) <;> rfl
  · cases e

theorem rest_setHeard {s s1 : S} {Hd : Kinds.Head.HeardAll}
    (e : (Kinds.Head.seatAt h iU3).setHeard s Hd = .ok s1) :
    FlashVerify.Serial.firstRest s1 = FlashVerify.Serial.firstRest s := by
  unfold Kinds.Head.seatAt at e
  dsimp only at e
  split at e
  · split at e
    · cases e; rfl
    · cases e
  · cases e

/-- **K6's decision keeps the rest at the stored seat.** -/
theorem rest_of_k6Decided {p : Kinds.Head.Par} {s s' : S} {rs : List Fmt.RoundView}
    (hd : K6Chunk.K6Decided (Kinds.Head.seatAt h iU3) p s rs s') :
    FlashVerify.Serial.firstRest s' = FlashVerify.Serial.firstRest s := by
  obtain ⟨_, _, _, _, _, s1, s2, -, -, -, -, h1, h2, rfl⟩ := hd
  exact (rest_setHeard h iU3 h2).trans (rest_setLedger h iU3 h1)

/-- **`KeptBy6` at the stored seat from `Inv` alone**: the rest part is `rest_of_k6Decided`; `Inv`
kept by K6's decision is the one hypothesis left (NAMED; owed by Head). -/
theorem keptBy6_stored {Inv : S → Prop} {H : CutHashI} {hH : H.InStatement} {p : Kinds.Head.Par}
    (hInv : ∀ s (rs : List Fmt.RoundView) s', K6Chunk.K6Decided (Kinds.Head.seatAt h iU3) p s rs s' →
      Inv s → Inv s') :
    K6Chunk.KeptBy6 (K6Chunk.recH6First Inv H hH) (Kinds.Head.seatAt h iU3) p :=
  fun s rs s' hd => ⟨rest_of_k6Decided h iU3 hd, hInv s rs s' hd⟩

/-! ### K6's decision keeps every stored form in place, so it keeps `InvF` (ruling 300) -/

open FlashVerify.Serial (formAt frameAt FPos)
open FlashVerify.Serial.ValueLaw (InvF)
open FlashVerify.Lane.Head.InvFKeep (SameForms ShapeStable RowsStable invF_of_same sameForms_of)

theorem sameForms_putFork (s : S) (F : OnBytes.Model.Fork) : SameForms s (s.putFork F) := by
  obtain ⟨st, book, roots, ro, fl, ck, out, here, req⟩ := s
  -- every case closes by `SameForms.refl` up to defeq: `putFork` writes only the mark's `F`, and the
  -- frames and forms read `L`, `fr`, `row` and `st`, which `{a with F := F}` keeps.
  cases here <;> simp only [S.putFork] <;> (try split) <;> exact SameForms.refl _

theorem sameForms_setLedger {s s1 : S} {F : OnBytes.Model.Fork}
    (e : (Kinds.Head.seatAt h iU3).setLedger s F = .ok s1) : SameForms s s1 := by
  change s.putFork? F = .ok s1 at e
  unfold S.putFork? at e
  split at e
  · obtain ⟨rfl, -⟩ := (S.unmarked_ok _ _).mp e
    exact sameForms_putFork s F
  · cases e

theorem sameForms_setHeard {s s1 : S} {Hd : Kinds.Head.HeardAll}
    (e : (Kinds.Head.seatAt h iU3).setHeard s Hd = .ok s1) : SameForms s s1 := by
  unfold Kinds.Head.seatAt at e
  dsimp only at e
  split at e
  next o ho =>
    split at e
    · cases e
      exact sameForms_of rfl rfl (fun cp => by cases cp <;> simp [frameAt, ho])
        (by simp [formAt, ho]) (fun k => by simp [formAt, ho])
    · cases e
  · cases e

/-- **K6's decision keeps every stored form in place** at the stored seat. -/
theorem sameForms_k6Decided {p : Kinds.Head.Par} {s s' : S} {rs : List Fmt.RoundView}
    (hd : K6Chunk.K6Decided (Kinds.Head.seatAt h iU3) p s rs s') : SameForms s s' := by
  obtain ⟨_, _, _, _, _, s1, s2, -, -, -, -, h1, h2, rfl⟩ := hd
  exact (sameForms_setLedger h iU3 h1).trans (sameForms_setHeard h iU3 h2)

/-- **K6's decision keeps `InvF ShapeOk RowsValid`** at the stored seat (ruling 300), from the two
parameter properties alone: the `hInv` of `keptBy6_stored`. -/
theorem invKept6_invF {p : Kinds.Head.Par} {ShapeOk : S → FPos → OnBytes.Form → Prop}
    {RowsValid : S → Prop} (hS : ShapeStable ShapeOk) (hR : RowsStable RowsValid) :
    ∀ s (rs : List Fmt.RoundView) s', K6Chunk.K6Decided (Kinds.Head.seatAt h iU3) p s rs s' →
      InvF ShapeOk RowsValid s → InvF ShapeOk RowsValid s' :=
  fun _ _ _ hd hi => invF_of_same hS hR (sameForms_k6Decided h iU3 hd) hi

end RestKept

section Chunk

open FlashVerify.Serial (FPos)
open FlashVerify.Serial.ValueLaw (InvF)
open FlashVerify.Lane.Head.InvFKeep (ShapeStable RowsStable)

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

local notation "Cl" => ProofFile.Cl
variable {H : CutHashI} {Inv : First.S → Prop} {lab ft : ℕ}
  (claim : OnBytes.Model.Aff → Cl) (h : OnBytes.Model.Head.Shape) (iU3 : ℕ)
  {link piece : ℕ} {p : VerifiableInference.Desc.Kinds.Head.Par} {lt lPd nsP : ℕ} [NeZero lt]
  {name : String} {but : VerifiableInference.Desc.Place → Bool}

/-- **K6's chunk is sound at the stored block** (`K6Pre.chunkSoundP` at the stored K6 block, its
`K6Block` closed by `k6Block_stored`). The block at `cuts.pos i` is K6's block as the stored first
chain holds it: `guardMark (tested ok st ms (kindWithJoin …))` under the spot's name `n`, behind the
seat's guard (`sameReply`, `but`); at the stored files `ok = laidOk W`, `st = startOk W`, `ms` from
`headBefore`, `claim = asClaim`, `h = W.hS`, `link = l`, `piece = 4`, `p = parOf …`. The entry test
is `FromK3Lay6` and the block's own start test `st` (upstream `tested` refuses in front of K6's
decision where `st` fails, so the incoming cut must hand it; (b), handover).
Premises left: `RecOpen6`, `Lay6` (as `chunkSoundR_wired6`); `hb` (the position fact only:
`hb_at_link` reduces it to `hoff`, 4.4's `blocks_at_link hD`, (b/c) owned by 4.4, `BlocksDecomp`
unproved, and the place fact `blockAt H a = some B`, Head's, open); `hf` ((c),
`frontNotK6_firstChain`; discharged in `chunkSoundR_wired6C`). -/
theorem chunkSoundR_wired6S (hlab : lab < P)
    (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd)
    (hH : H.InStatement)
    (RC : RecOpen6 H (K6Chunk.recH6First Inv H hH) p (Kinds.Head.seatAt h iU3) lt)
    (LY : Lay6 H (K6Chunk.recH6First Inv H hH) p (Kinds.Head.seatAt h iU3) lt lPd (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab))
    (hN : ∀ ch ∈ (step (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd)).channelsWithGuarantees ++
      (step (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd)).channelsWithRequirements, ch.name ≠ name)
    (hK : K6Chunk.KeptBy6 (K6Chunk.recH6First Inv H hH) (Kinds.Head.seatAt h iU3) p) (hHs : H.hash = stateHash)
    (bs : List (VerifiableInference.Desc.Block First.S Cl)) {N : ℕ} (cuts : Cuts (readSeq lab ft bs) N)
    (i : Fin N)
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
    (ok : Bool) (st : First.S → Bool) (ms : List (ℕ × ℕ)) (n : String)
    (hb : bs[cuts.pos i.val]? = some (({ ProofFile.guardMark (Kinds.Head.tested ok st ms
        (kindWithJoin (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p)) with name := n } :
        VerifiableInference.Desc.Block First.S Cl).guarded ProofFile.sameReply but))
    (hf : FrontNotK6 bs)
    (G : CutDigest.Gadget H K6Cells)
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements,
      ch.name ≠ name)
    (stepHint : Var (Msg K6Cells) (F P) →
      (SH (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab).Hr
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd).Hm) (Cell (F P)))
    (entryHint : Var (Msg K6Cells) (F P) → K6Cells (Cell (F P)))
    (stepPad : StepIn K6Cells
      (SH (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab).Hr
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd).Hm) (F P))
    (entryPad : EnIn K6Cells (F P))
    (exitPad : ExIn K6Cells unit (F P)) (nP nO : ℕ)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kindP hH hK hHs bs cuts i (hi0_of_front hb (k6Block_stored claim h iU3 link piece p ok ms n but (Pre := (fun s => FromK3Lay6 p (Kinds.Head.seatAt h iU3) lt lPd nsP s ∧ st s = true))
        (fun _ hs => hs.2)) hf) hlen hb
      (k6Block_stored claim h iU3 link piece p ok ms n but (Pre := (fun s => FromK3Lay6 p (Kinds.Head.seatAt h iU3) lt lPd nsP s ∧ st s = true))
        (fun _ hs => hs.2))
      ((row (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd) name hN).mono (fun _ hs => hs.1))
      G hG stepHint entryHint stepPad entryPad exitPad nP nO).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (FwdPre (readSeq lab ft bs) (pre6 (fun s => FromK3Lay6 p (Kinds.Head.seatAt h iU3) lt lPd nsP s ∧ st s = true))
        (rel6 (K6Chunk.recH6First Inv H hH)) sb6 (cuts.pos i.val) (cuts.pos (i.val + 1))) :=
  K6Pre.chunkSoundP hH hK hHs bs cuts i (hi0_of_front hb (k6Block_stored claim h iU3 link piece p ok ms n but (Pre := (fun s => FromK3Lay6 p (Kinds.Head.seatAt h iU3) lt lPd nsP s ∧ st s = true))
        (fun _ hs => hs.2)) hf) hlen hb
    (k6Block_stored claim h iU3 link piece p ok ms n but (Pre := (fun s => FromK3Lay6 p (Kinds.Head.seatAt h iU3) lt lPd nsP s ∧ st s = true))
        (fun _ hs => hs.2))
    ((row (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd) name hN).mono (fun _ hs => hs.1))
    G hG stepHint entryHint stepPad entryPad exitPad nP nO ens hv hA

/-- **K6's chunk is sound at the stored block, with the block list the stored first chain**
(`chunkSoundR_wired6S` at `bs := c.blocksInOrder` for `First.firstChain HB links several = some c`).
Its `hf : FrontNotK6 bs` is discharged by `K6Front.frontNotK6_firstChain` (class (c), upstream
`flat_places`: block 0 of the first chain is the front frame), so `hf` is no longer bound. `hb` still
indexes this same list (`hb_at_link` is stated over the chain's flat list). `HB`, `links` and
`several` are the first chain's inputs: an instantiation obligation (set to the stored blocks and
the plan's links at the stored files), not closed here.
Scope stated: this removes one bound premise from Head's top K6 exit; it does NOT make K6 reachable
from mainB (K6 still has no consumer outside Head).
Premises left: as `chunkSoundR_wired6S` minus `hf` (`RecOpen6`, `Lay6`, `hb`, the entry test), and
(head-6, firstRelHS re-statement) the relation's `Inv` is fixed to `InvF ShapeOk RowsValid` (ruling 300)
and `KeptBy6` is proved: the rest by `rest_of_k6Decided`, `Inv` by `invKept6_invF` from the parameter
properties `ShapeStable ShapeOk`, `RowsStable RowsValid` (bound here; owed by whoever fixes them). The record form is
`recH6First Inv H hH` = `firstRelHS` (rulings 242/250/251). -/
theorem chunkSoundR_wired6C (hlab : lab < P)
    (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd)
    (ShapeOk : First.S → FPos → OnBytes.Form → Prop) (RowsValid : First.S → Prop)
    (hSh : ShapeStable ShapeOk) (hRv : RowsStable RowsValid) (hH : H.InStatement)
    (RC : RecOpen6 H (K6Chunk.recH6First (InvF ShapeOk RowsValid) H hH) p (Kinds.Head.seatAt h iU3) lt)
    (LY : Lay6 H (K6Chunk.recH6First (InvF ShapeOk RowsValid) H hH) p (Kinds.Head.seatAt h iU3) lt lPd (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab))
    (hN : ∀ ch ∈ (step (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd)).channelsWithGuarantees ++
      (step (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd)).channelsWithRequirements, ch.name ≠ name)
(hHs : H.hash = stateHash)
    (HB : First.Blocks First.S Cl) (links : List First.ModelPart) (several : Bool)
    (c : Chain First.S Cl) (hc : First.firstChain HB links several = some c) {N : ℕ} (cuts : Cuts (readSeq lab ft c.blocksInOrder) N)
    (i : Fin N)
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
    (ok : Bool) (st : First.S → Bool) (ms : List (ℕ × ℕ)) (n : String)
    (hb : c.blocksInOrder[cuts.pos i.val]? = some (({ ProofFile.guardMark (Kinds.Head.tested ok st ms
        (kindWithJoin (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p)) with name := n } :
        VerifiableInference.Desc.Block First.S Cl).guarded ProofFile.sameReply but))
    (G : CutDigest.Gadget H K6Cells)
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements,
      ch.name ≠ name)
    (stepHint : Var (Msg K6Cells) (F P) →
      (SH (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab).Hr
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd).Hm) (Cell (F P)))
    (entryHint : Var (Msg K6Cells) (F P) → K6Cells (Cell (F P)))
    (stepPad : StepIn K6Cells
      (SH (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab).Hr
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd).Hm) (F P))
    (entryPad : EnIn K6Cells (F P))
    (exitPad : ExIn K6Cells unit (F P)) (nP nO : ℕ)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kindP hH (keptBy6_stored h iU3 (invKept6_invF h iU3 hSh hRv)) hHs c.blocksInOrder cuts i (hi0_of_front hb (k6Block_stored claim h iU3 link piece p ok ms n but (Pre := (fun s => FromK3Lay6 p (Kinds.Head.seatAt h iU3) lt lPd nsP s ∧ st s = true))
        (fun _ hs => hs.2)) (frontNotK6_firstChain HB links several c hc)) hlen hb
      (k6Block_stored claim h iU3 link piece p ok ms n but (Pre := (fun s => FromK3Lay6 p (Kinds.Head.seatAt h iU3) lt lPd nsP s ∧ st s = true))
        (fun _ hs => hs.2))
      ((row (wired6 lab p.work lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd) name hN).mono (fun _ hs => hs.1))
      G hG stepHint entryHint stepPad entryPad exitPad nP nO).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (FwdPre (readSeq lab ft c.blocksInOrder) (pre6 (fun s => FromK3Lay6 p (Kinds.Head.seatAt h iU3) lt lPd nsP s ∧ st s = true))
        (rel6 (K6Chunk.recH6First (InvF ShapeOk RowsValid) H hH)) sb6 (cuts.pos i.val) (cuts.pos (i.val + 1))) :=
  chunkSoundR_wired6S claim h iU3 hlab hlt hlPd hH RC LY hN (keptBy6_stored h iU3 (invKept6_invF h iU3 hSh hRv)) hHs c.blocksInOrder cuts i hlen
    ok st ms n hb (frontNotK6_firstChain HB links several c hc) G hG stepHint entryHint stepPad
    entryPad exitPad nP nO ens hv hA

end Chunk

end FlashVerify.Lane.Head.K6Stored
