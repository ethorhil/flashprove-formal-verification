import FlashVerify.Lane.Head.K6WireSound
import Johnson.Desc.First.Driver.PlacesLaw

/-!
# K6-C2: `hi0` discharged (K6's chunk is not the chain's first)

`hi0 : i.val ≠ 0` came from the schedule. Here it follows from K6's block at position
`cuts.pos i` (`hb`) and a public-plan fact about the block list: block 0 is not of kind K6
(`FrontNotK6`). At the stored files that fact is closed by upstream's `flat_places` (the first chain's
places are `flatPlacesOf`, whose first is `frameAt none 0`, of kind `.frame`), or `link_places` for a
link's own list (`frameAt (some l) 0`).

* `hi0_of_front`: `hb` + `FrontNotK6 bs` ⇒ `i.val ≠ 0` (via `hi0_of_pos`).
* `frontNotK6_of_places`: any list whose places start with a frame block.
* `frontNotK6_firstChain`, `frontNotK6_link`: at upstream's first chain and at a link (class (c)).
* `chunkSoundR_wired6F`: `chunkSoundR_wired6` with `hi0` replaced by `FrontNotK6 bs`.
-/

namespace FlashVerify.Lane.Head.K6Front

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
open VerifiableInference.Desc.Kinds.Head (kindWithJoin)

section Front
variable {S Cl : Type}

/-- **The block list's first block is not of kind K6** (a public-plan fact). -/
def FrontNotK6 (bs : List (Block S Cl)) : Prop := ∀ b ∈ bs[0]?, b.place.kind ≠ .K6

/-- K6's block has kind K6. -/
theorem kindWithJoin_kind (look : K3.Seat S Cl) (L : Kinds.Head.Seat S) (link piece : ℕ)
    (p : Kinds.Head.Par) : (kindWithJoin look L link piece p).place.kind = .K6 := rfl

/-- **`hi0` from the plan**: K6's block at `cuts.pos i` and a first block not of kind K6. -/
theorem hi0_of_front {lab ft : ℕ} {look : K3.Seat S Cl} {L : Kinds.Head.Seat S} {link piece : ℕ}
    {p : Kinds.Head.Par} {bs : List (Block S Cl)} {N : ℕ} {cuts : Cuts (readSeq lab ft bs) N}
    {i : Fin N} {B : Block S Cl} (hb : bs[cuts.pos i.val]? = some B) {Pre : S → Prop}
    (hB : K6Step.K6Block Pre B look L link piece p) (hf : FrontNotK6 bs) : i.val ≠ 0 :=
  hi0_of_pos fun h => by
    rw [h] at hb
    exact hf _ hb (by rw [hB.place]; exact kindWithJoin_kind look L link piece p)

/-- A list whose places start with a frame block has `FrontNotK6`. -/
theorem frontNotK6_of_places {bs : List (Block S Cl)} {l : Option ℕ} {rest : List Place}
    (h : bs.map (·.place) = First.frameAt l 0 :: rest) : FrontNotK6 bs := by
  intro b hb hk
  cases bs with
  | nil => simp at hb
  | cons b0 bs =>
    simp only [List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hb
    subst hb
    simp only [List.map_cons, List.cons.injEq] at h
    rw [h.1] at hk
    simp [First.frameAt] at hk

/-- **At upstream's first chain** (class (c), upstream `flat_places`): block 0 is the front frame. -/
theorem frontNotK6_firstChain (H : First.Blocks S Cl) (links : List First.ModelPart)
    (several : Bool) (c : Chain S Cl) (h : First.firstChain H links several = some c) :
    FrontNotK6 c.blocksInOrder :=
  frontNotK6_of_places (First.flat_places H links several c h)

/-- **At a link's own list** (class (c), upstream `link_places`): block 0 is the link's frame. -/
theorem frontNotK6_link (H : First.Blocks S Cl) (l : ℕ) (sub : First.ModelPart) (Lk : Link S Cl)
    (h : First.linkAt H l sub = some Lk) : FrontNotK6 Lk.blocksInOrder :=
  frontNotK6_of_places (First.link_places H l sub Lk h)

/-- **At a guarded link's list** (class (c), upstream `guarded_link_places`): block 0 is the link's
frame, behind the guard as the first chain holds it. -/
theorem frontNotK6_linkG (H : First.Blocks S Cl) (l : ℕ) (sub : First.ModelPart) (Lk : Link S Cl)
    (h : First.linkAt H l sub = some Lk) :
    FrontNotK6 (Lk.guarded H.same First.hearsReply).blocksInOrder :=
  frontNotK6_of_places (First.guarded_link_places H.same First.hearsReply H l sub Lk h)

/-! ### The guarded `hb` at the stored list -/

/-- A `mapM` that returns: its `k`-th value is `f` of the `k`-th argument. -/
theorem getElem?_of_mapM {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β) (k : ℕ) (a : α), l.mapM f = some r → l[k]? = some a → r[k]? = f a
  | [], _, _, _, _, h => by simp at h
  | a0 :: l, r, k, a, hm, hk => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := First.mapM_cons_some f a0 l r hm
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simpa using hb.symm
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk ⊢
      exact getElem?_of_mapM f l bs k a hbs hk

/-- **The guarded link's flat list holds the guarded hear block `k` at position `k + 1`.** -/
theorem guarded_hear_at (same : S → S → Bool) (but : Place → Bool) (Lk : Link S Cl) {k : ℕ}
    {b : Block S Cl} (h : Lk.hear[k]? = some b) :
    (Lk.guarded same but).blocksInOrder[k + 1]? = some (b.guarded same but) := by
  have hk : k < Lk.hear.length := (List.getElem?_eq_some_iff.1 h).1
  unfold Link.blocksInOrder
  rw [List.getElem?_append_left (by simp [Link.guarded]; omega),
    List.getElem?_append_left (by simp [Link.guarded]; omega),
    List.getElem?_append_left (by simp [Link.guarded]; omega)]
  simp [Link.guarded, h]

/-- **The new `hb` holds at the stored list, given the place**: in a link that `linkAt` lays (as the
first chain lays it, behind the guard `Chain.guarded H.same hearsReply`), where the `k`-th address of
the segment's kinds is a place `a` at which the driver's block is K6's, the guarded link's flat list
holds `Block.guarded H.same hearsReply (kindWithJoin …)` at position `k + 1`. -/
theorem hb_stored (H : First.Blocks S Cl) (l : ℕ) (sub : First.ModelPart) (Lk : Link S Cl)
    (hL : First.linkAt H l sub = some Lk) {k : ℕ} {a : Place}
    (ha : (First.addresses (some l) (First.kindsBeforeBatching sub (l == 0)))[k]? = some a)
    {look : K3.Seat S Cl} {L : Kinds.Head.Seat S} {link piece : ℕ} {p : Kinds.Head.Par}
    (hk : First.blockAt H a = some (kindWithJoin look L link piece p)) :
    (Lk.guarded H.same First.hearsReply).blocksInOrder[k + 1]? =
      some ((kindWithJoin look L link piece p).guarded H.same First.hearsReply) := by
  unfold First.linkAt at hL
  simp only [Option.bind_eq_bind, Option.pure_def] at hL
  obtain ⟨hear, hh, hL⟩ := Option.bind_eq_some_iff.1 hL
  obtain ⟨bt, -, hL⟩ := Option.bind_eq_some_iff.1 hL
  obtain ⟨cl, -, hL⟩ := Option.bind_eq_some_iff.1 hL
  cases hL
  exact guarded_hear_at _ _ _ ((getElem?_of_mapM _ _ _ k a hh ha).trans hk)

end Front

/-! ## The root with `hi0` discharged -/

section Chunk

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {S Cl : Type} {H : CutHashI} {RF : K6Chunk.RecH6 S} {lab ft : ℕ}
  {look : VerifiableInference.Desc.K3.Seat S Cl} {L : VerifiableInference.Desc.Kinds.Head.Seat S}
  {link piece : ℕ} {p : VerifiableInference.Desc.Kinds.Head.Par} {lt lPd nsP : ℕ} [NeZero lt]
  {name : String}

/-- **K6's chunk is sound, `hi0` from the plan** (`chunkSoundR_wired6` with `hi0_of_front`): as
`chunkSoundR_wired6` (`Rounds`, `TapeLink6` built; premises `RecOpen6`, `Lay6`), with `hi0` replaced
by `FrontNotK6 bs` (class (c): `frontNotK6_firstChain` at upstream's first chain). -/
theorem chunkSoundR_wired6F (hlab : lab < P)
    (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd)
    (RC : RecOpen6 H RF p L lt)
    (LY : Lay6 H RF p L lt lPd (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab))
    (hN : ∀ ch ∈ (step (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd)).channelsWithGuarantees ++
      (step (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd)).channelsWithRequirements, ch.name ≠ name)
    (hH : H.InStatement) (hK : K6Chunk.KeptBy6 RF L p) (hHs : H.hash = stateHash)
    (bs : List (VerifiableInference.Desc.Block S Cl)) {N : ℕ} (cuts : Cuts (readSeq lab ft bs) N)
    (i : Fin N)
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
    {B : VerifiableInference.Desc.Block S Cl} (hb : bs[cuts.pos i.val]? = some B)
    (hB : K6Step.K6Block (FromK3Lay6 p L lt lPd nsP) B look L link piece p) (hf : FrontNotK6 bs)
    (G : CutDigest.Gadget H K6Cells)
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements,
      ch.name ≠ name)
    (stepHint : Var (Msg K6Cells) (F P) →
      (SH (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab).Hr
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd).Hm) (Cell (F P)))
    (entryHint : Var (Msg K6Cells) (F P) → K6Cells (Cell (F P)))
    (stepPad : StepIn K6Cells
      (SH (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab).Hr
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd).Hm) (F P))
    (entryPad : EnIn K6Cells (F P))
    (exitPad : ExIn K6Cells unit (F P)) (nP nO : ℕ)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kindP hH hK hHs bs cuts i (hi0_of_front hb hB hf) hlen hb hB
      (row (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd) name hN)
      G hG stepHint entryHint stepPad entryPad exitPad nP nO).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (FwdPre (readSeq lab ft bs) (pre6 (FromK3Lay6 p L lt lPd nsP)) (rel6 RF) sb6
        (cuts.pos i.val) (cuts.pos (i.val + 1))) :=
  chunkSoundR_wired6 hlab hlt hlPd RC LY hN hH hK hHs bs cuts i (hi0_of_front hb hB hf) hlen hb hB G hG
    stepHint entryHint stepPad entryPad exitPad nP nO ens hv hA

end Chunk

end FlashVerify.Lane.Head.K6Front
