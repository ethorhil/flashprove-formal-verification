import FlashVerify.Lane.Enc.K2Record
import FlashVerify.Lane.Enc.K2ChunkRoundsEns
import FlashVerify.Lane.Enc.K2Instances

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-Cs, part 2: the rounds chunk's ensemble on the record with blobs and the stored plan

K2-C's rounds-chunk ensemble (`K2ChunkRoundsEns.ensemble`) at:
* the record with blobs (`Contract.Parts`: the `d[0]` handle via Batch's `d0Blob`, one handle per
  generator row, the core cells; form `p.form`, `Lr` cells, the core's cells `iR`/`iS`/`iG`), `RV Lr`
  (a 32-bit range row) with `hRVA` (`rv_assume`), `hRVg` (no lookups), `hRVr` (no pushes); chunk `i`
  after the run's first (`hi`, lead 4.7: forward clause only, no start obligation);
* the stored K2 place **A0:1** (`proof:c1:l1:p1`, the first of the 25 rows, `K2Instances.rows`):
  the two round entries `e1A`/`e2A` are the plan's (`entries_A`: `rounds pA` gives them, by `rfl`),
  the send plan `plK2` (own = false, a 29-coordinate seed point and its factor: 30 drawn elements,
  one seed, 4 answers, one tree) has the plan's shape (`plK2_sd`, `plK2_ans`, `plK2_answers`,
  `plK2_trees`, by `rfl`), the group is the row's (`grpA`), and the round-fact rows' numbers (`lab`,
  counter 1980, 4 seed message words, work 0 / 20, 140 / 55 verifier blocks) are the payload's;
  every plan fact by `decide`/`norm_num` on these small numbers (nothing is unrolled, `reqGroups` is
  never evaluated).

* **`ensemble_soundnessA`**, **`chunkSoundRA`**: `ChunkSpecR` for the rounds chunk `i`
  (`cuts.pos i = 0`) at every balance check, for any record split `p`, cap (`cuts`), hints and pads.
-/

namespace FlashVerify.Lane.Enc.K2RecordInst

open VerifiableInference.Desc
open VerifiableInference.Desc.First.K2 (P2 rounds)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkRounds
open FlashVerify.Lane.Enc.K2ChunkRoundsInst (TH E0)
open FlashVerify.Lane.Enc.K2Chunk (sb)
open FlashVerify.Lane.Enc.K2Record
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## The stored place A0:1 -/

/-- The first written K2 row (A0:1, `proof:c1:l1:p1`). -/
def rowA : K2Instances.Row := K2Instances.rows.headD default

/-- Its numbers as the kind's. -/
abbrev pA : P2 := rowA.p2

theorem rowA_name : rowA.name = "A0:1" := rfl

/-- The `SEND seed` round's entry: one root (32 message bytes), 30 drawn elements, one not 0. -/
def e1A : Fmt.Entry := { name := "SEND seed", msg := 32, roots := 1, drawE := 30, drawNZ := 1 }

/-- The `LOC` round's entry: 20 work bits, 4 answers (96 bytes), 219 positions below `2^23`. -/
def e2A : Fmt.Entry := { name := "LOC", work := 20, msg := 96, answers := 4, poss := 219, logN := 23 }

/-- **The two entries are the plan's.** -/
theorem entries_A : (rounds pA).map (·.entry) = [e1A, e2A] := rfl

theorem grpA : pA.grp = 1 := rfl

/-- **The send plan at A0:1** (K2's send is not the link's own). -/
abbrev plK2 : Send.SendPlan := ⟨false, 29, 1, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num,
  by norm_num⟩

theorem plK2_sd : plK2.sd = e1A.drawE := rfl
theorem plK2_ans : plK2.ans = e1A.drawNZ := rfl
theorem plK2_answers : plK2.need + 0 = e2A.answers := rfl
theorem plK2_trees : plK2.trees = e1A.roots := rfl

/-- The payload's round-fact numbers: the label, the seed round's counter (1980; LOC is 1981),
the seed message's words (`msg / 8`), the verifier blocks of the two queries. -/
abbrev labA : ℕ := 1179798785
abbrev r0A : ℕ := 1980
abbrev nRA : ℕ := 4
abbrev K1A : ℕ := 140
abbrev K2A : ℕ := 55

theorem nRA_msg : 8 * nRA = e1A.msg := rfl

instance : NeZero (ProvableType.size (fields nRec)) := ⟨by decide⟩

theorem size_openA : ProvableType.size (OpenIn nRec plK2.sd plK2.need 0 e2A.poss) = 430 := rfl

instance : NeZero (ProvableType.size (OpenIn nRec plK2.sd plK2.need 0 e2A.poss)) :=
  ⟨by rw [size_openA]; decide⟩

theorem rvg (n : ℕ) : ∀ c ∈ (RV n).channelsWithGuarantees,
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  intro c hc
  rw [rv_guar] at hc
  simp at hc

/-! ## The ensemble, on the record with blobs

The record is a `Parts` (`Contract/BlobParts.lean`: the `d[0]` handle, one handle per generator
row, the core cells), its form `p.form`; `Lr` is its number of cells at the plan
(`Parts.cells_length`: `32 + 32 · nG + |core|`), `iR`/`iS`/`iG` the core's roots / settled /
group cells. Chunk `i` is not the run's first (`hi`, lead 4.7): the start clause is the front's,
so no preimage of the record's handles is needed. -/

variable (p : Parts stateHashI First.S) (Lr : ℕ) (iR iS iG : Fin Lr) (T iF : ℕ) [NeZero T] (hT : T < 2 ^ 50)
  [NeZero (ProvableType.size (fields Lr))]
  [NeZero (ProvableType.size (OpenIn Lr plK2.sd plK2.need 0 e2A.poss))]
  (h21 : 2 ≤ ProvableType.size (fields Lr)) (hL1 : 8 * (ProvableType.size (fields Lr) + 2) < 2 ^ 64)
  (h22 : 2 ≤ ProvableType.size (OpenIn Lr plK2.sd plK2.need 0 e2A.poss))
  (hL2 : 8 * (ProvableType.size (OpenIn Lr plK2.sd plK2.need 0 e2A.poss) + 2) < 2 ^ 64)
  {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {lay : List Slot}
  (cuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (i : Fin N) (h0 : cuts.pos i.val = 0)
  (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1) (hi : i.val ≠ 0)
  (stepHint : Var (Msg Cut) (F P) → TH Lr plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A (Cell (F P)))
  (entryHint : Var (Msg Cut) (F P) → E0 Lr (Cell (F P)))
  (stepPad : StepIn Cut (TH Lr plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A) (F P))
  (entryPad : EnIn (E0 Lr) (F P)) (exitPad : ExIn Cut unit (F P))

/-- **The rounds chunk's ensemble at A0:1 and the record with blobs.** -/
def ensembleA (balance : Balance (F P)) : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  K2ChunkRoundsEns.ensemble plK2 0 Lr iR iS iG pA.grp 1 T iF labA r0A nRA e1A e2A 0 K1A 20 K2A
    rfl (by norm_num) (by norm_num) (RV Lr) p.form hT
    (by norm_num) (Or.inl rfl) (by norm_num) rfl rfl (by decide) (by decide)
    (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩) (by decide) rfl rfl rfl (by decide) (by decide)
    h21 hL1 h22 hL2 cuts i h0 hlen (rv_assume Lr) hi (rvg Lr) (rv_req Lr) stepHint entryHint stepPad
    entryPad exitPad balance

/-- The record relation of chunk A on the record with blobs (`unique` up to a collision). -/
abbrev relA : StateRelR (St First.S) :=
  K2ChunkCells.rel stateHashI (encS p.form) (encO p.form plK2.sd plK2.need 0 e2A.poss) (frS p.form T iF)
    stateHashI_inStatement (encS_binds p.form) (encO_binds p.form)

/-- **K2-Cs: the rounds chunk at A0:1 on the record with blobs is sound** (forward clause; chunk
`i` after the run's first). At every balance check, each public tuple meets `ChunkSpecR` for chunk
`i` (`cuts.pos i = 0`): every record behind `digIn` goes, by `seq`'s position 0, to an opened state
behind `digOut`, or a BLAKE2b collision. -/
theorem ensemble_soundnessA (balance : Balance (F P)) :
    (ensembleA p Lr iR iS iG T iF hT h21 hL1 h22 hL2 cuts i h0 hlen hi stepHint entryHint stepPad entryPad
      exitPad balance (nP := nP) (nO := nO)).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (relA p T iF) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  K2ChunkRoundsEns.ensemble_soundness plK2 0 Lr iR iS iG pA.grp 1 T iF labA r0A nRA e1A e2A 0 K1A 20 K2A
    rfl (by norm_num) (by norm_num) (RV Lr) p.form hT
    (by norm_num) (Or.inl rfl) (by norm_num) rfl rfl (by decide) (by decide)
    (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩) (by decide) rfl rfl rfl (by decide) (by decide)
    h21 hL1 h22 hL2 cuts i h0 hlen (rv_assume Lr) hi (rvg Lr) (rv_req Lr) stepHint entryHint stepPad
    entryPad exitPad balance

/-- **The rounds chunk's `ChunkSoundR` entry at A0:1** on the ensemble built for any balance. -/
theorem chunkSoundRA (b : Balance (F P)) : ∀ balance' : Balance (F P),
    (ensembleA p Lr iR iS iG T iF hT h21 hL1 h22 hL2 cuts i h0 hlen hi stepHint entryHint stepPad entryPad
      exitPad b (nP := nP) (nO := nO)).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (relA p T iF) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  K2ChunkRoundsEns.chunkSoundR plK2 0 Lr iR iS iG pA.grp 1 T iF labA r0A nRA e1A e2A 0 K1A 20 K2A
    rfl (by norm_num) (by norm_num) (RV Lr) p.form hT
    (by norm_num) (Or.inl rfl) (by norm_num) rfl rfl (by decide) (by decide)
    (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩) (by decide) rfl rfl rfl (by decide) (by decide)
    h21 hL1 h22 hL2 cuts i h0 hlen (rv_assume Lr) hi (rvg Lr) (rv_req Lr) stepHint entryHint stepPad
    entryPad exitPad b

end FlashVerify.Lane.Enc.K2RecordInst
