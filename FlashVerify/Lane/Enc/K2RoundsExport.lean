import FlashVerify.Lane.Enc.K2RecordSplit
import FlashVerify.Lane.Batch.MaskCarry
import Clean.Backends.Plonky3.Print
import Code.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-XR: export of chunk A's rounds chunk (`proof:c1:l1:p1`)

The rounds chunk is `K2BatchSwap.rounds_chunkSoundRB`'s ensemble (= `K2RecordSplit.rounds_chunkSoundRK`'s at Batch's blob) (`K2RecordInst.ensembleA` on
`k2PartsB tailOf ts`, Batch's `d[0]` blob): the chips, the `SEND seed` and `LOC` round-fact rows and
the rounds kind's entry/step/exit tables on `k2a`. Its hint cells come from two prover tables:

* `k2r_in`: one row of `|E0 LrK|` = 97 + 5,374 cells, the entry's cut-in and record cells;
* `k2r`: one row of `|TH …|` cells, the step's record cells, roots after, seeds and both rounds.

* `printed`: the ensemble with its prover input.
* **`exported_rounds`**: the printed ensemble is sound to `ChunkSpecR` (record relation `relA` on
  `k2PartsB tailOf ts`) for any chunk `i ≠ 0` with `cuts.pos i = 0` and one step.
* **`exported_rounds_cap`**: at the cap schedule `capCuts`, the rounds are chunk `0`; the kind
  proves the forward clause only (lead 4.7 b: the start clause is the run front's). Chunk `0` of
  `capCuts` is chunk `1` of `shiftCuts (capCuts …)` (an empty chunk `0` put in front), so the printed
  ensemble at that schedule gives **the forward clause of chunk `0` of `capCuts`** (`ChunkFwdR`).
-/

namespace FlashVerify.Lane.Enc.K2RoundsExport

open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkRoundsInst (TH E0)
open FlashVerify.Lane.Enc.K2Chunk (sb)
open FlashVerify.Lane.Enc.K2RecordInst (pA plK2 e1A e2A nRA ensembleA relA)
open FlashVerify.Lane.Enc.K2RecordSplit
open Air.Flat.WitnessGeneration (Cell)
open VerifiableInference.Desc.First.K2 (codeSwitchKind)

/-! ## An empty chunk in front of a schedule -/

section Shift

variable {Q : SeqSpec} {N : ℕ}

/-- `cuts` with an empty chunk `0` in front: cut `k + 1` is `cuts`' cut `k`. -/
def shiftPos (pos : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pos k

/-- **The shifted schedule** (`N + 1` chunks; chunk `k + 1` is `cuts`' chunk `k`). -/
def shiftCuts (cuts : Cuts Q N) : Cuts Q (N + 1) where
  pos := shiftPos cuts.pos
  zero := rfl
  last := cuts.last
  mono k hk := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact cuts.mono k (by omega)

/-- The forward clause of `ChunkSpecR` (its second conjunct). -/
def ChunkFwdR {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {L nP nO : ℕ} (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L) (Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ (x : R.Cells (F P)) (s : Q.σ), digestOf c.digIn = stateHash (sb.enc x) → R.Rel x s →
    (∃ (x' : R.Cells (F P)) (s' : Q.σ), digestOf c.digOut = stateHash (sb.enc x') ∧ R.Rel x' s' ∧
      Q.Segment (cuts.pos i.val) (cuts.pos (i.val + 1)) s s' ∧ (i.val + 1 = N → Finish c.pub x')) ∨
      HashCollision

/-- **Chunk `i + 1` of the shifted schedule gives chunk `i`'s forward clause.** -/
theorem fwd_of_shift {E : Q.σ → Q.σ → Prop} {R : StateRelR Q.σ E} {L nP nO : ℕ} {cuts : Cuts Q N}
    {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    {c : ChunkPub nP nO (F P)}
    (h : ChunkSpecR R (shiftCuts cuts) sb Start Finish ⟨i.val + 1, by omega⟩ c) :
    ChunkFwdR R cuts sb Finish i c := by
  intro x s hx hr
  rcases h.2 x s hx hr with ⟨x', s', h1, h2, h3, h4⟩ | hc
  · exact Or.inl ⟨x', s', h1, h2, h3, fun hN => h4 (by show i.val + 1 + 1 = N + 1; omega)⟩
  · exact Or.inr hc

end Shift

/-! ## The hint cells -/

/-- K2's record split at Batch's `d[0]` blob (= `K2BatchSwap.k2PartsB`, restated here so this file
does not import `K2BatchSwap`). -/
abbrev k2PartsB (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F) (ts : Fin 3 → ℕ) :
    Parts stateHashI S :=
  k2Parts FlashVerify.Lane.Batch.MaskCarry.d0Blob tailOf ts


/-- Width of the step's hint table `k2r`. -/
abbrev thW : ℕ := ProvableType.size (TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A)
/-- Width of the entry's hint table `k2r_in`. -/
abbrev e0W : ℕ := ProvableType.size (E0 LrK)

/-- The step row's hint cells: row 0 of `k2r`. -/
def stepHintR (_ : Var (Msg Cut) (F P)) : TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j : Fin thW => .witness (.hintGet "k2r" thW (.const 0) j))

/-- The entry row's hint cells: row 0 of `k2r_in`. -/
def entryHintR (_ : Var (Msg Cut) (F P)) : E0 LrK (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j : Fin e0W => .witness (.hintGet "k2r_in" e0W (.const 0) j))

/-- A padding row from its cells (missing cells read 0). -/
def padOf {M : TypeMap} [ProvableType M] (l : List ℕ) : M (F P) :=
  ProvableType.fromElements (Vector.ofFn fun j => ((l.getD j.val 0 : ℕ) : F P))

/-! ## The printed ensemble and its soundness -/

section Printed

variable (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
  (ts : Fin 3 → ℕ) {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {lay : List Slot}
  (cuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (i : Fin N) (h0 : cuts.pos i.val = 0)
  (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1) (hi : i.val ≠ 0)
  (stepPad : StepIn Cut (TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A) (F P))
  (entryPad : EnIn (E0 LrK) (F P)) (exitPad : ExIn Cut unit (F P))

/-- **The printed rounds chunk** (any balance; the tables do not depend on it). -/
def printed (bal : Balance (F P)) :=
  (ensembleA (k2PartsB tailOf ts) LrK iRK iSK iGK 3 iFK (by norm_num) h21K hL1K h22K hL2K cuts i
      h0 hlen hi stepHintR entryHintR stepPad entryPad exitPad bal (nP := nP) (nO := nO)).withProverInput
    (fields (e0W + thW)) [⟨"k2r_in", e0W, 0, 1⟩, ⟨"k2r", thW, e0W, 1⟩]

/-- **K2-XR: the printed rounds chunk is sound** (`rounds_chunkSoundRB`'s ensemble): at every
balance check, each public tuple meets `ChunkSpecR` for chunk `i` (`i ≠ 0`, `cuts.pos i = 0`, one
step) under K2's record relation on `k2PartsB tailOf ts`, up to a BLAKE2b collision. -/
theorem exported_rounds (bal balance : Balance (F P)) :
    (printed tailOf ts cuts i h0 hlen hi stepPad entryPad exitPad bal (nP := nP) (nO := nO)).ensemble.Soundness
      balance
      (fun _ _ => True)
      (ChunkSpecR (relA (k2PartsB tailOf ts) 3 iFK) cuts sb (fun _ _ => True) (fun _ _ => True) i) := by
  show ((ensembleA (k2PartsB tailOf ts) LrK iRK iSK iGK 3 iFK (by norm_num) h21K hL1K h22K hL2K cuts i
      h0 hlen hi stepHintR entryHintR stepPad entryPad exitPad bal (nP := nP) (nO := nO)).ensemble.withProverInput
    (fields (e0W + thW)) [⟨"k2r_in", e0W, 0, 1⟩, ⟨"k2r", thW, e0W, 1⟩]).Soundness balance _ _
  rintro pi hs _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact rounds_chunkSoundRK FlashVerify.Lane.Batch.MaskCarry.d0Blob tailOf ts cuts i h0 hlen hi stepHintR entryHintR stepPad entryPad exitPad bal
    balance pi hs trivial ⟨hfit, { w with }, h1, h2, h3, h4⟩

end Printed

/-! ## At the cap schedule: chunk 0 -/

section Cap

variable (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F) (ts : Fin 3 → ℕ) {nP nO : ℕ} {Cl : Type}
  (ft : ℕ) (lay : List Slot) (cap c : ℕ) (hc : e2A.poss ≤ c * cap)
  (stepPad : StepIn Cut (TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A) (F P))
  (entryPad : EnIn (E0 LrK) (F P)) (exitPad : ExIn Cut unit (F P))

/-- The cap schedule of the stored K2 block, shifted (the rounds are its chunk `1`). -/
abbrev capS : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) (c + 2 + 1) :=
  shiftCuts (capCuts ft (codeSwitchKind (Cl := Cl) pA) lay e2A.poss cap c hc)

theorem capS_h0 : (capS (Cl := Cl) ft lay cap c hc).pos (1 : ℕ) = 0 := rfl

theorem capS_hlen : (capS (Cl := Cl) ft lay cap c hc).pos (1 + 1) =
    (capS (Cl := Cl) ft lay cap c hc).pos 1 + 1 * 1 := by
  show capPos e2A.poss cap c 1 = 0 + 1 * 1
  unfold capPos
  rw [if_neg (by omega), if_pos (by omega), Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  omega

/-- The printed rounds chunk at the cap schedule (chunk `1` of `capS`). -/
abbrev printedCap (bal : Balance (F P)) :=
  printed tailOf ts (capS (Cl := Cl) ft lay cap c hc) ⟨1, by omega⟩ (capS_h0 ft lay cap c hc)
    (capS_hlen ft lay cap c hc) Nat.one_ne_zero stepPad entryPad exitPad bal (nP := nP) (nO := nO)

/-- **K2-XR at `capCuts`: chunk 0 (the rounds).** The printed rounds ensemble at the shifted cap
schedule is sound, and at every balance check each public tuple meets the **forward clause** of
`ChunkSpecR` for chunk `0` of `capCuts` (every record behind `digIn` goes, by `seq`'s position 0, to
an opened state behind `digOut`), up to a BLAKE2b collision. The start clause is not claimed: the
K2 block's entry is the previous chunk's exit, so the run's front chunk gives it (lead 4.7 b). -/
theorem exported_rounds_cap (bal balance : Balance (F P)) :
    (printedCap tailOf ts ft lay cap c hc stepPad entryPad exitPad bal (nP := nP) (nO := nO)
      (Cl := Cl)).ensemble.Soundness balance (fun _ _ => True)
      (ChunkFwdR (relA (k2PartsB tailOf ts) 3 iFK)
        (capCuts ft (codeSwitchKind (Cl := Cl) pA) lay e2A.poss cap c hc) sb (fun _ _ => True)
        ⟨0, by omega⟩) := by
  intro pi hs ha hw
  exact fwd_of_shift (exported_rounds tailOf ts _ _ _ _ _ stepPad entryPad exitPad bal balance pi hs ha hw)

end Cap

/-! ## The printer -/

/-- The stored K2 block (`A0:1`). -/
abbrev blkCl : Type := Unit

/-- Write the Rust AIR of the rounds chunk at the cap schedule (cap `cap`, `c` position chunks),
pads from their cells. The printed tables do not depend on `tailOf`/`ts` (record forms only enter
the relation). -/
def exportR (cap c : ℕ) (ts : Fin 3 → ℕ) (sPad ePad xPad : List ℕ) (path : System.FilePath) : IO Unit := do
  if hc : e2A.poss ≤ c * cap then
    match Backends.lower (printedCap (fun _ _ _ => #[]) ts 0 [] cap c hc (padOf sPad) (padOf ePad)
        (padOf xPad) Balance.multiset (nP := 1) (nO := 1) (Cl := blkCl)).ensemble 4000000000 with
    | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
    | .error e => throw (IO.userError s!"lowering failed: {e}")
  else throw (IO.userError "m > c * cap")

end FlashVerify.Lane.Enc.K2RoundsExport
