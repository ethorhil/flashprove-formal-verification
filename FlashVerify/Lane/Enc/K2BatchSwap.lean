import FlashVerify.Lane.Enc.K2RecordSplit
import FlashVerify.Lane.Enc.SwitchWidths
import FlashVerify.Lane.Batch.MaskCarry

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-V: Batch's carried-row facts plugged into K2 (BX-3 swap), and K2's relation up to `E`

**A. The swap.** K2 took Batch's `d[0]` byte form as a parameter named after Batch
(`d0Blob : Ledger.BlobFor CanonD`). `Lane/Batch/MaskCarry.lean` is now on this branch, so:
* `canonD_eq`: `SwitchState.CanonD` is `MaskCarry.CanonArr` (`rfl`);
* `k2PartsB` = `k2Parts MaskCarry.d0Blob`; `d0_handle_k2` says the record's `d[0]` handle is the
  hash of Batch's `d0Bytes` (`rfl`);
* the K2-Cp/K2-Cg results at Batch's blob, with no `d0Blob` parameter:
  `rounds_ensemble_soundnessB`, `rounds_chunkSoundRB`, `rounds_bound_soundnessB`,
  `ensemble_soundnessB'`, `chunkSoundRB'`, `position_openedB`;
* `expand_storedC`: SW-0e's `expand_stored` with `hv : old.d[0]? = some v.1` taken from Batch's
  carried-row relation `MaskCarry.Carried` (its `d0` field).
The generic `k2Parts d0Blob …` stays (the close ensemble in flight uses it); the instances above are
the ones downstream should cite.

**B. Contract 18.** K2's cut cells carry no form cells: the record is bound by the exact hash of its
serialization (`encS`/`encO`, one to one), so `unique` gives `=`. `relE` restates `K2ChunkCells.rel`
as a `StateRelR (St S) (StE E)` for any reflexive `E` (e.g. `ErasedEq`, contract 18 r2; see `K2ValueLaw.relErased`), through
`StateRelR.weaken`. See docs/lane-notes/K2-C.md, "Contract 18".
-/

namespace FlashVerify.Lane.Enc.K2BatchSwap

open FlashVerify.Contract
open FlashVerify.Lane.Enc.SwitchState (CanonD)
open FlashVerify.Lane.Enc.K2RecordSplit

/-! ## A. Batch's `d[0]` blob in K2's record -/

/-- K2's `CanonD` is Batch's `CanonArr` (the same term). -/
theorem canonD_eq : CanonD = FlashVerify.Lane.Batch.MaskCarry.CanonArr := rfl

section Rec

open VerifiableInference.Desc.First (S)

/-- **K2's record split at Batch's `d[0]` blob.** -/
abbrev k2PartsB (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F) (ts : Fin 3 → ℕ) :
    Parts stateHashI S :=
  k2Parts FlashVerify.Lane.Batch.MaskCarry.d0Blob tailOf ts

/-- The record's `d[0]` handle is the hash of Batch's `d0Bytes`. -/
theorem d0_handle_k2 (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F) (ts : Fin 3 → ℕ)
    (v : CanonD) :
    (k2PartsB tailOf ts).d0Blob.handle stateHashI v =
      stateHashI.hash (FlashVerify.Lane.Batch.MaskCarry.d0Bytes v) := rfl

end Rec

open VerifiableInference.Desc.First (S)
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkRoundsInst (TH E0)
open FlashVerify.Lane.Enc.K2Chunk (sb)
open FlashVerify.Lane.Enc.K2RecordInst (pA plK2 e1A e2A nRA ensembleA relA)
open Air.Flat.WitnessGeneration (Cell)

section Rounds

variable (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
  (ts : Fin 3 → ℕ) {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {lay : List Slot}
  (cuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (i : Fin N) (h0 : cuts.pos i.val = 0)
  (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1) (hi : i.val ≠ 0)
  (stepHint : Var (Msg Cut) (F P) → TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A (Cell (F P)))
  (entryHint : Var (Msg Cut) (F P) → E0 LrK (Cell (F P)))
  (stepPad : StepIn Cut (TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A) (F P))
  (entryPad : EnIn (E0 LrK) (F P)) (exitPad : ExIn Cut unit (F P))

/-- **The rounds chunk on K2's record at Batch's `d[0]` blob is sound** (forward clause). -/
theorem rounds_ensemble_soundnessB (balance : Balance (F P)) :
    (ensembleA (k2PartsB tailOf ts) LrK iRK iSK iGK 3 iFK (by norm_num) h21K hL1K h22K hL2K cuts i
      h0 hlen hi stepHint entryHint stepPad entryPad exitPad balance (nP := nP) (nO := nO)).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR (relA (k2PartsB tailOf ts) 3 iFK) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  rounds_ensemble_soundnessK _ tailOf ts cuts i h0 hlen hi stepHint entryHint stepPad entryPad
    exitPad balance

/-- The rounds chunk's `ChunkSoundR` entry at Batch's blob. -/
theorem rounds_chunkSoundRB (b : Balance (F P)) : ∀ balance' : Balance (F P),
    (ensembleA (k2PartsB tailOf ts) LrK iRK iSK iGK 3 iFK (by norm_num) h21K hL1K h22K hL2K cuts i
      h0 hlen hi stepHint entryHint stepPad entryPad exitPad b (nP := nP) (nO := nO)).ensemble.Soundness
      balance' (fun _ _ => True)
      (ChunkSpecR (relA (k2PartsB tailOf ts) 3 iFK) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  rounds_chunkSoundRK _ tailOf ts cuts i h0 hlen hi stepHint entryHint stepPad entryPad exitPad b

end Rounds

section Positions

open FlashVerify.Lane.Enc.K2Chunk
open FlashVerify.Lane.Enc.K2ChunkRounds (encS encO encS_binds encO_binds frS)

variable (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
  (ts : Fin 3 → ℕ) {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {lay : List Slot}
  (cuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (i : Fin N) (h0 : cuts.pos i.val = 0)
  (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1) (hi : i.val ≠ 0)
  (stepHint : Var (Msg Cut) (F P) → TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A (Cell (F P)))
  (entryHint : Var (Msg Cut) (F P) → E0 LrK (Cell (F P)))
  (stepPad : StepIn Cut (TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A) (F P))
  (entryPad : EnIn (E0 LrK) (F P)) (exitPad : ExIn Cut unit (F P))
  (p : LeafParams)
  (pcuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (j : Fin N) (n : ℕ)
  (pl : Place pcuts e2A.poss n j)
  (leafHint : Var (Msg Cut) (F P) → p.Own (Cell (F P)))
  (pad : StepIn Cut (K2ChunkStep.SH 319 3 p.Own) (F P))

/-- The rounds ensemble at Batch's blob initializes the position chunks' relation. -/
theorem rounds_bound_soundnessB (balance : Balance (F P)) :
    (ensembleA (k2PartsB tailOf ts) LrK iRK iSK iGK 3 iFK (by norm_num) h21K hL1K h22K hL2K cuts i
      h0 hlen hi stepHint entryHint stepPad entryPad exitPad balance (nP := nP) (nO := nO)).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR (positionRel FlashVerify.Lane.Batch.MaskCarry.d0Blob tailOf ts p) cuts sb
        (fun _ _ => True) (fun _ _ => True) i) :=
  rounds_bound_soundnessK _ tailOf ts cuts i h0 hlen hi stepHint entryHint stepPad entryPad exitPad p
    balance

/-- **K2-Cg position chunks at Batch's blob are sound** (vertex bridge discharged). -/
theorem ensemble_soundnessB' (balance : Balance (F P)) :
    (positionEnsemble FlashVerify.Lane.Batch.MaskCarry.d0Blob tailOf ts p pcuts j n pl leafHint pad
      balance (nP := nP) (nO := nO)).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (positionRel FlashVerify.Lane.Batch.MaskCarry.d0Blob tailOf ts p) pcuts sb
        (fun _ _ => True) (fun _ _ => True) j) :=
  ensemble_soundnessK' _ tailOf ts p pcuts j n pl leafHint pad balance

/-- The position chunks at Batch's blob, at every balance implementation. -/
theorem chunkSoundRB' (balance : Balance (F P)) : ∀ balance' : Balance (F P),
    (positionEnsemble FlashVerify.Lane.Batch.MaskCarry.d0Blob tailOf ts p pcuts j n pl leafHint pad
      balance (nP := nP) (nO := nO)).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (positionRel FlashVerify.Lane.Batch.MaskCarry.d0Blob tailOf ts p) pcuts sb
        (fun _ _ => True) (fun _ _ => True) j) :=
  chunkSoundRK' _ tailOf ts p pcuts j n pl leafHint pad balance

/-- The carried log's bindings at Batch's blob. -/
theorem position_openedB (x : Cut (F P)) (s : S) (rs : List Fmt.RoundView)
    (acc : List (List (F P)))
    (h : (positionRel FlashVerify.Lane.Batch.MaskCarry.d0Blob tailOf ts p).Rel x (.opened s rs acc)) :
    ∀ c ∈ acc, K2Chunk.ColBound p (rootsK ts s) c :=
  position_opened _ tailOf ts p x s rs acc h

end Positions

/-! ## A. The stored fragment with `d[0]` from Batch's carried-row relation -/

section Frag

open OnBytes
open FlashVerify.Lane.Enc.SwitchWidths FlashVerify.Lane.Enc.SwitchState
open VerifiableInference.Desc.Own (swRows)

/-- **SW-0e's `expand_stored` with `old.d[0]` from `MaskCarry.Carried`** (Batch's M2 relation;
its `d0` field is exactly `expand_stored`'s `hv`). -/
theorem expand_storedC {S0 S1 : Statement} {old : SingleRows} {T : SwitchTarget} {g grp : ℕ}
    {W : SwitchFrame} {anew : Array ℕ} {pos : Positions} {y : Array E} {rows : List Row}
    {s : VerifiableInference.Desc.First.S} (h : FrameAt S0 old T g) (hk : old.kept = #[])
    (hs : swRows S0 old T g anew pos y = some rows)
    (hG : (s.st.groups[SwitchSizes.nSeg]?).map (fun G => G.rows.toList) = some rows)
    (hp : positionsOf s = some pos) {v : CanonD}
    (hc : FlashVerify.Lane.Batch.MaskCarry.Carried S1 grp W old v)
    {I : Type} (R : K12RecomputeR I) {i : I} (hR : R.AtR i old) :
    (fragBW g old v s).ExpandsR recipesW R i (fragW s) :=
  expand_stored h hk hs hG hp hc.d0 R hR

end Frag

/-! ## B. Contract 18: K2's relation up to a reflexive `E` -/

section Equiv

variable {S : Type}

/-- `E` lifted to K2's block states: same constructor, `E` on the record, the rest equal. -/
def StE (E : S → S → Prop) : St S → St S → Prop
  | .pre s, .pre s' => E s s'
  | .opened s rs acc, .opened s' rs' acc' => E s s' ∧ rs = rs' ∧ acc = acc'
  | .post s, .post s' => E s s'
  | _, _ => False

theorem StE.refl {E : S → S → Prop} (hE : ∀ s, E s s) : ∀ t : St S, StE E t t
  | .pre s => hE s
  | .opened s _ _ => ⟨hE s, rfl, rfl⟩
  | .post s => hE s

variable (H : CutHashI) (encS : S → ByteArray) (encO : S × List Fmt.RoundView → ByteArray)
  (fr : S → ByteArray)

/-- **K2's cut relation up to any reflexive `E`** (contract 18 r2; `E := ErasedEq` on the first
chain): the cells are K2's, `unique` gives `StE E` because it gives `=`. -/
def relE (hH : H.InStatement) (hS : Binds H encS) (hO : Binds H encO) (E : S → S → Prop)
    (hE : ∀ s, E s s) : StateRelR (St S) (StE E) :=
  (rel H encS encO fr hH hS hO).weaken (StE E) (StE.refl hE)

/-- `relE`'s relation is K2's, unchanged. -/
theorem relE_rel (hH : H.InStatement) (hS : Binds H encS) (hO : Binds H encO) (E : S → S → Prop)
    (hE : ∀ s, E s s) : (relE H encS encO fr hH hS hO E hE).Rel = Rel H encS encO fr := rfl

end Equiv

end FlashVerify.Lane.Enc.K2BatchSwap
