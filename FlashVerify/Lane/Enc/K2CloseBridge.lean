import FlashVerify.Lane.Enc.K2ChunkCloseEns
import FlashVerify.Lane.Enc.K2BatchSwap

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! K2-CB: the close chunk on the position chunks' relation, and at Batch's `d[0]` blob.

The position chunks hand over `K2Chunk.boundRel` (K2's cut relation plus the carried
`LogBound`), at K2's record (`K2RecordSplit.positionRel`). The close chunk's ensemble is proved
with the plain relation (`K2ChunkCloseEns.relK`). `ChunkSpecR` uses one relation for entry and exit,
so the bridge lifts the close's spec to `positionRel`: at entry `BoundRel` projects to `Rel`; at
exit the close step yields a `.post` state, on which `LogBound` is `True`. No new hypothesis: the
exit state's shape comes from the sequence's own close step (`stepAt` at `m + 1`), the entry
projection is `And.left`. -/

namespace FlashVerify.Lane.Enc.K2CloseBridge

open VerifiableInference.Desc
open FlashVerify.Contract FlashVerify.Pilot
open FlashVerify.Lane.Enc.K2ChunkSeq FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2Chunk (LogBound BoundRel boundRel LeafParams)

section Generic

variable {S : Type} (p : LeafParams) (encS : S → ByteArray)
  (encO : S × List Fmt.RoundView → ByteArray) (fr : S → ByteArray)
  (V : S → ProvableVector (fields 32) 3 (F P))

/-- The entry projection: the position chunks' relation implies the plain cut relation. -/
theorem boundRel_rel (x : Cut (F P)) (s : St S) (h : BoundRel p encS encO fr V x s) :
    Rel stateHashI encS encO fr x s := h.1

/-- **The close lifts to the stronger relation.** At the close position (`m + 1`), a one-step
segment ends in a `.post` state (or does not exist), so `LogBound` holds there trivially; the entry
side projects. Chunk `0` is impossible at the close (`cuts.pos 0 = 0`). -/
theorem close_chunkSpec_bound (hS : Binds stateHashI encS) (hO : Binds stateHashI encO)
    {Cl : Type} {ft : ℕ} {b : VerifiableInference.Desc.Block S Cl} {lay : List Slot} {m N L nP nO : ℕ}
    (cuts : Cuts (seq ft b lay m) N) (sb : StateBytes Cut L)
    (Start Finish : PubIn nP nO (F P) → Cut (F P) → Prop) (i : Fin N)
    (h0 : cuts.pos i.val = m + 1) (h1 : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
    (c : ChunkPub nP nO (F P))
    (h : ChunkSpecR (rel stateHashI encS encO fr stateHashI_inStatement hS hO) cuts sb Start Finish i c) :
    ChunkSpecR (boundRel p encS encO fr V hS hO) cuts sb Start Finish i c := by
  refine ⟨fun he => ?_, fun x s hd hs => ?_⟩
  · rw [he, cuts.zero] at h0
    omega
  rcases h.2 x s hd hs.1 with ⟨y, s', hy, hs', hseg, hfin⟩ | hc
  · have hb : LogBound p V s' := by
      obtain ⟨ws, hw⟩ := hseg
      rw [h1, h0, show m + 1 + 1 * 1 - (m + 1) = 1 by omega] at hw
      change ((seq ft b lay m).step (m + 1) s (ws (m + 1))).bind (fun z => some z) = some s' at hw
      cases s' with
      | pre t => trivial
      | post t => trivial
      | opened t rs' acc' =>
        exfalso
        cases s with
        | opened u rs acc =>
          have hw' : (seq ft b lay m).step (m + 1) (.opened u rs acc) (ws (m + 1)) =
              some (.opened t rs' acc') := by
            cases h : (seq ft b lay m).step (m + 1) (.opened u rs acc) (ws (m + 1)) <;>
              rw [h] at hw <;> exact hw
          obtain ⟨-, hw⟩ := step_close_words ft b lay m rfl hw'
          cases hb : blockStep ft b u (rs, colsOf lay acc) with
          | none =>
            rw [hb] at hw
            have h' : (none : Option (St S)) = some (.opened t rs' acc') := hw
            cases h'
          | some z =>
            rw [hb] at hw
            have h' : (St.post z : St S) = .opened t rs' acc' := Option.some.inj hw
            cases h'
        | pre u =>
          simp [seq, stepAt, show m + 1 ≠ 0 by omega, show ¬ m + 1 ≤ m by omega] at hw
        | post u =>
          simp [seq, stepAt, show m + 1 ≠ 0 by omega, show ¬ m + 1 ≤ m by omega] at hw
    exact Or.inl ⟨y, s', hy, ⟨hs', hb⟩, hseg, hfin⟩
  · exact Or.inr hc

end Generic

open VerifiableInference.Desc.First (S)
open FlashVerify.Pilot.ChunkVm (StepIn Msg)
open FlashVerify.Lane.Enc.K2RecordSplit
open FlashVerify.Lane.Enc.K2RecordInst (pA plK2 e2A)
open FlashVerify.Lane.Enc.K2ChunkRounds (encS encO encS_binds encO_binds frS)
open FlashVerify.Lane.Enc.K2ChunkCloseEns
open FlashVerify.Lane.Enc.K2ChunkCloseCirc
open FlashVerify.Lane.Enc.K2BatchSwap (k2PartsB)
open FlashVerify.Lane.Enc.SwitchState (CanonD)
open FlashVerify.Lane.Enc.K2Chunk (sb)
open Air.Flat.WitnessGeneration (Cell)

section Close

variable (d0Blob : Ledger.BlobFor CanonD) (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
  (ts : Fin 3 → ℕ) (w : Sz) [NeZero w.nT] (Ly : Lay (zK w)) (e : Fmt.Entry) (hk : e.logN ≤ 32)
  (Sl : ReadOld.SymC.Sel (2 ^ (zK w).kk) (2 ^ (zK w).hh) (zK w).nKs)
  {Cl : Type} {ft : ℕ} {lay : List Slot} {nP nO N : ℕ}
  (cuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (i : Fin N)
  (hpos : cuts.pos i.val = e2A.poss + 1) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
  (hT : ∀ (a : CI (zK w) (F P)) s acc,
    TiesFor Ly e Sl (Cl := Cl) ft pA lay (k2Parts d0Blob tailOf ts).form a s acc)
  (stepHint : Var (Msg Cut) (F P) → CHz (zK w) (Cell (F P)))
  (stepPad : StepIn Cut (CHz (zK w)) (F P)) (p : LeafParams) (balance : Balance (F P))

/-- **K2-CB: the close chunk on the position chunks' exit relation** (`positionRel`, the same
record form, `frS … 3 iFK`, `rootsK ts` as `chunkSoundRK'`), at every balance implementation. -/
theorem close_chunkSoundRK_bound : ∀ balance' : Balance (F P),
    (closeEnsemble d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance
      (nP := nP) (nO := nO)).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (positionRel d0Blob tailOf ts p) cuts sb (fun _ _ => True) (fun _ _ => True) i) := by
  intro balance' pub heights _ hstatement
  have hs := close_chunkSoundRK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad
    balance balance' pub heights trivial hstatement
  exact close_chunkSpec_bound p (encS (k2Parts d0Blob tailOf ts).form)
    (encO (k2Parts d0Blob tailOf ts).form plK2.sd plK2.need 0 e2A.poss)
    (frS (k2Parts d0Blob tailOf ts).form 3 iFK) (rootsK ts)
    (encS_binds (k2Parts d0Blob tailOf ts).form) (encO_binds (k2Parts d0Blob tailOf ts).form)
    cuts sb (fun _ _ => True) (fun _ _ => True) i hpos hlen pub hs

end Close

section CloseB

open FlashVerify.Lane.Batch.MaskCarry (d0Blob)

variable (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
  (ts : Fin 3 → ℕ) (w : Sz) [NeZero w.nT] (Ly : Lay (zK w)) (e : Fmt.Entry) (hk : e.logN ≤ 32)
  (Sl : ReadOld.SymC.Sel (2 ^ (zK w).kk) (2 ^ (zK w).hh) (zK w).nKs)
  {Cl : Type} {ft : ℕ} {lay : List Slot} {nP nO N : ℕ}
  (cuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (i : Fin N)
  (hpos : cuts.pos i.val = e2A.poss + 1) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
  (hT : ∀ (a : CI (zK w) (F P)) s acc,
    TiesFor Ly e Sl (Cl := Cl) ft pA lay (k2PartsB tailOf ts).form a s acc)
  (stepHint : Var (Msg Cut) (F P) → CHz (zK w) (Cell (F P)))
  (stepPad : StepIn Cut (CHz (zK w)) (F P)) (p : LeafParams) (balance : Balance (F P))

/-- **The close chunk at Batch's `d[0]` blob is sound** (forward clause, plain relation). -/
theorem close_ensemble_soundnessB :
    (closeEnsemble d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance
      (nP := nP) (nO := nO)).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (relK d0Blob tailOf ts) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  close_ensemble_soundness d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance

/-- The close chunk at Batch's blob, at every balance implementation (plain relation). -/
theorem close_chunkSoundRB : ∀ balance' : Balance (F P),
    (closeEnsemble d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance
      (nP := nP) (nO := nO)).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (relK d0Blob tailOf ts) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  close_chunkSoundRK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance

/-- **The close chunk at Batch's blob on the position chunks' exit relation** (matches
`K2BatchSwap.chunkSoundRB'`'s `positionRel MaskCarry.d0Blob tailOf ts p`). -/
theorem close_chunkSoundRB_bound : ∀ balance' : Balance (F P),
    (closeEnsemble d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance
      (nP := nP) (nO := nO)).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (positionRel d0Blob tailOf ts p) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  close_chunkSoundRK_bound d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad p balance

end CloseB

end FlashVerify.Lane.Enc.K2CloseBridge
-- AXCHECK (temporary)
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.boundRel_rel
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.close_chunkSpec_bound
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.close_chunkSoundRK_bound
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.close_ensemble_soundnessB
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.close_chunkSoundRB
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.close_chunkSoundRB_bound
