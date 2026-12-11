import FlashVerify.Lane.Enc.K1ChunkSend
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
# K1-C: the export of the K1 send chunk (`proof:c1:l0:p1`)

`exportK1 lab r0 nP nO path` writes the Rust AIR and witness program of `K1Chunk.Inst.ensemble`
(chips, the `SEND seed` / `SEND answer` round-fact rows, the kind's entry/step/exit tables on
`chain:k1`) over Goldilocks. The prover's private input is the hint table `k1chunk`, one row of 295
cells: the cut-in `K1Cells` (142), then the step's `SH` (153) (`tools/k1_fixture.lean` writes them).
`withProverInput` only declares them; `exported_soundness` is `ensemble_soundness` of what is
printed, for any decision `dec` and send circuit `SC` with `SendTie`.

The printed file is made with the send circuit `SC := adapt R0` (K1-1e's `Send.circuit` behind the
limb adapter, `K1ChunkSend`) at `dec := fun _ _ => true` (the circuits and channels do not mention
`dec`: it enters only the chain channel's guarantee, which the printer drops). Padding rows: the
step's is the honest step row with `en = 0` (`padOf`, from the fixture's prover cells: it passes
every constraint and pulls the same round facts), entry and exit zero rows (`en = 0`).
-/

namespace FlashVerify.Lane.Enc.K1Chunk.Export

open FlashVerify.Lane.Enc.K1Chunk
open FlashVerify.Lane.Enc.K1Chunk.Inst
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn)

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

/-- Zero padding rows (`en = 0`). -/
def stepPad0 : StepIn (K1Cells 8 e1 12) (SH 8 e1 e2 12) (F FlashVerify.Draw.P) :=
  ProvableType.fromElements (Vector.replicate _ 0)
def entryPad0 : EnIn (K1Cells 8 e1 12) (F FlashVerify.Draw.P) := ProvableType.fromElements (Vector.replicate _ 0)
def exitPad0 : ExIn (K1Cells 8 e1 12) unit (F FlashVerify.Draw.P) := ProvableType.fromElements (Vector.replicate _ 0)

variable (lab r0 nP nO : ℕ) (hlab : lab < 2 ^ 48) (hr : r0 + 1 < 2 ^ 48)
  (dec : Fmt.RoundView → Fmt.RoundView → Bool)
  (SC : GeneralFormalCircuit (F FlashVerify.Draw.P) (SendIn e1 12) unit) (hSA : ∀ x d, SC.Assumptions x d)
  (hSC : SendTie e1 4 12 hE SC dec)
  (hSCg : ∀ c ∈ SC.channelsWithGuarantees, c = bytes.channel.toRaw ∨ c = Narrow.xChannel.toRaw ∨
    c = Narrow.fChannel.toRaw)
  (hSCr : SC.channelsWithRequirements = [])
  (stepPad : StepIn (K1Cells 8 e1 12) (SH 8 e1 e2 12) (F FlashVerify.Draw.P))

/-- The printed ensemble (any balance; the tables do not depend on it). -/
def printed (b : Balance (F FlashVerify.Draw.P)) :=
  ((ensemble lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad0 exitPad0 b).withProverInput
    (fields 295) [⟨"k1chunk", 295, 0, 1⟩])

/-- **The exported ensemble is the proved one.** -/
theorem exported_soundness (b balance : Balance (F FlashVerify.Draw.P)) :
    (printed lab r0 nP nO hlab hr dec SC hSA hSC hSCg hSCr stepPad b).ensemble.Soundness balance (fun _ _ => True)
      (FlashVerify.Contract.ChunkSpecR (R1 8 e1 4 12).toR (cuts1 lab r0 8 e1 e2 144 4 dec) (sb1 8 e1 4 12)
        (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) := by
  show ((ensemble lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad0 exitPad0 b).ensemble.withProverInput
    (fields 295) [⟨"k1chunk", 295, 0, 1⟩]).Soundness balance _ _
  rw [ensemble_indep lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad0 exitPad0 b balance]
  rintro pi hs _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact ensemble_soundness lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad0 exitPad0 balance
    pi hs trivial ⟨hfit, { w with }, h1, h2, h3, h4⟩

/-- `SendTie` at the trivial decision. -/
theorem tie_true (R0 : ℕ) : SendTie e1 4 12 hE (adapt R0) (fun _ _ => true) := fun _ _ _ _ _ => rfl

/-- The step's padding row from the hint cells: `en = 0`, `k = 1`, the honest cut-in and step
hint cells. -/
def padOf (prv : List ℕ) : StepIn (K1Cells 8 e1 12) (SH 8 e1 e2 12) (F FlashVerify.Draw.P) :=
  ProvableType.fromElements (Vector.ofFn fun j => ((([0, 1] ++ prv).getD j.val 0 : ℕ) : F FlashVerify.Draw.P))

def exportK1 (R0 : ℕ) (prv : List ℕ) (path : System.FilePath) : IO Unit := do
  if hlab : lab < 2 ^ 48 then
    if hr : r0 + 1 < 2 ^ 48 then
      match Backends.lower (printed lab r0 nP nO hlab hr (fun _ _ => true) (adapt R0) (fun _ _ => trivial)
          (tie_true R0) (adapt_guar R0) (adapt_req R0) (padOf prv) Balance.multiset).ensemble 4000000000 with
      | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
      | .error e => throw (IO.userError s!"lowering failed: {e}")
    else throw (IO.userError "r0 + 1 ≥ 2^48")
  else throw (IO.userError "lab ≥ 2^48")

end FlashVerify.Lane.Enc.K1Chunk.Export
