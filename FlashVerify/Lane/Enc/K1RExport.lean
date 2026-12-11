import FlashVerify.Lane.Enc.K1RSend
import FlashVerify.Lane.Enc.K1ChunkExport
import Johnson.Desc.Ok.PlanWritten.SizedLit

/-!
# K1-Cr: the export of the K1 send chunk with its sample rows (`proof:c1:l0:p1`)

As `K1ChunkExport`, with `ensembleR` at the send circuit `adaptR R0 ms` (`Send.circuitRows`). The
message plans `ms` are a parameter of the printed file; `msK1` is the stand-in used for the stored
instance (below). The prover's private input is the hint table `k1chunk`, one row of
`295 + 6 · nr` cells (`nr = cellsL ms`): the cut-in `K1CellsR` (142 + 3 nr), then the step's `SHR`
(153 + 3 nr) (`tools/k1_fixture.lean` writes them). `exported_soundnessR` is `ensemble_soundnessR`
of what is printed.

**`msK1` [stand-in, read from the plan, not from the arm state].** The messages `proof:c1:l0:p1`
samples: the request's first link's three moment-0 messages (106 main rows + 1 mask row; 9 main;
3 main) and the request's `atStart` message (1 mask row, mask code 12), each with one answer
(`proofSizedFull.request`, `fixtures/k1/payload.json` trees: four tenants with `has_ood`), at the
stored codes `proofSizedFull.codes`. Their order and message numbers are a guess (the order of
`sent`; `o` enters no cell). The theorems keep `ms` a parameter with the plan hypothesis `hm`.
-/

namespace FlashVerify.Lane.Enc.K1Chunk.Export

open FlashVerify.Lane.Enc.K1Chunk
open FlashVerify.Lane.Enc.K1Chunk.Inst
open FlashVerify.Lane.Enc.Send (MsgPlan cellsL msgOf)
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn)

/-- The stored codes. -/
def codesK1 : OnBytes.Codes := VerifiableInference.PlanWritten.proofSizedFull.codes

/-- **The sampled messages at `proof:c1:l0:p1`** [stand-in: order and numbers guessed]. -/
def shapesK1 : List (ℕ × OnBytes.OracleShape) :=
  [(0, { code := 0, mainRows := 106, mainDeg := 1, maskRows := 1, maskCode := 0, answers := 1 }),
   (1, { code := 0, mainRows := 9, mainDeg := 1, maskRows := 0, maskCode := 4294967295, answers := 1 }),
   (2, { code := 0, mainRows := 3, mainDeg := 1, maskRows := 0, maskCode := 4294967295, answers := 1 }),
   (4, { code := 4294967295, mainRows := 0, mainDeg := 1, maskRows := 1, maskCode := 12, answers := 1 })]

def msK1 : List MsgPlan := shapesK1.map (msgOf codesK1)

section Printed

variable (lab r0 nP nO : ℕ) (hlab : lab < 2 ^ 48) (hr : r0 + 1 < 2 ^ 48) (nr : ℕ)
  [NeZero (ProvableType.size (K1CellsR 8 e1 12 nr))]
  (h2 : 2 ≤ ProvableType.size (K1CellsR 8 e1 12 nr))
  (hL : 8 * (ProvableType.size (K1CellsR 8 e1 12 nr) + 2) < 2 ^ 64)
  (decR : Fmt.RoundView → Fmt.RoundView → Option RowsK)
  (SC : GeneralFormalCircuit (F FlashVerify.Draw.P) (SendInR e1 12 nr) unit) (hSA : ∀ x d, SC.Assumptions x d)
  (Bd : SendInR e1 12 nr (F FlashVerify.Draw.P) → RowsK → Prop) (hBd : ∀ y r r', Bd y r → Bd y r' → r = r')
  (hSC : SendTieR e1 4 12 nr hE SC Bd decR)
  (hSCg : ∀ c ∈ SC.channelsWithGuarantees, c = bytes.channel.toRaw ∨ c = Narrow.xChannel.toRaw ∨
    c = Narrow.fChannel.toRaw)
  (hSCr : SC.channelsWithRequirements = [])
  (stepPad : StepIn (K1CellsR 8 e1 12 nr) (SHR 8 e1 e2 12 nr) (F FlashVerify.Draw.P))

/-- The prover cells: one row of the hint table. -/
abbrev nPrv : ℕ := 295 + 6 * nr

def entryPad0R : EnIn (K1CellsR 8 e1 12 nr) (F FlashVerify.Draw.P) :=
  ProvableType.fromElements (Vector.replicate _ 0)
def exitPad0R : ExIn (K1CellsR 8 e1 12 nr) unit (F FlashVerify.Draw.P) :=
  ProvableType.fromElements (Vector.replicate _ 0)

/-- The printed ensemble (any balance). -/
def printedR (b : Balance (F FlashVerify.Draw.P)) :=
  ((ensembleR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad (entryPad0R nr)
    (exitPad0R nr) b).withProverInput (fields (nPrv nr)) [⟨"k1chunk", nPrv nr, 0, 1⟩])

/-- **The exported ensemble with rows is the proved one.** -/
theorem exported_soundnessR (b balance : Balance (F FlashVerify.Draw.P)) :
    (printedR lab r0 nP nO hlab hr nr h2 hL decR SC hSA Bd hBd hSC hSCg hSCr stepPad b).ensemble.Soundness
      balance (fun _ _ => True)
      (FlashVerify.Contract.ChunkSpecR (RR 8 e1 4 12 nr Bd hBd) (cuts1R lab r0 8 e1 e2 144 4 decR)
        (sb1R 8 e1 12 nr) (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) := by
  show ((ensembleR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad (entryPad0R nr)
    (exitPad0R nr) b).ensemble.withProverInput (fields (nPrv nr)) [⟨"k1chunk", nPrv nr, 0, 1⟩]).Soundness
      balance _ _
  rw [ensemble_indepR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad (entryPad0R nr)
    (exitPad0R nr) b balance]
  rintro pi hs _ ⟨hfit, w, h1, h2', h3, h4⟩
  exact ensemble_soundnessR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad
    (entryPad0R nr) (exitPad0R nr) balance pi hs trivial ⟨hfit, { w with }, h1, h2', h3, h4⟩

/-- `SendTieR` at the trivial decision and binding (no rows; the printer reads neither). -/
theorem tie_trueR (R0 : ℕ) (ms : List MsgPlan) :
    SendTieR e1 4 12 (cellsL ms) hE (adaptR R0 ms) (fun _ r => r = []) (fun _ _ => some []) :=
  fun _ _ _ _ _ => ⟨[], rfl, rfl⟩

/-- The step's padding row from the hint cells: `en = 0`, `k = 1`, the honest cells. -/
def padOfR (prv : List ℕ) : StepIn (K1CellsR 8 e1 12 nr) (SHR 8 e1 e2 12 nr) (F FlashVerify.Draw.P) :=
  ProvableType.fromElements (Vector.ofFn fun j => ((([0, 1] ++ prv).getD j.val 0 : ℕ) : F FlashVerify.Draw.P))

end Printed

/-- Write the Rust AIR of the K1 chunk with rows at the message plans `ms`. -/
def exportK1R (lab r0 nP nO : ℕ) (R0 : ℕ) (ms : List MsgPlan) (prv : List ℕ) (path : System.FilePath) : IO Unit := do
  if hlab : lab < 2 ^ 48 then
    if hr : r0 + 1 < 2 ^ 48 then
      if h2 : 2 ≤ ProvableType.size (K1CellsR 8 e1 12 (cellsL ms)) then
        if hL : 8 * (ProvableType.size (K1CellsR 8 e1 12 (cellsL ms)) + 2) < 2 ^ 64 then
          haveI : NeZero (ProvableType.size (K1CellsR 8 e1 12 (cellsL ms))) := ⟨by omega⟩
          match Backends.lower (printedR lab r0 nP nO hlab hr (cellsL ms) h2 hL (fun _ _ => some [])
              (adaptR R0 ms) (fun _ _ => trivial) (fun _ r => r = []) (fun _ _ _ h h' => h.trans h'.symm)
              (tie_trueR R0 ms)
              (adaptR_guar R0 ms) (adaptR_req R0 ms) (padOfR (cellsL ms) prv) Balance.multiset).ensemble
              4000000000 with
          | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
          | .error e => throw (IO.userError s!"lowering failed: {e}")
        else throw (IO.userError "cut cells too many")
      else throw (IO.userError "cut cells too few")
    else throw (IO.userError "r0 + 1 ≥ 2^48")
  else throw (IO.userError "lab ≥ 2^48")

end FlashVerify.Lane.Enc.K1Chunk.Export
