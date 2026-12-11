import FlashVerify.Lane.Head.K7Chunk
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
# K7-1: the export of the VM-chain K7 chunk

`exportK7 lab r nP nO path` writes the Rust AIR and witness program of `Lane.Head.K7Chunk.ensemble`
(chips, `REPLY` round-fact row, the chunk kind's entry/step/exit tables on `chain:k7`) at
`V = 202048` (`nb = 18`) over Goldilocks; the end message binds the reply to the public last output
token (`K7Chunk.Finish`, K7-1b). The
prover's private input is the same 29 hint cells as the pilot's (`k7chunk`, one row): the cut cells
before the step (13), message (6), nonce (2), next chain value (8). `withProverInput` only declares
them; `exported_soundness` is `ensemble_soundness` of what is printed. Run through
`tools/k7_fixture.lean`.
-/

namespace FlashVerify.Lane.Head.ExportK7

open FlashVerify.Lane.Head.K7Chunk

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

theorem hp18 : 2 ^ (18 + 1) < FlashVerify.Draw.P := by rw [FlashVerify.Draw.P_eq]; norm_num

/-- The printed ensemble (any balance; the tables do not depend on it). -/
def printed (lab r nP nO : ℕ) (hnO : 0 < nO) (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48)
    (b : Balance (F FlashVerify.Draw.P)) :=
  ((ensemble lab r 18 202048 (by norm_num) (by norm_num) hp18 nP nO hnO hlab hr b).withProverInput (fields 29) [⟨"k7chunk", 29, 0, 1⟩])

def exportK7 (lab r nP nO : ℕ) (path : System.FilePath) : IO Unit := do
  if hnO : 0 < nO then
  if hlab : lab < 2 ^ 48 then
    if hr : r < 2 ^ 48 then
      match Backends.lower (printed lab r nP nO hnO hlab hr Balance.multiset).ensemble 4000000000 with
      | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
      | .error e => throw (IO.userError s!"lowering failed: {e}")
    else throw (IO.userError "r ≥ 2^48")
  else throw (IO.userError "lab ≥ 2^48")
  else throw (IO.userError "nO = 0")

/-- **The exported ensemble is the proved one**, with K7's finish: the end state's reply is the
public last output token (`K7Chunk.reply_bound` reads it off). -/
theorem exported_soundness (lab r nP nO : ℕ) (hnO : 0 < nO) (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48)
    (b balance : Balance (F FlashVerify.Draw.P)) :
    (printed lab r nP nO hnO hlab hr b).ensemble.Soundness balance (fun _ _ => True)
      (FlashVerify.Contract.ChunkSpecR FlashVerify.Pilot.K7Chunk.R7.toR
        (FlashVerify.Pilot.K7Chunk.cuts7 lab r 202048) FlashVerify.Pilot.K7Chunk.sb7
        (fun _ _ => True) (Finish nP nO hnO) (0 : Fin 1)) := by
  show ((ensemble lab r 18 202048 (by norm_num) (by norm_num) hp18 nP nO hnO hlab hr
    b).ensemble.withProverInput (fields 29) [⟨"k7chunk", 29, 0, 1⟩]).Soundness balance _ _
  rw [ensemble_indep lab r 18 202048 _ _ hp18 nP nO hnO hlab hr b balance]
  rintro pi hs _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact ensemble_soundness lab r 18 202048 _ _ hp18 nP nO hnO hlab hr balance pi hs trivial
    ⟨hfit, { w with }, h1, h2, h3, h4⟩

end FlashVerify.Lane.Head.ExportK7
