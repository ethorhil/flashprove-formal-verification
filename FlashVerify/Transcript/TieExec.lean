import FlashVerify.Transcript.Tie
import OnBytes.TypedOracleCompiler.Run.PageIsChain
import OnBytes.TypedOracleCompiler.Compile.Batch.LessWireLaws

/-!
# The tie to the executable's chain replay `chainBX`

`executableVerifier` runs the copy of the compiler under `TypedOracleCompiler` (OnBytes/…), whose
arms call `verifyBSX` and so the chain replay `chainBX` (Compile/Batch/LessWire.lean). Upstream links,
all in the `TypedOracleCompiler` copy:
* `chainBX_eq` (LessWireLaws.lean): `chainBX … (lessS …) … = recomputeChain …`;
* `Run.Twin.chainT_eq` (TwinTie.lean): `chainT L.early L.late … = recomputeChain … (up S) …`;
* `Run.Twin.chainT_det` (TwinDetProofs.lean): `(chainT …).det g = chainTF g …`;
* `Run.Thin.chainP_eq` (ThinTieProofs.lean): `chainP (fun _ => L) g … = chainTF g …`;
* `Run.PQ.pi_chain` (Run/PageIsChain.lean of the copy): the facts on `chainP` at `Fmt.oracle`.

`exec_draws`: under `pi_chain`'s hypotheses at `O = Fmt.oracle`, if our chain over the reader's
rounds returns `some (cf, vbs)`, then `chainBX`, run under the oracle functions that `Fmt.oracle`
induces, succeeds, draws `drawRound` of the rows of `vbs` and passes its work tests.
`exec_draws_of_circuit`: the same from `Rounds.chainCircuit`'s spec; its domain hypothesis is
`DomL0` (label, round index, message sizes): the chain values' size follows (`Tie.domL_of`).
-/

namespace TypedOracleCompiler.Run.PQ
open Rom TypedOracleCompiler.Iop _root_.Compile TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Run.Twin
    TypedOracleCompiler.Run.Thin
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ TypedOracleCompiler.Run
open _root_.Run.Twin (allLo)
open FlashVerify.Transcript.Tie FlashVerify.Transcript.Rounds

/-- **The executable's chain replay draws from our verifier messages.** (Stated in the namespace of
upstream's copy, so that its names resolve as in `pi_chain`; the theorem's name is ours.) -/
theorem _root_.FlashVerify.Transcript.TieExec.exec_draws (Bd : Type) (leaf : Bd → Option (ℕ × ℕ × ByteArray)) (S : Fmt.Spec) (C : CK)
    (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (dec : View → Bool) (hok : ok S = true)
    (hkit : KitFits S.plan.field C K chal)
    (hroom : ∀ r ∈ S.rounds, Fmt.blocksFor (Fmt.wordsAtMost r.entry r.kind) ≤ K)
    (o : Fmt.ChainOut) (run : ByteArray) (pl : Plains (uL C (rds S)))
    (hL : LaxFacts (Fmt.HO Fmt.oracle) S o) (hrun : o.run = some run)
    (hpl : plainsSL C (rds S) o.rounds.toList = some pl)
    (cf : Fmt.Chain) (vbs : List (Array ByteArray))
    (hlen : S.rounds.length = o.rounds.toList.length)
    (hD : DomL S.rounds o.rounds.toList ⟨S.label, o.rho0, 0⟩)
    (hc : chainW ⟨S.label, o.rho0, 0⟩ (roundsOf S.rounds o.rounds.toList) = some (cf, vbs)) :
    ∃ (ρ : Rho (uL C (rds S))) (v : Bits),
      (chainBX .onl [bytesToDig o.pd] (some () : Option Unit) (bytesToBits run) (fun _ => false)
          (up (SOf C (rds S))) (allLo (SOf C (rds S))) (lessS _ _ (wqS C K chal (rds S) dec).sh)
          (embPS Bd C (rds S) dec) 0 .first ((rootsB o).map bytesToDig) ((), pl)).det
          (famOf Fmt.oracle (PDS Bd S C dec leaf) (K + 1)) =
        some ((default, ρ), ((none, some []), rtSL C (rds S) o.rounds.toList), .loc v) ∧
      drawnSL C (rds S) ρ = List.zipWith
        (fun r vb => Fmt.drawRound S.plan.field r.entry r.kind (Fmt.rowOf vb)) S.rounds vbs ∧
      passSL C (rds S) ρ = true := by
  obtain ⟨ρ, v, h1, h2, h3⟩ := TypedOracleCompiler.Run.PQ.pi_chain Bd leaf Fmt.oracle
    Fmt.size_oracle S C K chal dec hok hkit hroom o run pl hL hrun hpl
  obtain ⟨hr, hp⟩ := tie_rows _ _ _ _ _ hlen hD hc
  have hd := tie_draws S.plan S.rounds o.rounds.toList _ _ hL.trace
  refine ⟨ρ, v, ?_, by rw [h2, hd, hr], by rw [h3, hp]⟩
  rw [chainBX_eq, ← chainT_eq, chainT_det, ← chainP_eq]
  exact h1


section Circuit
variable {p : ℕ}
open FlashVerify.Narrow FlashVerify.Transcript.Call

/-- **From `Rounds.chainCircuit`'s spec to the executable's chain replay.** If the circuit's inputs
are the reader's (start = the reader's first value; rounds = the reader's rounds with the reader's
`K`), `chainBX` under `Fmt.oracle` succeeds, draws `drawRound` of the circuit's verifier blocks
(`blocksL rs out`) and passes its work tests. -/
theorem _root_.FlashVerify.Transcript.TieExec.exec_draws_of_circuit (Bd : Type)
    (leaf : Bd → Option (ℕ × ℕ × ByteArray)) (S : Fmt.Spec) (C : CK)
    (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (dec : View → Bool) (hok : ok S = true)
    (hkit : KitFits S.plan.field C K chal)
    (hroom : ∀ r ∈ S.rounds, Fmt.blocksFor (Fmt.wordsAtMost r.entry r.kind) ≤ K)
    (o : Fmt.ChainOut) (run : ByteArray) (pl : Plains (uL C (rds S)))
    (hL : LaxFacts (Fmt.HO Fmt.oracle) S o) (hrun : o.run = some run)
    (hpl : plainsSL C (rds S) o.rounds.toList = some pl)
    (hlen : S.rounds.length = o.rounds.toList.length)
    (hD : DomL0 S.rounds o.rounds.toList ⟨S.label, o.rho0, 0⟩)
    (rs : List QP) (x : CIn (tot rs) (F p)) (out : Vector (Vector (Word (F p)) 8) (totC rs))
    (hs : ChainSpec S.label rs 0 x out) (hrho : wordsBA (x.rho.toList.map Word.toU) = o.rho0)
    (hr : roundsIn rs x.rest = roundsOf S.rounds o.rounds.toList) :
    ∃ (ρ : Rho (uL C (rds S))) (v : Bits),
      (chainBX .onl [bytesToDig o.pd] (some () : Option Unit) (bytesToBits run) (fun _ => false)
          (up (SOf C (rds S))) (allLo (SOf C (rds S))) (lessS _ _ (wqS C K chal (rds S) dec).sh)
          (embPS Bd C (rds S) dec) 0 .first ((rootsB o).map bytesToDig) ((), pl)).det
          (famOf Fmt.oracle (PDS Bd S C dec leaf) (K + 1)) =
        some ((default, ρ), ((none, some []), rtSL C (rds S) o.rounds.toList), .loc v) ∧
      drawnSL C (rds S) ρ = List.zipWith
        (fun r vb => Fmt.drawRound S.plan.field r.entry r.kind (Fmt.rowOf vb)) S.rounds
        (blocksL rs out) ∧
      passSL C (rds S) ρ = true := by
  have h32 : o.rho0.size = 32 := by
    rw [← hrho, size_wordsBA, List.length_map, Vector.length_toList]
  unfold ChainSpec at hs
  rw [hrho, hr] at hs
  exact FlashVerify.Transcript.TieExec.exec_draws Bd leaf S C K chal dec hok hkit hroom o run pl hL
    hrun hpl _ _ hlen (domL_of _ _ _ h32 hD) hs

end Circuit

end TypedOracleCompiler.Run.PQ
