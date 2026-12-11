import Johnson.PVR.RideThe
import Ladder.Stored
import Clean.Air.FlatEnsemble
import FlashVerify.Contract.Repr
import FlashVerify.Transcript.Rounds

/-!
# Step 4.1 contract: the main statement (docs/contract.md section 1)

**The theorem is fixed, the layout is free** (PLAN.md, 7 Nov 2026). This file holds the fixed part:

* `execVerifier`: FlashProve's `executableVerifier`, written out (its module,
  `AtFullSide/Face/ExecutableVerifierIsLeanVerifier.lean:40`, is not in the built closure; the body
  is `PV.Ride.verdictThe Z Fmt.oracle B (PV.Ride.rideThe Z Fmt.oracle B commitment prompt output)`,
  and `Ledger.ExecIsExecutableVerifier` is the one-line `rfl` tie once that module is built).
* `PubIn`: the public input cells: the commitment's 32 bytes, the prompt's and the output's tokens.
* `SoundSpec`: what an accepting proof means: the public cells are well formed, and some parsed
  proof `B` makes `execVerifier` at the **stored public files** answer `some true` on exactly the
  public commitment, prompt and output.
* `MainStatement ens`: for every balance check, the ensemble `ens` is sound for `SoundSpec`
  (CLean's `Ensemble.Soundness`, FlatEnsemble.lean:427). The final theorem is
  `theorem main : MainStatement nP nO theEnsemble` for whichever ensemble is exported; the
  ensemble may change, the statement may not.
* `CompletenessStatement`: an honest proof whose draws all pass on the first try yields a witness
  the ensemble accepts (decision 6: the accepted exception, stated here as `ChainData.FirstTry`).

Lifting to `leanVerifier` is upstream's `executableVerifier_eq_leanVerifier_stored`
(`storedSetup`, exact-match policy); it needs no circuit fact and is listed in the ledger (4.8).
-/

namespace FlashVerify.Contract

open VerifierAndGoals (PublicFiles storedPublicFiles)
open VerifiableInference (Commitment Token)
open FlashProve (FormBytes)
open Air.Flat

/-! ## The target -/

/-- **FlashProve's `executableVerifier`, written out.** `Z`: the three public files; `B`: the
parsed proof (five files and the further tokens). `some true`: accept. -/
def execVerifier (Z : PublicFiles) (commitment : Commitment) (prompt output : List Token)
    (B : FormBytes) : Option Bool :=
  PV.Ride.verdictThe Z _root_.Fmt.oracle B
    (PV.Ride.rideThe Z _root_.Fmt.oracle B commitment prompt output)

/-! ## The public input -/

/-- The public input cells: the commitment as 32 byte cells, the prompt's and the output's tokens,
one cell each. `nP` and `nO` are the request shape the circuit is built for (fixed by the stored
public files; see docs/contract.md, open question Q2). -/
structure PubIn (nP nO : ℕ) (F : Type) where
  commitment : Digest32 F
  prompt : Vector F nP
  output : Vector F nO
deriving ProvableStruct

variable {nP nO : ℕ}

/-- The commitment the public cells mean: their bytes as a digest. -/
def commitmentOf (pub : PubIn nP nO (F P)) : Commitment :=
  _root_.Run.bytesToDig (digestOf pub.commitment)

/-- The tokens a vector of cells means. -/
def tokensOf {n : ℕ} (v : Vector (F P) n) : List Token := v.toList.map tokenOf

/-- The public cells are well formed: the commitment's cells are bytes. (Tokens are any cell; the
verifier's own instance test decides what it accepts.) -/
def PubOk (pub : PubIn nP nO (F P)) : Prop := IsDigest pub.commitment

/-! ## Soundness -/

/-- **What the circuit's acceptance means.** For the public cells `pub`: they are well formed, and
there is a parsed proof `B` that FlashProve's executable verifier, at the stored public files,
accepts for the public commitment, prompt and output. `B` is existential: the circuit's private
witness is one such `B` (`Ledger.decode_encode`), and no private witness can change the public
claim, since commitment, prompt and output are read from `pub` alone. -/
def SoundSpec (nP nO : ℕ) (pub : PubIn nP nO (F P)) : Prop :=
  PubOk pub ∧
  ∃ B : FormBytes,
    execVerifier storedPublicFiles (commitmentOf pub) (tokensOf pub.prompt) (tokensOf pub.output) B
      = some true

/-- **THE MAIN STATEMENT.** For every balance check: if the ensemble's statement holds at a public
input and some table heights (CLean's `Ensemble.Statement`: a witness satisfies all table
constraints and balances every channel), then `SoundSpec` holds at that public input. No assumption
on the public input or the heights. -/
def MainStatement (nP nO : ℕ) (ens : Ensemble (F P) (PubIn nP nO)) : Prop :=
  ∀ balance : Balance (F P), ens.Soundness balance (fun _ _ => True) (SoundSpec nP nO)

/-! ## Completeness, with the first-try exception

Our draw gadgets take FlashProve's first try only: `drawF` tries up to six words for one below `P`
and `drawNZ` up to two elements for one that is not 0 (`Fmt/Rules6.lean`); the circuit accepts a
draw only where the first word, or the first element, already serves. An honest proof fails to
prove with chance about `2^-32` per drawn word. It is never a security matter: soundness above has
no such clause. -/

/-- The words a round's draws use when every draw takes its first try: one word per position,
three per element, `⌈trits/32⌉` for the matrix entries, four for a seal. -/
def firstTryWords (e : Fmt.Entry) (k : Fmt.Kind) : ℕ :=
  e.poss + 3 * e.drawE + (e.trits + 31) / 32 + (if k = .sealed then 4 else 0)

/-- **First try at one round:** FlashProve's draws of the round, on the row of the round's verifier
blocks, use exactly the first-try number of words (so every `drawF` took its first word and every
`drawNZ` its first element). -/
def FirstTryRow (f : Fmt.Fld) (e : Fmt.Entry) (k : Fmt.Kind) (row : Fmt.Row) : Prop :=
  (Fmt.drawRoundD f e k row 0).2 = firstTryWords e k

/-- One chain of an honest proof as the reader hands it to the chain's query: label, first chain
value, the rounds (message bytes, kind, work, nonce, calls), and each round's entry and kind from
the public plan. -/
structure ChainData where
  label : ℕ
  rho0 : ByteArray
  rounds : List Transcript.Rounds.RoundIn
  decl : List (Fmt.Entry × Fmt.Kind)

/-- The chain replays (our `Rounds.chainW`, FlashProve's `Chain.queryW` at `formatHash`, which
`Transcript.TieExec` ties to the executable's `chainBX`) and every round draws on its first try. -/
def ChainData.FirstTry (f : Fmt.Fld) (c : ChainData) : Prop :=
  ∃ (cf : Fmt.Chain) (vbs : List (Array ByteArray)),
    Transcript.Rounds.chainW ⟨c.label, c.rho0, 0⟩ c.rounds = some (cf, vbs) ∧
    ∀ j (hj : j < c.decl.length) (hv : j < vbs.length),
      FirstTryRow f c.decl[j].1 c.decl[j].2 (Fmt.rowOf vbs[j])

/-- **The honest side.** The public cells are well formed; some parsed proof `B` is accepted by the
executable verifier for them; and every chain of `B` (as `chains` cuts the three files' seven
chains, at the stored plan: `Ledger.ChainsAreTheReaders`) draws on the first try. -/
def HonestSpec (nP nO : ℕ) (chains : FormBytes → List ChainData) (pub : PubIn nP nO (F P)) :
    Prop :=
  PubOk pub ∧
  ∃ B : FormBytes,
    execVerifier storedPublicFiles (commitmentOf pub) (tokensOf pub.prompt) (tokensOf pub.output) B
        = some true ∧
    ∀ c ∈ chains B, c.FirstTry .two

/-- **THE COMPLETENESS STATEMENT** (decision 6, with the first-try exception explicit). At the
deployed balance check `balance`: every honest public input has table heights at which the
ensemble's statement holds (CLean's `Ensemble.Completeness`, FlatEnsemble.lean:434). -/
def CompletenessStatement (nP nO : ℕ) (ens : Ensemble (F P) (PubIn nP nO)) (balance : Balance (F P))
    (chains : FormBytes → List ChainData) : Prop :=
  ens.Completeness balance (fun _ _ => True) (HonestSpec nP nO chains)

/-! ## Sanity: the statements are closed under the obvious weakening -/

theorem soundSpec_of_honest {chains : FormBytes → List ChainData} {pub : PubIn nP nO (F P)}
    (h : HonestSpec nP nO chains pub) : SoundSpec nP nO pub := by
  obtain ⟨hp, B, hB, _⟩ := h
  exact ⟨hp, B, hB⟩

/-! ## Form B: digest-joined chunks (PLAN.md decisions 10–11; docs/contract.md section 13)

the owner's choice of 7 Nov 2026 (Q7 = B). The layout is a fixed family of `N` chunk ensembles, each
with the shared public cells and two cut digests; chunks are glued by equal digests. The theorem
has a second conclusion, an explicit BLAKE2b collision (`Blake2bCollision`: two different inputs
with one `Fmt.formatHash` value under one label and one start; PLAN.md decision 13, the owner, 9 Nov
2026), and needs no assumption. The cut hash's own collision (`HashCollision`, label 255) is the
case the composition finds (`HashCollision.toBlake2b`); a Merkle vertex collision (label 166) is
another case. `SoundSpec`, `MainStatement` and `CompletenessStatement` above are unchanged;
`MainStatement` remains the statement of one unchunked ensemble (and of `N = 1`). -/

/-- The public cells of one chunk: the shared public input, the digest of the carried state the
chunk starts from, the digest of the one it ends in. The first chunk builds its start state from
`pub` and tests `digIn` against it; the last tests the end state (`ArmEnds`); the SP1 guest checks
one `pub` for all chunks and `digOut` of chunk `i` = `digIn` of chunk `i + 1`. -/
structure ChunkPub (nP nO : ℕ) (F : Type) where
  pub : PubIn nP nO F
  digIn : Digest32 F
  digOut : Digest32 F
deriving ProvableStruct

/-- The label the cut digests hash under. FlashProve's chains use `1`, `7` and `160`–`179`
(`Fmt/Rules23.lean`, `dlen 162 = 64`); `255` is used by nothing, so a cut digest can never be
confused with a chain's hash. -/
def cutLabel : ℕ := 255

/-- **The cut hash:** FlashProve's own `Fmt.formatHash` (BLAKE2b, 32 bytes out, FlashProve's
parameter block) under the reserved label, with the zero start. A collision of `stateHash` is a
collision of the same BLAKE2b that FlashProve's roots and transcript rely on. -/
def stateHash (bytes : ByteArray) : ByteArray :=
  Fmt.formatHash cutLabel 0 0 (Fmt.zeroBytes 32) bytes

/-- **A BLAKE2b collision, at any label** (PLAN.md decision 13; the owner, 9 Nov 2026): two different
byte strings with one `Fmt.formatHash` value under the **same** label (`number`, `tree`, `index`)
and the same `start`. `formatHash number tree index start` is one BLAKE2b function (digest length
`dlen number`, salt and personalization from `start`) applied to `label number tree index ++ bytes`,
so this is a collision of that one function (`Compose.Blake2bCollision.blake2b`), the function
FlashProve's Merkle roots (labels 160–179) and transcript (labels 1, 7) rely on. -/
def Blake2bCollision : Prop :=
  ∃ (number tree index : ℕ) (start a b : ByteArray),
    a ≠ b ∧ Fmt.formatHash number tree index start a = Fmt.formatHash number tree index start b

/-- **The cut hash's collision:** two different byte strings with one `stateHash`, of any lengths
(the owner, 7 Nov 2026, docs/contract.md section 14.1: the cut states and the side logs' blocks have
different lengths, and a collision of BLAKE2b is one whatever the lengths). The composition
(`Compose.lean`) and the lanes find this one; it is a `Blake2bCollision` at label `cutLabel`. -/
def HashCollision : Prop :=
  ∃ a b : ByteArray, a ≠ b ∧ stateHash a = stateHash b

/-- A cut-hash collision is a BLAKE2b collision (at label `cutLabel`, zero start). -/
theorem HashCollision.toBlake2b (h : HashCollision) : Blake2bCollision := by
  obtain ⟨a, b, hne, he⟩ := h
  exact ⟨cutLabel, 0, 0, Fmt.zeroBytes 32, a, b, hne, he⟩

/-- **All `N` chunks accept** at one public input, with one digest at every cut: chunk `i` runs
from `digs i` to `digs (i + 1)` (CLean's `Ensemble.Statement` for each chunk ensemble, at its own
table heights). -/
def ChainStatement {N : ℕ} (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) (balance : Balance (F P))
    (pub : PubIn nP nO (F P)) (digs : Fin (N + 1) → Digest32 (F P)) (heights : Fin N → List ℕ) :
    Prop :=
  ∀ i, (ens i).Statement balance ⟨pub, digs i.castSucc, digs i.succ⟩ (heights i)

/-- **THE MAIN STATEMENT, FORM B.** For every balance check, public input, cut digests and
heights: if all chunks accept with matching digests, then the executable verifier accepts the
public input, or two different byte strings share one BLAKE2b hash under one label. No assumption.
The final theorem is `theorem mainB : MainStatementB nP nO theChunks` for the exported family. -/
def MainStatementB (nP nO : ℕ) {N : ℕ} (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) : Prop :=
  ∀ (balance : Balance (F P)) (pub : PubIn nP nO (F P)) (digs : Fin (N + 1) → Digest32 (F P))
    (heights : Fin N → List ℕ),
    ChainStatement ens balance pub digs heights → SoundSpec nP nO pub ∨ Blake2bCollision

/-- **THE COMPLETENESS STATEMENT, FORM B.** At the deployed balance check: every honest public
input (first-try draws, as above) has cut digests and heights at which all chunks accept. An honest
prover never meets a collision, so no clause for it. -/
def CompletenessStatementB (nP nO : ℕ) {N : ℕ} (ens : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (balance : Balance (F P)) (chains : FormBytes → List ChainData) : Prop :=
  ∀ pub : PubIn nP nO (F P), HonestSpec nP nO chains pub →
    ∃ (digs : Fin (N + 1) → Digest32 (F P)) (heights : Fin N → List ℕ),
      ChainStatement ens balance pub digs heights

/-- Sanity: where no BLAKE2b collision exists, form B is plain soundness of the chunk family. -/
theorem soundSpec_of_mainB {N : ℕ} {ens : Fin N → Ensemble (F P) (ChunkPub nP nO)}
    (h : MainStatementB nP nO ens) (hno : ¬ Blake2bCollision)
    {balance : Balance (F P)} {pub : PubIn nP nO (F P)} {digs : Fin (N + 1) → Digest32 (F P)}
    {heights : Fin N → List ℕ} (hc : ChainStatement ens balance pub digs heights) :
    SoundSpec nP nO pub :=
  (h balance pub digs heights hc).resolve_right hno

end FlashVerify.Contract
