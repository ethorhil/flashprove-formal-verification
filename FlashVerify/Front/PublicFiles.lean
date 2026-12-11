import FlashVerify.Contract.Ledger
import Johnson.Goal.Files.ScopeExample
import Johnson.Goal.Tie.TieSteps
import Johnson.Flat.BuiltOK
import Fmt.Rules23Laws

/-!
# Step 4.4: the public-file facts (Ledger section A) and the request shape (contract Q2)

Each fact is closed by an upstream theorem, never by a number from Python:
* `scopeStored` (`Ledger.ScopeStored`): upstream `VerifierAndGoals.inScope_full`
  (Johnson/Goal/Files/ScopeExample.lean:31; five `decide +kernel` over the stored bytes).
* `cStoredSize`, `sevenStoredSize` (`Ledger.CStoredSize`, `SevenStoredSize`): every answer of
  `Fmt.oracle` has 32 bytes (`Fmt.size_oracle`, Fmt/Rules23Laws.lean:425), through upstream's
  `size_cThru`/`size_sevenThru` (Johnson/Goal/Tie/TieSteps.lean:227). Nothing about the stored
  files is evaluated.
* `tiePrem_stored`: the five tie premises at the stored files from `LiveStored` and the decoding.
  `LiveStored` itself is upstream's `AtFullSide.Top.theLive_zFull`, in a module this Mac has not
  built (`AtFullSide.Top.LiveAtFull`; the build server is building it): it stays a premise here.

**The request shape (Q2).** The stored full-size example (`examples/full-size`, README and the
`result-v1` line of `cp_verify`) has `r = 23`, `e = 1024`, `T = 1024`: a prompt of 24 tokens (positions
0..23) and an output of 1,001 tokens (the checked positions 24..1023, the last one being `y`).
So PLAN's "1,001 tokens" is the output and upstream's "1,025" is prompt and output together
(`= ppref.T + 1`, the most `requestOf` takes). Pinned here:
* `promptLen = 24`, `outputLen = 1001`, `promptLen + outputLen = ppref.T + 1` (kernel);
* `shape_of_build`: any request the verifier's builder (`Flat.buildReq`) returns has
  `r + 1 = prompt.length` and `e - r = output.length`; so `r = 23`, `e = 1024` force exactly
  24 and 1,001 (`stored_shape_of_build`).
* `build_at_shape`: at these lengths (tokens below the vocabulary) the builder returns a request
  (upstream `buildReq_total`).

**`Ledger.RequestShape` is false as stated** and is not needed: the builder accepts every
non-empty prompt and output with at most 1,025 tokens together (`buildReq_total`), so `buildOk`
does not fix `nP, nO`. Soundness needs no shape premise (`PubIn nP nO` fixes the lengths), and the
circuit is built for `PubIn promptLen outputLen`. The ledger entry is replaced by these constants.
-/

namespace FlashVerify.Front

open FlashVerify.Contract
open VerifierAndGoals (PublicFiles storedPublicFiles asDescriptionFiles InScope)
open VerifiableInference (Commitment Token)
open FlashProve (FormBytes DecodedProof decodeD)

/-! ## A. The public-file facts -/

/-- **The stored files are in scope.** -/
theorem scopeStored : Ledger.ScopeStored := VerifierAndGoals.inScope_full

/-- `c` has 32 bytes at any files, for any oracle with 32-byte answers. -/
theorem cOf_size (Z : PublicFiles) (O : ByteArray → ByteArray) (hO : ∀ s, (O s).size = 32) :
    (cOf Z O).size = 32 :=
  FlashProve.size_cThru O hO (asDescriptionFiles Z)

/-- So have the seven further digests. -/
theorem sevenOf_size (Z : PublicFiles) (O : ByteArray → ByteArray) (hO : ∀ s, (O s).size = 32) :
    ∀ b ∈ sevenOf Z O, b.size = 32 :=
  FlashProve.size_sevenThru O hO OnBytes.Tie.recordGround (asDescriptionFiles Z) (cOf Z O)

/-- **The configuration digest has 32 bytes at the stored files.** -/
theorem cStoredSize : Ledger.CStoredSize :=
  cOf_size storedPublicFiles _root_.Fmt.oracle _root_.Fmt.size_oracle

/-- **So have the seven further public digests.** -/
theorem sevenStoredSize : Ledger.SevenStoredSize :=
  sevenOf_size storedPublicFiles _root_.Fmt.oracle _root_.Fmt.size_oracle

/-- **The five tie premises at the stored files**, from `LiveStored` (upstream `theLive_zFull`,
not built on this Mac) and the decoding. -/
theorem tiePrem_stored (hlive : Ledger.LiveStored) {B : FormBytes} {d : DecodedProof}
    (hd : decodeD cStored B = some d) :
    FlashProve.tiePremB (PV.Ride.letsThe.live Zk) storedPublicFiles _root_.Fmt.oracle B = true :=
  Ledger.tiePrem_of_facts scopeStored hlive cStoredSize sevenStoredSize hd

/-- **The lift to `execVerifier` with three of the four public-file facts closed.** -/
theorem accept_of_steps_stored (hlive : Ledger.LiveStored) {B : FormBytes}
    {commitment : Commitment} {prompt output : List Token} {d : DecodedProof}
    {s : VerifiableInference.OnPublicFiles.SlotsBehindCutD.FastSteps}
    (hd : decodeD cStored B = some d) (hs : stepsAt commitment prompt output d = some s)
    (hyes : s.yes = true) :
    execVerifier storedPublicFiles commitment prompt output B = some true :=
  accept_of_steps scopeStored hlive cStoredSize sevenStoredSize hd hs hyes

/-! ## Q2. The request shape -/

/-- The stored example's prompt length (positions 0..r with r = 23). -/
def promptLen : ℕ := 24

/-- The stored example's output length (the checked positions r+1..e−1 and `y`, e = 1024). -/
def outputLen : ℕ := 1001

/-- Prompt and output together fill the window and its `y`: 1,025 = `ppref.T + 1`. -/
theorem shape_fills : promptLen + outputLen = Inst.Model.ppref.T + 1 := by decide

/-- The window is 1,024 tokens. -/
theorem window_T : Inst.Model.ppref.T = 1024 := rfl

/-- **The builder's request reads back the lengths:** `r + 1` prompt tokens, `e − r` output
tokens (upstream `buildReq_reads`, `promptOf`, `replyOf`). -/
theorem shape_of_build {a : List Token × List Token} {b : List Token}
    {q : VerifiableInference.OnPublicFiles.Flat.Req}
    (h : VerifiableInference.OnPublicFiles.Flat.buildReq a b = some q) :
    q.1.r + 1 = a.1.length ∧ q.1.e - q.1.r = a.2.length := by
  have hr := VerifiableInference.OnPublicFiles.Flat.buildReq_reads h
  unfold VerifiableInference.tokensOfRequest at hr
  rw [← hr]
  simp [IntegerModel.promptOf, IntegerModel.replyOf, IntegerModel.firstToks]

/-- **The stored example's printed `r = 23`, `e = 1024` force 24 prompt and 1,001 output
tokens.** -/
theorem stored_shape_of_build {a : List Token × List Token} {b : List Token}
    {q : VerifiableInference.OnPublicFiles.Flat.Req}
    (h : VerifiableInference.OnPublicFiles.Flat.buildReq a b = some q) (hr : q.1.r = 23)
    (he : q.1.e = 1024) : a.1.length = promptLen ∧ a.2.length = outputLen := by
  obtain ⟨h1, h2⟩ := shape_of_build h
  rw [hr] at h1
  rw [hr, he] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- **At the stored shape the builder returns a request** for any tokens of the vocabulary
(upstream `buildReq_total`). -/
theorem build_at_shape (prompt output tail : List IntegerModel.Token)
    (hp : prompt.length = promptLen) (ho : output.length = outputLen) :
    ∃ x, VerifiableInference.OnPublicFiles.Flat.buildReq (prompt.map Fin.val, output.map Fin.val)
      (tail.map Fin.val) = some x := by
  apply VerifiableInference.OnPublicFiles.Flat.buildReq_total
  · rw [hp]; decide
  · rw [ho]; decide
  · rw [hp, ho]; decide

end FlashVerify.Front
