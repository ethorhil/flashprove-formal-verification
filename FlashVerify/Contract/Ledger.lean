import FlashVerify.Contract.Boundary
import FlashVerify.Contract.Chunking
import FlashVerify.Contract.Compose
import OnBytes.TypedOracleCompiler.Run.ChainFrom
import Johnson.Desc.ReqLit.Full

/-!
# Step 4.1 contract, part 6: the premise ledger (docs/contract.md section 6)

Every open premise of the main theorem, as a named `Prop` (where its statement is fixed now) or as
a `structure` of deliverables (where the piece must first define its own terms; inhabiting the
structure is the proof). Each entry is tagged with the piece of docs/step4-plan.md that discharges
it. **A piece is done when it removes entries here**: it proves the `Prop` (or inhabits the
structure) in its own module and deletes the entry, so that an empty ledger means the premise list
of `main` is empty. Nothing in this file is assumed anywhere; the ledger only names.

Two premises cannot be stated in the built closure and live in docs/contract.md alone:
* **L0 [4.8]** `execVerifier = VerifiableInference.executableVerifier` (by `rfl`; the module
  `AtFullSide/Face/ExecutableVerifierIsLeanVerifier.lean` needs 940 more upstream jobs);
* **L1 [4.8]** the lift to `leanVerifier`: upstream's `executableVerifier_eq_leanVerifier_stored`
  (same module), at `storedSetup`, exact match.

Items marked [4.0] are docs/step4-0-results.md's leftovers (7 Nov 2026) in the ledger's form.
-/

namespace FlashVerify.Contract.Ledger

open FlashVerify.Contract
open VerifierAndGoals (PublicFiles storedPublicFiles asDescriptionFiles InScope)
open VerifiableInference (Commitment Token)
open VerifiableInference.OnPublicFiles.SlotsBehindCutD (FastSteps FileIn EntryIn)
open VerifiableInference.Desc
open OnBytes.Flat (RecFull)
open FlashProve (FormBytes DecodedProof decodeD)

/-! ## A. Public-file facts [4.4]. **Status (4.4, 7 Nov 2026):** `ScopeStored`, `CStoredSize`,
`SevenStoredSize` proved (`Front.scopeStored`, `cStoredSize`, `sevenStoredSize`, by upstream
`inScope_full` and `Fmt.size_oracle`; the defs stay as the theorems' statements). `LiveStored`
proved (`Front.liveStored`, upstream `AtFullSide.Top.theLive_zFull`; 8 Nov 2026). `PlanOk`
proved for the proof and the key file's description at the stored files (`Front.proofPlanOk`,
`Front.keyPlanOk`, by upstream `pseat_name`/`kseat_name`). -/

/-- [4.4, **proved**: `Front.scopeStored`] The stored files are in the goals' scope (`tieRows` 1;
`verdictFrom`). -/
def ScopeStored : Prop := InScope storedPublicFiles = true

/-- [4.4, **proved**: `Front.liveStored`] The stored files pass `protocolDataWellFormed` (`tieRows` 2 at `letsThe.live`;
`verdictThe`). Upstream: `AtFullSide.Top.theLive_zFull`. -/
def LiveStored : Prop := FlashProve.protocolDataWellFormed Zk = true

/-- [4.4, **proved**: `Front.cStoredSize`] `Fmt.oracle` answers the first public string with 32 bytes (`tieRows` 3; `theSteps` is
`none` otherwise). -/
def CStoredSize : Prop := cStored.size = 32

/-- [4.4, **proved**: `Front.sevenStoredSize`] … and the seven further public strings with 32 bytes
each (`tieRows` 4). -/
def SevenStoredSize : Prop := ∀ b ∈ sevenStored, b.size = 32

/-- **The five tie premises reduce to the four facts and the decoding** (`tiePrem_of_facts_gen`). -/
theorem tiePrem_of_facts (h1 : ScopeStored) (h2 : LiveStored) (h3 : CStoredSize)
    (h4 : SevenStoredSize) {B : FormBytes} {d : DecodedProof} (hd : decodeD cStored B = some d) :
    FlashProve.tiePremB (PV.Ride.letsThe.live Zk) storedPublicFiles _root_.Fmt.oracle B = true :=
  tiePrem_of_facts_gen storedPublicFiles _root_.Fmt.oracle _ h1 h2 h3 h4 hd

/-- [4.4, **proved** at the stored files: `Front.proofPlanOk`, `Front.keyPlanOk`] The plan tests of a file's description pass (`runCore`'s first test). `F`: the proof
file's, the key file's description at the stored files (4.2 names them: `theProofLaid`,
`theKeyLaid`). -/
def PlanOk {Xi : Type} (F : FileDescription Xi) : Prop := F.planWord = none

/-- [4.4, **proved**: `Front.writtenGroupsStart`] **The first chain's start frame is the written
request's** (lead, 9 Nov 2026; Batch K10-C's frame invariant `K10Kind.WrittenGroups` at the chain's
start). At the stored files, wherever the plain road returns `Zp`, the start state `Zp.s₀`'s frame
(as `check` and as K9's record view) has shape `ReqLit.shapeFull` and groups `reqGroups` of that
shape. Every closing keeps it (lane/batch `K10Seq.written_closeOut`); carrying it to chunk D's entry
is the chain-level induction (4.7). -/
def WrittenGroupsStart : Prop :=
  ∀ Zp : ProofFile.Pub, ProofFile.pureRoad.pub OnBytes.secondHashFunction storedPublicFiles.pol
      storedPublicFiles.lay storedPublicFiles.KL = .ok Zp →
    (VerifiableInference.Desc.K9.recOf Zp.s₀).frame = Zp.s₀.check.frame ∧
    Zp.s₀.check.frame.shape = VerifiableInference.Desc.ReqLit.shapeFull ∧
    Zp.s₀.check.frame.groups = OnBytes.reqGroups Zp.s₀.check.frame.shape

/-! **`RequestShape` removed (4.4).** As stated ("`buildOk` forces `nP`, `nO`") it was false: the
builder takes every non-empty prompt and output with at most 1,025 tokens together (upstream
`buildReq_total`). It is not needed: `PubIn nP nO` fixes the lengths, and the circuit is built for
the stored example's shape, pinned in `Front.PublicFiles` (`promptLen = 24`, `outputLen = 1001`,
`shape_fills`, `stored_shape_of_build`, `build_at_shape`; Q2). `buildOk` itself is
`Front.buildOk_stored` (every token below the vocabulary). -/

/-! ## B. The witness and its bytes [4.4] -/

/-- [4.4, **inhabited**: `Witness.encoder`, with `WF` = `Witness.WFd` (raw parts the readers take,
judged rows passing)] **The encoder and the round trip.** `encode` writes a decoded proof back as the five
parsed files (the inverse of `Carrier.read`, `keyRecD`, `laidOf`); `WF` is the shape every decoded
proof that came from bytes has (rising leaves per tree, chain numbers ≤ 2, salts ≤ 64 bytes, words
below `P`, 32-byte roots and run values, nonzero run values, non-empty chains: the readers' and
`madeFileOf`'s tests). The circuit enforces `WF` on its witness cells (`WitnessWellFormed`). -/
structure Encoder where
  encode : DecodedProof → FormBytes
  WF : DecodedProof → Prop
  decode_encode : ∀ d, WF d → decodeD cStored (encode d) = some d

/-- [4.4, 4.7] The decoded proof the circuit's cells mean satisfies the encoder's `WF`. Stated per
ensemble once the witness meaning function exists; here the shape. **4.4:**
`Witness.witnessWellFormed_of_raw` reduces it to `RawWF ∧ FrontOK` of the raw parts the cells mean
(4.7 proves that of its cells). -/
def WitnessWellFormed (E : Encoder) (meaning : ProverData (F P) → Option DecodedProof) : Prop :=
  ∀ data d, meaning data = some d → E.WF d

/-! [4.4] **Record bit order: settled.** `Boundary.recIndex` is upstream's `Sz.rowNo` by `rfl`
(`Witness.recIndex_eq_rowNo`); row `n`'s bits `vtx v n` have index `n` (`recIndex_vtx`), so cell `n`
is entry `n` of `keyOf` (`arr_of_recMeans`); the readers' record has answer `recIndex b` at bits `b`
(`recOne_arr`); the cells mean one record (`recMeans_inj`, `steps_of_boundary`'s `hrecInj`). -/

/-- The canonical byte form of carried cells (form B cut digests): every cell's `ZMod.val` in
8 little-endian bytes (`Fmt.u64n`), in `toElements` order; `L = 8 × size`. -/
def stateBytesCanon {S : Type} (R : StateRel S) (x : R.Cells (F P)) : ByteArray :=
  Fmt.cat ((ProvableType.toElements x).toList.map fun c => Fmt.u64n c.val)

/-- [4.3] **The carried cells as bytes.** For each exported `StateRel`: the encoding is the
canonical one, has `L` bytes and is injective (`ZMod.val` is injective below `P < 2^64`; fixed-width
concatenation is injective). `Compose.mainB_of_chunks` takes only the `StateBytes` part.
**Inhabited (4.3, `ee279c7`):** `Compose.stateBytesFor R : StateBytesFor R (8 * size R.Cells)` for
every `StateRel`; the name stays because `mainB_of_ledger` takes it. `size` is kept as a proved
fact although `HashCollision` (any lengths) no longer needs it. -/
structure StateBytesFor {S : Type} (R : StateRel S) (L : ℕ) extends StateBytes R.Cells L where
  canon : ∀ x, enc x = stateBytesCanon R x

/-! ## C. The arms as folds [4.3, 4.7] -/

/-- The three arms at the stored files, one each (RunPureFull.lean: `armTFullAllAt` …). -/
def theArmT (cm : Iop.Dig 256) (rcd : RecFull) (fT : FileIn) : Option Bool :=
  PV.RunPure.Full.armTFullAllAt {} (PV.Ride.letsThe.G Zk) (PV.MFull.spI (PV.Ride.letsThe.it Zk))
    _root_.Fmt.oracle cStored sevenStored (PV.Ride.letsThe.DK Zk) (PV.Ride.letsThe.DP Zk)
    (PV.Ride.letsThe.runK Zk) (PV.Ride.letsThe.runP Zk) (PV.Ride.letsThe.dec Zk) cm rcd fT

def theArmL (cm : Iop.Dig 256) (rcd : RecFull) (e : EntryIn) : Option Bool :=
  PV.RunPure.Full.armLFullAllAt {} (PV.Ride.letsThe.G Zk) (PV.MFull.spI (PV.Ride.letsThe.it Zk))
    _root_.Fmt.oracle cStored sevenStored (PV.Ride.letsThe.DK Zk) (PV.Ride.letsThe.DP Zk)
    (PV.Ride.letsThe.runK Zk) (PV.Ride.letsThe.runP Zk) (PV.Ride.letsThe.dec Zk) cm rcd e

def theArmB (prompt output aux : List Token) (e : EntryIn) (fB : FileIn) : Option Bool :=
  PV.RunPure.Full.armBFullAllAt {} (PV.Ride.letsThe.G Zk) (PV.MFull.spI (PV.Ride.letsThe.it Zk))
    _root_.Fmt.oracle cStored sevenStored (PV.Ride.letsThe.DK Zk) (PV.Ride.letsThe.DP Zk)
    (PV.Ride.letsThe.runK Zk) (PV.Ride.letsThe.runP Zk) (PV.Ride.letsThe.dec Zk)
    prompt output aux e fB

/-- [4.3] **The proof file's arm as the folds of its three chains.** 4.3 defines the step functions
(`Contract.ArmSeq`: chain replay, forests, `Block.step`) and how three lists of per-block witnesses
make a parsed proof file; it proves `arm_of_runs`: three runs of the sequences from the start
states and start carries to ends that pass `ArmEnds`, with every carry's work bit set, give
`theArmB … = some true` on the file made of the witnesses. The same shape serves the key file
(`theArmT`, three chains) and the entry file (`theArmL`, one chain, `stagesWL`).
**The block-fold half is proved (4.3, `ee279c7`):** `Compose.run_of_steps` (the three chains'
`Compose.steps` on per-block witnesses, with `ArmEnds` at the witnesses' views, give `F.run = true`;
nothing left over, the sealing round put back), `Compose.chainAt_of_runs` (from a run of
`Compose.blocksSeq`), `Compose.link_steps`/`chain_steps`, and for the link file
`Compose.one_run_of_fold`. What `arm_of_runs` still owes is the chain replay, the forests and
`F.run → theArmB` [4.7]; `viewsOf` is to be `Compose.viewOf` of the witnesses (first chain without
its sealing round, `Compose.withEmptySealRound_of`). -/
structure ArmBFold where
  Xi : Type
  F : FileDescription Xi
  instOf : List Token → List Token → List Token → EntryIn → Option Xi
  step₁ : ℕ → F.S₁ × ChainCarry → BlockWit → Option (F.S₁ × ChainCarry)
  step₂ : ℕ → F.S₂ × ChainCarry → BlockWit → Option (F.S₂ × ChainCarry)
  step₃ : ℕ → F.S₃ × ChainCarry → BlockWit → Option (F.S₃ × ChainCarry)
  carry₀ : Fin 3 → EntryIn → ChainCarry
  fileOf : (ws₁ ws₂ ws₃ : List BlockWit) → EntryIn → FileIn
  viewsOf : (ws₁ ws₂ ws₃ : List BlockWit) → EntryIn → Fmt.View × Fmt.View × Fmt.View
  arm_of_runs : ∀ (prompt output aux : List Token) (e : EntryIn) (x : Xi)
    (ws₁ ws₂ ws₃ : List BlockWit) (e₁ : F.S₁) (e₂ : F.S₂) (s₃ e₃ : F.S₃) (c₁ c₂ c₃ : ChainCarry),
    instOf prompt output aux e = some x →
    (ArmSeq F.first.blocksInOrder step₁).runFrom (fun j => ws₁.getD j ⟨[], []⟩) 0
      F.first.blocksInOrder.length (F.start₁ (F.pub x), carry₀ 0 e) = some (e₁, c₁) →
    (ArmSeq F.shared.blocksInOrder step₂).runFrom (fun j => ws₂.getD j ⟨[], []⟩) 0
      F.shared.blocksInOrder.length (F.start₂ (F.pub x), carry₀ 1 e) = some (e₂, c₂) →
    (ArmSeq F.second.blocksInOrder step₃).runFrom (fun j => ws₃.getD j ⟨[], []⟩) 0
      F.second.blocksInOrder.length (s₃, carry₀ 2 e) = some (e₃, c₃) →
    ArmEnds F x e₁ e₂ s₃ e₃ (viewsOf ws₁ ws₂ ws₃ e).1 (viewsOf ws₁ ws₂ ws₃ e).2.1
      (viewsOf ws₁ ws₂ ws₃ e).2.2 →
    c₁.work = true → c₂.work = true → c₃.work = true →
    theArmB prompt output aux e (fileOf ws₁ ws₂ ws₃ e) = some true

/-! **Views are reads [4.3]: discharged** (`ee279c7`). With the views made of the witnesses
(`Compose.viewOf`) and every block's step taking all the columns it is handed (`Contract.blockStep`),
`Compose.chainAt_of_steps` gives `chainAt`'s "nothing left over" by construction; the former
`ViewsAreReads` entry is removed. -/

/-- [4.8] **The model side from the arms.** `ModelOK` (Boundary) from the component facts: the
key's code hashes to the commitment, the key and leaf files are laid, the seeds pass, and the two
model arms accept. 4.8 names the component functions (`encF`, `piTE`, `piLE`, `seedE` as
`fastStepsT` applies them) and proves the dependency lemmas: each of `fastSteps`' Bools reads only
its own inputs once the gates before it pass. -/
structure ModelFromArms where
  Front : Commitment → Iop.Dig 256 → RecFull → FileIn → EntryIn → Prop
  modelOK_of : ∀ commitment cm rcd fT e, Front commitment cm rcd fT e →
    theArmT cm rcd fT = some true → theArmL cm rcd e = some true → ModelOK commitment cm rcd fT e

/-- [4.8] **The request side from the arm.** -/
structure RequestFromArm where
  Front : Iop.Dig 256 → RecFull → List Token → List Token → List Token → ℕ → FileIn → Prop
  requestOK_of : ∀ ecm ercd prompt output aux copy fB, Front ecm ercd prompt output aux copy fB →
    (∀ e : EntryIn, e.cm = ecm → e.rcd = ercd → theArmB prompt output aux e fB = some true) →
    RequestOK ecm ercd prompt output aux copy fB

/-! ## D. Transcript [4.3, 4.7] (route fixed after 4.0's finding)

`TieExec.exec_draws`/`pi_chain` are **not** at the executable's arguments: the proof arm replays
the whole file's three chains (`front | chain 1 | join | chain 2 | seam | chain 3`) at `.onl` under
`famFQ` (`Transcript.TieRide.chainBX_whole`, `armB_chain`, `armT_chain`, `armB_draws`). The
contract takes 4.0's **reader-free route**: upstream `whole_line`
(OnBytes/TypedOracleCompiler/Joined/K/RunsLine.lean:355) from `StretchFacts` per chain, the row laws
(`GRows` = `SpeaksExec.famFQ_grows`), the seed laws, the wire equations and 32-byte chain values.
The executable takes a parsed `FormBytes` and has no strict reader, so `ReadL`'s strict-reader facts
are not the premises; `LaxFacts`/`KitFits` are dropped. -/

/-- [4.3, 4.7] **The three chains as read, from the circuit.** For each chain of a file (3 for
the proof file, 3 for the key file; the link file's one chain is `stagesWL`'s and gets its own
twin) the plan, the rounds' data `ds` and declared rounds, and, for a decoded proof, the lenient
trace (`RoundOut`s, the end chain, the roots, the typed plain parts) that the circuit's round facts
(`roundChannel`: `TraceL`'s per-round clause via `Tie.tie_rows`/`query_step`) and opening facts
(`OpenFacts`) build; `StretchFacts` is what `whole_line` takes. -/
structure WholeReplay where
  plans : Fin 3 → Fmt.Plan
  ds : Fin 3 → List TypedOracleCompiler.Run.PQ.RD
  rounds : Fin 3 → List Fmt.Round
  K : ℕ
  trace : DecodedProof → (i : Fin 3) → List Fmt.RoundOut × Fmt.Chain × Array ByteArray ×
    Iop.Plains (TypedOracleCompiler.Run.PQ.uL (Run.ckP .two) (ds i))
  stretch : ∀ d i, TypedOracleCompiler.Run.PQ.StretchFacts _root_.Fmt.oracle (plans i)
    (Run.ckP .two) K (ds i) (rounds i) (trace d i).1 (trace d i).2.1 (trace d i).2.2.1
    (trace d i).2.2.2

/-- [4.3] **The chain starts' spellings** (`Channels.startChannel`): the bytes of the front query
(`.f1 cms early salt rtF`), the joining query (`OracleName.g`) and `.f4` query, and the seam query
(`.f3 seals`) as `famFQ` spells them (`SpeaksExec.famFQ_famRun`, upstream `cutAll`/`StringsList`),
such that `Fmt.oracle` at them is the chain value `whole_line`'s `s0`/`sG`/`s4`/`s3` name. -/
structure StartSpells where
  front : List ByteArray → ByteArray
  join : List ByteArray → ByteArray
  f4 : List ByteArray → ByteArray
  seam : List ByteArray → ByteArray

/-! Other premises of the route, stated by 4.3 with `WholeReplay` in hand (doc entries):
* the row laws: `famFQ_grows`'s hypotheses — `QuietAtQ` (the executable's queries meet `fitPAny`
  and `inDom`), `HeadFits Fmt.oracle Sᵢ oᵢ …` ×3 (`pd_eq`: `dP.dᵢ = pdOf (HO Fmt.oracle) Sᵢ`), and
  `rowsQ_fill`'s shape facts (`hsalt`, `hF`, `hJ`, `h3`, `t₁`–`u₃`, `late₁`, `late₃`, `hrs`,
  `some₂`);
* the wire equations `hw₁`–`hw₃` (OnBytes/Maker/LineAt.lean) and `SealLast`;
* `DomL` per chain (`Tie.domL_of` from `DomL0` and a 32-byte start);
* `OpenFacts` for the opening rounds and `plainsSL` against `π`'s plain parts;
* the key arm at `.test` with `DK` (same shape), and the link arm (`stagesWL`, `.link`,
  `Ask.runOk`, not `.det`): not done by 4.0. -/

/-! ## E. Merkle [4.3, 4.7] (after 4.0: `FlashVerify/Merkle/ForestMatch.lean`, `LeafLawStored.lean`)

Done by 4.0: stored-table leaves (174, `leafLaw_famFQ_stored`, no premise); siblings at the
verifier's reads up to one premise (`runForests_readsF`, `reads_of_paths`, `reads_of_fill`,
`ForestMatch.Exec.soundness_runForest_famFQ_reads`); own forests' `treeRoot` is constant, so cite
the `∀ x < T` root premise of `ForestMatch`, not `soundness_runForest_famFQ`'s `∀ x`.

**The one circuit change** is in the contract: `Channels.forestChannelP` carries each slot's path
and guarantees `ForestGTP` = `ForestGTV` ∧ `PathsOK`; `Merkle.reads_of_paths` then gives the
`reads` field of `GridRowT.ForestMatch`.

Premises left, each a field of `GridRowT.ForestMatch Leaf Fo d m V` for every forest `Fo` of
`forestsBX`, or a hypothesis of `pairwise_forestsBX` (stated by 4.7 at the wiring):
* `idx_mem`: `∀ x, x ∈ Fo.idx ↔ ∃ j, posN m.b[j] = x` (positions from the round's draws);
* `roots`: `∀ x < T, Fo.treeRoot x = bytesToDig (rootOfT m x)`; own forests: `T = 1`, `m.R[0]` =
  the chain's root `rt` of `rts` (LessWire.lean:138–150), i.e. the chain carry's root;
* `leaf`: `SpellsLeaf`/`SpellsLeafS`/`SpellsLeafAny` for `embS` and the parsed openings
  (`spellsLeaf_of_circuit`, `spellsLeafS_of_circuit`);
* `SortedRd (mkRd x ρ plains)` (upstream `LeavesT` gives sorted lists);
* `afterBOX`'s other tests: `(flatF Fs).length ≤ nOpen` (`cnt_le`), `wellFormed` (path length =
  depth, `j < 2^depth`: parsed-form facts), `depth ≤ maxDepth` (public schedule, kernel);
* external-oracle forests (`forestExtL`): not covered; `rdE` ordered by tree then leaf is a premise
  on `mkRdE`. -/

/-! ## F. Tables [4.0 → 4.6 K3 lane]

Done by 4.0: head FE/FC at the stored files (`HeadStored.tableAt_FE/FC`, `layout_stored`), all four
K3 place kinds (`PlaceS.layer_place`, `head_place`, `att_place`, `tail_place`), the tail at the pad's
own record (`TailS.tail_place_pad`). **The only premise left is plan-side:** `TailS.FromPieces` of
the record each sub-proof hands to `transcriptF` (layer `Layer.planG … = .ok hp → FromPieces hp.tl`,
LayerPlan.lean:209–239; head at `planH2`, HeadPlan.lean:190; attention `Seam.shape` then
`Seam.start`, AttentionPlan.lean:104), then the tie of each plan record to the `hp` the link runs. -/

/-! ## G. Completeness [4.4, 4.8] -/

/-- The seven chains of a decoded proof as their carriers hold them: items and nonce per round
(key file: three chains; entry file: its read chain; proof file: three chains). -/
def chainsOfDecoded (d : DecodedProof) : List (List (List Fmt.ItemValue × ℕ)) :=
  [d.fT.k.rounds1.map fun r => (r.items, r.nonce), d.fT.k.rounds2.map fun r => (r.items, r.nonce),
    d.fT.k.rounds3.map fun r => (r.items, r.nonce),
    d.e.o.rounds.toList.map fun r => (r.vals, r.nonce),
    d.fB.k.rounds1.map fun r => (r.items, r.nonce), d.fB.k.rounds2.map fun r => (r.items, r.nonce),
    d.fB.k.rounds3.map fun r => (r.items, r.nonce)]

/-- [4.4] **The honest chains are the readers'.** `chains` (the argument of
`CompletenessStatement`) cuts a parsed proof into its seven chains: the rounds' messages are the
carriers' items spelled (`messageBytesOf`) with their nonces, and labels, first values, kinds, work
and calls are the stored plan's and the reader's (`Fmt.Spec`, `ChainOut.rho0`). The message part
is fixed here; the rest is 4.4's. **4.4:** proved for the cutter `Witness.chainsWith md` at every
metadata `md` (`Witness.chainsAreTheReaders`); the metadata's values (first chain values = 4.3's
`StartSpells` at `Fmt.oracle`; kinds, work, calls = `WholeReplay.plans`) are instantiated by 4.8. -/
def ChainsAreTheReaders (chains : FormBytes → List ChainData) : Prop :=
  ∀ B d, decodeD cStored B = some d →
    (chains B).map (fun c => c.rounds.map fun r => (r.msg, r.nonce)) =
      (chainsOfDecoded d).map fun rs => rs.map fun r => (messageBytesOf r.1, r.2)

/-- [4.8] **Ensemble completeness** (no CLean theorem exists for it yet): the honest witness
generator's tables satisfy the constraints and balance every channel. Stated per ensemble as
`CompletenessStatement`; here the reminder that it is open. -/
def EnsembleCompletenessOpen (nP nO : ℕ) (ens : Air.Flat.Ensemble (F P) (PubIn nP nO))
    (balance : Balance (F P)) (chains : FormBytes → List ChainData) : Prop :=
  CompletenessStatement nP nO ens balance chains

/-! ## H. Constants [4.2]

Every number the theorem uses (the three files' block lists and round counts, `frS.P.v`, `Kb`, the
salt, table depths, `nP`, `nO`) comes from upstream definitions by `rfl`/`decide`, or from
upstream's public-file theorems; never from the Python census. 4.2 adds one `theorem … := by decide`
per constant to its own module and removes nothing here: this section only names the rule. -/

/-- [4.2] The record's bit width at the full size, as `RecFull` has it. -/
def RecordWidth (v : ℕ) : Prop := OnBytes.Slice.frS.P.v = v

/-! ## I. Schedule bridges [4.2 follow-up, 4.7] (doc entries; upstream theorems in unbuilt modules)

The constants pinned in the kernel (`FlashVerify.Census`, Codex's clone) describe the *written*
cuts and schedules. That the live run at the stored files has those schedules is upstream's:
* key rows: `Johnson.RunOne.Sound.rows_in_scope` / `laid_rows_in_scope`, then equality with the
  census literals (`KeyPlacesInScope`: 538 modules short of the cache);
* proof cuts: `P5J.cutIs_of_laid` / `cuts_of_laid` under `InScope` and `LaidAt`
  (`CutIsOfLaid`: 1,295 short); the driver-site correspondence also needs driver-construction facts;
* stored public files: `AtFullSide.Top.theLive_zFull`, `theProofLaid_zFull_returns`,
  `layoutRead_full` and the slot/data bridges (`LiveAtFull`: 4,990 short).
Not proved anywhere yet: the key file's before/claim absence beyond the K14 and lookup projections,
the key's sent-oracle values, the state lenses (`Block.lift` get/set pairs per kind), exact
executable hash counts, K8's arithmetic as one theorem over the whole dry list. A build-resource
question for the first three (cloud, the owner's OK), a 4.7 proof question for the rest.

The link file runs `OneChainFileDescription.runEnd`, not `runCore`: its one-chain twin of
`run_of_folds` is proved (`Compose.one_run_of_fold`, 4.3, `ee279c7`); `ArmLFold` (its chain replay
under `stagesWL`) stays with 4.7. -/

/-! ## J. Composition of the chunks [form B; the glue is proved; side logs after section 14]

`Compose.mainB_of_chunksR` (proved, 7 Nov 2026) turns the entries below into `MainStatementB`.
Nothing else is owed for the composition. Open and optional: the collision at the `compress`
level (`Compose.lean`, last section). -/

/-- [4.3] **The state relation with side logs** for each exported carried state: the core cells'
abstraction, the cells' view of the `m` logs (digest, count, open tail) and the split of the
upstream state into core and logs, one to one (`Compose.LogSplit.inj`: the arrays are their filled
prefix plus the `slots` initial values; the accumulators are zero at every cut under the rule "no
cut between `theta` and the door", docs/contract.md section 14.2). `Compose.StateRelR.ofLogs` turns
this into the `StateRelR` the composition takes. -/
structure LogStateFor (S C : Type) (m : ℕ) where
  Cells : TypeMap
  [inst : ProvableType Cells]
  abs : Cells (F P) → C
  view : Cells (F P) → LogView m
  split : LogSplit S C m

attribute [instance] LogStateFor.inst

/-- The `StateRelR` of a logged state. -/
def LogStateFor.rel {S C : Type} {m : ℕ} (ls : LogStateFor S C m) : StateRelR S :=
  StateRelR.ofLogs ls.Cells ls.abs ls.view ls.split

/-! [4.3] **The log block format.** Each absorbed block is `logStep` of the previous digest and
the block's bytes: 10 cells per block, written as `stateBytesCanon` writes cells (8 little-endian
bytes each), so a log input is 32 + 80 = 112 bytes. The *absorb* row and the *read* row are the
compression chips on these inputs (`Blake2b.FormatChain.formatHash_chain` gives the chain shape);
a reader holds the whole log as witness and recomputes `logDigest`. Stated here as the rule; the
gadgets' specs name `Compose.logStep`/`Compose.logDigest` directly.
**Built (4.3, `af3dd98`, `ca70138`):** `Log.Absorb.circuit` (spec `logStep` on four digest words),
`Log.readSeq_runs_iff`, `Log.logDigestC_eq`; `Log.splitOf` and the first `LogStateFor`,
`Log.roundLogState` (a sumcheck's challenges logged, 23 cells per cut). -/

/-- [4.3–4.7] **Per-chunk soundness.** Every chunk ensemble of the exported family is sound, at
every balance check, for `Compose.ChunkSpecR i` (forward form, contract.md section 14.9): every
state behind its input digest leads by the sequence's segment between its cuts to a state behind its
output digest (or a collision), with a start state at chunk 0 and `Finish` at the last chunk. Each chunk's proof is the sequence device of `Chunking.lean` run to the chunk's end
instead of the arm's. -/
def ChunkSoundR {nP nO : ℕ} {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ}
    (ens : Fin N → Air.Flat.Ensemble (F P) (ChunkPub nP nO)) (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) : Prop :=
  ∀ (i : Fin N) (balance : Balance (F P)),
    (ens i).Soundness balance (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i)

/-- The functional form of `ChunkSoundR` (no side logs). -/
def ChunkSound {nP nO : ℕ} {Q : SeqSpec} (R : StateRel Q.σ) {N L : ℕ}
    (ens : Fin N → Air.Flat.Ensemble (F P) (ChunkPub nP nO)) (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) : Prop :=
  ∀ (i : Fin N) (balance : Balance (F P)),
    (ens i).Soundness balance (fun _ _ => True) (ChunkSpec R cuts sb Start Finish i)

/-- [4.7, 4.8] **The arm lemma.** A whole run of the exported sequence from a state represented by
cells passing `Start` (built from the public cells and the public-file constants) to one
represented by cells passing `Finish` (`ArmEnds` and the twelve results, through
`ModelOK`/`RequestOK` and `accept_of_steps`) makes the executable verifier accept: `SoundSpec`. -/
def ArmLemmaR {nP nO : ℕ} {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) : Prop :=
  ∀ (pub : PubIn nP nO (F P)) (x xEnd : R.Cells (F P)) (s sEnd : Q.σ),
    Start pub x → Finish pub xEnd → R.Rel x s → R.Rel xEnd sEnd → Q.Runs s sEnd →
    SoundSpec nP nO pub

/-- The functional form of `ArmLemmaR`. -/
def ArmLemma {nP nO : ℕ} {Q : SeqSpec} (R : StateRel Q.σ)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) : Prop :=
  ∀ (pub : PubIn nP nO (F P)) (x xEnd : R.Cells (F P)),
    Start pub x → Finish pub xEnd → Q.Runs (R.abs x) (R.abs xEnd) → SoundSpec nP nO pub

/-- The entries give the theorem: `Compose.mainB_of_chunksR` on the ledger's names. -/
theorem mainB_of_ledgerR {nP nO : ℕ} {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ} (hN : 0 < N)
    (ens : Fin N → Air.Flat.Ensemble (F P) (ChunkPub nP nO)) (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (hsound : ChunkSoundR R ens cuts sb Start Finish) (harm : ArmLemmaR R Start Finish) :
    MainStatementB nP nO ens :=
  mainB_of_chunksR R hN ens cuts sb Start Finish hsound harm

/-- The functional instance on the ledger's names (`StateBytesFor` supplies the bytes). -/
theorem mainB_of_ledger {nP nO : ℕ} {Q : SeqSpec} (R : StateRel Q.σ) {N L : ℕ} (hN : 0 < N)
    (ens : Fin N → Air.Flat.Ensemble (F P) (ChunkPub nP nO)) (cuts : Cuts Q N) (sb : StateBytesFor R L)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (hsound : ChunkSound R ens cuts sb.toStateBytes Start Finish) (harm : ArmLemma R Start Finish) :
    MainStatementB nP nO ens :=
  mainB_of_chunks R hN ens cuts sb.toStateBytes Start Finish hsound harm

end FlashVerify.Contract.Ledger
