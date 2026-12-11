# Step 4.1: the contract (draft for the owner, 7 Nov 2026)

Status: **draft, waiting for the owner's approval.** Lean files under `FlashVerify/Contract/` compile
(`lake build FlashVerify.Contract.Ledger` builds all of them; no `sorry`). They hold definitions
and a few small theorems; no circuits. Paths below: ours relative to the repo, upstream relative to
`upstream/FlashProve/lean` (pinned `9e2bdd8f`).

**Pitfall:** a tactic (`unfold … at h; split at h`) on a term
that contains `storedPublicFiles` (a byte literal) and `Fmt.oracle` ran for 10+ minutes without
output: Lean tried to reduce the public files' hash. → prove such lemmas for any `Z O ℓ`
(`Boundary.lean`, section `Generic`) and instantiate at the stored files by `exact`, never by a
tactic that normalises. Also: two full-closure `lean` checks at once (ours + the 4.0 one)
thrash a 16 GB machine; run one at a time.

## Index
| § | Topic | Read it when | Status |
|---|---|---|---|
| 0 | The fixed theorem versus the changeable interface | you need to know what may change | current |
| 1 | Main statement: `execVerifier`, `PubIn`, `SoundSpec`, completeness | you touch or cite `Statement.lean` | current |
| 2 | Cell representation of bytes, words, digests, E3, rounds | you pick cell layouts or meaning functions | current |
| 3 | State relation: `SeqSpec`, `StateRel`, `BlockGadget` | you write a block or chunk gadget | current |
| 4 | Channel catalogue: messages, guarantees, status per channel | you push or pull a channel | current |
| 5 | Chunking and transcript binding via completions | you design sequence rows or chunk binding | current |
| 6 | Premise ledger: named premises and what discharges them | you check or discharge a ledger premise | current |
| 7 | What block-kind proofs may and may not use | you prove a block step | current |
| 8 | Trade-offs chosen and their rationale | you question a contract design choice | current |
| 9 | Open questions for the owner (Q1–Q7) | you need the Q1–Q7 wording or answers | partly answered; see PLAN decisions 10–13 |
| 10 | Census facts the contract depends on | you need request shape, record width, chain counts | current |
| 11 | Changes from the 4.2 census: sizes, chunking answer | you need census sizes or the sharding argument | current |
| 12 | Changes from 4.0's results: transcript route, start channel | you handle chain starts or transcript replay | current |
| 13 | Q7: shards under one balance (A) versus digest-joined chunks (B) | you need `ChunkPub`, `Blake2bCollision`, `MainStatementB` | decided: B (PLAN decision 10), see §14 |
| 14 | B with a side log; carried-state count; collision disjunct | you use `StateRelR`, log digests, `mainB_of_chunksR` | current |
| 15 | What 4.4 changes: raw-parts witness, encoder, front facts | you work on witness, `FrontOK` or public files | current |
| 16 | CS-0: cut schedule, link shape, overhead pricing | you place cuts or cost chunks | current |
| 17 | K12's form `c`: shape from plan, per-link delta blobs | you work on K12 or form `c` carried state | current; shape via ShapeOk (end of §18); value law r2 (§18 r2 note) adds the value tie |
| 18 | `StateRelR` takes an equivalence; erased-form equality | you build `StateRelR` instances or cut layouts | E = ErasedEq per the r2/r2b notes at the end of §18; SEquiv retired |
| 19 | **FROZEN join interface (`JoinB`: `Bnd`/`Fact`/`Duty`/`Meets`/`mainB`, `Duty.lift`) and the value-law layer** | you write a lane's duty, a cut, a set-once fact, or read form values | frozen 13 Nov (4.4); changes need approval |

## 0. The two layers

* **The fixed theorem** (`Statement.lean`): never changes. `PubIn`, `SoundSpec`, `MainStatement`,
  `CompletenessStatement`, and the meaning functions of `Repr.lean`. Since the owner's Q7 decision
  (7 Nov 2026, B; PLAN.md decisions 10–11) also the chunked form: `ChunkPub`, `stateHash`,
  `Blake2bCollision` (any label, since 9 Nov 2026, PLAN.md decision 13) with `HashCollision`
  (the cut hash, any lengths, since section 14) as its special case, `ChainStatement`,
  `MainStatementB`, `CompletenessStatementB` (section 13).
  The exported layout is the chunk family and the final theorem is `MainStatementB`;
  `MainStatement` stays as the one-ensemble (`N = 1`) statement.
* **The interface** (`State.lean`, `Channels.lean`, `Boundary.lean`, `Chunking.lean`): what the
  pieces 4.2–4.8 build against. Stable, but it *may* change while the theorem
  stays; every change is a review event, not a flag day for the statement.

## 1. The main statement (`Statement.lean`)

```lean
def execVerifier (Z : PublicFiles) (commitment : Commitment) (prompt output : List Token)
    (B : FormBytes) : Option Bool :=
  PV.Ride.verdictThe Z Fmt.oracle B (PV.Ride.rideThe Z Fmt.oracle B commitment prompt output)

structure PubIn (nP nO : ℕ) (F : Type) where
  commitment : Vector F 32      -- bytes
  prompt : Vector F nP          -- tokens, one cell each
  output : Vector F nO

def SoundSpec nP nO (pub : PubIn nP nO (F P)) : Prop :=
  PubOk pub ∧ ∃ B, execVerifier storedPublicFiles (commitmentOf pub) (tokensOf pub.prompt)
                     (tokensOf pub.output) B = some true

def MainStatement nP nO (ens : Ensemble (F P) (PubIn nP nO)) : Prop :=
  ∀ balance, ens.Soundness balance (fun _ _ => True) (SoundSpec nP nO)
```

What it says, in words: *for every balance check, if a proof for the exported ensemble passes
(all table constraints hold and every channel balances) at a public input, then the commitment
cells are bytes and some parsed proof `B` makes FlashProve's executable verifier accept, at the
stored public files, exactly the commitment, prompt and output written in the public cells.*

Why this shape:
* `execVerifier` is `executableVerifier`'s body written out
  (`AtFullSide/Face/ExecutableVerifierIsLeanVerifier.lean:40`). The tie is one `rfl`: ledger L0,
  **proved** as `Front.execVerifier_eq` (`Front/Live.lean`, 8 Nov 2026, after closure run 5 built
  the module).
* `B` is existential: the theorem never fixes the proof bytes. `commitment`, `prompt`, `output` come
  from `pub` alone, so a private witness cannot move the claim. The public files are the stored
  ones; the Ethereum verifier knows them through the verification key.
* `∀ balance`: the soundness proof never uses which balance check the proof system runs (as in
  every ensemble theorem so far).
* No assumptions on heights or public input: `fun _ _ => True`.
* Exact match and `leanVerifier`: upstream's `executableVerifier_eq_leanVerifier_stored` at
  `storedSetup` (ledger L1, **proved** as `Front.execVerifier_eq_leanVerifier`); no circuit fact
  is needed.

**Completeness** (decision 6):

```lean
def FirstTryRow (f) (e : Fmt.Entry) (k : Fmt.Kind) (row : Fmt.Row) : Prop :=
  (Fmt.drawRoundD f e k row 0).2 = firstTryWords e k       -- the draws used the fewest words

def HonestSpec nP nO (chains : FormBytes → List ChainData) (pub) : Prop :=
  PubOk pub ∧ ∃ B, execVerifier … B = some true ∧ ∀ c ∈ chains B, c.FirstTry .two

def CompletenessStatement nP nO ens (balance) (chains) : Prop :=
  ens.Completeness balance (fun _ _ => True) (HonestSpec nP nO chains)
```

*An honest proof that FlashProve accepts, and whose every draw passed on the first try (every
`drawF` took its first word, every `drawNZ` its first element), has a witness the ensemble
accepts at the deployed balance check.* "First try" is stated exactly as "the round's draws used
the minimum number of words", on the row of the round's verifier blocks as our proved chain
(`Rounds.chainW`, tied to the executable's `chainBX`) produces it. `chains` cuts a parsed proof into
its seven chains; its message part is fixed in the ledger (`ChainsAreTheReaders`), the rest is
4.4's. The failure chance is about 2^-32 per drawn word; it is never a security matter: soundness
has no such clause.

## 2. Representation (`Repr.lean`)

Field: Goldilocks `P = Code.pGold`. Cells mean upstream values through fixed functions; which
cells sit where is layout.

| Value | Cells | Meaning function | Well-formedness |
|---|---|---|---|
| byte | 1 | `.val` | `IsByte` (< 256) |
| flag, token, position, trit | 1 | `flagOf`, `tokenOf`, `posOf`, `tritOf` | `IsFlag`, —, `IsPos k`, `IsTrit` |
| 64-bit word | `Narrow.Word` (2 limbs) | `wordOf = Word.toU` | `Word.Ok`; `IsFieldWord` (< P) for view words |
| digest | 32 bytes | `digestOf` (bytes), `Run.bytesToDig` | `IsDigest` |
| E3 element | `E3.Ext` (3 cells) | `E3.toE` (math), `extWordsOf` (words) | — |
| message item | by `Fmt.Item` (`ItemCells`) | `itemValueOf` | `ItemOk` |
| a round's draws | `DrawnCells e sealed` | `drawnOf : Fmt.Drawn` | — |
| a round view | items + drawn | `roundViewOf` (roots dropped) | — |
| opened column | `ColCells W` (flag, key, pos, words) | `colOf`; `colsOf` keeps present slots | `ColOk` |

The private witness *means* one `FlashProve.DecodedProof`: `aux`, the key's `cm rcd`, `copy`,
`fT : FileIn`, `e : EntryIn`, `fB : FileIn` (parsed carriers: rounds' items and nonces, opened
leaves with columns, salts, paths). Presence flags handle the data-dependent counts (the parsed
form lists each opened leaf once). Fixed lengths come from the public plan (4.2). The obligation
`decodeD (encode d) = some d` is the ledger's `Encoder` (4.4), with `WF d` the readers' shape tests
that the circuit must enforce on its cells.

Field-specific gadgets (portability rule, `FieldGadget`): E3 arithmetic, byte tables, `Word`
limbs, canonical words (`DrawL`/`DrawE`/`NonZero`), bits of a word (`Trits32`, positions,
`Work`), BLAKE2b chips. Block-kind proofs use only their `Spec`s.

## 3. The state relation (`State.lean`)

Three devices, all at the value level, all proved where there is something to prove:

1. **Carried sequence** `SeqSpec`: values `σ`, witnesses `ω k`, `step k x w : Option σ`, length.
   `Completes k x xEnd` = "from `x` at `k`, some witnesses reach `xEnd` at the end".
   `completes_step` (proved): a step plus a completion from `k+1` is a completion from `k`.
   Used at three granularities: arm (one position per block of a chain's flat list), chunked block
   (one per chunk, e.g. one sumcheck round of a K3 place), claim phase (one per claim run).
2. **`StateRel S`**: cells plus `abs : Cells → S`. The cells determine the upstream state; extra
   helper cells are allowed. One per chain state `F.S₁ F.S₂ F.S₃` and per chunked block.
3. **`BlockGadget R firstTree b`**: what a block-kind proof delivers for upstream's
   `b : Block S Cl`: a `FormalCircuit` whose spec gives
   `b.step firstTree (abs s) (roundsOf i) (colsOf i) = .ok (abs s', (colsOf i).length)`.
   So one gadget covers `roundsFit`, the column match and `decide` at once, and takes all columns it
   is handed (for `chainAt`'s "nothing left over").

Frames: `step_lift` (proved) — a block typed at a part of the record (`Block.lift get set`)
changes only that part; `step_roundless` (proved) — a frame block is its record change. Claims
and after-checks: `claimSeq`, `afterSeq` (sequences with no witness; `claimsInStep`, `afterIn`).
The chain carry `ChainCarry` (rho, rounds done, roots so far, work bit) rides with the block state
in the arm's `σ`; the per-block witness `BlockWit` is the rounds' items and nonces plus the opened
leaves. `ArmEnds` names `runCore`'s start and end tests (plan test, instance test,
`viewWordsBelowPrime` ×3, `start₃`, `fin`); `run_of_folds` (proved) shows the three `chainAt`
folds plus `ArmEnds` give `FileDescription.run = true`.

Trade-off: an abstraction *function* rather than a relation. It makes composition trivial (the
next block's `abs` is the previous one's) at the price that every upstream state field the decision
reads must be reconstructible from cells. Fields fixed by the schedule need no cells (the
abstraction may take the position as a parameter in a lane's `StateRel`).

## 4. The channel catalogue (`Channels.lean`, `Boundary.lean`)

| Channel | Message | Guarantee | Status |
|---|---|---|---|
| `seqChannel Q R` | `(k, x, xEnd)` | `Q.Completes k (abs x) (abs xEnd)` | new |
| `roundChannel n e sealed k w K` | chain in `(lab, r, rho)`, message words, nonce, `next`, `drawn` | `Chain.queryW` at `formatHash` succeeds (so work passed) with this `next`; `drawnOf drawn = drawRound .two e k (rowOf blocks)` | gadgets exist (`Transcript.Query`, draws) |
| `roundChannel n e sealed k w K` + `startChannel m name spell` | one round; a chain start `(parts, rho)` | `RoundOK`; `rho = Fmt.oracle (spell parts)` (the family's spelling of the front / joining / `.f4` / seam query) | round gadgets exist; spellings 4.3 |
| `forestChannelP N a T d` | cfg, slot positions, leaf digests, roots, **each slot's path** (`OMsgP`) | `ForestGTP d` = `ForestGTV` (walk to the roots) ∧ `PathsOK` (lone sibling cells = the first slot's path digest) | new; `reads_of_paths` + `soundness_runForest_famFQ_reads` tie it to `runForests Fs (readsF Fs)` |
| `placeChannel kT cK NC desc` | `PIn` + output | `Tables.Join.placeSpec` (= `joinedTableAt`) | circuit exists |
| `tokenChannel lt nb V` | `ClaimIn` + output | `Tables.Tok.claimSpec` (= `claimE`) | circuit exists |
| hash facts | `vertex`, `blake2b_g`, `blake2b_f`, leaf | existing specs | exist |
| `modelChannel n` | `(commitment, cm, rcd)` (`RecCells n`, `n = 2^v`) | `∃ key file, leaf file, key root/record` with this leaf root and record satisfying `ModelOK` | new |
| `requestChannel n nP nO` | `(cm, rcd, prompt, output)` | `∃ aux, copy, proof file` satisfying `RequestOK` | new |

Requirements: CLean derives a push's requirement from the same predicate (`Channel.toRaw`), so
"real guarantees" is the whole rule. The verifier only pulls.

**The digest boundary** (decision 5). `stepsOf ℓ Z O` is `rideOf ℓ`'s one call of
`stepsFullAllAt`; `theSteps` is it at `letsThe`, the stored files and `Fmt.oracle`
(`steps_of_ride`/`ride_of_steps`, proved, show it is exactly what `rideThe` runs;
`accept_of_steps`, proved, lifts twelve `true`s to `execVerifier = some true` given the four
public-file facts; `stepsOf_some`: the twelve results exist where `c` has 32 bytes). All proved
for any files and instantiated at the stored ones, see the pitfall above. The twelve results are short-circuited in the code, so the two
sides are implications arranged without circularity (`yes_of_sides`, proved):

* `ModelOK commitment cm rcd fT e`: for every request, `buildOk → encOk ∧ idOk ∧ laidT ∧ laidL ∧
  (laidB → seed0 ∧ seedJ ∧ armT ∧ armL)`;
* `RequestOK e.cm e.rcd prompt output aux copy fB`: for every model data with that leaf root and
  record, `buildOk ∧ (encOk → idOk → laidT → laidL → laidB ∧ num ∧ armB)`.

What crosses is `(commitment, e.cm, e.rcd)` (the leaf index `k` is inside `e`; `c` is a
public-file constant). `e.rcd : RecFull = RecP NZ v 29 1` is 29 + 1 + 2^v E3 elements — about
6.3k cells at v = 11, carried as `RecCells`. `steps_of_boundary` (proved) is the top row's
argument: two facts on the same `(cm, rcd)` cells give one decoded proof with all twelve results.
A later physical split cuts exactly here.

## 5. Chunking and transcript binding (`Chunking.lean`)

The problem: CLean's ensemble soundness is row-local (each row's constraints plus the guarantees
of what it pulls give the guarantees of what it pushes). Two rows cannot agree on "the same run"
through a shared existential; only the balance check could identify them, and using it means a
global argument outside CLean's recipe.

The device: **guarantees are completions, and the transcript rides in the carried value.** A
sequence row at `k` pulls `(k+1, x', xEnd)` ("the rest exists from `x'`") and pushes
`(k, x, xEnd)` ("the rest exists from `x`"): `SeqRow.pushes` (proved) is just `completes_step`.
Because `rho`, the roots and the round count are inside `x`, the row's round facts take `rho` from
`x` and put the next `rho` into `x'`; every other fact is functional with the row's own cells as
inputs, so binding is by construction. The arm's top row pulls `(0, x₀, xEnd)` with `x₀` from
public cells and tests `xEnd`; `SeqRow.anchor` (proved) gives the run, and the final `B` is read
off that one existential. No uniqueness argument, no appeal to balance beyond CLean's recipe.

Both ends travel in every message (`xEnd`), so the end tests (`ArmEnds`, the twelve results) are
applied where the value is pulled, never assumed where it is pushed. `SeqRow.last` (proved) is the
last row's push.

What the layout may change without touching the theorem: rows per block, tables, shared chips vs
inlined facts, the cell encoding of the state, table order; positions as a cell (`SeqRowAt`) or
as a constant (`SeqRow`). The exported ensemble is one constant; `MainStatement nP nO theEnsemble`
is the theorem.

**The closed-chunk rule (Q7 = B, section 13).** When the layout is a family of chunk ensembles
joined by cut digests, there is no channel between two chunks: **every fact a chunk pulls is
pushed inside the same chunk.** So a chunk holds, beside its sequence rows, the hash rows whose
`roundChannel`/`startChannel` facts they pull, the Merkle rows whose openings they pull, the
range and byte tables, and the part of any shared table (a K3 place, the token tables) that its
rows use; a shared table that straddles a cut is split, with its own state in the cut digest. The
carried state at a cut is hashed by two rows (the ending chunk's `digOut`, the next chunk's
`digIn`) with `stateHash` of the state's canonical bytes (`stateBytes`, injective: each cell's
`ZMod.val` in 8 bytes). Inside a chunk the sequence device is unchanged, except that the carried
completion runs to the chunk's end state instead of the arm's end (`SeqSpec` segments; the chunk's
end state is what `digOut` hashes).

**Proved (`Compose.lean`, 7 Nov 2026; side logs added the same day, section 14):**
`SeqSpec.Segment k₁ k₂ x x'` with `segment_refl`,
`segment_trans` (via `runFrom_add`), `runs_iff`/`completes_iff` (the old notions are segments to
`len`); `StateBytes R L` (the one premise: `L` bytes, injective); `eq_or_collision` (equal cut
hashes ⇒ equal cells ∨ `StateCollision L`); `Cuts Q N`; `ChunkSpec` (what one chunk proves: two
cells behind its two digests, a segment between them, `Start` at chunk 0, `Finish` at chunk
`N − 1`); `prefix_of_chunks` (induction over the cuts), `runs_of_chunks`, and
**`mainB_of_chunks`**: per-chunk CLean soundness for `ChunkSpec i` at every balance check, plus
the arm lemma (`Ledger.ArmLemma`: a whole run from a `Start` state to a `Finish` state gives
`SoundSpec`), give `MainStatementB`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
With side logs: `logDigest`, `logDigest_inj_or_collision` (equal lengths and digests ⇒ equal logs
∨ `HashCollision`), `StateRelR` (cells *represent* a state; `unique`), `StateRel.toR`,
`StateRelR.ofLogs` (`logRel`, `logRel_unique`), `ChunkSpecR`, `prefix_of_chunksR`,
`runs_of_chunksR`, **`mainB_of_chunksR`**; `mainB_of_chunks` is its functional instance. What
the pieces owe is now exactly `Ledger.ChunkSoundR` (4.3–4.7), `Ledger.ArmLemmaR` (4.7/4.8),
`Ledger.StateBytesFor` (4.3, inhabited by `FlashVerify.Compose.stateBytesFor`) and
`Ledger.LogStateFor` per logged state (4.3).

## 6. The premise ledger (`Ledger.lean`)

Named Props where the statement is fixed, structures of deliverables where a piece must first
define its terms. Done = removed. Highlights (tags = the piece that discharges them):

* **L0, L1 [4.8]:** `execVerifier = executableVerifier` by `rfl`; the `leanVerifier` lift.
  **Proved (8 Nov 2026):** `Front.execVerifier_eq`, `Front.execVerifier_eq_leanVerifier`
  (`Front/Live.lean`).
* **A. Public files [4.4]:** `ScopeStored`, `LiveStored`, `CStoredSize`, `SevenStoredSize`,
  `PlanOk F`. `tiePrem_of_facts` (proved) reduces the five tie premises to
  the first four plus the decoding. **4.4 (`547f438`):** `ScopeStored`, `CStoredSize`,
  `SevenStoredSize` proved (`Front.scopeStored` etc.); **8 Nov 2026:** `LiveStored` proved
  (`Front.liveStored`), `PlanOk` proved at the stored files' proof and key descriptions
  (`Front.proofPlanOk`, `Front.keyPlanOk`), the tie premises and the `execVerifier` lift with no
  premise left (`Front.tiePrem_stored'`, `Front.accept_of_steps_stored'`); `WrittenGroupsStart` (the first chain's start
  frame is the written request's, Batch K10-C's `WrittenGroups` at the start) proved
  (`Front.writtenGroupsStart`, `Front.writtenGroups_start`); `RequestShape` removed (false as stated, not needed; Q2 constants in `Front.PublicFiles`).
* **B. Witness [4.4]:** `Encoder` (`encode`, `WF`, `decode_encode`), `WitnessWellFormed`; the
  record's bit order (doc entry). **4.4 (`547f438`):** `Witness.encoder` inhabits `Encoder`;
  `witnessWellFormed_of_raw`; bit order settled (`Witness.recIndex_eq_rowNo`, `recMeans_inj`).
* **C. Arms [4.3, 4.7, 4.8]:** `theArmT/L/B`, `ArmBFold` (step functions, `fileOf`, `viewsOf`,
  `arm_of_runs`), `ModelFromArms`, `RequestFromArm`. **4.3 (`ee279c7`):** `ViewsAreReads` removed
  (`Compose.chainAt_of_steps`: nothing left over when the views are the witnesses' `viewOf`); the
  block-fold half of `arm_of_runs` is `Compose.run_of_steps` (and `one_run_of_fold` for the link
  file); left for 4.7: chain replay, forests, `F.run → theArmB`.
* **D. Transcript [4.0]:** `ChainPremises` (`LaxFacts` stated; `KitFits`, room, `DomL0` and
  `verdictThe` down to `chainBX` owed by 4.0).
* **E. Merkle [4.0]:** doc entries with the exact targets: 4a (the hypotheses of
  `soundness_runForest_famFQ` for every forest of `forestsOfX`), 4b (siblings = the parsed paths'
  digests, `det_runForests`), stored-table leaves (174). Not statable without 4.0's definitions.
* **F. Tables [4.0]:** head FE/FC at the stored files (doc), `PlacesStored` (the 50 places'
  descriptors for `PlaceAt`).
* **G. Completeness [4.4, 4.8]:** `chainsOfDecoded`, `ChainsAreTheReaders` (the message part of
  the chain cutter is fixed), `EnsembleCompletenessOpen`.
* **H. Constants [4.2]:** by `rfl`/`decide` from upstream, never from the Python census;
  `RecordWidth v` (`OnBytes.Slice.frS.P.v`).

D–F are the 4.0 leftovers of docs/step4-0-results.md in the ledger's form; where a statement needs
4.0's own definitions it is a doc entry with its exact upstream target, to be turned into a `Prop`
as that file fills, without touching the theorem.

## 7. What block-kind proofs may use

*Added by 4.3 (7 Nov 2026):* the composition laws of `FlashVerify/Compose/Laws.lean` (`steps`,
`chainAt_of_steps`, `link_steps`, `chain_steps`, `claimSeq_runs_iff`, `afterSeq_runs_iff`,
`lift_frame`, `steps_keeps`, `run_of_steps`) and the round gadget's spec (`Round.PscRound`,
`round_spec_tie`, `pscSeq`). A lane proves `blockStep … = some …` for its block from its gadget;
the laws do the rest.

`BlockGadget`'s spec (upstream `Block.step`), the gadget specs of the field-specific list, the
channel guarantees above, `SeqSpec.completes_step`, `step_lift`, `step_roundless`, and the
existing proved specs (E3, Horner, EqTable, DotConst, draws, Query, forest, tables, token claims).
Never a gadget's constraints, never a channel's balance.

## 8. Trade-offs chosen

* Statement against `rideThe`/`verdictThe` instead of the unbuilt `executableVerifier` name: one
  `rfl` of debt.
* Abstraction function, not relation (section 3).
* Completions as guarantees (section 5) instead of a global balance lemma: keeps CLean's recipe
  and the existing proof style (the forest grid already works this way).
* Both ends in every sequence message: a few more cells per row, no end-state existential.
* The boundary carries `rcd` in cells (~6.3k) rather than a digest of it: no hash, no
  collision-resistance appeal (which is no Lean theorem).
* Model/request sides as non-circular implications over `fastSteps`' Bools, so the split is
  *proved* consistent now (`yes_of_sides`) and 4.8's dependency lemmas are the only glue left.
* Completeness parameterised by the deployed balance check and the chain cutter; the first-try
  clause is exact ("minimum words"), not "the gadget accepted".

## 9. Open questions for the owner

**All answered, 7 Nov 2026** (PLAN.md decisions 10–11, docs/step4-plan.md section 3
item 8): Q1–Q6 as recommended below (build-server-first closure build; one fixed request shape; tokens as
plain cells; the record in cells for now — now also answered by Q7 = B, whose cut digests are the
record's digest when the model/request boundary becomes a cut; completeness at the deployed
balance check with the exact first-try clause; interface changes with a note here).
Q7: option B in its strong form (section 13), with the side log and the any-length collision
disjunct of section 14 (the owner, 7 Nov 2026, later).

1. **Q1 – closure build.** Build `AtFullSide.Face.ExecutableVerifierIsLeanVerifier` and
   `AtFullSide.Top.LiveAtFull` (940 / 537 jobs) **on the build server first** (4.0 built a 2,000-module
   closure there in 37 min at 10.5 GB), a rented machine only if that fails — so L0, L1 and `LiveStored` become
   one-line theorems? Or leave them as ledger entries until 4.8?
2. **Q2 – request shape.** `PubIn nP nO` fixes the prompt and output lengths. One shape per
   theorem (the stored full-size example's) is my choice; a variable length would need length cells
   and padding, and `buildReq` decides what it accepts. Is one fixed shape right for step 5?
3. **Q3 – public cells of tokens.** Tokens are one cell each, read as `ℕ`, with no range check in
   `SoundSpec` (the verifier's own instance test decides). Fine, or do you want `token < V` in
   `PubOk`?
4. **Q4 – the boundary record.** `e.rcd` (~6.3k cells) travels in cells, not as a digest; a later
   physical split would hash it inside the request circuit. OK to leave the digest for that split?
5. **Q5 – completeness form.** Completeness is stated at the deployed balance check and with the
   exact "minimum words" first-try clause. Accept this as the meaning of decision 6's exception?
6. **Q6 – interface changes.** Sections 3–5 are interface, not theorem. May they change
   during 4.3–4.7 with a note in this file, or do you want to approve each change?

## 10. Census facts this contract depends on (to check against 4.2's numbers)

The chunking and transcript-binding design (section 5) does not depend on the total size: it
works for any number of rows per block and any table split. These are the only numbers and shapes
the contract takes from upstream reading; each is to be confirmed by 4.2 with a kernel-checked
constant (`rfl`/`decide`), never from the Python census.

| Fact | Where it enters | Source assumed |
|---|---|---|
| Request shape `nP`, `nO` (prompt and output token counts the stored files admit) | `PubIn nP nO` | **settled (4.4):** 24 and 1,001 (1,025 together = `ppref.T + 1`): `Front.promptLen`, `outputLen`; the builder admits any non-empty shape up to 1,025, so the shape is the circuit's choice (Q2), not a premise |
| Record width `v = frS.P.v` (array of `2^v` E3 elements), 29 words, one slot | `RecCells (2^v)`, `RecMeans`, `Ledger.RecordWidth`; boundary size ≈ 6.3k cells at v = 11 | `OnBytes/Flat/EntryTerm.lean:89`, verifier-map ("records of 2^11 rows") |
| Seven chains: key 3, entry 1, proof 3 | `Ledger.chainsOfDecoded`, `ChainData` list | `Carrier.File` (rounds1/2/3), `EntryIn.o` |
| Blocks and rounds per chain | `ArmSeq … .len = blocksInOrder.length`; round shapes `RoundMsg n e sealed` per declared round | upstream `F.first/shared/second.blocksInOrder` and `plans`, not the census (374 steps / 48,391 proof-arm rounds are the census's check values) |
| Items per round and their kinds; message words `n = e.msg / 8` | `ItemCells`, `RoundMsg` | `Fmt.Entry.cut`, `Item.bytes` (f/word 8, e/answer 24, root 32) |
| Calls per round `K = (wordsAtMost e k + 3) / 4`, work bits `w = e.work`, kind `kindOf e.name` | `RoundOK k w K` | transcript-design.md (`Fmt.step`) |
| Draw counts per round (`drawE`, `poss`, `trits`, seal 4 words) | `DrawnCells`, `firstTryWords` | `Fmt.drawRoundD` |
| Opened leaves per (round, tree) ≤ positions drawn; each leaf once | `ColCells` presence flags, forest slots `N` | parsed form (PARSED-FORM.md), `groupsOf`/`listOf` |
| `c` has 32 bytes; seven further digests of 32 bytes | `Ledger.CStoredSize`, `SevenStoredSize`; `stepsOf_some` | `tieRows` 3–4 |
| 50 K3 places with their `kT cK NC desc` | `Ledger.PlacesStored` | `CutLit` (census: 50 places, 43,730 rounds) |
| Model/request split of the twelve results; `armB` reads only `(c, e.cm, e.rcd)` | `ModelOK`/`RequestOK`, boundary message | `VerifyVFastStepsD.lean` `armBE`; `Ledger.ModelFromArms`/`RequestFromArm` are where 4.8 proves it |
| Positions fit in a cell (`k + 1 < P`) | `SeqRow.pushes` | trivial at every real length |

If 4.2 finds one Plonky3 proof implausible, nothing above changes: chunking inside the theorem is
the default (PLAN.md, decision 5); a physical split cuts at the boundary channels and needs its own
composition theorem.

## 11. What the 4.2 census changes (7 Nov 2026, later; Codex estimates and counts, 36 kernel ties)

Numbers received: 23–30B main cells, 0.86–1.0M BLAKE2b compressions (Fiat-Shamir
455k, of which K3 190k and K8 216k; Merkle 0.4–0.55M), key arm 18,949 rounds (28% of all rounds),
link 41, all 417 steps owned. **One Plonky3 proof is not plausible; hundreds of proving chunks of
2k–16k compressions are.** Interface facts: the link file runs `OneChainFileDescription.runEnd`,
not `runCore`; the key file's roundless steps (lay, caller, layer, behind-batching, clear) carry
real state; today's forest grid is too wide at N = 219.

### 11.1 Chunking answer: shards under one global balance, not digest composition

The unit of the theorem is CLean's `Ensemble.Statement`: *some witness for all tables of the one
ensemble satisfies every table's constraints and balances every channel.* Nothing in it says how
many proofs realise the tables. So the layout answer to "hundreds of chunks" is **sharding**: a
table's rows are split into shards, each shard is proved on its own, and the outer verifier checks
that the per-shard channel accumulators sum to zero over all shards (one global LogUp balance, as
SP1 does for its shards). Every row of this contract is already local (section 5: a sequence row
pulls `(k+1, …)` and pushes `(k, …)`; facts have the row's own cells as inputs), so shards need no
shared state beyond the channels' balance, and no row cares which shard it lands in. The chunk size
is a free layout parameter; the fixed theorem is unchanged.

What this costs and where it sits in the trust model:
* The *proof system* ("Plonky3 and LogUp are sound at our settings", trust-model.md) grows into
  "the sharded prover with a global balance check is sound for `Ensemble.Statement`". That is
  backend work in CLean's exporter/Plonky3 harness (trusted code, as today), plus the SP1 guest
  checking the global sum; no hand-written adapter on the Lean side.
* ~~The alternative, cutting the circuit into separately *stated* chunk ensembles joined by digests
  of the boundary data, needs collision resistance of the digest to compose — no Lean theorem — or
  a composition proof per cut. Rejected for step 4.~~ **Withdrawn.** That was the weak form. In the
  strong form the collision is a second conclusion and the composition is a Lean theorem with no
  assumption (section 13); the owner chose it. The model/request boundary (decision 5) is one more cut
  of the same kind.
* Consequence for 4.3/4.5: measure cells per compression for the narrow hash chips first (19,893
  per compression today, incl. the G rows); the hash chips are the central interface and the
  biggest lever (Codex: fixing padding rows, truncating hash rows to first-try draws, both need
  proofs).

**Q7 for the owner:** accept "shards of one ensemble under a global balance check, backend-side" as
the chunking model for step 4 (so the theorem stays one `Ensemble.Statement`), with the sharded
prover in the trusted column next to Plonky3?
**Answered: B** (the owner, 7 Nov 2026), in the strong form of section 13; the sharded prover is not
needed and nothing is added to the trusted column.

### 11.2 Smaller changes

* **Link file.** `DecisionAsFolds`/`run_of_folds` (State.lean) are for `runCore` (proof and key
  files). The link runs `OneChainFileDescription.runEnd`: one chain, no seal restored, its own end
  block checks the tested groups. 4.3 adds the one-chain twin (`ArmLFold`, Ledger section C); the
  sequence device is the same.
* **Key file.** 35 steps, 17 roundless, six named claim runs at two K3s with objects/planes/guests;
  the layer step builds rows and pays the join debt. All are blocks of the flat list, so
  `BlockGadget` and `step_roundless` cover them; the claim runs go through `claimSeq`.
* **Merkle channel.** `forestChannel` is stated as the *opening* (cfg, slot positions, leaf
  digests, roots) with guarantee `ForestGT`, tied to `runForest` at the executable family. That is
  layout-free: a sorted-neighbour grid pushes the same message. The grid's level rows
  (`GridRow.LRowN`, two N² arrays) are layout and may be replaced by 4.3 without touching the
  channel.
* **Schedule bridges as premises** (Ledger section I, doc): `rows_in_scope`/`laid_rows_in_scope`
  (key, 538 unbuilt modules), `cutIs_of_laid`/`cuts_of_laid` (proof, 1,295), `theLive_zFull`,
  `theProofLaid_zFull_returns`, `layoutRead_full` (4,990); key before/claim absence beyond the K14
  and lookup projections, key sent-oracle values, state lenses, exact executable hash counts, K8
  arithmetic as one theorem. The 36 `FlashVerify.Census` theorems (Codex's clone, `9fa21be`) are
  the only kernel facts so far; each costs under 1 s, so pinning constants in the kernel is cheap.
* The census confirms the shapes of section 10 that it touched (seven chains, 50 K3 places,
  roundless frames, `c` and seven digests). `nP`/`nO` and `frS.P.v` are still to be pinned.

## 12. What 4.0's final results change (7 Nov 2026, later; commit 690f7ae, docs/step4-0-results.md)

Two findings contradicted the draft; both are now in the files.

1. **Transcript route.** `TieExec.exec_draws`/`pi_chain` is not what the executable runs: the
   proof arm replays the whole file's three chains as one line (`front | chain 1 | join | chain 2 |
   seam | chain 3`, Whole.lean:132) at `.onl` under `famFQ`; the key arm the same at `.test`; the
   link arm is one chain under `stagesWL`. The contract now:
   * keeps `roundChannel` as the per-round fact (`queryW` at `formatHash` + `drawRound`): it is
     exactly `TraceL`'s per-round clause, which `Tie.tie_rows`/`query_step` give;
   * adds `startChannel` for the three chain starts (front, joining/`.f4`, seam queries), with the
     family's spelling as a 4.3 deliverable (`Ledger.StartSpells`);
   * chooses the **reader-free route** (4.0's recommendation): upstream `whole_line` from
     `StretchFacts` per chain (`Ledger.WholeReplay`, statable now), the row laws
     (`SpeaksExec.famFQ_grows`' hypotheses), seed laws, wire equations, 32-byte chain values. The
     executable has no strict reader, so `ReadL` is not the premise. `LaxFacts`/`KitFits` are
     dropped from Ledger D. In the chain carry nothing changes: `rho` still rides in the sequence
     value; the start facts feed the carry's first `rho` of each chain.
2. **Merkle siblings need a circuit change.** The grid's lone sibling cells are free today, so the
   executable's `reads` (digests off the proof's paths) cannot be derived. The opening message now
   carries each slot's path (`OMsgP`, `forestChannelP`) and the guarantee `ForestGTP` adds
   `PathsOK` (each lone sibling cell equals the first slot's path digest at that level);
   `Merkle.reads_of_paths` then gives `ForestMatch.reads`. Ledger E lists the remaining
   `ForestMatch` fields (`idx_mem`, `roots` as `∀ x < T`, `leaf`, `SortedRd`, `afterBOX`'s
   `cnt_le`/`wellFormed`/`depth`); external-oracle forests are uncovered.
3. **Smaller.** Own forests' `treeRoot` is constant: cite the `∀ x < T` root premise. Tables: head
   FE/FC and all four K3 place kinds are closed at the stored files; Ledger F's only premise is the
   plan-side `TailS.FromPieces`. Q1 reworded: build server first, a rented machine only if that fails.

## 13. Q7 again: shards under one balance (A) against digest-joined chunks (B)

**Decided: B, strong form** (the owner, 7 Nov 2026; PLAN.md decisions 10–11). The statement of 13.1
is now in `Statement.lean` (`ChunkPub`, `cutLabel = 255`, `stateHash`, `StateCollision`,
`ChainStatement`, `MainStatementB`, `CompletenessStatementB`, `soundSpec_of_mainB`); the
closed-chunk rule is in section 5. The comparison below is kept as the record of why.

**The disjunct, as of 9 Nov 2026** (the owner, PLAN.md decision 13; built by 4.1 the same day). The
collision clause covers any BLAKE2b collision, not only the cut hash's:

```lean
/-- two different inputs, one formatHash value, under the SAME label and start -/
def Blake2bCollision : Prop :=
  ∃ (number tree index : ℕ) (start a b : ByteArray),
    a ≠ b ∧ Fmt.formatHash number tree index start a = Fmt.formatHash number tree index start b

def HashCollision : Prop := ∃ a b : ByteArray, a ≠ b ∧ stateHash a = stateHash b   -- unchanged
theorem HashCollision.toBlake2b : HashCollision → Blake2bCollision                   -- label 255

def MainStatementB (nP nO : ℕ) {N : ℕ} (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) : Prop :=
  ∀ balance pub digs heights, ChainStatement ens balance pub digs heights →
    SoundSpec nP nO pub ∨ Blake2bCollision
theorem soundSpec_of_mainB : MainStatementB nP nO ens → ¬ Blake2bCollision → … → SoundSpec nP nO pub
```

* **Faithful to one BLAKE2b function.** `formatHash number tree index start` is `Fmt.blake2b` at
  digest length `dlen number`, salt and personalization cut from `start`, on
  `label number tree index ++ bytes`. Same label and start on both sides means the same function
  and a common message prefix, so a `Blake2bCollision` is a collision of that one `blake2b`
  (`Compose.Blake2bCollision.blake2b`, proved). Two hashes under *different* labels agreeing is
  not a collision and is not covered: the label is part of the message.
* **Why.** Head's RC-2 Merkle grid splits a forest across rows and chunks and glues the pieces by
  equal vertex hashes (label 166); where two openings disagree under one vertex hash it finds a
  collision of `formatHash 166 …`, not of `stateHash`. With the general disjunct that case ends the
  proof in the right branch. Nothing else changes: the lanes keep proving `… ∨ HashCollision` (the
  cut hash and the side-log/blob digests all go through `stateHash`), and `Compose.mainB_of_chunksR`
  weakens once at the top with `HashCollision.toBlake2b`. `ChunkSpecR`, `StateRelR`,
  `eq_or_collision`, `logDigest_inj_or_collision`, `CutHashI.InStatement` are unchanged.
* **Trust.** None added: a collision of FlashProve's own BLAKE2b at any label already breaks
  FlashProve's Merkle binding or transcript (section 13.2's last row holds as written).

Asked by the owner (7 Nov 2026, later), with B in its strong form: *all chunks accept ⇒ the executable
verifier accepts, or here is a BLAKE2b collision.* Section 11.1 rejected B because it needed
collision resistance "as an assumption". That was the weak form. In the strong form the collision
is a second conclusion, and Lean proves the theorem with no assumption at all. This section
compares the two properly. Nothing in `Statement.lean` is changed by it; the B statement below is a
draft for the owner.

### 13.1 The statement change

**A.** None. The theorem stays `MainStatement nP nO theEnsemble`: one `Ensemble`, one
`Ensemble.Statement`. "Shards" are how the prover realises its tables; the theorem never sees them.

**B.** The one ensemble becomes a fixed family of `N` chunk ensembles. Every chunk has the same
public cells plus two digests, the digest of the carried state it starts from and the one it ends
in. The chunks are glued by equal digests; the first builds its start state from the public cells
and the last tests the end state (`ArmEnds`). Draft, in `Statement.lean`'s terms:

```lean
/-- public cells of one chunk: the shared public input and the two cut digests -/
structure ChunkPub (nP nO : ℕ) (F : Type) where
  pub    : PubIn nP nO F
  digIn  : Digest32 F
  digOut : Digest32 F
deriving ProvableStruct

/-- the hash the cut digests use: BLAKE2b through FlashProve's own `Fmt.formatHash`, under a label
no real chain uses; `L` is the byte length of the carried state at a cut (fixed per cut) -/
def stateHash (bytes : ByteArray) : ByteArray := Fmt.formatHash cutLabel 0 0 zero32 bytes

/-- an explicit collision: two different byte strings of the same length, one digest -/
def StateCollision (L : ℕ) : Prop :=
  ∃ a b : ByteArray, a.size = L ∧ b.size = L ∧ a ≠ b ∧ stateHash a = stateHash b

/-- all N chunks accept at one public input, with matching digests at every cut -/
def ChainStatement {N : ℕ} (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) (balance : Balance (F P))
    (pub : PubIn nP nO (F P)) (digs : Fin (N + 1) → Digest32 (F P)) (heights : Fin N → List ℕ) : Prop :=
  ∀ i, (ens i).Statement balance ⟨pub, digs i.castSucc, digs i.succ⟩ (heights i)

/-- THE MAIN STATEMENT, form B -/
def MainStatementB (nP nO L : ℕ) {N : ℕ} (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) : Prop :=
  ∀ balance pub digs heights, ChainStatement ens balance pub digs heights →
    SoundSpec nP nO pub ∨ StateCollision L
```

* **Level of the collision.** Stated at `stateHash`, a call of `Fmt.formatHash`, so a witness of
  `StateCollision` is two equal-length messages with one BLAKE2b digest under FlashProve's own
  parameter block — the same function FlashProve's Merkle roots and transcript use. A lemma
  (`formatHash_chain`, Blake2b/FormatChain.lean, already proved: every `formatHash` is a chain of
  compressions) brings it down to a `compress` collision if we want it there; optional.
* **Composition over hundreds of chunks.** Yes, and the disjunct does not grow with `N`. The proof
  is an induction over the cuts: chunk `i`'s statement gives `x_i, x_i'` with
  `digs i = stateHash (bytes x_i)`, `digs (i+1) = stateHash (bytes x_i')` and a run from `x_i` to
  `x_i'`; `stateHash (bytes x_i') = stateHash (bytes x_{i+1})` gives `x_i' = x_{i+1}` or a
  `StateCollision L` (if `bytes` is injective, which it is: each cell's `ZMod.val` in 8 bytes). Any
  collision found anywhere ends the proof in the right disjunct, so there is one `StateCollision L`
  for all `N`. If cuts have different state lengths, `L` ranges over the finite set of cut lengths.
* (Superseded by section 14: the disjunct is `HashCollision`, any lengths.)
* The completeness statement gains nothing: an honest prover never produces a collision, so
  `CompletenessStatement` becomes "every chunk's statement holds" at the honest digests.
* Section 5's device is unchanged inside a chunk; only the end of the carried completion moves from
  the arm's end to the chunk's end (`SeqSpec.len` becomes a segment end).

### 13.2 What is trusted (trust-model.md columns)

| | A: shards, global balance | B: digest-joined chunks |
|---|---|---|
| Proof system row | grows: "the *sharded* Plonky3 prover with one LogUp challenge drawn after **all** shard commitments, and the outer sum check, is sound for `Ensemble.Statement`" | unchanged: stock single-proof Plonky3 per chunk, as today |
| Why A needs that | the per-shard accumulators can only be summed at one challenge; a challenge drawn per shard lets a prover adapt a later shard to it. Also: concatenating shard traces must satisfy every table constraint, so tables must have no next-row constraints across a seam (ours are row-local, to be kept so) | — |
| "Lean circuit = Rust AIR" row | same exporter per table; plus a shard-splitting prover (trusted code, paper argument "N shard proofs ⇒ one `Ensemble.Statement`") | same exporter per chunk; no new code between Lean and the prover |
| Wrapper row (SP1 guest) | verifies N proofs and checks the sum is zero | verifies N proofs and checks `digOut_i = digIn_{i+1}` and one `pub` |
| New cryptographic assumption | the global-challenge sharding argument (standard, SP1 does it, but ours to write) | **none beyond what FlashProve's soundness already assumes**: a BLAKE2b collision already breaks FlashProve's Merkle binding and transcript, so the disjunct names a case that was already fatal |
| Lean statement | `SoundSpec` | `SoundSpec ∨ StateCollision L` |

So B puts everything into the Lean column and leaves the trusted column as it is today; A adds a
trusted prover and a paper argument. In trust-model.md's own rule ("nothing hand-written between
the Lean circuit and the prover"), B is the cleaner fit.

### 13.3 Circuit cost of B

Cells are Goldilocks (`pGold`, 8 bytes), so 16 cells per 128-byte compression; the hash gadget
costs 19.8k–26.4k main cells per compression. Hashing one cell of state costs about 1.2k–1.6k
cells, on each side of a cut (the ending chunk hashes `x'`, the next hashes the same `x`).

| State at a cut | Cells | Compressions per side |
|---|---|---|
| position, `rho`, round, work (ChainCarry minus roots) | ~10 | ~1 |
| roots sent so far, 50–300 × 32 bytes, packed | 200–1,200 | 12–75 |
| block state `S` (sumcheck claims, challenges, batch state); a K3 place state if a place straddles the cut | 500–5,000 | 30–310 |
| the boundary record `e.rcd` (request-arm cuts only) | 6,300 | 400 |

Per cut (both sides): about 90 (small state) to 780 (large) compressions; request-arm cuts add
800. Cut counts from 4.2: 60 (16k-compression chunks) to 250 (4k chunks).

* Low: 60 cuts × 90 = **5k** compressions (0.5% of 1M).
* Typical: 250 cuts × 250 = **62k** (6%; ~1.2B cells on 23–30B).
* High: 250 cuts × 780 + 30 request cuts × 800 = **220k** (20%).

Expect 3–8%. It is paid in hash rows, which are the gadget we must make cheap anyway. The real
constraint of B is not cells but **closed chunks**: every fact a chunk pulls must be pushed in the
same chunk (no cross-chunk channel exists), so hash rows and the table facts live beside the rows
that use them, and a shared table (range tables; a K3 place; the token tables) that straddles a cut
is split with its own state in the digest. Section 5's rows are already local, so this is a layout
rule for 4.3, not a redesign. A has no such rule (any row may look up any other, hash-only shards
are allowed), which is its one real advantage.

### 13.4 Lean work

**A:** none for the statement. The argument "N shard proofs with a global balance ⇒
`Ensemble.Statement`" is a paper argument about the backend, not Lean.

**B:**
1. `Statement.lean`: `ChunkPub`, `stateHash`, `StateCollision`, `ChainStatement`, `MainStatementB`
   (the owner's approval; a pinned statement).
2. `Repr`: `stateBytes : R.Cells (F P) → ByteArray` with `stateBytes_inj` (each cell's `ZMod.val`,
   8 bytes, little-endian); one lemma, small. **Done (4.3, `ee279c7`):** `Compose.stateBytesFor`
   (`stateBytesCanon_size`, `stateBytesCanon_inj`) for every `StateRel`.
3. The digest gadget: our compression chips iterated over `stateBytes`, spec
   `digOut = stateHash (stateBytes x')`; `formatHash_chain` already gives the chain shape; the
   chip is 4.5's.
4. ~~`Chunking.lean`: `SeqSpec` segments …~~ **Done** (`Compose.lean`, section 5 above):
   `SeqSpec.Segment`, `segment_trans`, `eq_or_collision`, `Cuts`, `ChunkSpec`, `prefix_of_chunks`,
   `runs_of_chunks`, `mainB_of_chunks`; 200 lines, axioms clean. `StateBytes` (item 2) is taken as
   a premise (`Ledger.StateBytesFor`), to be inhabited by 4.3 for the exported state cells.
5. Optional, **open**: lowering `StateCollision L` to one `compress` call. `formatHash_chain` gives
   the chain; what is missing is (a) different equal-length messages give different block
   sequences (`MessageBlock.ofBytesPlain` injective), (b) the walk to the first differing call with
   equal outputs, (c) the 32-byte truncation of the last state (the collision found is of
   `truncate ∘ compress`). About 150 lines; not needed for the statement, which is already at
   FlashProve's own BLAKE2b.
6. Impact on 4.3–4.7: block gadgets, hash chips, Merkle and tables unchanged; 4.3's layout gets the
   closed-chunk rule and two digest rows per chunk; 4.7/4.8 prove `Runs` as before. **Bonus:**
   decision 5's "physical split later, with a composition proof" is this same theorem with the
   model/request digest as one more cut (Q4's digest comes for free; `Boundary.lean` is already
   the cut).

### 13.5 Prover and step-5 effort

* **A:** a new sharded prover in CLean's Plonky3 harness: commit every shard's main trace, draw the
  global challenge, then build every shard's LogUp trace — so either all traces stay resident (TBs,
  not plausible) or witness generation runs twice (commit pass, prove pass). Weeks of backend work,
  and it is new trusted code. The SP1 guest checks N proofs and the sum.
* **B:** stock single-proof Plonky3 per chunk, as today; chunks are independent, so any machine
  (the build server, a 16 GB machine) proves any chunk with no shared phase; the witness generator computes the
  cut digests with plain BLAKE2b. Days. The SP1 guest checks N proofs and N−1 digest equalities.
* Step 5 is the same either way: N STARK verifications in the guest dominate; the sum or the
  digest chain is noise.

### 13.6 Recommendation

**B, in the strong form.** It keeps the trusted column exactly as today, gives a gap-free Lean
theorem whose only extra conclusion is a case already fatal to FlashProve, uses the off-the-shelf
prover, parallelises trivially, and gives decision 5's physical split for free. The price is 3–8%
more hashing and the closed-chunk layout rule.

What would flip it to A:
* 4.3 measures the carried state at typical cuts above ~20k cells (claims ledgers or root lists far
  larger than estimated), pushing the overhead past ~25%;
* 4.3 finds that cross-chunk lookups are essential — e.g. hash chips must live in hash-only shards
  for memory reasons, or Merkle openings cannot be kept beside the rounds that drew them;
* The owner wants the theorem with no disjunct at all, at the price of a trusted sharded prover.

If B is chosen, section 11.1's rejection is withdrawn, Q4 and Q7 are answered, and the first
concrete step is item 4 of 13.4 (the generic composition theorem), which can be written and proved
before any chunk layout exists.

## 14. B with a side log (7 Nov 2026, after 4.3's carried-state count)

**Decided** (the owner, 7 Nov 2026, later): B stays, with (a) and (b) below and the any-length
disjunct of 14.1 option 1. Done the same day: `Statement.lean` has `HashCollision` (no `L`) and
`MainStatementB nP nO ens`; `Compose.lean` has `logDigest`, `logDigest_inj_or_collision`,
`StateRelR`, `StateRel.toR`, `StateRelR.ofLogs`, `ChunkSpecR`, `mainB_of_chunksR` with
`mainB_of_chunks` as the functional instance; the Ledger has `LogStateFor`, `ChunkSoundR`,
`ArmLemmaR`, `mainB_of_ledgerR`. `StateBytes` keeps its `size` field (4.3's `stateBytesFor`
proves it; the statement no longer uses it). The log is over byte blocks (`List ByteArray`), the
cells-to-bytes injectivity of a block being part of `LogSplit.inj`'s side, so 4.3 chooses the
block's cell count freely (10 is the cost estimate's).

4.3 counted the carried state at a cut from upstream's types (its note `step4-3-carried-state.md`;
not evaluated at the stored files, not kernel-checked): the model/request boundary is ~6.3k cells
(fine); inside a key-file K3 lookup the sub-proof's `Fork` holds `vp`, `mf`, `LS` (E3 each) and
`gotF` for every slot, 5,289 / 5,020 slots, ≥ 50k cells naive and 18–22k compact; and on the
proof file's first chain every closed link leaves a **dense mask row**, one E3 per slot, kept until
the second chain tests it, so late first-chain cuts carry ≥ 135k, likely 200–300k cells. Hashing
that at every cut breaks the 20k line of section 13.6. The owner stays with B; this section says how.

The fix is two rules, both layout, plus one small extension of the composition theorem:

* **(a) Side log.** Data that is written once and read later leaves the carried state. It goes
  into an append-only log of fixed-size blocks; the state keeps the log's running digest and its
  length. The chunk that writes absorbs its blocks into the digest; a chunk that reads supplies the
  whole log as witness cells, recomputes the digest, and compares. Each logged cell is hashed
  twice in all, not once per cut.
* **(b) Compact encodings.** Everything a position fixes carries no cells: unfilled slots, zero
  accumulators, arrays whose filled prefix is the slot counter.

### 14.1 (a) The side log: Lean shape

**The log digest.** A block is 10 cells (80 bytes); the chain hashes the previous digest and the
block under the cut hash, so every log input is 32 + 80 = 112 bytes, one compression after
`formatHash`'s 16-byte label:

```lean
def logBlock (prev : ByteArray) (b : Vector (F P) 10) : ByteArray :=
  stateHash (prev ++ cellBytes b)                      -- 112 bytes in
def logDigest (l : List (Vector (F P) 10)) : ByteArray :=
  l.foldl logBlock (Fmt.zeroBytes 32)

/-- the Merkle–Damgård walk-back: equal digests of equal-length logs are equal logs or a collision -/
theorem logDigest_inj_or_collision {l₁ l₂ : List (Vector (F P) 10)} (hl : l₁.length = l₂.length)
    (h : logDigest l₁ = logDigest l₂) : l₁ = l₂ ∨ HashCollision
```

The length is compared, not hashed: both sides of a cut carry the count as a cell, and the counts
are equal because the cut states are equal. Without equal lengths the walk-back could end at the
empty log against a non-empty one, which is a preimage of the IV, not a collision.

**Cells with logs.** The carried cells are the core cells plus, per log `j` of `m`: the digest
(32 byte cells), the count, and the open partial block (up to 9 cells and its length):

```lean
structure LogCells (Core : TypeMap) (m : ℕ) (F : Type) where
  core   : Core F
  dig    : Vector (Digest32 F) m
  cnt    : Vector F m
  buf    : Vector (Vector F 10) m
  bufLen : Vector F m
```

**The relational abstraction.** `StateRel.abs : Cells → S` cannot return the logged data from a
digest, so the state relation becomes a relation, with the one law the composition needs:

```lean
structure StateRelR (S : Type) (E : S → S → Prop := Eq) where   -- E since 9 Nov 2026, section 18
  Cells : TypeMap
  [inst : ProvableType Cells]
  Rel : Cells (F P) → S → Prop
  /-- two upstream states behind one cell state are equal up to the form view `E` (`Eq` by
      default; section 18), or a collision is found. Never used by the composition theorems. -/
  unique : ∀ x s s', Rel x s → Rel x s' → E s s' ∨ HashCollision

/-- the functional case is an instance -/
def StateRel.toR (R : StateRel S) : StateRelR S :=
  { Cells := R.Cells, Rel := fun x s => s = R.abs x, unique := fun _ _ _ h h' => Or.inl (h.trans h'.symm) }

/-- the side-log case: core by abstraction, each log by digest, count and open block -/
def logRel (abs : Core (F P) → C) (split : S → C × (Fin m → List (Vector (F P) 10) × List (F P)))
    (x : LogCells Core m (F P)) (s : S) : Prop :=
  (split s).1 = abs x.core ∧ ∀ j,
    digestOf x.dig[j] = logDigest ((split s).2 j).1 ∧ ((split s).2 j).1.length = x.cnt[j].val ∧
    ((split s).2 j).2 = (x.buf[j]).toList.take x.bufLen[j].val
theorem logRel_unique (hsplit : Function.Injective split) : ∀ x s s', logRel … x s → logRel … x s' → s = s' ∨ HashCollision
```

`logRel_unique` is `logDigest_inj_or_collision` once per log plus injectivity of `split`; the
`m` collisions collapse into the one `HashCollision`.

**The composition theorem, relational.** `ChunkSpec` quantifies the two upstream states instead
of computing them, and the glue uses `unique` after `eq_or_collision`:

```lean
def ChunkSpecR (R : StateRelR Q.σ) (cuts : Cuts Q N) (sb : StateBytes R) (Start Finish) (i : Fin N)
    (c : ChunkPub nP nO (F P)) : Prop :=
  ∃ x x' s s', digestOf c.digIn = stateHash (sb.enc x) ∧ digestOf c.digOut = stateHash (sb.enc x') ∧
    R.Rel x s ∧ R.Rel x' s' ∧ Q.Segment (cuts.pos i) (cuts.pos (i + 1)) s s' ∧
    (i.val = 0 → Start c.pub x) ∧ (i.val + 1 = N → Finish c.pub x')

theorem mainB_of_chunksR … (hsound : ∀ i balance, (ens i).Soundness balance (fun _ _ => True) (ChunkSpecR …))
    (harm : ∀ pub x xEnd s sEnd, Start pub x → Finish pub xEnd → R.Rel x s → R.Rel xEnd sEnd →
      Q.Runs s sEnd → SoundSpec nP nO pub) : MainStatementB nP nO ens
```

The proof is `prefix_of_chunks` with one more `rcases`: at cut `i`, `eq_or_collision` gives
`x'ᵢ = xᵢ₊₁`, then `unique` gives `s'ᵢ = sᵢ₊₁` or the collision. About 60 lines on top of
`Compose.lean`; `mainB_of_chunks` becomes the instance `StateRel.toR`. Reads and writes of a log
are chunk-internal gadgets (absorb: the chain gadget on the block; read: the chain gadget over the
witness copy, equality with the carried digest) and need no theorem of their own beyond their
specs.

**Does the statement change?** Yes, in one place, for the owner. `StateCollision L` fixes one input
length; the log inputs have another (112 bytes), and the cut states of different cut kinds may
differ in length too. Two ways:

1. **Drop the length** (recommended):
   ```lean
   def HashCollision : Prop := ∃ a b : ByteArray, a ≠ b ∧ stateHash a = stateHash b
   def MainStatementB (nP nO : ℕ) {N : ℕ} (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) : Prop :=
     ∀ balance pub digs heights, ChainStatement ens balance pub digs heights →
       SoundSpec nP nO pub ∨ HashCollision
   ```
   Two different byte strings, one BLAKE2b digest under FlashProve's parameter block: the same
   claim without the bookkeeping. `L` leaves `MainStatementB`, `StateBytes` loses its `size`
   field, `eq_or_collision` loses two hypotheses. (A later lowering to `compress` still works:
   BLAKE2b's last block carries the length counter, so unequal lengths differ in the last call's
   input.)
   *Since 9 Nov 2026 (decision 13, section 13): `HashCollision` stays as written and is what the
   glue finds; `MainStatementB`'s disjunct is the general `Blake2bCollision` (any label, same
   label and start on both sides), one implication above it.*
2. **Make every hash input a log input**: hash the cut state itself as `logDigest` of its blocks,
   so all inputs are 112 bytes and `StateCollision 112` is the one disjunct, with no `L`
   parameter at all. Cleaner-looking, 60% more compressions on the (now small) cut hash, and the
   cut digest becomes a chain. Second choice.

`SoundSpec`, `MainStatement`, `ChunkPub`, `ChainStatement`, `CompletenessStatementB` are unchanged
either way. Drafted here only; `Statement.lean` waits for the owner.

### 14.2 (b) Compact encodings of in-link state

Inside a link (a K3 place, a key lookup) the state is `Fork` (Hide.lean:197) and `Psc`
(Psc.lean:71) with these fields and what fixes them:

| Field | What the position fixes | Carried |
|---|---|---|
| `Fork.ns`, `next`, `nClaim`, `planClaimsF`, flags (`thetaDrawnF`, `doorShutF`) | public plan / counters | ~6 cells |
| `Fork.vp`, `mf` (shown values and factors, filled in slot order by `hideRun`/`hide`) | slots `≥ next` hold the `Fork.slots` initial `zeroE`; the filled prefix is data | **log** (6 cells per slot), hot tail (the last sumcheck's end values, read by `shown` soon after) in the state |
| `Fork.gotF` | `false` from `next` on; below `next` mostly `true`, except the slots of hiding coefficients, filled when the claim is made | bits of the prefix, 60 per cell: ≤ 90 cells |
| `Fork.LS`, `c0`, `trees[].rows[].L` (the one equation's accumulators) | all zero until the claims are pushed (`push` needs a weight from `kapTake`, which needs `theta`); consumed by `settle` at the door | **0 cells**, under the rule *no cut between `theta` and the door* |
| `Fork.kapMapF` | bits, ≤ `planClaimsF` (≤ 275) | ≤ 5 cells |
| `Fork.trees` (`HTree`: name, kind, R, K, root mark) | public plan except the root marks | ≤ 1 cell per tree |
| `Fork.owed` | names (plan) and `added` bits | ≤ 5 cells |
| `Psc.claim`, `eps`, `target`, `first`, `ended` | running values | ~8 cells |
| `Psc.start : Aff` | the plan's form with shown values substituted (`publicPart`) | small, or recomputed from logged `vp` |
| `Psc.vars`, `Psc.r` (one weight and one challenge per round, `pscRound` pushes both; read at the end) | written once | **log** (≤ 4 cells per round) |

**Injectivity argument.** The encoding is `(counters, bits, hot tail, core values, log digests and
counts)`; the upstream state is the pair (core, logs). Core: `abs` on the core cells is a
function of the carried cells, and the state's arrays are determined by (counter, prefix, initial
value): `vp = prefix ++ replicate (ns − next) zeroE`, so two states with one core and equal logs
are equal — that is `split`'s injectivity in `logRel_unique`. Logs: `logDigest_inj_or_collision`.
The claims-phase rule makes `LS`, `c0`, `L` constant (`zeroE`) at every cut, so they are not in
the encoding at all; `settle`'s inputs are then exactly the logged `vp`/`mf` plus `LS` built in
the closing chunk.

**Cells per cut inside a link after (a)+(b):** ~150 core and counters + hot tail (≤ ~100) + the
chain carry (~10, roots separate) + per log 32 + 1 + 10 + 1 = 44 cells × 2–3 logs: **≈ 0.4–0.5k
cells**, against 18–22k compact / ≥ 50k naive.

### 14.3 4.3's counts against upstream

Checked by reading upstream at `9e2bdd8f` and by the formula where the module is unbuilt (no cold
upstream build was run):

* `Fork.slots` allocates `vp`, `mf`, `LS` (E3) and `gotF` for all `n` slots (Hide.lean:239).
  ✔ 10 cells per slot naive.
* `Face.slots` (K3LookupGeneral.lean:120) at the stored lookups' parameters
  (`KeyRangesFull.lean`: `lk0Full` d = 8, mu = 6, live = 40, twelve parts of 18 bits; `lk1Full`
  d = 13, mu = 6, live = 39, twelve parts of 17 bits; `planes = live`): **5,289 and 5,020** by the
  formula. ✔ (`KeyRangesFull` has no `.olean`, so this is the formula evaluated, not `#eval`.)
* Dense mask rows: `ReqRows.row` adds `row.addRun o .mask 0 1 (.own eq.onMasks)`
  (ReqRows.lean:323), a dense run from mask entry 0 with step 1 over all `eq.onMasks.size`
  entries, after `Blk.takeMasks o eq.onMasks.size` has taken exactly those; `eq.onMasks` is
  `settle`'s `maskCoef`, one entry per slot of the link. ✔ one E3 per slot per closed link.
* ~~Kept until the second chain~~ **✘ corrected (8 Nov 2026, 4.6 prep job 3,
  `docs/lane-packs/mask-rows.md`, `FlashVerify/Lane/Prep/MaskRows.lean`):** the door adds the row to
  the *current link's* group, and that link's K10 (first chain, `First.Close.kind`, chain 1) consumes
  it: `Closing.bat` → `Ground.beginRunP` returns the rows and empties the group, then `Own.batch`
  (Closing.lean:131; Ground.lean:285; `closeFrame_clears`). Proof/File.lean:73 is about `pending`
  rows, not these. The shared chain starts with no groups (`K14/Blocks.lean:213`,
  `shared_starts_empty`). What lives on is K10's output (`SingleRows`), carried to the next K2:
  24,576 field cells for the old mask vector (link groups have h = 0, mask length 8,192), 49,152 with
  the fresh weights (`written_link_mask_shape`, upstream `closeFrame_carried`).
* Slots per round: `pscRound` takes `w.d − 1 ≥ 1` slots (Psc.lean:134); `pscEnds` takes one per
  end value; `claimsIn n` takes `n`. With 43,730 K3 rounds and 3,962 K4/K5 rounds on the proof
  arm, Σ slots ≥ ~48k ⇒ ≥ 143k cells of mask rows *in total over the arm* (the arithmetic is
  right). **Not** live at one cut: each link's rows end at its K10 (corrected bullet above), so there
  is no 143k–300k bank at the last first-chain cut.
* Not in 4.3's note: `Psc.r` and `Psc.vars` grow by one entry per round (Psc.lean:135) and are
  read at the sumcheck's end: 9,581 / 9,220 entries in the key lookups, ≈ 30–40k cells each at the
  end — as large as the compact `Fork`. Both go to the log.

**Frozen data besides the mask rows** (written once, read later; all side-log candidates):
`Psc.r`/`vars` per sumcheck; `Fork.vp`/`mf` per link; the chain's roots (`ChainCarry.roots`, read
at later openings; small, ~1.2k cells at most, kept in the state); `Statement.oracles[o].sampleRows`
(one `Row` per answer from the moment answers arrive, read when the group is tested);
`out.pending : List TensorRow` (rows the links return, tested on the table later: `g : List Tensor`,
`psi`, `masks`, `target`); the reply. Group `rows` (open rows) are the mask rows plus sparse
`terms`/`units`. Logs should be **one per consumer** (one per link's row set, one per sumcheck), so
that a reader re-hashes only what it reads.

### 14.4 Cost

Compressions at 19.8k–26.4k cells each; cells are Goldilocks (16 per compression flat, 10 per log
block).

| Item | Logged cells | Compressions (write + read) |
|---|---|---|
| ~~Mask rows, proof-arm first chain, read once by the second-chain group tests~~ (wrong data and lifetime, 14.3 corrected bullet; the recurring per-link items are K10's `d[0]`, the door row and `vp`: section 16.4) | ~~143k–300k~~ | ~~29k–60k~~ |
| `Psc.r`/`vars`, links cut inside: two key lookups (56k) + proof-arm places that straddle a cut (≤ 50 × 2.6k) | 56k–186k | 11k–37k |
| `Fork.vp`/`mf`, same links | 62k–110k | 12k–22k |
| `sampleRows`, `pending`, reply | small (not counted by 4.3) | ≤ 5k |
| **Logs in all** | | **52k–124k (5–12%)** |
| Cut hashes at 0.4k–3k cells per cut (roots and request-arm record included), both sides | | 60 cuts: 3k–23k; 250 cuts: 13k–95k |
| **B overhead after (a)+(b)** | | **60 cuts: 6–15%; 250 cuts: 7–22%; central ≈ 10%** |

Against section 13.3's 3–8%: the logs cost what carrying would have cost over about two cuts, and
the carried state is now 0.4–3k cells at every cut instead of 20–300k. ~~Still under the 25% line of
13.6 at every chunk size; 4k-compression chunks sit near the top of the range.~~ **Superseded
(8 Nov 2026, CS-0, section 16.4):** with the carried state mapped, B is 16–23% at a 16k-compression
chunk cap, 13–19% at 20k, and over 25% at 8k and 4k; the chunk cap decides, not the cut count.

### 14.5 Trust

Nothing is added. The glue uses two facts, both `stateHash` collisions: equal cut digests
(`eq_or_collision`) and equal log digests (`logDigest_inj_or_collision`). The log chain's IV
(`zeroBytes 32`) and the cut label are constants; no random-oracle property, no binding beyond
collision resistance, no assumption on the prover. The glue finds one `HashCollision` for all
cuts and all logs; the statement's disjunct is the general `Blake2bCollision` since 9 Nov 2026
(section 13, decision 13), reached by `HashCollision.toBlake2b`, so a Merkle vertex collision
(label 166, Head's RC-2) is covered too. The trusted column of trust-model.md is as in section
13.2 (stock Plonky3 per chunk; the SP1 guest checks `N` proofs and `N − 1` digest equalities).

### 14.6 Lean work and order

1. **The owner:** the statement change of 14.1 (`HashCollision` for `StateCollision L`, or the
   112-byte variant).
2. **Compose.lean extension (4.1, half a day):** `logBlock`, `logDigest`,
   `logDigest_inj_or_collision` (~50 lines, induction on the lists from the end); `StateRelR`,
   `StateRel.toR`, `logRel`, `logRel_unique` (~40); `ChunkSpecR`, `mainB_of_chunksR` (~60, the
   present proof plus one `rcases`); `mainB_of_chunks` restated as the functional instance.
3. **4.3 can build now, before 1 and 2:** the log gadgets — *absorb* (the compression chips on
   `prev ++ block`, `formatHash_chain` gives the spec; buffer handling in the row) and *read*
   (the chain over a witness list, equality with the carried digest); the compact `Rel` for
   `Fork`/`Psc` with the prefix encodings of 14.2; the layout rules: no cut between `theta` and
   the door; one log per consumer; hot values in the state; a chunk that reads a log holds the
   whole log as witness. None of this depends on the exact form of the collision disjunct.
4. **Ledger:** `StateBytesFor` loses `size`; `ChunkSound` is restated on `ChunkSpecR`; `ArmLemma`
   is unchanged (it speaks of `Runs` on upstream states); new entries `LogDigestIs` (the block
   format and `cellBytes`) and `LogRelFor` per logged component [4.3]; `Ledger.mainB_of_ledger`
   on the relational names.

### 14.7 What would still force option A

* *(8 Nov 2026, 4.6 prep job 3: the mask-row instance of this bullet is replaced. The rows' only
  consumer is the link's own K10, one logical consumer per group; the open risks are the K10 → K2
  transport (24.6k–49.2k cells per link) and K12's dense accumulator, both owned by task CS-0.
  CS-0's answer is section 16: the transport is 24.6k cells per link as a
  flat blob, the accumulator never crosses a cut, and the bullet below that bites is the last one —
  overhead above 25% at chunk caps of 8k and below.)*
  A log that many chunks must **read**: every reader re-hashes its log, so a row set read by `k`
  second-chain chunks costs `k` passes. One log per consumer avoids it where the consumer is one
  chunk; if 4.3 finds a consumer spread over many chunks with no natural split (the group tests of
  one link over dozens of chunks), the cost grows with `k` and A has no such term.
* A core that stays large after (b): `pending`, `sampleRows`, the K12/K14/K15 states and the open
  group rows are not counted; if any is above ~10k cells at cuts that cannot be moved, B's cut
  hash grows again. *(8 Nov 2026, 4.6 prep job 2, `docs/lane-packs/carried-state.md`: now counted
  in part. Sample rows 9,075 cells; pending rows 24 (key) / 13 (proof); one table key 6,234 cells,
  K15 holds two (frozen, side log); key K14 points 120, link K15 gamma 33. K12's dense `GroupRow.d`
  is 196,608 cells at the first key range, and the first chain's last K12 test holds 98,304: above
  ~10k, so a cut must not fall inside K12's batch unless it is streamed. Expanding the key file's
  pending vectors would cost 188–326% of the baseline: use the recipe form (2,556 cells of points).
  Certifying 25% needs a cut schedule: CS-0.)*
* Hand-made `Rel` for the `Fork`/`Psc` proving too laborious in 4.3 (the one place where the
  encoding is not mechanical).
* Measured overhead above 25%, or the owner wanting the theorem without a disjunct.

### 14.8 What 4.3 built (7 Nov 2026, late; `af3dd98`, `ca70138`)

* **Absorb** (`Log.Absorb.circuit`): ten cells to their canonical words (`CellWord`: eight
  range-checked bytes and `DrawL`), one `blake2b_f` pull; spec: the four output words spell
  `logStep prev (cellBytes blk)` (`absorb_value`: one compression). Sound with no assumption,
  complete for `Ok` digest words. **106 cells** plus the compression row. The digest is carried as
  four limb words (8 cells), not 32 byte cells: any injective encoding serves the cut hash.
* **Read** = a run of absorb rows (`readSeq`, `readSeq_runs_iff`, `read_step_of_spec`): a reader
  never needs one row per log, and a read may span chunks (its running digest is 20 cells of carried
  state), so a consumer larger than a chunk costs no extra pass *if it consumes in a stream*.
* **Compact relation** (`Log.Split`): `splitOf` builds a one-to-one `LogSplit` from a compact core
  (defined where the layout cuts) and a frozen cell stream, with core `C ⊕ S`, so non-canonical
  words and states never cut at need no subtype. Instance: the round sequence with its challenges
  logged, `roundLogState`, 23 cells per cut.
* **Layout rules** (layout, not Lean): closed chunks; one log per consumer; no cut between `theta`
  and the door (`LS`, `c0`, `L` are zero at every cut); cut only where the compact core is defined;
  hot values (the last sumcheck's end values) stay in the core.
* **14.7 flags, as found:** (1) ~~the mask rows' consumer (the second chain's group tests) reads
  ≥ 143k cells … **not checked** against K12's text~~ **answered by 4.6 prep job 3 (8 Nov 2026):**
  the consumer is the link's own K10 in the first chain, not the second chain. The shared batch
  routine `Own.batch` (K10 and K12) is an ordered fold over the rows but **not** a small-state
  stream: a dense `GroupRow.d` of 2^(h+logEll) E3 with strided indexed writes, then halving passes
  (`foldLow`). One logical consumer per group (a second `beginRun` refuses), not one read per value.
  Cost scenario: logging K10's output at all 25 closings is 8.2–14.2% of the estimated baseline (old
  vector only, fresh weights recomputed and not priced) or 16.4–28.3% (both vectors), before other
  overhead. Does not force A; needs lifetime-aware logs (retire raw rows after K10, fresh weights as
  a recipe, K9 door / K10 / K2 in one chunk) and, for general K12, a proved streaming refinement of
  `Own.batch` + `foldOutput`. Owner: task CS-0 — done, section 16: no streaming batch is needed
  (cuts fall between stages, never inside a batch), the matrix of K8 is recomputed in the door
  chunk, and the price is in 16.4;
  (2) ~~still uncounted~~ counted in part by job 2 (see 14.7, second bullet): (3) the real
  `Fork`/`Psc` relation is not built: `Psc.start` (an `Aff`), `Psc.vars` (weights: log `(form, z)`,
  compact only for maker weights), `Fork.trees[].rows[].L`, `gotF` bits, the hot tail each need a
  field rule — laborious, mechanical with `splitOf`; (4) no end-to-end overhead measured.

### 14.9 The chunk spec in forward form (8 Nov 2026; Q6 interface change)

`Compose.ChunkSpecR` was `∃ x x' s s'` with `Rel x s`: for a cut with a side log that asks the chunk
for a digest preimage, i.e. to take and re-absorb the whole log since the link start (about 4.8k
compressions per chunk in the key-K3 links). It is now **forward**: for every cells `x` behind
`digIn` and every state `s` with `Rel x s`, there are `x'` behind `digOut` and `s'` with `Rel x' s'`,
the segment `s → s'` and, at the last chunk, `Finish` — **or `HashCollision`** (a chunk that reads a
log takes it as witness; equal digests give the same events or a collision); chunk 0 also gives
start cells and a state behind `digIn` — or a collision. `prefix_of_chunksR`, `runs_of_chunksR`,
`mainB_of_chunksR` keep their names and statements; the functional `ChunkSpec` (the old existential
form with `abs`) and `ChunkSpec.toR` remain, so K7's chunk proofs are unchanged. `Statement.lean`
is untouched; `Ledger.ChunkSoundR` names the new `ChunkSpecR`.

## 15. What 4.4 changes (7 Nov 2026; `547f438` and the non-arm commit)

Interface changes (Q6), all in the ledger's favour, none to `Statement.lean`:

* **The witness means raw parts.** The circuit's witness is best read as `Witness.RawProof` (further
  tokens, key carrier and seeds, parsed leaf file and seeds, proof carrier), not as a
  `DecodedProof`: everything `decodeD` hands the verifier is a pure function of the parts
  (`decodedOf`), so no derived field (`rcd`, `pF pJ p3`, the leaf tables) has to be inverted.
  `Ledger.Encoder` is inhabited with `WF d := ∃ r, RawWF r ∧ FrontOK r ∧ decodedOf cStored r = d`
  (`Witness.encoder`); a circuit meaning `(rawOf data).map (decodedOf cStored)` gets
  `WitnessWellFormed` from `RawWF ∧ FrontOK` of its cells (`witnessWellFormed_of_raw`). `FrontOK`
  lists `decodeD`'s judged rows as plain facts (leaf paths' digests 32 bytes, answer counts 2^v,
  one seed of 29 coordinates per file, 41 leaf rounds, the leaf's first table = the key's, run
  values non-zero, chains non-empty). The leaf file had no writer upstream: `Witness.wrLeaf`,
  `rdLeaf_wrLeaf`.
* **`Ledger.RequestShape` removed** (false as stated: `buildReq_total`). The shape is the circuit's
  choice: `PubIn promptLen outputLen` with `promptLen = 24`, `outputLen = 1001`.
* **`buildOk` is the token range check** (Q3 unchanged: it is the verifier's own instance test):
  at the stored shape `buildOk = true ↔` every prompt, output and further token is below
  `ppref.V = 202048` (`Front.buildOk_stored`).
* **`idOk` is one hash call:** past `buildOk` and with a code, `idOk = true ↔ bytesToDig
  (Fmt.oracle (Fmt.oStr 0 179 0 0 zero32 (idBytesS (idKeyF c cm rcd)))) = commitment`
  (`Front.idOk_stored`): `c`, the key root and the record spelled, number 179. The later gates
  (`laidT/L/B` = the typed proofs exist; `num`, `seed0`, `seedJ` once all three exist) are
  `Front.Gates.fastStepsT_laid`.
* **Completeness cutter:** `Witness.chainsWith md` satisfies `ChainsAreTheReaders` for every
  metadata `md` (`chainsAreTheReaders`); the metadata (first chain values, per-round kind, work,
  calls) is 4.3's `StartSpells`/`WholeReplay.plans`, instantiated in 4.8. The first-try clause is
  unchanged (section 1).

## 16. CS-0: the cut schedule and the overhead (4.1, 8 Nov 2026)

Section 14 priced B before the carried state was mapped. 4.6 prep jobs 2 and 3 (INVENTORY.md and the mask-row report) mapped it; this section places the cuts, prices them with
INVENTORY's formula, and says where B stands against the 25% line of section 13.6. Numbers are
estimates on the census counts (`evidence/census/`, per-round FS and Merkle costs summed per step),
not measurements; the certified parts are the counts themselves and the absorb arithmetic.

### 16.1 What a link of the first chain looks like

The proof file's first chain is 25 links (`proof:c1:l0 … l24`), each the same shape. Compressions
below are the census's per-step sums (FS exact; Merkle at the expected value, upper envelope in
brackets):

| Block (in order) | Rounds | Compressions | What it leaves behind for later blocks |
|---|---:|---:|---|
| K2 switch: SEND seed, LOC (219 positions, 3 trees of depth 23) | 2 | 11.8–12.9k [16.9–18.0k] | the carried row (K10's `SingleRows`, laid by `swCarried`), 1.3–3.3k generator rows, ~7 sample rows, roots |
| K3a lookup | 984–1,080 | 3.0–3.3k | `Fork.vp`/`mf` of its slots (read at the door), `Psc.r`/`vars` (read at its own end) |
| K4 or K5 layer | 162–170 | 0.7k | slots as K3a |
| K1 send | 2 | 0.06k | a root |
| K8 RNG: the smallness test's matrix | 1 | **5,125 (odd links), 12,044 (even), 10,352 (head)** | `cfF`: 1.3M / 3.1M / 2.6M trits, read at the door |
| K1 send | 2 | 0.07k | a root |
| K3b smallness sumcheck | 716–746 | 2.2–2.3k | slots as K3a |
| K9 batching: θ drawn, claims pushed (`objectsF` reads `cfF` twice: `foldSums`, `sumAgain`) | 1 | 0.003k | `LS`, `c0`, `trees[].rows[].L` (non-zero until the door) |
| K9 door (`settle`): the one equation as a mask row | 0 | 0 | the door row: 4,058–4,190 E3 = 12.2–12.6k cells |
| K10 closing: BAT (all group rows), FOLD ε, k FOLD rounds | 9–10 | 0.03k | `SingleRows`: `c`, `kept`, `d[0]` (8,192 E3 = 24,576 cells), `d[1]`, γ, target |
| K9 shut, clear | 0 | 0 | — |

Per link 24.3k (odd) / 30.3k (even) expected, 29.3k / 35.3k upper; chain 1 is 694k expected, 823k
upper; the whole run 0.86–1.0M as in the census.

Who reads what (upstream, pinned `9e2bdd8f`):

* **The K8 matrix** is read only at the door chunk: `foldSums` sums each column under the powers of
  θ (`vp`/`vt` in `HTailF2` are "the powers of the batching element", Tail.lean:272; θ is drawn at
  K9's round), and `tieWeightsHeld` sums it again under `xi2 = θ^u` (Tail.lean:1474). Both need θ,
  so nothing of the matrix can be consumed before K9. The matrix is `SubM.trits` of the transcript
  state at K8 (Tail.lean:662): a public-coin function of ρ at that point, no prover message.
* **The door row** `maskCoef[j] = −LS[j] · mf[j]` (Hide.lean:372): `mf` is public ("the public factor
  of its mask entry", −1 or β); `LS` is the θ-weighted sum of the claims' slot coefficients, which
  may use shown values (Look.lean:238, AttentionDivide.lean:210). Treat it as prover data: 12.3k
  cells. Its only consumer is this link's K10 (job 3).
* **The carried row.** K10's `d[0] = foldMaskForm` of the batch's dense `GroupRow.d` (with h = 0 a
  scalar multiple of it, `mask_fold_zero`): 24,576 cells of prover-dependent data, written at K10,
  read at the next link's K10 (`Own.batch` lays the carried row first, weight χ⁰). K2 itself never
  reads the values: `swCarried` slices them into runs, `onesV` reads `c`, `kept` and sample terms
  (SwitchFrontFits.lean:193). `d[1] = foldMaskWeights k h len γ` has 2k + 1 ≤ 21 non-zero entries
  computed from γ: carry γ (≤ 30 cells), never the vector.
* **The form `c`.** Every generator row (one per opened position per member: BAT row counts 3,295 /
  1,324 per link, `batch_rows_written`) adds one tensor to the batch's `Form.c` (`Form.add` conses,
  `Form.plus` appends: no merging, Tensor.lean:430–450), and the carried row's form is appended to
  the next group's `c` (`addFormTo`). So `c` holds every generator tensor since link 0: 55.4k tensors
  at the last closing (Σ BAT rows 56,167). Each tensor is a `product`/`eq` tensor whose pairs are
  fixed by the position and the code; only its scalar carries history (`fixLow` on a product
  tensor keeps the pairs above k, `insertChoice` adds choice pairs). Every scalar is a product of
  public-coin factors (χ, ε, γ, the pairs at γ). **`c` carries no prover data**, but upstream
  rewrites all of it at every closing (`fixLow`) and switch (`switchLift`).
* **Slots.** `Fork.vp` (shown values, 3 cells per slot, 4,058–4,190 slots per link) is prover data
  read at the door; `mf` is public; `gotF` is bits.
* **The rest** is as 14.3's corrected list: `Psc.r`/`vars` read at a sumcheck's own end (inside its
  K3 block unless that block is cut), sample rows (9,075 cells over the run), `pending` (recipe,
  ~22k cells), roots (≤ 200 cells live), the K12/K14/K15 states.

### 16.2 The schedule

**Rule 0 (chunk size is a parameter, blocks are not).** A chunk is a run of consecutive upstream
blocks, cut only at block boundaries, except for blocks that are divisible for free: Merkle openings
(K2's LOC, K14's LOC, K15's LINK, K12's CS: the positions are independent, the carried state is a
cursor and the partial sample rows) and K3/K4/K5 rounds (`Psc` is a sequence; cutting a place costs
its `vp` and `r` prefix, so avoid it). Never cut inside `Own.batch`, inside K10's fold, inside a
K12 stage, or between θ and the door.

**Rule 1 (K8 moves to its consumer).** The circuit does not hash the matrix where upstream draws
it. The state relation represents `cfF` by ρ at K8 (8 cells); the door chunk recomputes
`SubM.trits` from that ρ (5.1k / 12.0k / 10.4k compressions, the same work, done once) and sums it.
The upstream K8 step is a segment any chunk can prove (its effect is `cfF := trits ρ`, which the
relation makes true by definition). Job 6's word-progress refinement of K8 (its item 3) is not
needed; nothing of the matrix ever crosses a cut. Consequence: the door chunk is at least
12.0k + 2.3k (K3b) compressions on the twelve even links and the head, whatever the cap.

**Rule 2 (frozen vectors are blobs, not logs).** Data that is complete inside one chunk and read
whole later (`d[0]`, the door row, a `vp` prefix, a K12 stage's `SingleRows`, a key lookup's
`vp`/`r` prefix) is hashed flat: `stateHash` of its canonical cells, 16 cells per compression, the
handle (8 limb cells) in the core. Equal handles give equal vectors or `HashCollision` by
`eq_or_collision` with the vector's own injective byte form: no new theory, and 37% fewer
compressions than the 10-cell log chain. Logs (14.1) remain for data written incrementally across
chunks (a cut `Psc`, `pending`).

**Rule 3 (recipes).** Data that is a function of public values already in the core carries no
cells: `d[1]` from γ, `mf` from the plan and β, the K8 matrix from ρ, and the scalars of `c` from
the challenge history (16.3).

**Rule 4 (the per-link chunks).** With `cap` the largest chunk allowed, each link is cut into at
most four chunks, fused when they fit:

| Chunk | Content | Size (odd / even link) | Crosses the cut after it |
|---|---|---|---|
| A | K2 (SEND seed, LOC), split by positions if above cap | 12–13k [17–18k] | sample rows, roots (core) |
| B | K3a, K4/K5, K1 | 4.0k | `vp` of ~62% of the slots (7.6k cells → blob 0.95k) unless fused with C |
| C | K1, K3b, K9 (θ, claims with the matrix recomputed, door) | 7.5k / 14.4k (head 13.0k) | the door row (12.3k cells → blob 1.54k) unless fused with D |
| D | K10: blobs in (`d[0]`, door row), BAT, FOLD, `d[0]` blob out, shut, clear | 4–6k (+ `c` work, 16.3) | `d[0]` (24.6k cells → blob 3.07k), always |

Fusions: B+C = 11.5k / 18.4k; C+D = 12–14k / 18–20k; B+C+D = 16–18k / 22–24k. Position-splitting
A is free at any cap. The earlier "door, K10 and the next K2 in one chunk" becomes: door and K10
fused where the cap allows; K2 need not be fused, the transport goes through it as a handle.

**Other arms.** Key file: the two K3 lookups (28.8k and 27.7k FS) are cut inside at every cap
below 28k; **[corrected 8 Nov, Lookup 210daa9, proved over the written key plan: full `vp` is
53,451 cells (all 17,817 slots shown) and `Psc.r` 27,324 cells (9,108 drawn elements); the second place
51,348 / 26,280. Hashing both blobs once costs about 5.0k compressions per late cut, so write plus read
is about 2 × 5.0k, not 2 × 2.8k. That adds roughly 9–26k compressions to the run (≈1–3%,
depending on 1–3 cuts per key K3 place).]** their `vp` (15.9k cells) and `Psc.r` (28.7k cells; `vars` are plan data) prefixes cross
each cut as blobs (one cut: 2 × 2.8k; three cuts: 2 × 8.4k; or the streaming log at 2 × 8.9k). The
key's K12 ranges test (9k) and the K12 tests of chains 2 and 3 (10–13k, [14–18k]) fit one chunk at
cap 16k; below that they are cut between stages, carrying the stage's `SingleRows`. **Correction
(Prox, ab83fd4; 8 Nov):** the K12 cut is at F_j, after the fold, and only `rows.d[0]` is a
blob there (3·ell = 192–24,576 cells), not 3k–98k. The link file's two depth-32 reads (19.2k Merkle) split by position; its K12 (10.2k) is
one chunk at 16k. K13 and K14/K15 are small. `pending` goes as a recipe log (2.8k), sample rows as
a log or in the core (≤ 2k).

**Streaming `Own.batch` for general K12: not needed.** Every batch (K10's and every K12 stage's)
stays inside one chunk at every cap considered; cuts between stages carry the finished
`SingleRows`, never the accumulator. The dense `GroupRow.d` (up to 196,608 cells at the key ranges)
is chunk-internal arithmetic. The question only returns if a single stage exceeds the cap. **Correction (Prox, 84f5bf0; 8
Nov):** two stages do exceed it: key:c1:p5 at 16.7–19.9k and proof:c1:p2 at 13.8–18.1k compressions.
Each needs one stage cut, at F_0 and F_1, of 12,288 cells each, 3,072 compressions in total. That
still matches 16.4's ~3k. Every single `Own.batch` call still fits one 16k chunk (largest:
key:c1:p5's BAT, 981 rows × D = 65,536, 7.3–9.7k compression-equivalents). So no streaming batch is
needed at a cap ≥ ~10k.

**Note (9 Nov, Batch CL-1e, 1bba2c4): chunk-B state that crosses the B/C cut.** It wasn't listed
above. The pending claim list is empty at every cut, but K3a's objects claims sit in `Heard.rows`
(built in chunk B's hearing), and K4-front's claims are computed at K9 from chunk-B `Own` and the
shown values `vp`. Under the skeleton-plus-values rule, only the prover **values** cross, as one flat
blob of ⌈V/16⌉ compressions per side (V = 44,475 → 2,780). The skeleton is rebuilt in C from the
plan (`skeleton_of_plan`, one `SkelLaw` per run kind).

### 16.3 The form `c`: the one item that needs a representation choice

Three ways to carry `c` across a closing, all under B:

| Representation | Cells crossing per link | Cost over the run | Lean obligation |
|---|---|---|---|
| (i) the scalars as upstream has them (3 cells per tensor, pairs public) | 3 × T_i, T_i up to 55.4k | **244k compressions (24–28%)**: not viable | none beyond blobs |
| (ii) recompute from the challenge history (χ, ε, γ per closing: ≤ 45 cells per link, in the core) | 0 | 1.14G cells of `fixLow` re-done (3.8–5.0% of 23–30B) | `c` is a function of the history: the refinement of `fixLow`/`switchLift`/`addFormTo` on product tensors |
| (iii) as (ii) with same-position tensors merged after each `fixLow` (the 15 members' tensors at one position share pairs once the choice bits are fixed) | 0 | 0.11G cells (0.4%); T_i ≤ 5.4k | as (ii), plus "`Form` by value": merging preserves `writeOut`, and every later use (`fixLow_val`, `dot_val`, `entry`) is on the value |

(ii) is safe and mechanical; (iii) is the cheap one and should be tried first. Either way the K10
chunk does the `fixLow` work for all live tensors: under (ii) up to 152M cells at link 24 (≈ 7.6k
compression-equivalents, so late K10 chunks grow to ~12k); under (iii) a tenth of that. Note for
the census: upstream evaluates `c` at the BASE positions of the last K12 test (55.4k tensors × 50
positions ≈ 0.7G cells unmerged); that is baseline work the estimate's arithmetic allowance did not
include, and (iii) shrinks it tenfold too.

### 16.4 The price

Unit: compressions (19.9k–26.4k cells each; 106 caller cells per absorb are inside the rounding).
Baseline 0.86–1.0M compressions, 23–30B cells. Chain-1 terms per link: `d[0]` 3.07k always; door row
1.54k when C and D are apart; `vp` 0.95k (B apart from C) or 1.54k (K3b apart from the door too);
matrix partial sums when C is split (the finished columns' sums: 58k cells on even links → up to
7.2k, 3.3k with the split placed late); K10's batch state when D is split (~3.1k). Cut hashes at
~0.6k core cells: 76 per cut.

| Cap (compressions) | Chunks | Chain 1 | Key lookups | K12 stage blobs | Link | `pending`, samples | Cut hashes | **Total** | plus `c` (ii) / (iii) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 24k (B+C+D fused on most links) | ~70 | 87k | 5.6k | 3k | 0 | 4.8k | 5k | **111k = 11–13%** | 15–18% / 11.5–13.5% |
| 20k (B+C fused; C+D on odd links) | ~85 | 100k | 5.6k | 3k | 0 | 4.8k | 6.5k | **126k = 12.6–14.6%** | 16.5–19.5% / 13–15% |
| **16k** (B, C, D apart on even links) | ~120 | 131k | 5.6k | 3k | 0 | 4.8k | 9k | **159k = 16–18.5%** | **20–23.5% / 16.5–19%** |
| 8k (C split on even links and the head; every K12 cut between stages) | ~215 | 189k | 17k | 35k | 4k | 4.8k | 16k | **267k = 27–31%** | 31–36% / 27–31.5% |
| 4k (C in three, D split, K12 in three) | ~400 | 332k | 18k | 60k | 6k | 4.8k | 30k | **451k = 45–52%** | over 45% |

Reading: the chunk cap, not the number of chunks, decides B's cost. Above ~16k the per-link cost is
the `d[0]` transport (77k over the run, 7.7–9%) plus whatever of the door row and `vp` the cap
forces apart; below 16k the even links' door chunk (the 12k matrix recompute beside K3b) and the
K12 stages must be cut inside, and each such cut carries 25k–60k cells. The 16k row is the
smallest cap at which B stays under 25%, and only with `c` as (iii), or as (ii) at the low end of
the cell range. Error bars: the census's Merkle envelope (±15%), the K10 chunk's arithmetic (not
counted beyond 1k), and the ±30% on cells per compression; none moves 8k under the line.

Against section 14.4's 6–15%: the 52k–124k of logs there were the wrong data (the mask bank) at
the wrong lifetime; the real recurring items are `d[0]`, the door row and `vp`, each a per-link
blob, and they are what a chunk cap below the door chunk's size multiplies.

### 16.5 Decision for the owner (the option-A question, as asked in 14.7)

B certifies below 25% **only with a chunk cap of about 16k compressions or more** (the census
extrapolates 62 GB of hash-table RSS per 16,384-compression chunk; 20k ≈ 76 GB, 24k ≈ 91 GB), at an
estimated 16.5–23.5% at 16k and 13–19.5% at 20k. At 8k it is 27–36% and at 4k above 45%: over the
line under every schedule found. Three ways out, in order of what they change:

1. **Accept 16k–24k chunks** (70–120 chunks, 60–90 GB prover boxes). B as designed, 13–23%.
2. **Hash internal blobs with Poseidon2** (the Plonky3-native hash, ~30–60 cells per hashed cell
   against BLAKE2b's 1,250–1,650): every blob term above shrinks 25–50×, B costs 2–4% plus `c` at
   any cap from 6k up, and the chunk cap is set by RAM alone. Price: the statement's disjunct
   becomes `HashCollision ∨ Poseidon2Collision` (the proof system already relies on Poseidon2, so
   trust-model.md's trusted column does not grow, but the theorem's wording does).
3. **Option A** (13.1): a crossing costs ~2 channel cells per cell, so all of 16.4 is under 1% at
   any cap; the trade-offs of 13.2–13.3 (one ensemble under a global balance, the wrapper's
   cross-shard check) come back.

Recommendation: 1 if the prover boxes allow it, else 2 before 3.

### 16.6 Lean work and Ledger changes

1. **Blobs** (4.1 or 4.3, ~40 lines): `Ledger.BlobFor` — a frozen component's canonical bytes and
   `eq_or_collision` for it; `LogSplit`/`StateRelR.ofLogs` extended so a component may be a blob
   (handle in the core) instead of a log. No change to `Compose.lean`'s theorems or to
   `Statement.lean`.
   **Done (4.7, `FlashVerify/Contract/Blob.lean`):** `CutHashI` (the swappable
   cut/blob hash: function, 32-byte law, collision disjunct; `stateHashI` = `stateHash` with
   `HashCollision`; `InStatement` = its collision is a `HashCollision`), `Ledger.BlobFor` with
   `bytes_inj`, `handle`, `eq_or_collision` (`ofProvable`, `cellList`), `PartSplit`/`PartView`
   (`m` logs and `k` blobs), `partRel_unique`, `StateRelR.ofParts`, `ofParts_toParts` (no blobs =
   `ofLogs`), `Ledger.BlobStateFor` (hash a field, default `stateHashI`).
   After the 4.1 review: `partRel_iff`, `partRel_frame`, `partRel_read`, `PartSplit.ofComponents`,
   `ofComponents_read`. Layout rules: handle limbs range-checked (one digest, one cell spelling);
   the blob writer is a flat multi-block `formatHash` (`formatHash_chain`), not the absorb row.
   **Addendum (Enc-K12 K2-Cs, 9 Nov, `FlashVerify/Contract/BlobParts.lean`):** a record blob whose
   cells hold blob handles (SW-0b/0c) is one to one only up to a collision: `Binds H f`,
   `RecForm H S` (`cells`, `bind`; `RecForm.ofBlob`), `Ledger.byteCells`, and `Parts H S` (one
   `d[0]`-style blob, `nG` row blobs, strict core cells; `Parts.bind`, `Parts.form`,
   `cells_length`, `cells_d0`, `cells_core`), the cells-level counterpart of
   `PartSplit.ofComponents`. A relation on a `RecForm` keeps `unique`'s collision disjunct. Kinds on
   such records prove only `ChunkSpecR`'s forward clause (4.7: only the run's first chunk gives
   the `i = 0` start), since a handle need not have a preimage.
2. **Recipes in the relation** (4.3/4.5, per component): `cfF = trits ρ_K8` (the door chunk's
   spec proves it, `Fmt.drawTrits`/`queryW` give the words), `d[1] = foldMaskWeights k h len γ`,
   `mf` from the plan, `c` by (iii) or (ii). The last is the only non-mechanical proof: product
   tensors under `fixLow`, `insertChoice`, `scale` keep public pairs; merging is sound on
   `writeOut` (upstream's `Form.fixLow_val`, `dot_val` help).
3. **The chunk kinds for `ChunkSoundR`**: opening chunks (K2/K14/K15/CS positions), round chunks
   (K3/K4/K5 segments with `Psc` logs when cut), the door chunk (θ, matrix recompute, claims,
   `settle`), the closing chunk (K10 with blobs in and out), K12 stage chunks, key lookup chunks,
   K13. The cut positions `Cuts Q N` are the block boundaries above; `pos` is the schedule.
4. **Layout rules added to 14.8's list:** no cut inside a batch or a K12 stage; K8's hashing in the
   door chunk; frozen vectors as blobs; door and K10 fused when the cap allows; K2 need not be.
5. **Ledger entries for 4.2:** the per-step compression table above (`evidence/census/` sums) as a
   named fact, so the schedule can be checked when the live closure runs.
   **Done:** `evidence/census/step-cost.csv` and `Census.stepCost` (`tools/census_step_cost.py`);
   `Ledger.stepCompressions_census`: 417 rows, rounds equal to the census lists chain by chain, sums
   67,381 rounds, 454,742 FS, 546,655 Merkle upper, 401,926 expected. The compressions are evidence.

6. **Witnessed side logs** (K13-5, approved shared addition, 8 Nov; for the 4.1 review):
   `FlashVerify/Contract/LogSplitR.lean`. `LogSplit` needs each log to be a function of the state;
   the pile's recipe log (one recipe per link, written by K10-C at the closing) holds data the state
   no longer has. `LogSplitR` gives the logs as a witness relation `Logs s cl t` with `inj`;
   `logRelR`, **`logRelR_unique`** (digest pins the blocks by `logDigest_inj_or_collision`, then
   `inj`), `StateRelR.ofLogsR`; `LogSplit.toR`/`logRelR_toR` and `Ledger.LogStateForR`,
   `LogStateFor.toR`/`rel_toR` (the functional case, same `Rel`). Used by
   `Lane/Batch/K13Pile.lean` (`recipeSplit`, `pileState`). No upstream field is added.

No change to `HashCollision` or `ChunkSpecR` for 1–6; option 2 of 16.5 would change
`HashCollision` only. (`MainStatementB`'s disjunct became `Blake2bCollision` on 9 Nov 2026 for
another reason, decision 13, section 13; 1–6 are untouched by it.)

## 17. K12's form `c`: shape from the plan, values through per-link delta blobs (9 Nov 2026)

This replaces option A's "carry the full recipe history" (16.3 and the 8 Nov notes). The decision came
from a Fable reading of upstream at 9e2bdd8f (Own/Batch, Own/Shapes, Own/Fold, K12/JoinGuarded,
First/Batch/Lay+Text, Tail, G/LayoutLit), with Prox's K12-6c consumer table and Enc-SW's
`SwitchWidths` §9 as inputs.

- **What K12 reads from `c`:**
  - its **shape** (G28 `formFits`, `foldRowFits`, BASE `formFits (c.fixLow [0])`), which is a
    function of the plan alone: every maker changes shape by plan quantities only;
  - **one value**: BASE's `claimAt` dense claim (`dense (row.c.fixLow [zeroE]) (log ell_last)`),
    linear in `c`, at K12's own draws (known only after all K12 draws).
- **Shape:** prove `shape (c at closing i) = shapeRecipe plan i`, and `formFits f v = formFitsS
  (shape f) v` **under the dense-pair order invariant**. The bare identity is false
  (`K12Shape.shape_does_not_determine_formFits`); the invariant holds on the actual chain by the maker
  induction (`made_formFits`, `made_base_formFits`, `batch_foldRowFits_eq`, `closing_order`; Prox
  K12-6S, 9 Nov). That costs zero cells, and it's a projection of option A, so no shape check can be
  missed.
- **Values:** link i's K10 chunk writes a **delta blob Δ_i**, its door tensors after fold γ_i:
  - `gam` slices;
  - claim factors;
  - d[0]-folded entries;
  - positions;
  - seeds.

  That's ≈ 25–45k cells on even links and 12k on odd ones, so ≈ 2k / 0.8k compressions. Each Δ_i
  is written once as a `BlobFor` on `CutHashI`, with its handle in the core. The chunk that computes
  Δ_i proves its contents (it regenerates the trits anyway).
- **K12:** FS/Merkle stages run on the shape only. After the last draw, **settle chunks** each read a
  few Δ_i, apply folds γ_{i+1..24} and K12's γs, and emit a partial dense claim (≤ 768 cells).
  BASE sums the partials and runs `baseDecide`. It's sound because `fixLow` distributes over
  `plus`/`scale` (`fixLow_val`), and the BASE claim is a function of bound data. **This is an
  exception to 16.2 rule 0:** BASE's claim step is deferred behind the settle chunks.
- **Cost:** ≈ 36k compressions per side, ≈ 72k ≈ 7%. Settle cut hashes are < 0.5%. **Checked (Batch, 9 Nov): no.**
  Every link's switch target has `main.bits = 0` [Req.lean:97-99], so later closings only multiply a
  door tensor's scalar by choice-pair factors [Fold.lean:161,340; Tensor.lean:205/215]. The first fold
  that cuts the slices is K12's first stage. So **Δ_i stays at ≈ 7%**, and the settle chunks apply
  γ_{i+1..24} as scalar factors only.
- **Fragment:** positions and seeds move into Δ_i. The carried switch fragment shrinks to the live
  positions, the tenant and the handles (~2.7k cells), and fits one cut.
- **Theorem and trust:** unchanged (`SoundSpec ∨ HashCollision`, BLAKE2b only). Total overhead ≈ 20%
  if even links fuse chunks C+D at a 24k cap. At 16k everywhere, `gam` goes unfolded (≈ 15% more).
  So it's another reason for the 24k step-5 cap.
- **Owners:**
  - **Batch:** the Δ writer in K10-C, the folded-slice format, `fixLow_plus_val`, and the
    next-closing check;
  - **Prox:** the shape lemma, the settle-chunk kind, `claimAt` by value;
  - **Enc-SW:** shrink the fragment.

## 18. States equal up to the form view: `StateRelR` takes an equivalence (9 Nov 2026)

This comes from Prox's K12 finding and a Fable reading of `Compose`/`FirstChainRel`. Under section 17,
raw `c` lives in the Statement's rows (`GroupRow.c`, `kept[*].c`, `sampleRows`). Those are part of
`firstCore`, but they're never materialized in cells. So `unique` (strict equality) fails
**first-chain-wide**, from link 0's K10 closing on: it isn't K12-only.

- **`unique` is unused in Compose's proofs.** `prefix_of_chunksR`, `runs_of_chunksR`,
  `mainB_of_chunksR` and `ChunkSpec.toR` never call it; it's only built in instances. So weakening it is
  sound for free, and `mainB_of_chunksR` is unchanged.
- **The change:**
  - `StateRelR (S) (E : S → S → Prop := Eq)`, with `unique : Rel x s → Rel x s' → E s s' ∨
    HashCollision`. Likewise `LogSplit.inj`, `PartSplit.inj` and `Parting.inj` take `E`.
  - The first chain uses `SEquiv`: equal everywhere, except that stored forms agree up to Prox's
    `SameDeltaView` (`Lane/Prox/K12CoeffIndep.lean`).
  - The core type becomes `FirstCoreV`: the Statement, with each form as shape × entry values.
  - **`StoreOrder` on every stored form is a conjunct of `Rel`** (needed by `Form.fits`; re-established
    by `made_order`/`closing_order`).
- **Per-part duty:** each chunk kind that touches `c` proves its step respects the view: K10 closing
  (`delta_of_closing`), the switch's `switchLift`/G29, K12's settle/BASE/fold, and `fixLow`/`scale`/
  `plus`/`insertChoice` congruences (several already proved). This is its ordinary forward duty,
  stated on views.
- **4.7:** `start_exact : E s start → s = start`. There are no forms at the start, so `E` is `Eq`
  there. `ArmLemmaR` is unchanged, since `Runs` stays on raw states.
- **Theorem and trust: unchanged** (`SoundSpec ∨ Blake2bCollision`, BLAKE2b only). `E` is a
  definitional device inside lane relations. Section 14.1's "two states behind one cell state are
  equal" now reads "equal up to the form view".
- **Owners:**
  - **4.1:** the `E` parameter in `Contract/Compose.lean`, and the docstrings.
  - **4.4:** `E` in `Blob`/`LogSplitR`/`WholeCut`, plus `FirstCoreV`, `firstParting` up to `SEquiv`,
    and `StoreOrder` in `Rel`.
  - **Batch:** the K10 view projection.
  - **Enc-SW:** the switch projection.
  - **Prox:** the K12 parts.
  - **4.7:** `start_exact`.

**Correction to 17 and 18 (9 Nov, Prox K12-6S, `K12ShapeEntryObstruction.lean`).** The exact
tensor count of `c` depends on seed values (tensors present or omitted), so `shape (c at closing i) =
shapeRecipe plan i` is false as an exact equation. It is replaced by a **plan-derived validity invariant
`ShapeOk plan i (shape c)`**: every present tensor has the planned dimensions and order, and tensors may
be missing. Prox proves that `formFits`, `foldRowFits`, G28 and BASE's `formFits` are **decided by
`ShapeOk` plus the order invariant**. If any check also depends on the count (a bound, say), that goes into
`ShapeOk`. Still zero cells. **Contract 18's view:** `SEquiv`/`SameDeltaView` compare forms **after
normalizing omitted tensors as zero** (they contribute nothing to values), so states that differ only by
omitted tensors are view-equal. `formFits_of_shape` (K12-BV) uses the order-aware version.

**r2 (4.4, 9 Nov, after the Fable review; design only, nothing proved).**
- `FirstChainRelV` can't be instantiated: no relation fixes form values.
- **E becomes `ErasedEq s s' := eraseForms s = eraseForms s'`.** Every stored form is erased (16 field paths, `check` and `here` included), and `unique` is the plain log proof on the erased view.
- **`Rel` is `FirstRelW`: the strict cut on the erased view, plus `InvF` (order, plan-derived ShapeOk, row validity), plus `∃ hist`** behind blob handles and fragment cells, with the **tie** `∀ position, formVals = valueOf (slotOf position) hist`.
  - `valueOf`/`carriedOf` follow upstream on values only (`fixLow`, `insertChoice`, scale, Δ).
  - A frame copy's slot is its `frame.link`.
- **Why the tie can't be dropped.** With an erased-only `Rel`, one cell state stands for states where BASE accepts and states where it refuses, since BASE reads `c`'s values. And the values build up from link 0, so the tie is on every first-chain cut.
- **New in `Blob.lean`:** a witnessed-blob split (`WitSplit`, `PartSplitW`, `partRelW_unique`, `partRelW_read`, `StateRelR.withWit`).
- **Retired:** `FirstCoreV`, `SEquiv`, `fv`, `FirstChainRelV`.
- **To confirm:** `CoinBind` looks subsumed by the tie.
- **Open:** the 16 positions need a compiler check; K10/K12-internal cuts; chain 3's forms (F4).
- **r2b (after run 2; design only).** Block-boundary cuts get one fixed layout per chain (`Cut1/2/3` for arm B: front, record handle, hist handle, carry with a root log), shared by `CutRels` (`armRelR`) and run 2's digest form (`ArmCut b pub d r`). `PosInv` (round and root counts, `failed = none`, `ReqFit`, `WrittenGroups`) is a zero-cell conjunct. A mid-block cut's frame is the block-start digest. The frozen chain-1 hist rides through chains 2 and 3, which settles F4 for chain 1's forms. Open: chains 2/3's own forms, and the key and link arms.

## 19. FROZEN: the join interface (`LaneDuty`, SP1 style) and the value-law layer (4.4, 13 Nov 2026)

**Status: frozen.** Built in `draft/combined` b8341f4 (full build, no `sorry`,
standard axioms). Lanes build on the names below. Changing a field or a statement listed here needs approval and a
line in this section.

### 19.1 The join layer: `FlashVerify/Contract/LaneBnd.lean`, namespace `FlashVerify.Contract.JoinB`
One boundary record at every block cut (SP1's public-values record), set-once facts, one duty record per lane span,
composition proved once.

| Name | What it is (frozen) |
|---|---|
| `BFrame nP nO Q` | `ArmCut : ℕ → DigPred` (the one block-boundary cell layout, **4.4 fixes it**, §19.3), `Keep : Q.σ → Prop` (chain-wide conjuncts), `Init : PubIn → Q.σ → Prop` |
| `Fact Q` | `made used : ℕ`, `P : Q.σ → Prop`, `frame : ∀ k s s', made ≤ k → k < used → P s → Q.Segment k (k+1) s s' → P s'` |
| `Facts Q` | indexed family `ι`, `fact : ι → Fact Q`; `Facts.ofList`; `Facts.Inv Fs k s` = every fact with `made ≤ k ≤ used` holds |
| `Bnd B Fs k` | `fun pub d s => B.ArmCut k pub d s ∧ Fs.Inv k s ∧ B.Keep s` — **the one record, the same for every lane** |
| `Duty B Fs k k'` | `M`, `hM : 0 < M`, `Mid`, `Out`, `posAt` (`pos0`, `posM`, `mono`), `ens : Fin M → Ensemble`, `fwd` (each chunk sound for `ChunkFwd (dcut … i) (dcut … (i+1))`; entry cut `Bnd k`, exit cut `ArmCut k' ∧ Out`), `keeps` (Keep over the span), `makes` (only the facts with `k < made ≤ k' ≤ used`) |
| `Duty.sound` | a duty's span is `SpanSound B Fs k k' D.Acc` (proved) |
| `Span.comp`, `SpanSound.refl`, `SpanSound.fold` | SP1's compress, proved once for all `k k' k''` |
| `Front`, `FrontE`, `FrontSpec` | chunk 0 produces `Bnd k₀` from `Init` (owns every fact live at `k₀`) |
| `mainB`, `mainB_list`, `mainStatementB`, `mainStatementB_ofList` | front + fold + `harm` ⇒ `SoundSpec ∨ Blake2bCollision` / `MainStatementB`; `harm : Init pub s₀ → Bnd Q.len pub d s → Q.Runs s₀ s → SoundSpec pub ∨ Blake2bCollision` (arm ties' lemma; fix 1) |
| `DutyAt`, `Meets`, `ListAcc`, `Meets.sound` | the join table: a list of duties whose indices meet (equations of symbolic indices, checked by Lean) is one sound span |
| `Lens` (`LaneLens.lean`), `LensDown`, `LensFixes`, `WrapsStmt`, `LiftData`, `Duty.lift`, `Duty.lift_ens` | a lane's **local** duty lifted through its lens to the whole-run `Q` (wrapper chunks copy the frame handle) |
| `RecFixed`, `recFixed_of_lenses`, `Fact.ofRec` | a fact on a record no lane between `made` and `used` touches, framed by the lenses in between |
| `Join.Handover.factAt` / `.fact` / `.posInv_of_bnd` / `.made_of_liftB` / `.makes_of_out` | the K3 → K6 hand-off as one `Fact` |

**Built instance:** `FlashVerify/Lane/Lookup/K3DutyB.lean` (`k3DutyB`, `k3DutyLift`, `k3_k6_meets`): K3-C as a `Duty`.

**Superseded (don't build new work on them; adapters stay):** `Join.LaneDuty`, `Join.mainB_of_duties`, `BlockCut`/`ExitCut`,
`JoinFrame.PosInv` as the interface. `JoinB.Duty.ofLane` converts an old `LaneDuty`; `JoinB.bOf` an old `JoinFrame`.

### 19.2 What each lane owes (and nothing else) — revised 13 Nov after the Fable review
1. **A duty over its chain's block sequence `L_c`** (4.4 publishes `L_c` first: one position per block of the chain,
   step = `armStep` = round reads + path checks + `blockStep`, state = that chain's arm state). The lane's chunks and
   their `fwd`: entry/exit cuts at block boundaries are 4.4's `ArmCut` layout; **sub-block progress lives in the lane's
   own `Mid` predicates as zero-step cuts** (`posAt i = posAt (i+1)`; K2's `block_of_runs` shape: the local state keeps
   the block's start state, and the chunk that ends the block uses the lane's whole-step lemma). **Do not build a
   duty over your own `SeqSpec` frame** (its lens law fails for K3 `TS`, K10, K6 `readSeq`; `Duty.lift` can't lift
   sub-block cuts). Lanes' local sequences survive inside `Mid` and the whole-step lemma; chunk soundness proofs stay.
2. **The chain lens** `L_c → Q` is 4.4's (one per chain; `RunSt` is a product `FrontRec × ArmT × ArmL × ArmB`, the step
   chosen by position). Lanes don't write lenses.
3. **`makes`** for each fact whose `made` falls in its span, from its last chunk's `Out` (set-once: one maker per fact).
   Position-dependent conjuncts (round counter, ledger `next`/room) are a fact family `posFact k` with
   `made = used = k` (made by the duty whose span ends at `k`), not `Keep` and not extra `ArmCut` fields.
   **Wording aligned 13 Nov (4.4, approved): `failed = none` is NOT a posFact — it stays in `Keep` as §19.3 has
   it.** It holds from the start and refusing steps refuse rather than set it, so a posFact would duplicate the
   obligation at every position. `PosPart₁` keeps only the round counter as its position-dependent part.
4. **`keeps`** for `Keep` over its span (only conjuncts every `Q` step keeps).
5. Facts it reads come from its entry `Bnd k` only (`Fs.Inv k`). Mid-span reads are not part of the interface.
6. A zero-step duty makes no fact and changes nothing; zero-step kinds (K12 settle, re-splits) get an identity
   position in `Q` (4.4).

**Collision exits (fixes 1–3 of the review, applied in place 13 Nov, approved):** `ChunkFwd`, `ChunkProd`/`Front`,
`harm`, `WrapsStmt`, `LiftData.hin`/`hout` end in `∨ Blake2bCollision` (not `HashCollision`); old proofs adapt with
`HashCollision.toBlake2b`.

Rules (SP1 lessons): no per-lane `PosIn/PosOut` families and no extra join predicates; every fact names its maker by
`made` (a fact with no `makes` proof cannot be used); first/last conditions (`idOk`, `tokensFit`, `fin`'s
facts) live in `Front` and `harm`, never in a middle lane — **exception, aligned 13 Nov (4.4, approved):
`leafRoot0` and `leafAnswers0Eq` are REFUSALS at the `tl` boundary step, since `tl` is where the leaf pair is
written from its witness**; no bus or multiset across cuts; never evaluate the plan
(`made`/`used`/`start r` are symbolic terms; `decide` only on `Schedule.Ok`).

### 19.3 Still 4.4's (not frozen yet; the shapes above don't change when they land)
- The concrete `B.ArmCut` (the per-chain `Cut1/2/3` layout of value law r2b), the block-level `Q` and `RunSt` v2
  (`FlashVerify/Front/RunSt.lean`), `Keep` (the `PosInv₁` conjuncts: `RunEmpty`, `OwnFree`, `SampleFree`, `ReqFit`,
  `StoreOrderAll`, `WrittenGroups`, `failed = none`, the round counter), and the list of `Facts` with their makers.
- The generic frame wrapper behind `LiftData.wrap`/`hin`/`hout` (Layers, after the reset).

### 19.4 The value-law layer (frozen)
- **`FlashVerify/Serial/ValueLaw.lean`** (`FlashVerify.Serial.ValueLaw`): `LinkH` (χ, ε, γ, `pos : OnBytes.Positions`,
  `seeds : List E`, Δ, kept Δs; `pos`/`seeds` are exactly upstream's `Blk.closePositions : Blk (Positions × List E)`,
  `OnBytes/Iop/Ground.lean:877`), `CurH`, `Hist NL StageH` (`closedAt`, `close`), `FSlot`, `slotOf`, `ValOps`, `Parts`,
  `carriedOf`, `valueOf`, `Parts.RecipeLocal`, `carriedOf_congr`, `valueOf_close_keep`, `FormTie`, `OrderAll`, `InvF`,
  `StNoForms`, `NoFormsLaw` (`Hist := Unit`, `Tie := True`).
- **`FlashVerify/Serial/ValueLawRel.lean`**: `firstPartingE` (E = `ErasedEq`), **`FirstRelW`** with `firstRelW_rel_iff`,
  `_unique`, `_core`, `_inv`, `_hist`, `_vals`, `_read`, `_step`, `_step_id`, `_step_open`; `HistEnc`, `HistCell`,
  **`histWit`** (NL+2 blobs: links, door, stages), `Hist.setCur`, `Hist.setDoor`, the moves `histWit_{close,setCur,setDoor}_move`
  and `firstRelW_step_{close,setCur,setDoor}`; `formTie_mono`/`_same`/`_mono_new`, `orderAll_mono`, `ShapeOkAll`,
  `shapeOkAll_mono`, `invF_iff`, `invF_same`.
- **`FlashVerify/Contract/BlobW.lean`**: `WitSplit` (`Pins`, `pins_unique`, `handles`, `handleC`, `handle`, `_open`,
  `_inj`, `_unique`), `PartSplitW`, `partRelW` (`_unique`, `_read`), `StateRelR.ofPartsW`, `StateRelR.withWit`,
  **`StateRelR.withWitH`** (one handle; `_wit_unique`, `_read`), `PartSplit.toW`.
- **`FlashVerify/Serial/NoFormsC12.lean`** and `NoFormsSteps.lean`: `RowsFree`, `RunEmpty`, `SampleFree`, `OwnFree`,
  `RowsRun`, `Keeps`, `noForms_firstOfS` (chains 2/3 hold no forms), the step-keeping lemmas.
- **Allowed additive change:** if Batch's `recipeV` needs the sample rows' `SampleSeed {z, beta}` (`Iop/Send.lean:76`),
  it adds one field `sample : List SampleSeed := []` to `LinkH`/`CurH` (and the `histWit` cell); nothing else changes.
- **Not frozen:** `carriedOf_linear` (needs the statement decision "what settle computes", Batch); the lane-owned `FormTie`
  moves (close/door: Batch; switch/sample: Enc-SW; stages/BASE: Prox) keep their owners and use the names above.
