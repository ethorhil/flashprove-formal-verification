import FlashVerify.Contract.State
import FlashVerify.Transcript.Rounds
import FlashVerify.Merkle.GridRowT
import FlashVerify.Merkle.ForestMatch
import FlashVerify.Tables.JoinedAt
import FlashVerify.Tables.TokenClaim

/-!
# Step 4.1 contract, part 4: the channel catalogue (docs/contract.md section 4)

Every channel of the main ensemble, with its message cells and its **guarantee** (what a puller may
assume about a message; what a pusher must prove: CLean derives a push's `Requirements` from the
same predicate, `Channel.toRaw`). No `True` placeholders. Two families:

* **Functional facts** (demand mode: a chip pushes one row per distinct fact, consumers pull): the
  message holds inputs and outputs and the guarantee says "the outputs are FlashProve's function of
  the inputs". Hash facts (`vertex`, `blake2b_g`, `blake2b_f`, leaf), one transcript round
  (`roundChannel`), a Merkle forest (`forestChannel`), a K3 place's table value
  (`placeChannel`), a token-indexed claim (`tokenChannel`).
* **Sequence channels** (`seqChannel`): the carried sequences of `Contract.State`. A message is
  `(k, x, xEnd)`; its guarantee is `Completes k x xEnd`: *from the carried value `x` at position
  `k`, the sequence can be completed to the end value `xEnd`.* Rows at position `k` pull
  `(k + 1, x', xEnd)` and push `(k, x, xEnd)`; the verifier (or a parent row) pulls `(0, x₀, xEnd)`
  and tests `xEnd`. Guarantees are existential over the *rest* of the proof, which is why no
  global uniqueness argument is needed (`Contract.Chunking`).

The model digest boundary and the request boundary (two more sequence-like facts whose carried
value is the eight model results, resp. the four request results) are in `Contract.Boundary`.
-/

namespace FlashVerify.Contract

open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)
open FlashVerify.Transcript.Call (wordsBA)

/-! ## 1. Sequence channels -/

/-- A sequence message: the position, the carried cells, the end cells. -/
abbrev SeqMsg (C : TypeMap) : TypeMap := ProvablePair field (ProvablePair C C)

/-- **The sequence channel** of a carried sequence `Q` whose values are carried by the cells `R`.
Guarantee of `(k, x, xEnd)`: from `R.abs x` at position `k` the sequence completes to `R.abs xEnd`.
One channel per sequence (chain arm, chunked block, claim phase); the name tells them apart. -/
def seqChannel (Q : SeqSpec) (R : StateRel Q.σ) (name : String) :
    Channel (F P) (SeqMsg R.Cells) where
  name := name
  Guarantees m _ := Q.Completes m.1.val (R.abs m.2.1) (R.abs m.2.2)

/-! ## 2. The transcript: one round, and the chain starts (functional facts)

**What the executable replays** (4.0, `Transcript.TieRide.chainBX_whole`; OnBytes/Maker/Whole.lean:132):
the *whole file's* three chains as one line, `front query | chain 1 | joining query | chain 2 |
seam query | chain 3`, at tag `.onl` (proof file; `.test` for the key file) under the executable
family `famFQ` at `Fmt.oracle`. Each round inside a chain is one `Chain.queryW` at `formatHash`
(`roundChannel`); the chain *starts* are three further hash queries whose spellings are the
family's (`startChannel`: the front query gives chain 1's first value from the codes, the request
part and the front roots; the joining query and the `.f4` query give chain 2's from the first
chain's end and the request root; the seam query gives chain 3's from the two seals). The link
file is one chain (`stagesWL`, tag `.link`). -/

/-- One round of the Fiat-Shamir chain as a fact: the chain in (`lab`, `r`, `rho`), the message
words and the nonce, the chain value out, and what the round drew. `n`: the message's words;
`e`: the round's plan entry (counts of the draws); `sealed`: whether its kind seals. -/
structure RoundMsg (n : ℕ) (e : Fmt.Entry) (sealed : Bool) (F : Type) where
  lab : F
  r : F
  rho : Vector (Word F) 4
  msg : Vector (Word F) n
  nonce : Word F
  next : Vector (Word F) 4
  drawn : DrawnCells e sealed F
deriving ProvableStruct

/-- **Round guarantee.** FlashProve's `Chain.queryW` at `formatHash` (what `Fmt.step` calls, and
what `Transcript.TieExec` ties to the executable's `chainBX`) succeeds on these inputs — so the
proof-of-work test passed — gives this next value, and the round's draws are `Fmt.drawRound` on the
row of its verifier blocks. `k`: the kind of the round's name (`Fmt.kindOf`); `w`: its work bits;
`K`: its calls, `(wordsAtMost e k + 3) / 4`. -/
def RoundOK {n : ℕ} {e : Fmt.Entry} {sealed : Bool} (k : Fmt.Kind) (w K : ℕ)
    (m : RoundMsg n e sealed (F P)) : Prop :=
  ∃ blocks : Array ByteArray,
    Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨m.lab.val, wordsBA (m.rho.toList.map wordOf), m.r.val⟩
        (wordsBA (m.msg.toList.map wordOf)) k w (wordOf m.nonce).toNat K =
      some (⟨m.lab.val, wordsBA (m.next.toList.map wordOf), m.r.val + 1⟩, blocks) ∧
    drawnOf m.drawn = Fmt.drawRound .two e k (Fmt.rowOf blocks)

/-- The round channel of a round shape. Pushed by the transcript chip (`Transcript.Query`, the
draw gadgets); pulled by the block rows that consume the round. -/
def roundChannel (n : ℕ) (e : Fmt.Entry) (sealed : Bool) (k : Fmt.Kind) (w K : ℕ) :
    Channel (F P) (RoundMsg n e sealed) where
  name := "round:" ++ e.name
  Guarantees m _ := RoundOK k w K m

/-- A chain start: the digests the start query hashes (codes, roots, seals, plain-part digests, as
the chain's start needs them) and the chain's first value. -/
structure StartMsg (m : ℕ) (F : Type) where
  parts : Vector (Digest32 F) m
  rho : Vector (Word F) 4
deriving ProvableStruct

/-- **Start guarantee.** The first chain value is `Fmt.oracle` at the start query's bytes, spelled
by `spell` from the parts. `spell` is the family's spelling of that query (`famFQ_reads`,
upstream `cutAll`/`StringsList`), one per chain start of each file: 4.3 defines them
(`Ledger.StartSpells`). -/
def StartOK {m : ℕ} (spell : List ByteArray → ByteArray) (x : StartMsg m (F P)) : Prop :=
  wordsBA (x.rho.toList.map wordOf) = _root_.Fmt.oracle (spell (x.parts.toList.map digestOf))

def startChannel (m : ℕ) (name : String) (spell : List ByteArray → ByteArray) :
    Channel (F P) (StartMsg m) where
  name := "start:" ++ name
  Guarantees x _ := StartOK spell x

/-! ## 3. Merkle forests (functional facts) -/

/-- The forest opening **with the paths**: the step-3 message `OMsgFT N a T` (configuration digest,
`N` slots' position bits, `N` leaf digests, `T` roots) plus each slot's path, `d` digests, the
leaf's sibling first (the parsed proof's `Row.path`). 4.0 found that the executable reads the
sibling digests off the proof's paths (`Forest.reads`), so the grid's lone sibling cells must be
tied to them; the paths therefore belong in the message. -/
structure OMsgP (N a T d : ℕ) (F : Type) where
  base : Merkle.GridRowT.OMsgFT N a T F
  paths : ProvableVector (ProvableVector (fields 32) d) N F
deriving ProvableStruct

/-- The slots' (position, path) list, as `Merkle.PathsOK` reads it. -/
def slotPaths {N a T d : ℕ} (m : OMsgP N a T d (F P)) : List (ℕ × List ByteArray) :=
  List.ofFn fun k : Fin N => (Merkle.GridRow.posN m.base.b[k], m.paths[k].toList.map digestOf)

/-- **Forest guarantee with paths** (`ForestGTV` + `PathsOK`): some node valuation `V` of the grid
walks from the leaf digests to the roots under FlashProve's vertex hash (sorted positions below
`T · 2^d`), and at every level each lone sibling cell is the path digest of the first slot at its
place. With `Merkle.reads_of_paths` this gives `Fo.reads = sibVals …`, the `reads` field of
`GridRowT.ForestMatch`, and with `ForestMatch.Exec.soundness_runForest_famFQ_reads` the
executable's `runForests Fs (readsF Fs)` at its hash family. -/
def ForestGTP {N a T : ℕ} (d : ℕ) (m : OMsgP N a T d (F P)) : Prop :=
  ∃ V : ℕ → ℕ → ByteArray, Merkle.GridRowT.ForestGTV d m.base V ∧
    Merkle.PathsOK (fun e i => V (e + (a - d)) i) d (slotPaths m)

/-- **The forest channel.** Pushed by the forest grid (a sorted-neighbour layout may replace
today's `GridRow.LRowN` level rows; the message and the guarantee stay); pulled by the block rows
that read the opened columns, with the roots from the chain carry and the positions from the
round's draws. -/
def forestChannelP (N a T d : ℕ) : Channel (F P) (OMsgP N a T d) where
  name := "openP"
  Guarantees m _ := ForestGTP d m

/-- The step-3 opening without paths (`Merkle.GridRowT.openChannelFT`, guarantee `ForestGT`): kept
for the existing grid proofs; `forestGT_iff` relates it to `ForestGTV`. Not the main ensemble's
channel. -/
abbrev forestChannel (N a T d : ℕ) : Channel (F P) (Merkle.GridRowT.OMsgFT N a T) :=
  Merkle.GridRowT.openChannelFT N a T d

/-! ## 4. Tables and token reads (functional facts; exist as circuits) -/

/-- **A K3 place's table value**: `Tables.Join.PlaceAt`'s input (the row point `u`, the call point
`zc`, the shift `theta`) and its output, with guarantee `placeSpec`: the output is FlashProve's
`joinedTableAt` of the calls' `tableAt` values (`Tables.Join.placeAt_of_spec`). -/
def placeChannel (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → Tables.Join.CallDesc kT) :
    Channel (F P) (ProvablePair (Tables.Join.PIn kT cK) Ext) where
  name := "place"
  Guarantees m _ := Tables.Join.placeSpec kT cK NC desc m.1 m.2

/-- **A token-indexed claim**: `Tables.Tok.TokenClaim`'s input (the position point, the token
point, the tokens) and output, with guarantee `claimSpec`: every token is below `V` and the output
is the eq-weighted sum FlashProve's `claimE` computes (`Tables.Real.tokenClaim_eq_claimE`). -/
def tokenChannel (lt nb V : ℕ) :
    Channel (F P) (ProvablePair (Tables.Tok.ClaimIn lt nb (2 ^ lt)) Ext) where
  name := "tokenClaim"
  Guarantees m _ := Tables.Tok.claimSpec lt nb V m.1 m.2

/-! ## 5. Hash facts (exist)

* `Slice.vertexChannel` / the narrow vertex ensemble: `(cfg, l, r, d)` with `VertexOK`: `d` is
  `Fmt.vertexW (HO Fmt.oracle) cfg l r` (FlashVerify/Slice/Ensemble.lean, Narrow/Vertex.lean).
* `Narrow.gChannel` (`blake2b_g`, `GOK`) and the `blake2b_f` chip (`fRow`): one G call, one
  compression, against FlashProve's `Run.Blake2b.G`/`compress` (Narrow/GChip.lean, FChip.lean).
* Leaf hashes: `Leaf.circuit` = `Merkle.leafHash` (Leaf/Hash.lean), as a channel in the forest
  grid's slot row.
* Lookup tables `bytes`, `byte_xor` (CLean's).
These are cited, not restated: their guarantees are the specs already proved. -/

/-! ## 6. What a channel's message may not be

Rules for every channel of the main ensemble (trust-model.md):
* a guarantee is a statement about FlashProve's definitions or `Contract.SeqSpec.Completes`;
  never `True`, never "this cell is a witness";
* a functional fact's inputs are the puller's own cells (so binding is by construction);
* a sequence message carries the end value, so that the end tests (`ArmEnds`, the twelve results)
  are applied where the value is pulled, not assumed where it is pushed;
* the verifier only pulls (CLean's `Ensemble.soundness_of_tableSoundness_and_specConsistency`
  needs an empty requirements list on the verifier). -/

end FlashVerify.Contract
