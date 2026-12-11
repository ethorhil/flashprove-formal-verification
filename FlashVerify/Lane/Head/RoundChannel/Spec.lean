import FlashVerify.Contract.Channels
import FlashVerify.Contract.Blob
import FlashVerify.Compose.Laws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-1, stage 1: the round-channel and forest-channel gadgets at the chunk level (the spec)

Card RC-1 (lead, step4-status.md 3de322c; Head lane). Every chunk kind that runs an upstream block
must show `Block.step`'s two tests before `decide` (Johnson/Desc/Block.lean:296):

* **`roundsFit b.rounds rs`**: each round view has the items its entry cuts (no roots), the
  entry's draw counts, positions below `2 ^ logN`, trits in {-1, 0, 1} and non-zero marked
  elements (**view shape, draw counts, position ranges**);
* **the column match**: the columns handed are, in key, position and width, those the rounds read
  (`groupsOf`), all of them (**CS openings by position**).

and it must get the views and columns from the transcript and the forests, which is Chunking §3
items 1–2 (`Contract/Chunking.lean`): one `roundChannel` fact per round, chained by the carry's
`rho` and counter; one `forestChannelP` fact per (round, tree) opened, at the round's drawn
positions and the carry's roots. This file names all of it. **Defs and propositions only**:
every soundness fact is a `def …Fact : Prop` or a structure field; stage 2 proves the facts
(`theorem fitsCons : FitsConsFact`, …, in `RoundChannel/Facts.lean`) and builds the two gadgets.

Generic: nothing here is K12's. The hash of cut state is a parameter (`CutHashI`, §7); the
protocol's own hashes (`Fmt.formatHash` for the transcript and the leaves, the vertex hash inside
`ForestGTP`) are FlashProve's and fixed.

## Names (stable; docs/lanes/head/RC-1-spec.md says how a chunk kind uses them)

1. **The block's reads** (value level, what Prox's parts cite): `colShape`, `wantCols`, `Fits`,
   `ColsMatch`, `StepReady`, `groupedCols`; facts `StepOfReadyFact` (Prox's K12-8 T3),
   `ReadyOfStepFact`, `FitsAppendFact`, `ColsMatchAppendFact`.
2. **One round's view**: `KindOf`, `msgWords`, `sealedOf`, `callsOf`, `RoundMsgOf`,
   `roundChannelOf`, `RoundOKOf`, `ItemsCut`, `Spelled`, `viewOf`, `DrawsCounted`, `FitsOne`,
   `ViewShape`; facts `FitsConsFact`, `ViewShapeFact`, `DrawCountsFact`, `FitOneFact`.
3. **The round channel at the chunk** (chain carry): `CarryC`, `CarryC.Holds`, `rootsOf`,
   `readRound`, `readRounds`, `Linked`, `nextCarry`, `ReadSpec`; facts `ReadOfSpecFact`,
   `FitsOfReadFact`; gadget **`RoundReader`**.
4. **Positions and the column match**: `readPositions`, `treeWant`, `roundGroups`, `SlotsOK`,
   `RangeMatch`, `ColumnAt`; facts `GroupsConsFact`, `TreeMatchFact`, `SlotsSplitFact`,
   `RangeAppendFact`, `RangeWholeFact`, `GroupNodupFact`, `GroupedFact`, `ColumnAtFact`.
5. **The forest channel at the chunk**: `OpenMsgOf`, `openChannelOf`, `rootOf`, `TreeOpened`;
   facts `OpenedIdxFact`, `OpenedLeafFact`; gadget **`TreeReader`**.
   5b. **Stored reads** (added in stage 2a, Prox's Q6): `storedWant`, `StoredRead`; facts
   `StoredMatchFact`, `StoredIdxFact`, `StoredGroupsFact`.
6. **A block's reads together**: `BlockReads`; fact `ReadyOfReadsFact`.
7. **Cut state** (hash as a parameter): `CarryCut`, `CarryCut.Holds`, `CarryCut.toC`,
   `carryBlob`, `carryHandle`; fact `CarryCutUniqueFact`.
-/

namespace FlashVerify.Lane.Head.RoundChannel

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.Transcript.Call (wordsBA)
open VerifiableInference.Desc (Block OpenedColumn roundsFit groupsOf regroup noDigest itemOf
  drawsMarkedNonzeroHaveNonzeroWords)

/-! ## 1. The block's reads at the value level

`Block.step ft b s rs cols` = `roundsFit b.rounds rs` ∧ (the first `want` columns match `want`) ∧
`decide s (rs.map noDigest) (regroup … got)`. `Contract.blockStep` asks that *all* columns handed
are taken, so the match below is on the whole list. -/

/-- A column's key, position and width: what `Block.step` compares. -/
def colShape (c : OpenedColumn) : ℕ × ℕ × ℕ := (c.1, c.2.1, c.2.2.length)

/-- What the rounds `ds`, at the views `rs`, are owed: key, position and width of every column,
group after group (`Block.step`'s `want`). `ft`: the chain's first own tree. -/
def wantCols (ft : ℕ) (ds : List Fmt.DeclaredRound) (rs : List Fmt.RoundView) :
    List (ℕ × ℕ × ℕ) :=
  (groupsOf ft ds (rs.map (·.drawn))).flatMap id

/-- **`roundsFit` as a proposition**: view shape, draw counts, position ranges (§2 splits it). -/
def Fits (ds : List Fmt.DeclaredRound) (rs : List Fmt.RoundView) : Prop := roundsFit ds rs = true

/-- **The column match**: the columns are, in key, position and width, exactly those owed. -/
def ColsMatch (ft : ℕ) (ds : List Fmt.DeclaredRound) (rs : List Fmt.RoundView)
    (cols : List OpenedColumn) : Prop :=
  cols.map colShape = wantCols ft ds rs

/-- **Both tests before `decide`**, at a block witness `w = (views, columns)`. -/
def StepReady (ft : ℕ) (ds : List Fmt.DeclaredRound) (w : Compose.BWit) : Prop :=
  Fits ds w.1 ∧ ColsMatch ft ds w.1 w.2

/-- The column groups `decide` is handed: one per stored part, then per tree, of each round,
each column as (position, words) (`Block.step`'s `regroup`). -/
def groupedCols (ft : ℕ) (ds : List Fmt.DeclaredRound) (rs : List Fmt.RoundView)
    (cols : List OpenedColumn) : List (List (ℕ × List UInt64)) :=
  regroup ((groupsOf ft ds (rs.map (·.drawn))).map (·.length)) cols

/-- **Fact (= Prox's K12-8 T3).** Ready, and `decide` accepts at the views without digest and the
grouped columns: the block's step succeeds and takes every column. -/
def StepOfReadyFact : Prop :=
  ∀ {S Cl : Type} (ft : ℕ) (b : Block S Cl) (s s' : S) (w : Compose.BWit),
    StepReady ft b.rounds w →
    b.decide s (w.1.map noDigest) (groupedCols ft b.rounds w.1 w.2) = .ok s' →
    blockStep ft b s w = some s'

/-- **Fact.** The converse: a step that takes every column was ready, and `decide` accepted. -/
def ReadyOfStepFact : Prop :=
  ∀ {S Cl : Type} (ft : ℕ) (b : Block S Cl) (s s' : S) (w : Compose.BWit),
    blockStep ft b s w = some s' →
    StepReady ft b.rounds w ∧
      b.decide s (w.1.map noDigest) (groupedCols ft b.rounds w.1 w.2) = .ok s'

/-- **Fact.** `roundsFit` splits at a round boundary (for `Block.andThen`, Prox's L2). -/
def FitsAppendFact : Prop :=
  ∀ (ds₁ ds₂ : List Fmt.DeclaredRound) (rs₁ rs₂ : List Fmt.RoundView),
    rs₁.length = ds₁.length → (Fits (ds₁ ++ ds₂) (rs₁ ++ rs₂) ↔ Fits ds₁ rs₁ ∧ Fits ds₂ rs₂)

/-- **Fact.** The column match glues at a round boundary. -/
def ColsMatchAppendFact : Prop :=
  ∀ (ft : ℕ) (ds₁ ds₂ : List Fmt.DeclaredRound) (rs₁ rs₂ : List Fmt.RoundView)
    (c₁ c₂ : List OpenedColumn),
    rs₁.length = ds₁.length → ColsMatch ft ds₁ rs₁ c₁ → ColsMatch ft ds₂ rs₂ c₂ →
      ColsMatch ft (ds₁ ++ ds₂) (rs₁ ++ rs₂) (c₁ ++ c₂)

/-! ## 2. One round: view shape, draw counts, position ranges

A round of entry `d.entry` and kind `k` (`Fmt.kindOf` of its name) is one `Contract.roundChannel`
message (`RoundMsg n e sealed`): label, counter, chain value in; message words; nonce; chain value
out; drawn cells. Its guarantee `RoundOK` is FlashProve's `Chain.queryW` at `formatHash` and
`drawnOf drawn = Fmt.drawRound .two e k (rowOf blocks)`. The view a block sees is the round's
items without roots (`roundViewOf`) and the drawn values. -/

/-- The round's kind, by its name (a round whose name the format does not know has none). -/
def KindOf (d : Fmt.DeclaredRound) (k : Fmt.Kind) : Prop := Fmt.kindOf d.entry.name = some k

/-- The message's words (every item is 8, 24 or 32 bytes, so `msg` is a multiple of 8). -/
def msgWords (d : Fmt.DeclaredRound) : ℕ := d.entry.msg / 8

/-- Whether the round's kind seals (its drawn cells then hold the digest). -/
def sealedOf (d : Fmt.DeclaredRound) : Bool := decide (Fmt.kindOf d.entry.name = some .sealed)

/-- The round's calls: `(wordsAtMost e k + 3) / 4`, as upstream's `step` hands `queryW`
(Fmt/Rules8.lean:443). -/
def callsOf (d : Fmt.DeclaredRound) (k : Fmt.Kind) : ℕ := (Fmt.wordsAtMost d.entry k + 3) / 4

/-- **The round channel's message for the declared round `d`.** -/
abbrev RoundMsgOf (d : Fmt.DeclaredRound) : TypeMap := RoundMsg (msgWords d) d.entry (sealedOf d)

/-- **The round channel for `d` at kind `k`** (the contract's `roundChannel` at `d`'s numbers;
pushed by `Pilot.RoundFactD`-style rows, pulled by the chunk's `RoundReader`). -/
def roundChannelOf (d : Fmt.DeclaredRound) (k : Fmt.Kind) : Channel (F P) (RoundMsgOf d) :=
  roundChannel (msgWords d) d.entry (sealedOf d) k d.entry.work (callsOf d k)

/-- The round channel's guarantee at `d`'s numbers. -/
def RoundOKOf (d : Fmt.DeclaredRound) (k : Fmt.Kind) (m : RoundMsgOf d (F P)) : Prop :=
  RoundOK k d.entry.work (callsOf d k) m

/-- The items are of the kinds the entry cuts (roots included), in order. -/
def ItemsCut (d : Fmt.DeclaredRound) (vals : List Fmt.ItemValue) : Prop :=
  vals.map itemOf = d.items

/-- The message words spell the items (`Fmt.spellGot`, roots included). -/
def Spelled {d : Fmt.DeclaredRound} (vals : List Fmt.ItemValue) (m : RoundMsgOf d (F P)) : Prop :=
  messageBytesOf vals = wordsBA (m.msg.toList.map wordOf)

/-- **The round's view**: the items without roots, and the drawn cells' values. -/
def viewOf {d : Fmt.DeclaredRound} (vals : List Fmt.ItemValue) (m : RoundMsgOf d (F P)) :
    Fmt.RoundView :=
  roundViewOf vals (drawnOf m.drawn)

/-- Plan side: no more non-zero elements than elements (`Fmt.Entry.fits` has it for every kind
that draws them). Checked per instance by `decide`. -/
def DrawsCounted (d : Fmt.DeclaredRound) : Prop := d.entry.drawNZ ≤ d.entry.drawE

/-- `roundsFit` at one round. -/
def FitsOne (d : Fmt.DeclaredRound) (r : Fmt.RoundView) : Prop := roundsFit [d] [r] = true

/-- **`roundsFit` at one round, by its parts** (what a part's view bindings read off). -/
structure ViewShape (d : Fmt.DeclaredRound) (r : Fmt.RoundView) : Prop where
  /-- view shape: the items the entry cuts, without roots -/
  items : r.vals.map itemOf = d.items.filter (· != Fmt.Item.root)
  /-- draw counts -/
  elems : r.drawn.elems.length = d.entry.drawE
  poss : r.drawn.poss.length = d.entry.poss
  trits : r.drawn.trits.length = d.entry.trits
  /-- position range: every drawn position is below `2 ^ logN` -/
  inRange : ∀ p ∈ r.drawn.poss, p < 2 ^ d.entry.logN
  tritVals : ∀ t ∈ r.drawn.trits, t = -1 ∨ t = 0 ∨ t = 1
  nonzero : drawsMarkedNonzeroHaveNonzeroWords d r = true

/-- **Fact.** `roundsFit` is the conjunction over the rounds. -/
def FitsConsFact : Prop :=
  ∀ (d : Fmt.DeclaredRound) (ds : List Fmt.DeclaredRound) (r : Fmt.RoundView)
    (rs : List Fmt.RoundView), Fits (d :: ds) (r :: rs) ↔ FitsOne d r ∧ Fits ds rs

/-- **Fact.** One round fits just if its parts hold. -/
def ViewShapeFact : Prop := ∀ (d : Fmt.DeclaredRound) (r : Fmt.RoundView), FitsOne d r ↔ ViewShape d r

/-- **Fact (draw counts by construction).** Drawn cells have the entry's counts. -/
def DrawCountsFact : Prop :=
  ∀ (e : Fmt.Entry) (sealed : Bool) (c : DrawnCells e sealed (F P)),
    (drawnOf c).elems.length = e.drawE ∧ (drawnOf c).poss.length = e.poss ∧
      (drawnOf c).trits.length = e.trits

/-- **Fact (`roundsFit` from the round channel).** A pulled round fact, items of the entry's cut
and a counted plan entry: the round's view fits. -/
def FitOneFact : Prop :=
  ∀ (d : Fmt.DeclaredRound) (k : Fmt.Kind) (m : RoundMsgOf d (F P)) (vals : List Fmt.ItemValue),
    KindOf d k → RoundOKOf d k m → ItemsCut d vals → DrawsCounted d → FitsOne d (viewOf vals m)

/-! ## 3. The round channel at the chunk: the chain carry

The carry's chain value and counter live in the chunk's carried cells (`CarryC`); the chain's label
is a constant of the chain. A round reader pulls the round fact at the carry and gives the carry
after it: Chunking §3 item 1. `readRound`/`readRounds` are that step at the value level (FlashProve's
`queryW`, then the view), the form 4.3's arm step (`Ledger.ArmIsFold`) is to use. -/

/-- **The chain carry's cells at a chunk**: the counter (rounds done) and the chain value. -/
structure CarryC (F : Type) where
  r : F
  rho : Vector (Word F) 4
deriving ProvableStruct

/-- The cells stand for the carry's chain value and round count. -/
def CarryC.Holds (x : CarryC (F P)) (c : ChainCarry) : Prop :=
  c.rho = wordsBA (x.rho.toList.map wordOf) ∧ c.round = x.r.val

/-- The roots among a message's items, in order (they go to the carry's `roots`). -/
def rootsOf (vals : List Fmt.ItemValue) : List ByteArray :=
  vals.filterMap fun v => match v with
    | .root dg => some dg
    | _ => none

/-- **One round read at the value level**: the round's kind, the items of its cut, FlashProve's
chain query at the carry (`lab`, `rho`, `round`) with the items' bytes and the nonce, the view
(items without roots, `Fmt.drawRound` on the query's blocks), and the carry after (chain value and
round from the query, the round's roots appended). -/
def readRound (lab : ℕ) (c : ChainCarry) (d : Fmt.DeclaredRound)
    (w : List Fmt.ItemValue × ℕ) : Option (Fmt.RoundView × ChainCarry) :=
  match Fmt.kindOf d.entry.name with
  | none => none
  | some k =>
    if w.1.map itemOf = d.items then
      match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, c.rho, c.round⟩ (messageBytesOf w.1) k
          d.entry.work w.2 (callsOf d k) with
      | none => none
      | some (ch, blocks) =>
        some (roundViewOf w.1 (Fmt.drawRound .two d.entry k (Fmt.rowOf blocks)),
          { c with rho := ch.rho, round := ch.round, roots := c.roots ++ rootsOf w.1 })
    else none

/-- **The rounds of a block read in order**, each from the carry the last left. -/
def readRounds (lab : ℕ) : ChainCarry → List Fmt.DeclaredRound → List (List Fmt.ItemValue × ℕ) →
    Option (List Fmt.RoundView × ChainCarry)
  | c, [], [] => some ([], c)
  | c, d :: ds, w :: ws =>
    (readRound lab c d w).bind fun x =>
      (readRounds lab x.2 ds ws).map fun y => (x.1 :: y.1, y.2)
  | _, _, _ => none

/-- The pulled message is at the carry: the chain's label, the carry's counter and chain value. -/
def Linked (lab : ℕ) {d : Fmt.DeclaredRound} (x : CarryC (F P)) (m : RoundMsgOf d (F P)) : Prop :=
  m.lab.val = lab ∧ m.r = x.r ∧ m.rho = x.rho

/-- The carry after the round: counter + 1, the message's next chain value. -/
def nextCarry {d : Fmt.DeclaredRound} (m : RoundMsgOf d (F P)) : CarryC (F P) := ⟨m.r + 1, m.next⟩

/-- **The round reader's spec** (cells): the pulled fact holds, at the carry, for items of the
entry's cut spelled by the message words; the carry out is `nextCarry`; the counter does not wrap
(the gadget shows `r + 1 ≠ 0` by an inverse cell, as `Pilot.RoundFactD`). -/
structure ReadSpec (lab : ℕ) (d : Fmt.DeclaredRound) (k : Fmt.Kind) (x : CarryC (F P))
    (m : RoundMsgOf d (F P)) (vals : List Fmt.ItemValue) (x' : CarryC (F P)) : Prop where
  ok : RoundOKOf d k m
  kind : KindOf d k
  linked : Linked lab x m
  cut : ItemsCut d vals
  spelled : Spelled vals m
  next : x' = nextCarry m
  noWrap : x.r + 1 ≠ 0

/-- **Fact (the reader is the value-level read).** A reader's spec at cells standing for the carry
`c`: `readRound` succeeds with the round's view and a carry the out-cells stand for, the roots
appended, the work flag kept. -/
def ReadOfSpecFact : Prop :=
  ∀ (lab : ℕ) (d : Fmt.DeclaredRound) (k : Fmt.Kind) (x : CarryC (F P)) (m : RoundMsgOf d (F P))
    (vals : List Fmt.ItemValue) (x' : CarryC (F P)) (c : ChainCarry),
    ReadSpec lab d k x m vals x' → x.Holds c →
    ∃ c' : ChainCarry, readRound lab c d (vals, (wordOf m.nonce).toNat) = some (viewOf vals m, c') ∧
      x'.Holds c' ∧ c'.roots = c.roots ++ rootsOf vals ∧ c'.work = c.work

/-- **Fact (`roundsFit` from the reads).** Rounds read in order fit, if the plan counts its draws. -/
def FitsOfReadFact : Prop :=
  ∀ (lab : ℕ) (c c' : ChainCarry) (ds : List Fmt.DeclaredRound)
    (ws : List (List Fmt.ItemValue × ℕ)) (rs : List Fmt.RoundView),
    readRounds lab c ds ws = some (rs, c') → (∀ d ∈ ds, DrawsCounted d) → Fits ds rs

/-- **The round-reader gadget** for declared round `d` of kind `k` on the chain labelled `lab`. It
pulls one `roundChannelOf d k` fact at the carry cells and gives the next carry cells; the round's
item cells and drawn cells stay in its input for the block gadget to read (layout free: `In` and
the meaning functions). Stage 2 builds it (one instance per round shape; a VM step row per round
where a part has many rounds of one shape, e.g. K12's folds). -/
structure RoundReader (lab : ℕ) (d : Fmt.DeclaredRound) (k : Fmt.Kind) where
  In : TypeMap
  [instIn : ProvableType In]
  /-- the carry cells in -/
  carryIn : In (F P) → CarryC (F P)
  /-- the pulled message (its cells are the gadget's own) -/
  msgOf : In (F P) → RoundMsgOf d (F P)
  /-- what the round's item cells mean -/
  valsOf : In (F P) → List Fmt.ItemValue
  circuit : GeneralFormalCircuit (F P) In CarryC
  assume : ∀ i data, circuit.Assumptions i data
  sound : ∀ (i : In (F P)) (x' : CarryC (F P)) (data : ProverData (F P)),
    circuit.Spec i x' data → ReadSpec lab d k (carryIn i) (msgOf i) (valsOf i) x'

attribute [instance] RoundReader.instIn

/-! ## 4. Positions and the column match (CS openings by position)

A round reads, from each tree it opens, the positions `listOf (poss mod 2 ^ a)`: the drawn
positions' set, increasing (`groupsOf`). The chunk lays a tree's columns in **slots**, one per
drawn position (`d.entry.poss` of them, a fixed count), sorted with repeats; a slot's `present`
flag marks the first slot of each position. Then the present slots are the read list
(`TreeMatchFact`, from `Merkle.listOf_eq_of_mem`), and `decide`'s group lookup at a position finds
that slot's words (`ColumnAt`). A Merkle opening split by position (contract 16.2 rule 0) cuts the
slot list: `SlotsSplitFact`, `RangeMatch`. -/

/-- The positions a round reads from a tree of depth `a`. -/
def readPositions (a : ℕ) (dr : Fmt.Drawn) : List ℕ := Fmt.listOf (dr.poss.map (· % 2 ^ a))

/-- What one opened tree of a round is owed: key (tree number less `ft`), position, width. -/
def treeWant (ft : ℕ) (o : Fmt.Shape × Fmt.TreeSource) (dr : Fmt.Drawn) : List (ℕ × ℕ × ℕ) :=
  (readPositions o.1.a dr).map fun x => (o.1.tree - ft, x, o.1.W)

/-- One round's groups, as `groupsOf` lays them: stored parts, then opened trees. -/
def roundGroups (ft : ℕ) (d : Fmt.DeclaredRound) (dr : Fmt.Drawn) : List (List (ℕ × ℕ × ℕ)) :=
  (d.stored.map fun s =>
      (Fmt.listOf ((Fmt.partOf s dr.poss).map (· % 2 ^ s.sh.a))).map fun x =>
        (Fmt.storedKey s.item, x, s.sh.W)) ++
    d.opens.map fun o => treeWant ft o dr

/-- **Fact.** `groupsOf` is `roundGroups` round after round. -/
def GroupsConsFact : Prop :=
  ∀ (ft : ℕ) (d : Fmt.DeclaredRound) (ds : List Fmt.DeclaredRound) (R : Fmt.Drawn)
    (Rs : List Fmt.Drawn), groupsOf ft (d :: ds) (R :: Rs) = roundGroups ft d R ++ groupsOf ft ds Rs

/-- **A tree's slots** (cells, `Contract.ColCells W`): flags; positions sorted (with repeats) and,
as a set, the drawn positions mod `2 ^ a`; `present` just at the first slot of each position; the
tree's key. -/
structure SlotsOK {W : ℕ} (key a : ℕ) (ps : List ℕ) (sl : List (ColCells W (F P))) : Prop where
  flags : ∀ c ∈ sl, IsFlag c.present
  sorted : (sl.map fun c => c.pos.val).Pairwise (· ≤ ·)
  mem : ∀ x, x ∈ sl.map (fun c => c.pos.val) ↔ x ∈ ps.map (· % 2 ^ a)
  first : ∀ (j : ℕ) (hj : j < sl.length), flagOf (sl[j]).present = true ↔
    (j = 0 ∨ (sl[j - 1]'(by omega)).pos.val ≠ (sl[j]).pos.val)
  key : ∀ c ∈ sl, c.key.val = key

/-- **Fact (the column match of one tree).** Slots that are `SlotsOK` at the tree's key, depth and
the round's drawn positions give exactly the columns owed for that tree. -/
def TreeMatchFact : Prop :=
  ∀ (ft : ℕ) (o : Fmt.Shape × Fmt.TreeSource) (dr : Fmt.Drawn) (sl : List (ColCells o.1.W (F P))),
    SlotsOK (o.1.tree - ft) o.1.a dr.poss sl → (Contract.colsOf sl).map colShape = treeWant ft o dr

/-- **Fact.** Cutting the slots cuts the columns (an opening split by position). -/
def SlotsSplitFact : Prop :=
  ∀ (W : ℕ) (sl : List (ColCells W (F P))) (j : ℕ),
    Contract.colsOf (sl.take j) ++ Contract.colsOf (sl.drop j) = Contract.colsOf sl

/-- A run of columns matches the owed list `g` from index `lo` to `hi`. -/
def RangeMatch (g : List (ℕ × ℕ × ℕ)) (lo hi : ℕ) (cs : List OpenedColumn) : Prop :=
  cs.map colShape = (g.drop lo).take (hi - lo)

/-- **Fact.** Adjacent ranges glue. -/
def RangeAppendFact : Prop :=
  ∀ (g : List (ℕ × ℕ × ℕ)) (lo mid hi : ℕ) (c₁ c₂ : List OpenedColumn),
    lo ≤ mid → mid ≤ hi → RangeMatch g lo mid c₁ → RangeMatch g mid hi c₂ →
      RangeMatch g lo hi (c₁ ++ c₂)

/-- **Fact.** The whole range is the match. -/
def RangeWholeFact : Prop :=
  ∀ (g : List (ℕ × ℕ × ℕ)) (cs : List OpenedColumn), RangeMatch g 0 g.length cs ↔ cs.map colShape = g

/-- `decide`'s lookup in a group at position `x` (as K12's parts do: `g.find? (·.1 == x)`) finds
the words `ws`. -/
def ColumnAt (g : List (ℕ × List UInt64)) (x : ℕ) (ws : List UInt64) : Prop :=
  g.find? (fun y => y.1 == x) = some (x, ws)

/-- **Fact.** Every owed group lists each position once. -/
def GroupNodupFact : Prop :=
  ∀ (ft : ℕ) (ds : List Fmt.DeclaredRound) (Rs : List Fmt.Drawn),
    ∀ g ∈ groupsOf ft ds Rs, (g.map fun y => y.2.1).Nodup

/-- **Fact.** Under the match, the groups `decide` is handed have the owed positions, group by
group, and together are the columns as (position, words). -/
def GroupedFact : Prop :=
  ∀ (ft : ℕ) (ds : List Fmt.DeclaredRound) (rs : List Fmt.RoundView) (cols : List OpenedColumn),
    ColsMatch ft ds rs cols →
    (groupedCols ft ds rs cols).map (fun g => g.map (·.1)) =
        (groupsOf ft ds (rs.map (·.drawn))).map (fun g => g.map fun y => y.2.1) ∧
      (groupedCols ft ds rs cols).flatten = cols.map fun c => (c.2.1, c.2.2)

/-- **Fact (CS openings by position).** In a group with each position once, the lookup at a
position finds its column. -/
def ColumnAtFact : Prop :=
  ∀ (g : List (ℕ × List UInt64)) (x : ℕ) (ws : List UInt64),
    (g.map (·.1)).Nodup → (x, ws) ∈ g → ColumnAt g x ws

/-! ## 5. The forest channel at the chunk

One `Contract.forestChannelP` message per (round, tree) opened. For one tree (`T = 1`, so the
position bits are the tree's depth, `a = d = sh.a`) the chunk pulls it with its own cells: the
slots' positions, the leaf digests of the slots' columns (`Merkle.leafHash Fmt.formatHash`, the
`Leaf.circuit` spec), the tree's root from the carry (or the given root of a taken tree), the
chain's vertex configuration. `TreeOpened` is what 4.7's `GridRowT.ForestMatch` fields `roots`,
`idx_mem` and `leaf` take (`OpenedIdxFact`, `OpenedLeafFact`). -/

/-- **The forest channel's message for one tree of depth `a` with `N` slots.** -/
abbrev OpenMsgOf (N a : ℕ) : TypeMap := OMsgP N a 1 a

/-- **The forest channel for one tree** (the contract's `forestChannelP` at `T = 1`). -/
def openChannelOf (N a : ℕ) : Channel (F P) (OpenMsgOf N a) := forestChannelP N a 1 a

/-- The root of a tree a round opens: an own tree's from the carry's roots; a taken tree's from
`taken chain sent` (another chain's root, which the chunk keeps in cut state). -/
def rootOf (c : ChainCarry) (taken : ℕ → ℕ → Option ByteArray) : Fmt.TreeSource → Option ByteArray
  | .own n => c.roots[n]?
  | .taken ch s => taken ch s

/-- **One tree opened at the chunk's slots** `sl` (with salts `salts`): the pulled forest fact,
the vertex configuration `cfg`, the root `root`, and slot by slot the position and the leaf digest
of the slot's column (leaf start `start`: the sender's run value, R7.4). -/
structure TreeOpened (cfg start root : ByteArray) (sh : Fmt.Shape) {N : ℕ}
    (sl : Vector (ColCells sh.W (F P)) N) (salts : Fin N → ByteArray)
    (m : OpenMsgOf N sh.a (F P)) : Prop where
  forest : ForestGTP sh.a m
  cfg : digestOf m.base.cfg = cfg
  root : digestOf m.base.R[0] = root
  pos : ∀ j : Fin N, Merkle.GridRow.posN m.base.b[j] = (sl[j]).pos.val
  leaf : ∀ j : Fin N, digestOf m.base.lf[j] =
    Merkle.leafHash Fmt.formatHash sh start (sl[j]).pos.val ((sl[j]).words.toList.map wordOf, salts j)

/-- **Fact (ForestMatch's `idx_mem`).** The forest's slots are the positions the round reads. -/
def OpenedIdxFact : Prop :=
  ∀ (cfg start root : ByteArray) (sh : Fmt.Shape) (key : ℕ) (dr : Fmt.Drawn) {N : ℕ}
    (sl : Vector (ColCells sh.W (F P)) N) (salts : Fin N → ByteArray) (m : OpenMsgOf N sh.a (F P)),
    TreeOpened cfg start root sh sl salts m → SlotsOK key sh.a dr.poss sl.toList →
    ∀ x, x ∈ readPositions sh.a dr ↔ ∃ j : Fin N, Merkle.GridRow.posN m.base.b[j] = x

/-- **Fact (ForestMatch's `leaf`).** Every column handed to the block is the leaf of the forest at
its position. -/
def OpenedLeafFact : Prop :=
  ∀ (cfg start root : ByteArray) (sh : Fmt.Shape) {N : ℕ}
    (sl : Vector (ColCells sh.W (F P)) N) (salts : Fin N → ByteArray) (m : OpenMsgOf N sh.a (F P)),
    TreeOpened cfg start root sh sl salts m →
    ∀ c ∈ Contract.colsOf sl.toList, ∃ j : Fin N, Merkle.GridRow.posN m.base.b[j] = c.2.1 ∧
      digestOf m.base.lf[j] = Merkle.leafHash Fmt.formatHash sh start c.2.1 (c.2.2, salts j)

/-- **The tree-reader gadget** for one tree of shape `sh`, key `key`, `N` slots, on a chain with
vertex configuration `cfg` and leaf start `start`. It hashes the slots' columns to leaves, pulls
one `openChannelOf N sh.a` fact with the slots' positions, the leaves and the root, and checks the
slots against the round's drawn positions. Stage 2 builds it. -/
structure TreeReader (cfg start : ByteArray) (sh : Fmt.Shape) (key N : ℕ) where
  In : TypeMap
  [instIn : ProvableType In]
  /-- the slots (the block gadget reads the columns from them) -/
  slotsOf : In (F P) → Vector (ColCells sh.W (F P)) N
  /-- the round's drawn positions (from its drawn cells) -/
  possOf : In (F P) → List ℕ
  saltsOf : In (F P) → Fin N → ByteArray
  /-- the tree's root (from the carry's root cells) -/
  rootIn : In (F P) → ByteArray
  /-- the pulled message -/
  msgOf : In (F P) → OpenMsgOf N sh.a (F P)
  circuit : GeneralFormalCircuit (F P) In unit
  assume : ∀ i data, circuit.Assumptions i data
  sound : ∀ (i : In (F P)) (o : unit (F P)) (data : ProverData (F P)), circuit.Spec i o data →
    SlotsOK key sh.a (possOf i) (slotsOf i).toList ∧
      TreeOpened cfg start (rootIn i) sh (slotsOf i) (saltsOf i) (msgOf i)

attribute [instance] TreeReader.instIn

/-! ## 5b. Stored reads (Prox's answer Q6: K14's `readsAtLoc`, K15's `readsAtLink`)

A round's stored part `s : Fmt.Stored` (`d.stored`) reads, from the stored tree `s.sh`, the
positions of its part of the draws (`Fmt.partOf s poss`, mod `2 ^ s.sh.a`), with key
`Fmt.storedKey s.item`. Its root is the statement's item `s.item` (`Fmt.itemRoot`); its leaf start
is the configuration (`Fmt.readStored` hands `cfg` as `start`). The chunk lays it in slots as a
tree (`SlotsOK` at the part's positions) and pulls one `openChannelOf N s.sh.a` fact. -/

/-- What one stored part of a round is owed: key, position and width (`groupsOf`'s stored group). -/
def storedWant (s : Fmt.Stored) (dr : Fmt.Drawn) : List (ℕ × ℕ × ℕ) :=
  (Fmt.listOf ((Fmt.partOf s dr.poss).map (· % 2 ^ s.sh.a))).map fun x =>
    (Fmt.storedKey s.item, x, s.sh.W)

/-- **One stored part read at the chunk's slots** `sl`: slots at the part's positions and the
stored key, opened under the statement item's root `root`, leaf start `cfg`. -/
structure StoredRead (cfg statement root : ByteArray) (s : Fmt.Stored) (dr : Fmt.Drawn) {N : ℕ}
    (sl : Vector (ColCells s.sh.W (F P)) N) (salts : Fin N → ByteArray)
    (m : OpenMsgOf N s.sh.a (F P)) : Prop where
  slots : SlotsOK (Fmt.storedKey s.item) s.sh.a (Fmt.partOf s dr.poss) sl.toList
  itemRoot : Fmt.itemRoot statement s.item = some root
  opened : TreeOpened cfg cfg root s.sh sl salts m

/-- **Fact (the column match of one stored part).** -/
def StoredMatchFact : Prop :=
  ∀ (cfg statement root : ByteArray) (s : Fmt.Stored) (dr : Fmt.Drawn) {N : ℕ}
    (sl : Vector (ColCells s.sh.W (F P)) N) (salts : Fin N → ByteArray)
    (m : OpenMsgOf N s.sh.a (F P)),
    StoredRead cfg statement root s dr sl salts m → (Contract.colsOf sl.toList).map colShape = storedWant s dr

/-- **Fact (the stored part's forest slots are the positions it reads).** -/
def StoredIdxFact : Prop :=
  ∀ (cfg statement root : ByteArray) (s : Fmt.Stored) (dr : Fmt.Drawn) {N : ℕ}
    (sl : Vector (ColCells s.sh.W (F P)) N) (salts : Fin N → ByteArray)
    (m : OpenMsgOf N s.sh.a (F P)),
    StoredRead cfg statement root s dr sl salts m →
    ∀ x, x ∈ Fmt.listOf ((Fmt.partOf s dr.poss).map (· % 2 ^ s.sh.a)) ↔
      ∃ j : Fin N, Merkle.GridRow.posN m.base.b[j] = x

/-- **Fact.** A round's groups are its stored parts', then its trees'. -/
def StoredGroupsFact : Prop :=
  ∀ (ft : ℕ) (d : Fmt.DeclaredRound) (dr : Fmt.Drawn),
    roundGroups ft d dr = d.stored.map (storedWant · dr) ++ d.opens.map (treeWant ft · dr)

/-! ## 6. A block's reads together -/

/-- **What RC-1 hands a block gadget** (Chunking §3 items 1–2, value level, without the forest
facts, which 4.7 assembles chain-wide): from the carry `c`, the rounds read from the witness `ws`
are the views `w.1` and leave the carry `c'`; the columns `w.2` match. -/
structure BlockReads (lab ft : ℕ) (ds : List Fmt.DeclaredRound) (c : ChainCarry)
    (ws : List (List Fmt.ItemValue × ℕ)) (w : Compose.BWit) (c' : ChainCarry) : Prop where
  rounds : readRounds lab c ds ws = some (w.1, c')
  cols : ColsMatch ft ds w.1 w.2

/-- **Fact.** A block's reads make it ready for `decide`. -/
def ReadyOfReadsFact : Prop :=
  ∀ (lab ft : ℕ) (ds : List Fmt.DeclaredRound) (c : ChainCarry) (ws : List (List Fmt.ItemValue × ℕ))
    (w : Compose.BWit) (c' : ChainCarry),
    BlockReads lab ft ds c ws w c' → (∀ d ∈ ds, DrawsCounted d) → StepReady ft ds w

/-! ## 7. Cut state: the carry across a cut (hash as a parameter)

At a cut the carry crosses as cells (contract 16.2: roots and cursors stay in cut state). The cut
digest or blob handle of these cells goes through `CutHashI` (`CutDigest.Gadget H (CarryCut R)` on
the circuit side), never BLAKE2b directly. -/

/-- **The carry's cut cells**: counter, chain value, and the first `nRoots` of `R` root slots. -/
structure CarryCut (R : ℕ) (F : Type) where
  r : F
  rho : Vector (Word F) 4
  nRoots : F
  roots : Vector (Digest32 F) R
deriving ProvableStruct

/-- The cut cells stand for the carry (its work flag set: a round fact exists only where the work
test passed). -/
def CarryCut.Holds {R : ℕ} (x : CarryCut R (F P)) (c : ChainCarry) : Prop :=
  c.rho = wordsBA (x.rho.toList.map wordOf) ∧ c.round = x.r.val ∧ x.nRoots.val ≤ R ∧
    c.roots = (x.roots.toList.take x.nRoots.val).map digestOf ∧ c.work = true

/-- The in-chunk carry cells of the cut cells. -/
def CarryCut.toC {R : ℕ} (x : CarryCut R (F P)) : CarryC (F P) := ⟨x.r, x.rho⟩

/-- The cut cells as a blob (`Ledger.BlobFor.ofProvable`). -/
def carryBlob (R : ℕ) : Ledger.BlobFor (CarryCut R (F P)) := Ledger.BlobFor.ofProvable (CarryCut R)

/-- The cut cells' handle under the cut hash `H` (equal handles: equal cells or `H.Collision`, by
`BlobFor.eq_or_collision`). -/
def carryHandle (H : CutHashI) {R : ℕ} (x : CarryCut R (F P)) : ByteArray := (carryBlob R).handle H x

/-- **Fact.** The cut cells determine the carry. -/
def CarryCutUniqueFact : Prop :=
  ∀ (R : ℕ) (x : CarryCut R (F P)) (c c' : ChainCarry), x.Holds c → x.Holds c' → c = c'

end FlashVerify.Lane.Head.RoundChannel
