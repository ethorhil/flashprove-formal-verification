import FlashVerify.Lane.Head.RoundChannel.Spec

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2, stage 1: the Merkle grid's slot rows (the spec)

Card RC-2 (lead, step4-status.md 43c4b14; Head lane). The **producer** side of the forest channel:
the table whose rows push `Contract.forestChannelP N a T d` (message `OMsgP`, guarantee `ForestGTP`)
with the Merkle paths, each backed by the path's hashes checked in cells. RC-1's `TreeReader`
(`RoundChannel/Tree.lean`, `openChannelOf N a = forestChannelP N a 1 a`) and K2's leaf binding
(`K2ChunkLeaf.LeafCol`, `forestChannelP 1 a T d`) **pull** these messages; until RC-2 lands their
ensembles run with `LeafG.none` as a named gap.

**Layout: sorted neighbours, not the `N²` grid.** 4.2 found `GridRow.LRowN` (two `N × N` arrays per
level row) at about 269M cells. Here a row holds `N` consecutive slots of one forest opening, sorted
by position (repeats allowed). Per slot and level `t < d` the row has: the slot's **node** (its
ancestor at height `t`: the leaf at `t = 0`, else the parent cell `par[t-1]`), its **sibling** (the
message's path entry `t`: the path *is* the sibling column, so `PathsOK` holds at every level), the
**position bit** `b[t]` (message cell), the **parent** `par[t]` (the vertex fact's output; `par[d-1]`
is the tree's root), and the **neighbour link** against the previous slot: one equality flag per
height (an inverse cell each) saying whether the two slots share the place there. The link orders
the slots (`PairOK.le`) and ties them: equal places have equal nodes and siblings (`copy`), sibling
places swap them (`cross`). Since sorted slots that share a place are contiguous, checking only
neighbours gives one valuation for the whole row (no sibling search). The first slot has no
predecessor in the row (its link is switched off). **No cursor** (RC-2 2b, lane decision): rows of one
forest are joined by `JoinFact` (route B, PLAN decision 13), so `SlotRow` has no `cin`/`cinOn` and
there is no `Cursor`/`cursorBlob`/`cursorHandle`.

**Hashes.** The Merkle compression is FlashProve's vertex hash, fixed (protocol, not a parameter):
`Merkle.Proto.vh cfg l r = Fmt.formatHash 166 0 0 cfg (l ++ r)`, i.e. **BLAKE2b with a 32-byte digest
(`dlen 166 = 32`), the chain's configuration digest `cfg` as the start, label (166, 0, 0)**; one
compression per vertex (16 label bytes + 64 input bytes). Channel guarantees take it through 256-bit
digests (`Merkle.GridRowT.vhT`, = `vh` on 32-byte inputs). The leaf hash is `Merkle.leafHash
Fmt.formatHash` (on the puller's side, `Leaf.circuit`).

**Roots.** The grid is root-agnostic: the roots are message cells, so the puller supplies them (a
functional fact's inputs are the puller's own cells; balance makes the row's `R` the puller's). A
puller takes them from the record core (lead item 2: K2, K14, K15; `RootSrc.core`, `CoreRootsRel`)
or from the chain carry (RC-1 `rootOf`: K12's openings; `RootSrc.carry`).

**Defs and propositions only** (no proofs): each fact is a `def …Fact : Prop`; stage 2 proves
`theorem push : PushFact`, … in `MerkleGrid/Facts.lean` and builds the row circuit.

## Names (stable; docs/lanes/head/RC-2-spec.md says how a kind uses them)

1. **Hash**: `vtx`, `VertexCollision`, `VhSized`.
2. **Layout**: `Slot` (one slot: bits, leaf, siblings = path, parents), `SlotRow N a T d` (the row:
   configuration, roots, `N` slots, links, inverses, tree selectors, enable, multiplicities),
   `SlotRow.msg` (the pushed `OMsgP`), `SlotRow.slotMsg` (one slot's 1-slot `OMsgP`),
   `SlotRow.treeMsg` (= RC-1's `OpenMsgOf` at `T = 1`, `d = a`),
   `gridChannel`, `slotChannelOf` (K2's 1-slot shape).
3. **Values**: `Slot.pos`, `Slot.nodeAt`, `Slot.sibAt`, `Slot.bitAt`, `SlotLevel`, `Slot.at`
   (the per-slot-per-level view), `place`, `Slot.Hashed`, `Slot.Rooted`, `PairOK` (the neighbour
   link), `Live`, `RowOK`.
4. **Push**: `PushFact` (a live row's `N`-slot message meets `ForestGTP`: what the push owes),
   `PushOneFact` (each slot's own 1-slot message, `SlotRow.slotMsg`).
5. **Consumer facts**: `foldPath`, `PathOpens`, `OpensOfOneFact` (a 1-slot opening is a true path
   to its root); `treeNode`, `treeRoot`, `BindFact` (a pushed opening is the known tree's leaf, or
   a `VertexCollision`); `UniqueFact` (two openings at one position under one root agree, or a
   collision); `ReadsFact` (4.0's `reads_of_paths`: the executable's `Fo.reads` are the grid's
   sibling values).
6. **Splits**: `ChainOK`, `joinMsg`, `SplitFact` (route A, dropped: stated, not proved);
   `joinOne`, `JoinFact` (independent 1-slot openings: one valuation or a `VertexCollision`).
7. **Roots**: `RootSrc`, `rootOfSrc`, `RootsIn`, `CoreRootsRel`, `ItemRootsRel`.
8. **The gadget stage 2 builds**: `SlotRowGadget`.
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open FlashVerify.Merkle.GridRow (posN BitsN)
open FlashVerify.Lane.Head.RoundChannel (OpenMsgOf openChannelOf rootOf)

/-! ## 1. The hash -/

/-- **The Merkle compression** at configuration `cfg`, as channel guarantees state it: FlashProve's
vertex hash `Merkle.Proto.vh cfg` (BLAKE2b-256 via `Fmt.formatHash 166 0 0 cfg`), its inputs taken
as 256-bit digests (`vhT`; equal to `vh` on 32-byte inputs, `Merkle.GridRowT.vhT_eq`). -/
abbrev vtx (cfg : ByteArray) : ByteArray → ByteArray → ByteArray := Merkle.GridRowT.vhT cfg

/-- **A vertex-hash collision** at `cfg`: two different pairs of 32-byte inputs with one output.
Not the same as `Contract.HashCollision` (that is `stateHash`, label 255, zero start): see the
spec doc, open question G1. -/
def VertexCollision (cfg : ByteArray) : Prop :=
  ∃ l r l' r' : ByteArray, l.size = 32 ∧ r.size = 32 ∧ l'.size = 32 ∧ r'.size = 32 ∧
    (l, r) ≠ (l', r') ∧ Merkle.Proto.vh cfg l r = Merkle.Proto.vh cfg l' r'

/-- The vertex hash gives 32 bytes on 32-byte inputs (BLAKE2b at `dlen 166 = 32`). A premise of the
binding facts; stage 2 proves it once for every `cfg`. -/
def VhSized (cfg : ByteArray) : Prop :=
  ∀ l r : ByteArray, l.size = 32 → r.size = 32 → (Merkle.Proto.vh cfg l r).size = 32

/-! ## 2. The layout -/

/-- **One slot** of a forest opening, as the row holds it: the position's `a` bits (low first;
message cells), the leaf digest (message cell), and per level `t < d` the sibling digest `sib[t]`
(the message's path entry `t`) and the parent digest `par[t]` (the slot's ancestor at height
`t + 1`, the vertex fact's output; `par[d-1]` is the slot's tree root). -/
structure Slot (a d : ℕ) (F : Type) where
  b : Vector F a
  lf : Vector F 32
  sib : ProvableVector (fields 32) d F
  par : ProvableVector (fields 32) d F
deriving ProvableStruct

/-- **The slot rows' table row**: `N` consecutive slots of one forest opening (`T` trees of depth
`d`, positions of `a ≥ d` bits: tree number above bit `d`), sorted by position, repeats allowed.

* `cfg`, `R`: the configuration digest and the `T` roots (message cells; the puller's values);
* `s`: the slots;
* `link[k][h]`, `inv[k][h]` (`h < a`): slot `k` against its predecessor slot `k - 1` (unused for
  `k = 0`): `link = 1` iff the two positions agree above bit `h` (same place at height `h`), as an
  IsZero pair on the places' difference;
* `sel[k]`: one-hot tree selector (`T` cells; for `T = 1` it is the constant 1 and may be dropped);
* `en`: 1 on live rows, 0 on padding (gates the vertex pulls);
* `mult`: the multiplicity of the row's `N`-slot push (demand mode: the number of pulls of `msg`);
  `mults[k]`: the multiplicity of slot `k`'s own 1-slot push (`slotMsg k`). A table uses one mode
  (`TreeReader`: whole; K2: per slot) and fixes the other multiplicities to 0. -/
structure SlotRow (N a T d : ℕ) (F : Type) where
  cfg : Vector F 32
  R : ProvableVector (fields 32) T F
  s : ProvableVector (Slot a d) N F
  link : ProvableVector (fields a) N F
  inv : ProvableVector (fields a) N F
  sel : ProvableVector (fields T) N F
  en : F
  mult : F
  mults : Vector F N
deriving ProvableStruct

variable {N a T d : ℕ}

/-- **The pushed message** (`emitted mult`): configuration, the slots' bits, leaves, the roots, and
the slots' paths = their sibling cells. Exactly `forestChannelP N a T d`'s `OMsgP`. -/
def SlotRow.msg {F : Type} (r : SlotRow N a T d F) : OMsgP N a T d F :=
  ⟨⟨r.cfg, r.s.map Slot.b, r.s.map Slot.lf, r.R⟩, r.s.map Slot.sib⟩

/-- **Slot `k`'s own message** (`emitted mults[k]`): the 1-slot opening of that slot with the row's
configuration and roots (K2's `slotChannelOf a T d`). -/
def SlotRow.slotMsg {F : Type} (r : SlotRow N a T d F) (k : Fin N) : OMsgP 1 a T d F :=
  ⟨⟨r.cfg, #v[(r.s[k]).b], #v[(r.s[k]).lf], r.R⟩, #v[(r.s[k]).sib]⟩

/-- **The row's channel**: the contract's forest channel at the row's shape. -/
def gridChannel (N a T d : ℕ) : Channel (F P) (OMsgP N a T d) := forestChannelP N a T d

/-- At `T = 1`, `d = a` the pushed message is RC-1's `TreeReader` message (`OpenMsgOf N a`, pulled
on `openChannelOf N a = gridChannel N a 1 a`). -/
def SlotRow.treeMsg {F : Type} (r : SlotRow N a 1 a F) : OpenMsgOf N a F := r.msg

/-- **K2's shape** (`K2ChunkLeaf.LeafCol`): one slot, the step's `T` roots, depth `d`. Pushed by a
`SlotRow 1 a T d`. -/
def slotChannelOf (a T d : ℕ) : Channel (F P) (OMsgP 1 a T d) := forestChannelP 1 a T d

/-! ## 3. Values: the per-slot-per-level view and the row's constraints

Stated on digests (`digestOf` of the cells). The circuit enforces the cell equalities, which imply
these; padding rows (`en = 0`) owe nothing. -/

/-- A slot's position (its bits' number). -/
def Slot.pos (x : Slot a d (F P)) : ℕ := posN x.b

/-- A slot's place at height `t`. -/
def place (x : Slot a d (F P)) (t : ℕ) : ℕ := x.pos / 2 ^ t

/-- The slot's value at height `t ≤ d`: the leaf digest at `0`, the parent `par[t-1]` above. -/
def Slot.nodeAt (x : Slot a d (F P)) (t : ℕ) : ByteArray :=
  if t = 0 then digestOf x.lf else if h : t - 1 < d then digestOf x.par[t - 1] else ByteArray.empty

/-- The slot's sibling digest at level `t < d` (= its path entry `t`). -/
def Slot.sibAt (x : Slot a d (F P)) (t : ℕ) : ByteArray :=
  if h : t < d then digestOf x.sib[t] else ByteArray.empty

/-- The slot's position bit at level `t` (a cell). -/
def Slot.bitAt (x : Slot a d (F P)) (t : ℕ) : F P := if h : t < a then x.b[t] else 0

/-- **One slot at one level**, as the consumers' docs name it: the node, its sibling, the position
bit and the parent (the neighbour link is `PairOK` between consecutive slots). -/
structure SlotLevel where
  node : ByteArray
  sib : ByteArray
  bit : F P
  par : ByteArray

/-- The per-slot-per-level view at level `t`. -/
def Slot.at (x : Slot a d (F P)) (t : ℕ) : SlotLevel :=
  ⟨x.nodeAt t, x.sibAt t, x.bitAt t, x.nodeAt (t + 1)⟩

/-- **The vertex law along a slot**: at every level the parent is the vertex hash of the node and
the sibling, in the order the place's low bit says (what the row's `vertex` pulls give). -/
def Slot.Hashed (cfg : ByteArray) (x : Slot a d (F P)) : Prop :=
  ∀ t < d, x.nodeAt (t + 1) =
    if place x t % 2 = 0 then vtx cfg (x.nodeAt t) (x.sibAt t) else vtx cfg (x.sibAt t) (x.nodeAt t)

/-- **The tree**: the slot lies in one of the `T` trees and its top value is that tree's root
(the selector). -/
def Slot.Rooted (R : Fin T → ByteArray) (x : Slot a d (F P)) : Prop :=
  ∃ h : place x d < T, x.nodeAt d = R ⟨place x d, h⟩

/-- **The neighbour link** between a slot `x` and the next slot `y` of the same forest: sorted;
where they share the place at height `t` their nodes and siblings agree (`copy`); where they are
siblings at height `t` (same parent, different places) each one's sibling is the other's node
(`cross`). Enforced by one equality flag per height (`link`, `inv`), whose differences give the
`copy`/`cross` selectors and, with the bits, the order. -/
structure PairOK (x y : Slot a d (F P)) : Prop where
  le : x.pos ≤ y.pos
  copy : ∀ t < d, place x t = place y t → x.nodeAt t = y.nodeAt t ∧ x.sibAt t = y.sibAt t
  cross : ∀ t < d, place x t ≠ place y t → place x (t + 1) = place y (t + 1) →
    x.nodeAt t = y.sibAt t ∧ x.sibAt t = y.nodeAt t

/-- **A live row** (`en = 1`), on values: bits, the vertex law and the tree along every slot, and the
neighbour link between consecutive slots. -/
structure Live (r : SlotRow N a T d (F P)) : Prop where
  bits : ∀ k : Fin N, BitsN (r.s[k]).b
  hashed : ∀ k : Fin N, (r.s[k]).Hashed (digestOf r.cfg)
  rooted : ∀ k : Fin N, (r.s[k]).Rooted (fun t => digestOf r.R[t])
  pair : ∀ (k : ℕ) (hk : k + 1 < N), PairOK (r.s[k]) (r.s[k + 1])

/-- **What the row circuit gives** (stage 2: the circuit's soundness is `RowOK`): `en` a flag, a
pushed message only on live rows, and live rows `Live`. -/
structure RowOK (r : SlotRow N a T d (F P)) : Prop where
  en : r.en = 0 ∨ r.en = 1
  mult : r.mult ≠ 0 → r.en = 1
  mults : ∀ k : Fin N, r.mults[k] ≠ 0 → r.en = 1
  live : r.en = 1 → Live r

/-! ## 4. The push -/

/-- **Fact (the push obligation).** A row the circuit accepts meets the forest channel's guarantee
whenever it pushes: `ForestGTP d r.msg`, i.e. one valuation `V` (the slots' nodes, and the siblings
where no slot sits) that is consistent under `vtx cfg` on the `d` levels above the slots, gives the
leaves, gives each slot's tree root at the top, and whose sibling values are the paths (at every
level, not only where `PathsOK` asks). No collision appeal. -/
def PushFact : Prop :=
  ∀ (N a T d : ℕ) (r : SlotRow N a T d (F P)), d ≤ a → RowOK r → r.mult ≠ 0 → ForestGTP d r.msg

/-- **Fact (the per-slot push obligation).** Each slot of an accepted row meets the guarantee of its
own 1-slot message whenever it pushes it (each slot's path is hashed whole, so no neighbour is
needed). -/
def PushOneFact : Prop :=
  ∀ (N a T d : ℕ) (r : SlotRow N a T d (F P)) (k : Fin N), d ≤ a → RowOK r → r.mults[k] ≠ 0 →
    ForestGTP d (r.slotMsg k)

/-! ## 5. What a consumer cites -/

/-- A path folded from a leaf: at each level the node is hashed with the next path entry, in the
order the place's low bit says. -/
def foldPath (H : ByteArray → ByteArray → ByteArray) : ℕ → ByteArray → List ByteArray → ByteArray
  | _, x, [] => x
  | j, x, s :: ss => foldPath H (j / 2) (if j % 2 = 0 then H x s else H s x) ss

/-- **A true Merkle opening**: the leaf digest `lf` at position `pos`, with the path, folds to
`root` under the vertex hash at `cfg`. -/
def PathOpens (cfg : ByteArray) (pos : ℕ) (lf : ByteArray) (path : List ByteArray)
    (root : ByteArray) : Prop :=
  foldPath (vtx cfg) pos lf path = root

/-- **Fact (a 1-slot opening is a true opening).** K2's pull (`slotChannelOf a T d`) gives the
slot's whole path folding to its tree's root. -/
def OpensOfOneFact : Prop :=
  ∀ (a T d : ℕ) (m : OMsgP 1 a T d (F P)), d ≤ a → ForestGTP d m →
    PathOpens (digestOf m.base.cfg) (posN m.base.b[0]) (digestOf m.base.lf[0])
      (m.paths[0].toList.map digestOf) (Merkle.GridRowT.rootOfT m.base (posN m.base.b[0] / 2 ^ d))

/-- A known tree's node at height `h`, place `i`, from its leaf digests `lv`. -/
def treeNode (H : ByteArray → ByteArray → ByteArray) (lv : ℕ → ByteArray) : ℕ → ℕ → ByteArray
  | 0, i => lv i
  | h + 1, i => H (treeNode H lv h (2 * i)) (treeNode H lv h (2 * i + 1))

/-- A known tree's root (depth `d`). -/
def treeRoot (H : ByteArray → ByteArray → ByteArray) (d : ℕ) (lv : ℕ → ByteArray) : ByteArray :=
  treeNode H lv d 0

/-- **Fact (binding).** If the roots of a pushed opening are the roots of known trees (tree `x`
with 32-byte leaf digests `lv x`), every slot's leaf is the known tree's leaf at its position, or
there is a vertex-hash collision. Any `N` (1-slot for K2, `N`-slot for `TreeReader`). -/
def BindFact : Prop :=
  ∀ (N a T d : ℕ) (m : OMsgP N a T d (F P)) (lv : ℕ → ℕ → ByteArray), d ≤ a →
    VhSized (digestOf m.base.cfg) → (∀ x i, (lv x i).size = 32) → ForestGTP d m →
    (∀ x < T, Merkle.GridRowT.rootOfT m.base x = treeRoot (vtx (digestOf m.base.cfg)) d (lv x)) →
    ∀ k : Fin N, digestOf m.base.lf[k] = lv (posN m.base.b[k] / 2 ^ d) (posN m.base.b[k] % 2 ^ d) ∨
      VertexCollision (digestOf m.base.cfg)

/-- **Fact (uniqueness).** Two pushed openings with one configuration, at one position, under one
root of that position's tree, have one leaf, or there is a vertex-hash collision (two reads of one
stored part, K15's `readsAtLink`; a K2 column read in two chunks). -/
def UniqueFact : Prop :=
  ∀ (N₁ N₂ a T d : ℕ) (m₁ : OMsgP N₁ a T d (F P)) (m₂ : OMsgP N₂ a T d (F P)) (j : Fin N₁)
    (k : Fin N₂), d ≤ a → digestOf m₁.base.cfg = digestOf m₂.base.cfg → VhSized (digestOf m₁.base.cfg) →
    ForestGTP d m₁ → ForestGTP d m₂ → posN m₁.base.b[j] = posN m₂.base.b[k] →
    Merkle.GridRowT.rootOfT m₁.base (posN m₁.base.b[j] / 2 ^ d) =
      Merkle.GridRowT.rootOfT m₂.base (posN m₂.base.b[k] / 2 ^ d) →
    digestOf m₁.base.lf[j] = digestOf m₂.base.lf[k] ∨ VertexCollision (digestOf m₁.base.cfg)

section Reads
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-- **Fact (the reads, via 4.0's `Merkle.reads_of_paths`).** An executable forest `Fo` whose opened
leaves, with their whole paths, are (as a set) the message's slots and paths, at depth `d`, sorted:
the message's valuation gives `ForestMatch.reads`, i.e. the verifier's `Fo.reads` (read off the
proof's paths) are the grid's sibling values. With `ForestGTV` this is what
`ForestMatch.Exec.runForest_famFQ_match` takes besides the leaf, root and index fields. -/
def ReadsFact : Prop :=
  ∀ {I X : Type} {L : BatchProtocolWithLeafBody I X} (Fo : Forest 256 L) (N a T d : ℕ)
    (m : OMsgP N a T d (F P)), d ≤ a → Fo.depth = d → Fo.idx.Pairwise (· < ·) →
    (∀ x, x ∈ Merkle.leafPathsF Fo ↔
      x ∈ (slotPaths m).map fun y => (y.1, y.2.map _root_.Run.bytesToDig)) →
    ForestGTP d m →
    ∃ V : ℕ → ℕ → ByteArray, Merkle.GridRowT.ForestGTV d m.base V ∧
      Fo.reads = (Merkle.sibVals a d V Fo.idx).map _root_.Run.bytesToDig

end Reads

/-! ## 6. Split openings: one valuation across rows

An executable forest is one tree opened whole (`Forest.split true`, upstream
`Compile/Batch/Verifier.lean:448`) or one forest per check. A whole forest whose slots are spread
over several rows (contract 16.2 rule 0: K2's LOC, K14's LOC, K15's LINK split by position) needs one
valuation over all of them for `ForestMatch`. Independent 1-slot openings give it up to a vertex
collision (`JoinFact`, route B, the one used). `SplitFact` (route A: the neighbour link carried
across rows by a cursor, no collision) is kept as a statement only; the cursor was dropped in 2b. -/

/-- **Slots chained by the neighbour link** (one forest, in order): each slot's bits, vertex law
and tree, and `PairOK` between consecutive slots (inside a row, or across rows through the cursor). -/
structure ChainOK (cfg : ByteArray) (R : Fin T → ByteArray) (sl : List (Slot a d (F P))) : Prop where
  bits : ∀ x ∈ sl, BitsN x.b
  hashed : ∀ x ∈ sl, x.Hashed cfg
  rooted : ∀ x ∈ sl, x.Rooted R
  pair : sl.IsChain PairOK

/-- The forest message of a list of slots (a value: the meta-level message `ForestMatch` takes). -/
def joinMsg (cfg : Vector (F P) 32) (R : ProvableVector (fields 32) T (F P))
    (sl : List (Slot a d (F P))) : OMsgP sl.length a T d (F P) :=
  ⟨⟨cfg, Vector.ofFn fun k => (sl.get k).b, Vector.ofFn fun k => (sl.get k).lf, R⟩,
    Vector.ofFn fun k => (sl.get k).sib⟩

/-- **Fact (splits keep one valuation).** Slots chained by the neighbour link (all slots of one
forest, over any number of rows and chunks) meet `ForestGTP` as one message. With `ReadsFact` and
the consumers' leaf/index facts this is `ForestMatch` for a whole forest. -/
def SplitFact : Prop :=
  ∀ (a T d : ℕ) (cfg : Vector (F P) 32) (R : ProvableVector (fields 32) T (F P))
    (sl : List (Slot a d (F P))), d ≤ a → ChainOK (digestOf cfg) (fun t => digestOf R[t]) sl →
    ForestGTP d (joinMsg cfg R sl)

/-- The forest message of independent 1-slot openings with one configuration and one root list. -/
def joinOne (cfg : Vector (F P) 32) (R : ProvableVector (fields 32) T (F P))
    (ms : List (OMsgP 1 a T d (F P))) : OMsgP ms.length a T d (F P) :=
  ⟨⟨cfg, Vector.ofFn fun k => (ms.get k).base.b[0], Vector.ofFn fun k => (ms.get k).base.lf[0], R⟩,
    Vector.ofFn fun k => (ms.get k).paths[0]⟩

/-- **Fact (joining independent openings, collision route).** 1-slot openings of one forest (one
configuration, one root list), sorted by position, meet `ForestGTP` as one message, or there is a
vertex-hash collision. (The disjunct is not `HashCollision`: open question G1.) -/
def JoinFact : Prop :=
  ∀ (a T d : ℕ) (cfg : Vector (F P) 32) (R : ProvableVector (fields 32) T (F P))
    (ms : List (OMsgP 1 a T d (F P))), d ≤ a → VhSized (digestOf cfg) →
    (∀ m ∈ ms, m.base.cfg = cfg ∧ m.base.R = R ∧ ForestGTP d m) →
    (ms.map fun m => posN m.base.b[0]).Pairwise (· ≤ ·) →
    ForestGTP d (joinOne cfg R ms) ∨ VertexCollision (digestOf cfg)

/-! ## 7. Roots -/

/-- **Where a consumer's roots come from**: record-core root cell `i` (lead item 2: K2, K14, K15),
a tree source read from the chain carry (RC-1's `rootOf`: K12's openings), or a statement item's
root (`item k`, `k` a plan constant: K14/K15's stored reads, whose roots are witness values
`Fmt.itemRoot statement k`, checked by `Fmt.readStored`, Rules8X.lean:130-133, 172; Prox, 9 Nov). -/
inductive RootSrc where
  | core (i : ℕ)
  | carry (src : Fmt.TreeSource)
  | item (k : ℕ)

/-- The root a source names: `core i` from the record core's roots (`coreRoots`, the kind's view of
its core cells), `carry src` from the carry and the kept taken roots (`rootOf`), `item k` from the
kind's statement-item root cells (`itemRoots`; their tie to the statement is `ItemRootsRel`). -/
def rootOfSrc (coreRoots : ℕ → Option ByteArray) (c : ChainCarry)
    (taken : ℕ → ℕ → Option ByteArray) (itemRoots : ℕ → Option ByteArray) :
    RootSrc → Option ByteArray
  | .core i => coreRoots i
  | .carry src => rootOf c taken src
  | .item k => itemRoots k

/-- The row's roots are the named ones (tree `t` from source `srcs t`). Holds on the puller's side by
its own cells; the row gets it through the message. -/
def RootsIn (coreRoots : ℕ → Option ByteArray) (c : ChainCarry) (taken : ℕ → ℕ → Option ByteArray)
    (itemRoots : ℕ → Option ByteArray) (srcs : Fin T → RootSrc)
    (R : ProvableVector (fields 32) T (F P)) : Prop :=
  ∀ t : Fin T, rootOfSrc coreRoots c taken itemRoots (srcs t) = some (digestOf R[t])

/-- **The record core's `Rel` condition on roots** (lead item 2, option (a)): the core's root cells
are the roots of the opened state's trees (`stateRoots`, the kind's projection of its upstream
state, e.g. `rootOf c taken` at the trees' sources). -/
def CoreRootsRel (R : ProvableVector (fields 32) T (F P)) (stateRoots : Fin T → Option ByteArray) :
    Prop :=
  ∀ t : Fin T, stateRoots t = some (digestOf R[t])

/-- **The statement items' `Rel` condition on roots** (K14/K15, Prox 9 Nov): the kind's item-root
cells are the statement's item roots (`Fmt.itemRoot statement k`). Named here; proving it is the
consumer's job (the statement bytes are tied to the public commitment only through its hash). -/
def ItemRootsRel (statement : ByteArray) (itemRoots : ℕ → Option ByteArray) : Prop :=
  ∀ k r, itemRoots k = some r → Fmt.itemRoot statement k = some r

/-! ## 8. The gadget stage 2 builds -/

/-- **The slot-row circuit** at shape `(N, a, T, d)`: it pulls one vertex fact per live slot and
level (`Slice.vertexChannel`, inputs ordered by the bit, output `par[t]`), checks the links, the
order, the copies and crosses, the tree selector, and pushes `r.msg` on `gridChannel N a T d` with
multiplicity `mult`. Its soundness gives `RowOK`; with `PushFact` that discharges the push. -/
structure SlotRowGadget (N a T d : ℕ) where
  circuit : GeneralFormalCircuit (F P) (SlotRow N a T d) unit
  assume : ∀ i data, circuit.Assumptions i data
  sound : ∀ (i : SlotRow N a T d (F P)) (o : unit (F P)) (data : ProverData (F P)),
    circuit.Spec i o data → RowOK i

end FlashVerify.Lane.Head.MerkleGrid
