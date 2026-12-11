import FlashVerify.Lane.Head.MerkleGrid.Ensemble
import FlashVerify.Lane.Head.RoundChannel.Facts

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2E: what RC-2 exports toward `ForestMatch` (for 4.7's arm ties)

Card RC-2E (ledger item E of docs/step4-7-design.md, Head + 4.7).

**The agreed interface (with the 4.7 arm ties, 9 Nov): `ForestSide Coll`, proved by
`forestSide hB`.** The arm step checks each slot's path on values (`PathOK`); `ForestSide` turns
strictly sorted checked slots plus `Fo`'s depth, leaf numbers and paths into a grid message `m`
(`sl.length` slots, `a = d`, `T = 1`), a valuation `V` with `ForestGTV`, `m`'s configuration, root,
positions and leaf digests, and `Fo.reads = sibVals …` (`ForestMatch.reads`), or a collision
(`oneB_gtp` per slot, `joinFB`, `ReadsFact`). The reader-level statement below
(`ForestMatchFromGrid`) is the same tie from a reader row's soundness. The 4.7 arm ties need, per
executable forest `Fo`, `∃ V, ForestGTV d m V ∧ ForestMatch Leaf Fo d m V` (and `toBA m.cfg = c`):
that is exactly the premise of `ForestMatch.Exec.runForests_famFQ_match`. This file fixes which
part RC-2 proves and which part the arm side proves, and proves RC-2's part.

* **Layer 0, any grid message** (`forestMatch_of_gtp`): from one `ForestGTP d m` (any `N a T d`; a
  route-B reader's joined message, K2's `joinFB` of its 1-slot pulls, or a single 1-slot pull for a
  per-check forest) and six premises about `Fo`, the whole `ForestMatch`. RC-2's work here:
  `ForestMatch.reads` (from `PathsOK` and `reads_of_paths`, with only "each check's path is the path
  of *some* slot at its position", not `ReadsFact`'s set equality, which fails on repeated slots),
  and `ForestMatch.leaf` for *every* slot from one slot per position (the one valuation gives
  repeated slots one leaf digest).
* **Layer 1, a tree reader** (`ForestMatchFromGrid`, proved by `forestMatchFromGrid`): from a reader
  row's soundness (`(SlotsOK ∧ TreeOpened) ∨ Coll`: `TreeReaderB.sound`, `ens_opened`, RC-1's `tree`
  without `Coll`), the kind's root source (`rootOfSrc … src = some root`) and the arm's half
  `ArmForestTie` (stated on the reader's *present* slots, the ones `colsOf` hands to the block):
  `((∃ V, ForestGTV ∧ ForestMatch) ∧ toBA m.cfg = cfg) ∨ Coll`.
* Corollaries: `reader_forestMatch` (any `TreeReaderB`), `ens_forestMatch` (RC-2's ensemble `ens`,
  from `ens_opened`; with `vertexCollision_blake2b`, lane/enc-k12 c5b7dd6, the premise `hB` is
  discharged and `Coll = Blake2bCollision`).

**Field split** (`GridRowT.ForestMatch`):

| Field | RC-2 (this file) | Arm side (`ArmForestTie`) |
|---|---|---|
| `depth` | — | `depth : Fo.depth = sh.a` (the forest is one tree of the read's shape) |
| `roots` | `rootOfT m 0 = root` (`TreeOpened.root`), `root` = the source's root | `root`: the executable forest's tree root is the source's root in the replayed state |
| `idx_lt` | — | `idx_lt` (`ForestMatch.pairwise_forestsBX` from `SortedRd`) |
| `idx_mem` | slots' positions = the reader's drawn positions (`slots_idx`, = `openedIdx`) | `idx`: `Fo.idx` = the drawn positions mod `2^a` (as a set) |
| `leaf` | every slot's leaf digest = the present slot's leaf hash at its position | `leaf`: each check's leaf query spells the present slot's column (`Leaf`, e.g. `SpellsLeaf`) |
| `reads` | all of it (`PathsOK` → `reads_of_paths`) | `path`: each check's file path = the present slot's path cells |
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open FlashVerify.Merkle.GridRow (posN)
open FlashVerify.Lane.Head.RoundChannel (SlotsOK TreeOpened)

/-! ## PathsOK on a sub-list with the same positions -/

/-- `PathsOK` passes to a sub-list `l'` of `l` (as members) that has every position of `l`: the
"first below its ancestor" and "nothing below the sibling" hypotheses only look at positions. -/
theorem pathsOK_sub {D : Type} [Inhabited D] (V : ℕ → ℕ → D) (d : ℕ) (l l' : List (ℕ × List D))
    (hsub : ∀ x ∈ l', x ∈ l) (hpos : ∀ y ∈ l, ∃ y' ∈ l', y'.1 = y.1)
    (h : Merkle.PathsOK V d l) : Merkle.PathsOK V d l' := by
  intro x hx t ht hfirst hno
  refine h x (hsub x hx) t ht (fun y hy hyx => ?_) (fun y hy => ?_)
  · obtain ⟨y', hy', e⟩ := hpos y hy
    rw [← e]
    exact hfirst y' hy' (by rw [e]; exact hyx)
  · obtain ⟨y', hy', e⟩ := hpos y hy
    rw [← e]
    exact hno y' hy'

/-! ## Value helpers for `ForestSide` (bytes as cells, the path check, one checked slot) -/

/-- 32 bytes as field cells (as RC-2W's `cellsOf`). -/
def bytesF (x : ByteArray) : Vector (F P) 32 :=
  Vector.ofFn fun i => (((x.get! i.val).toNat : ℕ) : F P)

theorem bytesF_val (x : ByteArray) (i : ℕ) (hi : i < 32) :
    ((bytesF x)[i]).val = (x.get! i).toNat := by
  rw [show (bytesF x)[i] = (((x.get! i).toNat : ℕ) : F P) by simp [bytesF]]
  exact ZMod.val_natCast_of_lt (lt_trans (x.get! i).toNat_lt (by rw [P_eq']; norm_num))

theorem toBA_bytesF {x : ByteArray} (h : x.size = 32) : FlashVerify.Bytes.toBA (bytesF x) = x := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [FlashVerify.Bytes.toBA, Vector.size_toArray]
    exact h.symm
  · intro i h1 h2
    have hi : i < 32 := by simpa only [FlashVerify.Bytes.toBA, Vector.size_toArray] using h1
    simp only [FlashVerify.Bytes.toBA, Vector.toArray_map, Array.getElem_map, Vector.getElem_toArray]
    unfold FlashVerify.Bytes.u8
    rw [bytesF_val x i hi, UInt8.ofNat_toNat]
    simp [ByteArray.get!, getElem!_pos x.data i h2]

/-- The `a` bits of `p`, low first (as RC-2W's `bitsOf`). -/
def posBits (a p : ℕ) : Vector (F P) a := Vector.ofFn fun i => ((p / 2 ^ i.val % 2 : ℕ) : F P)

theorem posBits_get (a p t : ℕ) (ht : t < a) : (posBits a p)[t] = ((p / 2 ^ t % 2 : ℕ) : F P) := by
  simp [posBits]

theorem bitsN_posBits (a p : ℕ) : Merkle.GridRow.BitsN (posBits a p) := fun i => by
  rw [Fin.getElem_fin, posBits_get _ _ _ i.isLt]
  rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ i.val) with h | h <;> rw [h] <;> simp

theorem plN_posBits {a : ℕ} (p : ℕ) : ∀ n t, t + n ≤ a →
    Merkle.GridRow.plN (posBits a p) n t = p / 2 ^ t % 2 ^ n
  | 0, t, _ => by show 0 = _; rw [pow_zero, Nat.mod_one]
  | n + 1, t, h => by
    simp only [Merkle.GridRow.plN]
    rw [dif_pos (by omega), posBits_get _ _ _ (by omega),
      ZMod.val_natCast_of_lt (lt_trans (Nat.mod_lt _ (by norm_num)) (by rw [P_eq']; norm_num)),
      plN_posBits p n (t + 1) (by omega), div_succ, pow_succ', Nat.mod_mul]

theorem posN_posBits {a p : ℕ} (hp : p < 2 ^ a) : posN (posBits a p) = p := by
  show Merkle.GridRow.plN (posBits a p) a 0 = p
  rw [plN_posBits p a 0 (by omega), pow_zero, Nat.div_one, Nat.mod_eq_of_lt hp]

/-- **One slot's path check, on values** (decidable; what the arm step runs): a 32-byte leaf
digest, `d` path digests of 32 bytes, the position inside the tree (`pos < 2^d`), and the path
folds from the leaf to `root` under the vertex hash `vtx cfg` (`= Merkle.Proto.vh cfg` on 32-byte
inputs, `vhT_eq`; the executable's node law, `nodeLaw_famFQ`). -/
def PathOK (cfg root : ByteArray) (d pos : ℕ) (lf : ByteArray) (path : List ByteArray) : Bool :=
  decide (lf.size = 32) && decide (path.length = d) && path.all (fun x => decide (x.size = 32)) &&
    decide (pos < 2 ^ d) && ((foldPath (vtx cfg) pos lf path).data == root.data)

theorem pathOK_spec {cfg root : ByteArray} {d pos : ℕ} {lf : ByteArray} {path : List ByteArray}
    (h : PathOK cfg root d pos lf path = true) :
    lf.size = 32 ∧ path.length = d ∧ (∀ x ∈ path, x.size = 32) ∧ pos < 2 ^ d ∧
      foldPath (vtx cfg) pos lf path = root := by
  simp only [PathOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, ByteArray.ext h5⟩

/-- The values along a path: the leaf at height 0, then each parent from the node and the path
digest, ordered by the position's bit. -/
def climb (H : ByteArray → ByteArray → ByteArray) (pos : ℕ) (lf : ByteArray)
    (path : List ByteArray) : ℕ → ByteArray
  | 0 => lf
  | t + 1 => if pos / 2 ^ t % 2 = 0 then H (climb H pos lf path t) (path.getD t ByteArray.empty)
      else H (path.getD t ByteArray.empty) (climb H pos lf path t)

theorem climb_hashed (H : ByteArray → ByteArray → ByteArray) (d pos : ℕ) (lf : ByteArray)
    (path : List ByteArray) :
    PathHashed H d (climb H pos lf path) (fun t => path.getD t ByteArray.empty)
      (fun t => pos / 2 ^ t) := fun _ _ => rfl

theorem climb_top (H : ByteArray → ByteArray → ByteArray) {d : ℕ} (pos : ℕ) (lf : ByteArray)
    {path : List ByteArray} (hl : path.length = d) :
    climb H pos lf path d = foldPath H pos lf path := by
  have h := fold_of_path (climb_hashed H d pos lf path) path 0 (by omega) (fun i hi => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ hi])
  rw [pow_zero, Nat.div_one, Nat.zero_add, hl] at h
  exact h.symm

/-- One checked slot `(pos, leaf digest, path)` as a 1-slot grid message (one tree, `a = d`). -/
def oneB (cfg root : ByteArray) (d : ℕ) (s : ℕ × ByteArray × List ByteArray) :
    OMsgP 1 d 1 d (F P) :=
  ⟨⟨bytesF cfg, #v[posBits d s.1], #v[bytesF s.2.1], #v[bytesF root]⟩,
    #v[Vector.ofFn fun t : Fin d => bytesF (s.2.2.getD t.val ByteArray.empty)]⟩

theorem pathCells_toList {d : ℕ} {p : List ByteArray} (hl : p.length = d)
    (hs : ∀ x ∈ p, x.size = 32) :
    (Vector.ofFn fun t : Fin d => bytesF (p.getD t.val ByteArray.empty)).toList.map digestOf = p := by
  apply List.ext_getElem
  · simp [hl]
  · intro n h1 h2
    simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ h2]
    exact toBA_bytesF (hs _ (List.getElem_mem h2))

/-- **A checked slot meets the forest guarantee** (no collision): its 1-slot message `oneB`. -/
theorem oneB_gtp {cfg root : ByteArray} {d : ℕ} {s : ℕ × ByteArray × List ByteArray}
    (hc : cfg.size = 32) (h : PathOK cfg root d s.1 s.2.1 s.2.2 = true) :
    ForestGTP d (oneB cfg root d s) := by
  obtain ⟨hl, hlen, hps, hpos, hf⟩ := pathOK_spec h
  have hcfg : digestOf (oneB cfg root d s).base.cfg = cfg := toBA_bytesF hc
  have hH := climb_hashed (vtx cfg) d s.1 s.2.1 s.2.2
  have hsz := size_path (vhSized cfg) hH hl
  have htop : climb (vtx cfg) s.1 s.2.1 s.2.2 d = root := by
    rw [climb_top _ _ _ hlen]; exact hf
  have hroot : root.size = 32 := htop ▸ hsz d le_rfl
  have hq : s.1 / 2 ^ d = 0 := Nat.div_eq_of_lt hpos
  refine forestGTP_of_chain (le_refl d) (oneB cfg root d s) (fun _ => s.1)
    (fun _ => climb (vtx cfg) s.1 s.2.1 s.2.2) (fun _ t => s.2.2.getD t ByteArray.empty)
    (fun k => by rw [Fin.fin_one_eq_zero k]; exact (posN_posBits hpos).symm)
    (fun k => by rw [Fin.fin_one_eq_zero k]; exact bitsN_posBits d s.1) ?_
    (fun _ => by rw [hq]; exact Nat.one_pos)
    (fun k => by rw [Fin.fin_one_eq_zero k]; exact (toBA_bytesF hl).symm)
    (fun k t ht => ?_)
  · rw [hcfg]
    refine ⟨fun _ _ _ => le_rfl, fun _ => hH, fun _ => ?_, fun k hk => absurd hk (by omega)⟩
    rw [hq, htop, Merkle.GridRowT.rootOfT, dif_pos Nat.one_pos]
    exact (toBA_bytesF hroot).symm
  · rw [Fin.fin_one_eq_zero k]
    have hs : (s.2.2.getD t ByteArray.empty).size = 32 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hps _ (List.getElem_mem _)
    show s.2.2.getD t ByteArray.empty =
      digestOf ((Vector.ofFn fun t : Fin d => bytesF (s.2.2.getD t.val ByteArray.empty))[t])
    rw [Vector.getElem_ofFn]
    exact (toBA_bytesF hs).symm

section Match
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-- A grid message's paths as the executable's digests (`slotPaths`, mapped by `bytesToDig`). -/
def slotPathsDig {N a T d : ℕ} (m : OMsgP N a T d (F P)) :
    List (ℕ × List (_root_.Iop.Dig 256)) :=
  (slotPaths m).map fun y => (y.1, y.2.map _root_.Run.bytesToDig)

/-- `ForestGTP`'s `PathsOK`, on the executable's digests. -/
theorem pathsOK_dig {N a T d : ℕ} (m : OMsgP N a T d (F P)) (V : ℕ → ℕ → ByteArray)
    (hP : Merkle.PathsOK (fun e i => V (e + (a - d)) i) d (slotPaths m)) :
    Merkle.PathsOK (fun e i => _root_.Run.bytesToDig (V (e + (a - d)) i)) d (slotPathsDig m) := by
  intro x hx t ht hfirst hno
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have e := hP y hy t ht
    (fun z hz he => hfirst (z.1, z.2.map _root_.Run.bytesToDig) (List.mem_map.2 ⟨z, hz, rfl⟩) he)
    (fun z hz => hno (z.1, z.2.map _root_.Run.bytesToDig) (List.mem_map.2 ⟨z, hz, rfl⟩))
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
  simp only at e ⊢
  rw [getD_map_toList _ _ _ ht] at e
  rw [List.map_map, getD_map_toList _ _ _ ht, Function.comp_apply, e]

/-- **Layer 0: `ForestMatch` from one grid message.** For any message `m` with `ForestGTP d m` and
an executable forest `Fo` of depth `d` whose roots are the message's, whose leaf numbers rise and
are, as a set, the slots' positions, and where each check has *some* slot at its position whose
leaf digest its leaf query spells (`Leaf`) and whose path is the check's path: the message's
valuation gives the whole `ForestMatch`. `reads` comes from `PathsOK` (no set equality of paths
needed: repeated slots may carry other path cells), `leaf` for every slot from the one valuation. -/
theorem forestMatch_of_gtp {I X : Type} {L : BatchProtocolWithLeafBody I X}
    (Leaf : LeafIn L → ByteArray → Prop) (Fo : Forest 256 L) {N a T d : ℕ}
    (m : OMsgP N a T d (F P)) (hG : ForestGTP d m) (hdepth : Fo.depth = d)
    (hroots : ∀ x < T, Fo.treeRoot x = _root_.Run.bytesToDig (Merkle.GridRowT.rootOfT m.base x))
    (hidx_lt : Fo.idx.Pairwise (· < ·))
    (hidx : ∀ x, x ∈ Fo.idx ↔ ∃ j : Fin N, posN m.base.b[j] = x)
    (hleaf : ∀ e ∈ Fo.cs, ∃ j : Fin N, posN m.base.b[j] = e.1 * 2 ^ Fo.depth + e.2.j ∧
      Leaf e.2.inp (FlashVerify.Bytes.toBA m.base.lf[j]))
    (hpath : ∀ e ∈ Fo.cs, ∃ j : Fin N, posN m.base.b[j] = e.1 * 2 ^ Fo.depth + e.2.j ∧
      e.2.path = ((m.paths[j]).toList.map digestOf).map _root_.Run.bytesToDig) :
    ∃ V : ℕ → ℕ → ByteArray, Merkle.GridRowT.ForestGTV d m.base V ∧
      Merkle.GridRowT.ForestMatch Leaf Fo d m.base V := by
  obtain ⟨V, hV, hP⟩ := hG
  have hlf := hV.2.2.2.2.1
  refine ⟨V, hV, hdepth, hroots, hidx_lt, hidx, fun e he j hj => ?_, ?_⟩
  · obtain ⟨i, hi, hL⟩ := hleaf e he
    rw [← hlf j, hj, ← hi, hlf i]
    exact hL
  · have hsub : Merkle.PathsOK (fun e i => _root_.Run.bytesToDig (V (e + (a - Fo.depth)) i))
        Fo.depth (Merkle.leafPathsF Fo) := by
      rw [hdepth]
      refine pathsOK_sub _ d (slotPathsDig m) _ (fun x hx => ?_) (fun y hy => ?_)
        (pathsOK_dig m V hP)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        obtain ⟨j, hj, hp⟩ := hpath e he
        refine List.mem_map.2 ⟨(posN m.base.b[j], (m.paths[j]).toList.map digestOf),
          List.mem_ofFn.2 ⟨j, rfl⟩, ?_⟩
        rw [hj, hp]
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hz
        have hk : posN m.base.b[k] ∈ (Merkle.leafPathsF Fo).map Prod.fst := by
          rw [Merkle.map_fst_leafPathsF]
          exact (hidx _).2 ⟨k, rfl⟩
        obtain ⟨y', hy', e⟩ := List.mem_map.1 hk
        exact ⟨y', hy', e⟩
    have h := Merkle.reads_of_paths Fo (A := a) (fun e i => _root_.Run.bytesToDig (V e i)) hidx_lt
      hsub
    rw [h, hdepth, Merkle.sibVals_map]

/-! ## Layer 1: a tree reader's forest -/

/-- A sorted slot list has a present slot at every slot's position: the first slot there
(`SlotsOK.first`). -/
theorem present_at {W key a : ℕ} {ps : List ℕ} {N : ℕ} {sl : Vector (ColCells W (F P)) N}
    (hs : SlotsOK key a ps sl.toList) (j : Fin N) :
    ∃ i : Fin N, flagOf (sl[i]).present = true ∧ (sl[i]).pos.val = (sl[j]).pos.val := by
  classical
  have hex : ∃ i, ∃ h : i < N, (sl[i]'h).pos.val = (sl[j]).pos.val := ⟨j, j.2, rfl⟩
  obtain ⟨hi, hpos⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, hi⟩, ?_, hpos⟩
  have hl : Nat.find hex < sl.toList.length := by simpa using hi
  have hf := (hs.first (Nat.find hex) hl).2
  simp only [Vector.getElem_toList] at hf
  apply hf
  by_cases h0 : Nat.find hex = 0
  · exact Or.inl h0
  · refine Or.inr fun heq => Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      ⟨by omega, ?_⟩
    rw [heq]
    exact hpos

/-- **The arm side's half of one reader's `ForestMatch`** (what 4.7's arm ties prove about the
executable forest `Fo`, the reader's slots `sl`, salts, path digests `paths` and the root source's
value `rootSrc`). Stated on the reader's **present** slots (the first slot at each position: the
columns `colsOf` hands to the block), so the arm needs nothing about repeated slots.
* `depth`: `Fo` is one tree of the read's shape, opened whole (`Forest.split true`);
* `root`: `Fo`'s tree root is the source's root (core: `CoreRootsRel`; carry: the replayed carry's
  `rootOf`; item: `ItemRootsRel`);
* `idx_lt`: `Fo`'s leaf numbers rise (`ForestMatch.pairwise_forestsBX`);
* `idx`: `Fo`'s leaf numbers are, as a set, the read's drawn positions mod `2 ^ sh.a` (`ps`: the
  reader's drawn-position cells, `readPositions` when `ps = dr.poss`);
* `leaf`: each check's leaf query spells (`Leaf`) the leaf hash of the present slot's column at the
  check's position (the batch protocol's leaf body; `SpellsLeaf` at the executable family);
* `path`: each check's path (the file's) is the present slot's path cells. -/
structure ArmForestTie {I X : Type} {L : BatchProtocolWithLeafBody I X}
    (Leaf : LeafIn L → ByteArray → Prop) (Fo : Forest 256 L) (start : ByteArray) (sh : Fmt.Shape)
    (ps : List ℕ) {N : ℕ} (sl : Vector (ColCells sh.W (F P)) N) (salts : Fin N → ByteArray)
    (paths : Fin N → List ByteArray) (rootSrc : Option ByteArray) : Prop where
  depth : Fo.depth = sh.a
  root : ∀ r, rootSrc = some r → Fo.treeRoot 0 = _root_.Run.bytesToDig r
  idx_lt : Fo.idx.Pairwise (· < ·)
  idx : ∀ x, x ∈ Fo.idx ↔ x ∈ Fmt.listOf (ps.map (· % 2 ^ sh.a))
  leaf : ∀ e ∈ Fo.cs, ∀ j : Fin N, flagOf (sl[j]).present = true →
    (sl[j]).pos.val = e.1 * 2 ^ Fo.depth + e.2.j →
    Leaf e.2.inp (Merkle.leafHash Fmt.formatHash sh start (sl[j]).pos.val
      ((sl[j]).words.toList.map wordOf, salts j))
  path : ∀ e ∈ Fo.cs, ∀ j : Fin N, flagOf (sl[j]).present = true →
    (sl[j]).pos.val = e.1 * 2 ^ Fo.depth + e.2.j → e.2.path = (paths j).map _root_.Run.bytesToDig

/-- **What RC-2 exports toward `ForestMatch` (RC-2E; the statement 4.7's arm ties target).** For a
tree read whose reader row is sound (`(SlotsOK ∧ TreeOpened) ∨ Coll`: `TreeReaderB.sound`,
`ens_opened`, or RC-1's `tree` with no `Coll`), whose root cell is its source's root (the kind's
`RootsIn` at `T = 1`), and for an executable forest `Fo` meeting the arm's half `ArmForestTie`:
the reader's message `m` gives the executable's whole forest match (`∃ V, ForestGTV ∧ ForestMatch`,
the premise of `ForestMatch.Exec.runForests_famFQ_match`) at configuration `cfg`, or `Coll`. -/
def ForestMatchFromGrid : Prop :=
  ∀ {I X : Type} {L : BatchProtocolWithLeafBody I X} (Coll : Prop)
    (Leaf : LeafIn L → ByteArray → Prop) (Fo : Forest 256 L) (cfg start root : ByteArray)
    (sh : Fmt.Shape) (key : ℕ) (ps : List ℕ) {N : ℕ} (sl : Vector (ColCells sh.W (F P)) N)
    (salts : Fin N → ByteArray) (m : RoundChannel.OpenMsgOf N sh.a (F P))
    (coreRoots : ℕ → Option ByteArray) (c : ChainCarry) (taken : ℕ → ℕ → Option ByteArray)
    (itemRoots : ℕ → Option ByteArray) (src : RootSrc),
    ((SlotsOK key sh.a ps sl.toList ∧ TreeOpened cfg start root sh sl salts m) ∨ Coll) →
    rootOfSrc coreRoots c taken itemRoots src = some root →
    ArmForestTie Leaf Fo start sh ps sl salts (fun j => (m.paths[j]).toList.map digestOf)
      (rootOfSrc coreRoots c taken itemRoots src) →
    ((∃ V : ℕ → ℕ → ByteArray, Merkle.GridRowT.ForestGTV sh.a m.base V ∧
        Merkle.GridRowT.ForestMatch Leaf Fo sh.a m.base V) ∧
      FlashVerify.Bytes.toBA m.base.cfg = cfg) ∨ Coll

/-- **RC-2E proved**: `TreeOpened.forest` (the reader's `ForestGTP`), `slots_idx` (= `openedIdx`),
`TreeOpened.leaf`/`.pos`/`.root`/`.cfg`, a present slot at each position (`present_at`), and
`forestMatch_of_gtp` (`reads_of_paths` via `PathsOK`). -/
theorem forestMatchFromGrid : ForestMatchFromGrid := by
  intro I X L Coll Leaf Fo cfg start root sh key ps N sl salts m coreRoots c taken itemRoots src
    hR hsrc hA
  rcases hR with ⟨hS, hT⟩ | hC
  · refine Or.inl ⟨?_, hT.cfg⟩
    have hidx : ∀ x, x ∈ Fo.idx ↔ ∃ j : Fin N, posN m.base.b[j] = x := fun x => by
      rw [hA.idx x]
      exact RoundChannel.slots_idx hT.pos hS x
    -- a present slot at each check's position
    have hat : ∀ e ∈ Fo.cs, ∃ i : Fin N, flagOf (sl[i]).present = true ∧
        (sl[i]).pos.val = e.1 * 2 ^ Fo.depth + e.2.j ∧
        posN m.base.b[i] = e.1 * 2 ^ Fo.depth + e.2.j := fun e he => by
      obtain ⟨j, hj⟩ := (hidx _).1 (List.mem_map.2 ⟨e, he, rfl⟩)
      obtain ⟨i, hpr, hi⟩ := present_at hS j
      have hi' : (sl[i]).pos.val = e.1 * 2 ^ Fo.depth + e.2.j := by rw [hi, ← hT.pos j, hj]
      exact ⟨i, hpr, hi', by rw [hT.pos i, hi']⟩
    refine forestMatch_of_gtp Leaf Fo m hT.forest hA.depth (fun x hx => ?_) hA.idx_lt hidx
      (fun e he => ?_) (fun e he => ?_)
    · obtain rfl : x = 0 := by omega
      rw [hA.root root hsrc, Merkle.GridRowT.rootOfT, dif_pos hx, ← hT.root]
      rfl
    · obtain ⟨i, hpr, hi, hb⟩ := hat e he
      refine ⟨i, hb, ?_⟩
      show Leaf e.2.inp (digestOf m.base.lf[i])
      rw [hT.leaf i]
      exact hA.leaf e he i hpr hi
    · obtain ⟨i, hpr, hi, hb⟩ := hat e he
      exact ⟨i, hb, hA.path e he i hpr hi⟩
  · exact Or.inr hC

/-- **Any route-B tree reader**: an accepted reader row (its circuit's spec), the kind's root
source and the arm's half give the forest match, or `Coll`. -/
theorem reader_forestMatch {I X : Type} {L : BatchProtocolWithLeafBody I X}
    {cfg start : ByteArray} {sh : Fmt.Shape} {key N : ℕ} {Coll : Prop}
    (tr : TreeReaderB cfg start sh key N Coll) (i : tr.In (F P)) (o : unit (F P))
    (data : ProverData (F P)) (hspec : tr.circuit.Spec i o data)
    (Leaf : LeafIn L → ByteArray → Prop) (Fo : Forest 256 L)
    (coreRoots : ℕ → Option ByteArray) (c : ChainCarry) (taken : ℕ → ℕ → Option ByteArray)
    (itemRoots : ℕ → Option ByteArray) (src : RootSrc)
    (hsrc : rootOfSrc coreRoots c taken itemRoots src = some (tr.rootIn i))
    (hA : ArmForestTie Leaf Fo start sh (tr.possOf i) (tr.slotsOf i) (tr.saltsOf i)
      (fun j => ((tr.msgOf i).paths[j]).toList.map digestOf)
      (rootOfSrc coreRoots c taken itemRoots src)) :
    ((∃ V : ℕ → ℕ → ByteArray, Merkle.GridRowT.ForestGTV sh.a (tr.msgOf i).base V ∧
        Merkle.GridRowT.ForestMatch Leaf Fo sh.a (tr.msgOf i).base V) ∧
      FlashVerify.Bytes.toBA (tr.msgOf i).base.cfg = cfg) ∨ Coll :=
  forestMatchFromGrid Coll Leaf Fo cfg start (tr.rootIn i) sh key (tr.possOf i) (tr.slotsOf i)
    (tr.saltsOf i) (tr.msgOf i) coreRoots c taken itemRoots src (tr.sound i o data hspec) hsrc hA

/-! ## `ForestSide`: the value-level interface agreed with the 4.7 arm ties

The arm step (lane arm-ties, A3/A6) checks each opened slot's path decidably at the value level
(`PathOK`) and knows the executable forest `Fo`'s depth, root, leaf numbers and paths. `ForestSide`
turns strictly sorted, path-checked slots into the grid message, valuation and reads that
`ForestMatch` needs (one tree, `T = 1`, `a = d`), or a collision (`joinFB`). The arm adds the `leaf`
field from `toBA m.lf[j] = leaf digest`. -/

/-- **`ForestSide` (RC-2E, agreed with the 4.7 arm ties).** Strictly sorted slots
`(pos, leaf digest, path)` of one tree of depth `d`, each passing `PathOK` under a 32-byte
configuration `cfg` and a 32-byte `root`, and an executable forest `Fo` of depth `d` whose root is
`root`, whose leaf numbers are the slots' positions and whose (leaf number, path) list is the slots':
then a grid message `m` (`N = sl.length` slots, `a = d`, `T = 1`) and valuation `V` with
`ForestGTV`, `m`'s configuration, root, positions and leaf digests the given ones, and the
executable's reads `sibVals` of `V` (`ForestMatch.reads`); or a collision. With the arm's `leaf`
field (`Leaf e.inp (leaf digest)`) this is `ForestMatch Leaf Fo d m V` (`depth`, `roots`, `idx_lt`,
`idx_mem` follow from the premises and `m`'s positions). -/
def ForestSide (Blake2bCollision : Prop) : Prop :=
  ∀ {I X : Type} {L : BatchProtocolWithLeafBody I X} (Fo : Forest 256 L) (cfg root : ByteArray)
    (d : ℕ) (sl : List (ℕ × ByteArray × List ByteArray)),
    cfg.size = 32 → root.size = 32 → sl.Pairwise (fun s t => s.1 < t.1) →
    (∀ s ∈ sl, PathOK cfg root d s.1 s.2.1 s.2.2 = true) →
    Fo.depth = d → Fo.treeRoot 0 = _root_.Run.bytesToDig root → Fo.idx = sl.map (·.1) →
    Merkle.leafPathsF Fo = sl.map (fun s => (s.1, s.2.2.map _root_.Run.bytesToDig)) →
    (∃ (a : ℕ) (m : Merkle.GridRowT.OMsgFT sl.length a 1 (F P)) (V : ℕ → ℕ → ByteArray),
      d ≤ a ∧ Merkle.GridRowT.ForestGTV d m V ∧ FlashVerify.Bytes.toBA m.cfg = cfg ∧
      Merkle.GridRowT.rootOfT m 0 = root ∧
      (∀ j : Fin sl.length, posN m.b[j] = (sl.get j).1 ∧
        FlashVerify.Bytes.toBA m.lf[j] = (sl.get j).2.1) ∧
      Fo.reads = (Merkle.sibVals a d V Fo.idx).map _root_.Run.bytesToDig) ∨ Blake2bCollision

/-- **`ForestSide` proved**, for any collision proposition that a vertex collision implies
(`vertexCollision_blake2b`, lane/enc-k12 c5b7dd6, gives it for the contract's
`Blake2bCollision`): each slot's `oneB` meets `ForestGTP` (`oneB_gtp`), `joinFB` joins them
(sorted), and `ReadsFact` (`reads`) gives the reads. -/
theorem forestSide {Coll : Prop} (hB : ∀ c : ByteArray, VertexCollision c → Coll) :
    ForestSide Coll := by
  intro I X L Fo cfg root d sl hc hr hsort hok hdep _htr hidx hpaths
  have hspec := fun k : Fin sl.length => pathOK_spec (hok _ (List.get_mem sl k))
  have hG : ∀ k : Fin sl.length, ForestGTP d (oneB cfg root d (sl.get k)) :=
    fun k => oneB_gtp hc (hok _ (List.get_mem sl k))
  have hp1 : ∀ k : Fin sl.length, posN (oneB cfg root d (sl.get k)).base.b[0] = (sl.get k).1 :=
    fun k => posN_posBits (hspec k).2.2.2.1
  have hmono : Monotone fun k : Fin sl.length => posN (oneB cfg root d (sl.get k)).base.b[0] := by
    intro i j hij
    show posN (oneB cfg root d (sl.get i)).base.b[0] ≤ posN (oneB cfg root d (sl.get j)).base.b[0]
    rw [hp1, hp1]
    rcases lt_or_eq_of_le hij with h | h
    · exact le_of_lt (List.pairwise_iff_get.1 hsort i j h)
    · rw [h]
  rcases joinFB hB (bytesF cfg) #v[bytesF root] (fun k => oneB cfg root d (sl.get k)) (le_refl d)
    (fun _ => rfl) (fun _ => rfl) hG hmono with hJ | hC
  · left
    have hpos : ∀ k : Fin sl.length,
        posN (joinVec (bytesF cfg) #v[bytesF root] (fun k => oneB cfg root d (sl.get k))).base.b[k] =
          (sl.get k).1 := fun k => by
      rw [← hp1 k]; simp [joinVec]
    have hpath : ∀ k : Fin sl.length,
        ((joinVec (bytesF cfg) #v[bytesF root] (fun k => oneB cfg root d (sl.get k))).paths[k]).toList.map
          digestOf = (sl.get k).2.2 := fun k => by
      rw [← pathCells_toList (hspec k).2.1 (hspec k).2.2.1]
      simp [joinVec, oneB]
    have hslot : (slotPaths (joinVec (bytesF cfg) #v[bytesF root]
        (fun k => oneB cfg root d (sl.get k)))).map (fun y => (y.1, y.2.map _root_.Run.bytesToDig)) =
        sl.map (fun s => (s.1, s.2.2.map _root_.Run.bytesToDig)) := by
      unfold slotPaths
      conv_rhs => rw [← List.ofFn_get sl]
      rw [List.map_ofFn, List.map_ofFn]
      congr 1
      funext k
      simp only [Function.comp]
      rw [hpos k, hpath k]
    obtain ⟨V, hV, hR⟩ := MerkleGrid.reads Fo sl.length d 1 d
      (joinVec (bytesF cfg) #v[bytesF root] (fun k => oneB cfg root d (sl.get k))) (le_refl d) hdep
      (by rw [hidx]; exact List.pairwise_map.2 hsort) (fun x => by rw [hpaths, hslot]) hJ
    have hlf : ∀ k : Fin sl.length,
        (joinVec (bytesF cfg) #v[bytesF root] (fun k => oneB cfg root d (sl.get k))).base.lf[k] =
          bytesF (sl.get k).2.1 := fun k => by simp [joinVec, oneB]
    have hR0 : (joinVec (bytesF cfg) #v[bytesF root] (fun k => oneB cfg root d (sl.get k))).base.R =
        #v[bytesF root] := rfl
    refine ⟨d, (joinVec (bytesF cfg) #v[bytesF root] (fun k => oneB cfg root d (sl.get k))).base, V,
      le_refl d, hV, toBA_bytesF hc, ?_, fun j => ⟨hpos j, ?_⟩, hR⟩
    · rw [Merkle.GridRowT.rootOfT, dif_pos Nat.one_pos, hR0]
      exact toBA_bytesF hr
    · rw [hlf j]
      exact toBA_bytesF (hspec j).1
  · exact Or.inr hC

end Match

/-! ## At RC-2's ensemble -/

section Ens
open Air.Flat
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch
open FlashVerify.Lane.Head.RoundChannel (baOf cfgF omsg)
open FlashVerify.Transcript.Call (wordsBA)

/-- **In RC-2's ensemble** (`ens`: chips, vertex table, grid table, route-B reader): every row of the
reader table of an accepted witness, with the kind's root source and the arm's half for an
executable forest `Fo`, gives that forest's match against the row's joined message, or a
`Blake2bCollision` (from `hB`; `vertexCollision_blake2b`, lane/enc-k12 c5b7dd6, discharges it). -/
theorem ens_forestMatch {Blake2bCollision : Prop}
    (hB : ∀ c : ByteArray, VertexCollision c → Blake2bCollision)
    (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
    (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)
    (hpa : 2 ^ sh.a < P) (balance : Balance (F P)) (hN : N < P) (han : sh.a ≤ nb)
    (hnb : 2 ^ nb < P) (hA2 : 2 ^ (sh.a + 1) < P) (hkey : key < P)
    (witness : EnsembleWitness (ens sh s8 key nb N sw cv h4 h64 ha hpa balance).ensemble)
    (hcon : witness.Constraints) (hfit : witness.InteractionsFit balance)
    (hbal : witness.Balanced balance) (table : Table (F P)) (ht : table ∈ witness.tables)
    (hcomp : table.component = readerComp sh s8 key nb N sw cv h4 h64 ha)
    (row : Array (F P)) (hrow : row ∈ table.table)
    {I X : Type} {L : BatchProtocolWithLeafBody I X} (LeafP : LeafIn L → ByteArray → Prop)
    (Fo : Forest 256 L) (coreRoots : ℕ → Option ByteArray) (c : ChainCarry)
    (taken : ℕ → ℕ → Option ByteArray) (itemRoots : ℕ → Option ByteArray) (src : RootSrc)
    (hsrc : rootOfSrc coreRoots c taken itemRoots src =
      some (digestOf ((readerComp sh s8 key nb N sw cv h4 h64 ha).rowInput
        (table.environment row)).t.root))
    (hA : let i := (readerComp sh s8 key nb N sw cv h4 h64 ha).rowInput (table.environment row)
      ArmForestTie LeafP Fo (wordsBA sw.toList) sh (i.t.dp.toList.map posOf) i.t.slots
        (fun j => wordsBA ((i.t.salts[j]).toList.map wordOf))
        (fun j => ((omsg (cfgF cv) i.t).paths[j]).toList.map digestOf)
        (rootOfSrc coreRoots c taken itemRoots src)) :
    let i := (readerComp sh s8 key nb N sw cv h4 h64 ha).rowInput (table.environment row)
    ((∃ V : ℕ → ℕ → ByteArray, Merkle.GridRowT.ForestGTV sh.a (omsg (cfgF cv) i.t).base V ∧
        Merkle.GridRowT.ForestMatch LeafP Fo sh.a (omsg (cfgF cv) i.t).base V) ∧
      FlashVerify.Bytes.toBA (omsg (cfgF cv) i.t).base.cfg = baOf cv) ∨ Blake2bCollision :=
  forestMatchFromGrid Blake2bCollision LeafP Fo (baOf cv) (wordsBA sw.toList) _ sh key _ _ _ _
    coreRoots c taken itemRoots src
    (ens_opened sh s8 key nb N sw cv h4 h64 ha hpa balance hB hN han hnb hA2 hkey witness hcon hfit
      hbal table ht hcomp row hrow) hsrc hA

end Ens

end FlashVerify.Lane.Head.MerkleGrid
