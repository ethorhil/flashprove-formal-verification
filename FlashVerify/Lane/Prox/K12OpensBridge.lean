import FlashVerify.Lane.Head.MerkleGrid.Facts
import FlashVerify.Lane.Prox.K12ChunkBaseReadG
import FlashVerify.Lane.Prox.K12OpensSplit
import FlashVerify.Lane.Head.RoundChannel.SlotStart

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! # Route (A), chunk side: `TreeOpened → opensOK` for K12's base part (prox, 14 Nov)

`K12ChunkBaseReadG.commit_readG` takes the guard's opening part as two plain hypotheses
(`hopens : Arm.opensOK …` and `hcols : leaves.map Arm.colOfLeaf = colsOf sl`). This file produces
`leaves` with both from the open circuit's soundness (`K12ChunkRead.open_sound`).

**Statements.**
* `pathOK_of_opened` (any tree): `TreeOpened cfg start root sh sl salts m →
  ∃ path, ∀ j, Arm.pathOKB cfg root sh.a (sl[j]).pos.val (leafHash … (sl[j]) (salts j)) (path j)`.
* `opens_of_open` (K12's base part, the hypotheses of `K12ChunkBaseRead.ready`'s open half):
  `∃ leaves, Arm.opensOK X rts [d1, d2] ((views lab o).map (·.drawn)) (inputOf o cols).rounds
  leaves = true ∧ leaves.map Arm.colOfLeaf = colsOf tree.slots.toList`.
* `hroot_of_cut`: discharges `hroot` from a carry cut.

**No collision disjunct.** `leaves` is an existential witness, so each leaf's path is ours to
choose. We read it off the valuation `V` of `ForestGTP` (`pathOfV`: the sibling values, normalized
to 32 bytes by `nm`, which `vhT` cannot see). `ForestGTV`'s `PCons` makes `V` hash-consistent on
every ancestor of every slot, its leaves are the slots' leaf digests and its top is the root, so the
fold climbs to the root by `fold_of_path`. No step inverts a hash, hence no `Coll`. (Head's
`ForestSide`/`forestMatchFromGrid` need `Coll` for the other direction: from checked per-slot paths
*to* a forest, which must merge paths that share nodes.) The message's own path cells (`m.paths`)
are not used and could not be: `PathsOK` pins a slot's path cell only at a lone sibling.

**Remaining hypotheses of `opens_of_open`** (ties of the arm context `X` to the circuit's
constants and start cells): `hcfg : X.cfg = baOf cv`, `hrun : X.run = wordsBA (st.toList.map wordOf)`,
`hsalt : X.saltB = 8 * s8`, and the root tie
`hroot : (rts ++ (inputOf o cols).rounds.flatMap (rootsOf ·.1))[slot.val]? = some (digestOf roots[slot])`.
`slotPlan` looks an own tree's root up in the roots sent so far plus both rounds' roots, which is
exactly the after-carry's roots: `commit_read` reports `c'.roots = s.chain.roots ++
(inputOf o cols).rounds.flatMap (rootsOf ·.1)`. So `hroot` follows (`hroot_of_cut`, via
`K12ChunkRead.own_root`) when the open circuit's `roots` vector is a carry cut `x` of `c'`
(`x.Holds c'`, `x.roots = roots`) with `slot.val < x.nRoots.val`; `ready` itself leaves `roots`
free, so that wiring is the chunk's job.

## ⚠️ Status of `opens_of_open`'s remaining hypotheses (lead's ruling, 14 Nov). None of them is closed.

* `hroot`: **class (b)**. It crosses the after-carry cut. `hroot_of_cut` derives it from
  `x : CarryCut R` at `c'` and `commit_read`'s `c'.roots = rts ++ …`, once the chunk feeds the open
  circuit's `roots` from that cut's cells. Not wired yet (`ready` leaves `roots` free).
* `hcfg : X.cfg = baOf cv` and `hsalt : X.saltB = 8 * s8`: **INSTANTIATION OBLIGATIONS**, not (a),
  (b) or (c). The instance construction must set the static circuit parameter to the public value and
  cite it. **Public-value check, from the format spec (not Lean):** the configuration's digest is
  "computed from the public files" (upstream `docs/format/FORMAT.md:64`, R4.9). The salt width is
  "the third … of the plan's eight words" (`FORMAT.md:885-886`, R4.3). Not checked in Lean: that
  `BCtx.cfg`/`saltB` at the instance are those values.
* `hrun`: **ROUTE (i) TAKEN (Gate C; rulings 188 Q2 / 231).** A chain's run value is built from 32
  random bytes that sit **in the proof file** (`FORMAT.md:877`, case (a) of R4.5;
  `10-proof-file.md:179`), so it is per-proof, prover-supplied data. ~~`hrun : X.run = wordsBA sw`
  with `sw` a static parameter of `openCircuit`~~ is **struck**: it matched a per-proof value with a
  family parameter. `opens_of_open` now takes the tree fact from Head's start-from-cells reader
  (`TreeSpecS`, `RoundChannel/SlotStart.lean`) with four start word cells `st`, and
  `hrun : X.run = wordsBA (st.toList.map wordOf)` ties the context's run value (at
  `X := BCtx.of K R`, `R.run` from the state) to those cells. Both sides are per-proof: **class (b)**,
  the cut carries the run value (`StartTie` in `docs/lane-notes/PROX-GATEC-STATE.md`). Not yet paid:
  the chunk that composes `treeSC` must take `st` from cells tied to the chain's `RunCtx`
  (`ArmCut.RunCtxH`).

**`StartTie` (ruling 252 Q3): `hrun : Rc.run = wordsBA (st.toList.map wordOf)` is class (b), OPEN,
premise side, owners Prox + Front run stack (3).** It is a hypothesis of `opens_of_open` (and of
`K12PathHalf.basePart_guarded`); nothing in this branch discharges it. -/

namespace FlashVerify.Lane.Prox.K12OpensBridge

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.MerkleGrid (foldPath PathHashed fold_of_path nm nm_of_size size_nm
  div_succ size_digestOf)

/-! ## Part 1: one tree opened gives every slot a checked path (no collision disjunct) -/

/-- The sibling place of `i` (same parent, other child). -/
def sibP (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

/-- The path of the slot at position `y` in a tree of depth `a`, read off a node valuation `V`
(depth `a - t` is level `t` above the leaves): the sibling values, normalized to 32 bytes. -/
def pathOfV (V : ℕ → ℕ → ByteArray) (a y : ℕ) : List ByteArray :=
  List.ofFn fun t : Fin a => nm (V (a - t.val) (sibP (y / 2 ^ t.val)))

theorem nm_nm (x : ByteArray) :
    _root_.Run.digToBytes (_root_.Run.bytesToDig (_root_.Run.digToBytes (_root_.Run.bytesToDig x))) =
      _root_.Run.digToBytes (_root_.Run.bytesToDig x) :=
  nm_of_size (size_nm x)

/-- `vhT` reads its inputs as digests, so normalizing an input changes nothing. -/
theorem vhT_nm_right (c l r : ByteArray) :
    Merkle.GridRowT.vhT c l (nm r) = Merkle.GridRowT.vhT c l r := by
  unfold Merkle.GridRowT.vhT
  rw [nm_nm]

theorem vhT_nm_left (c l r : ByteArray) :
    Merkle.GridRowT.vhT c (nm l) r = Merkle.GridRowT.vhT c l r := by
  unfold Merkle.GridRowT.vhT
  rw [nm_nm]

/-- **One tree opened: each slot's leaf, with the path read off the forest valuation, passes the
arm's path check** against the tree's root. No collision disjunct: the valuation `V` of
`ForestGTP` is consistent (`PCons`) on every ancestor of every slot, so folding the slot's leaf
digest with `V`'s sibling values (normalized to 32 bytes, which `vhT` cannot see) climbs to `V`'s
top, the root. The message's own path cells are *not* used: `PathsOK` pins them only at lone
siblings. -/
theorem pathOK_of_opened {cfg start root : ByteArray} {sh : Fmt.Shape} {N : ℕ}
    {sl : Vector (ColCells sh.W (F P)) N} {salts : Fin N → ByteArray}
    {m : OpenMsgOf N sh.a (F P)} (h : TreeOpened cfg start root sh sl salts m) :
    ∃ path : Fin N → List ByteArray, ∀ j : Fin N,
      Arm.pathOKB cfg root sh.a (sl[j]).pos.val
        (Merkle.leafHash Fmt.formatHash sh start (sl[j]).pos.val
          ((sl[j]).words.toList.map wordOf, salts j)) (path j) = true := by
  obtain ⟨V, ⟨-, -, hT, hP, hlf, htop⟩, -⟩ := h.forest
  have hc : FlashVerify.Bytes.toBA m.base.cfg = cfg := h.cfg
  refine ⟨fun j => pathOfV V sh.a (sl[j]).pos.val, fun j => ?_⟩
  have hy := h.pos j
  set y := (sl[j]).pos.val with hydef
  have hT0 : y / 2 ^ sh.a = 0 := by
    have := hT j
    rw [hy] at this
    exact Nat.lt_one_iff.mp this
  have hlt : y < 2 ^ sh.a := by
    rcases Nat.lt_or_ge y (2 ^ sh.a) with h' | h'
    · exact h'
    · exact absurd (Nat.div_pos h' (Nat.two_pow_pos _)) (by omega)
  -- the hashed path along the valuation
  have hH : PathHashed (Merkle.GridRowT.vhT cfg) sh.a (fun t => V (sh.a - t) (y / 2 ^ t))
      (fun t => nm (V (sh.a - t) (sibP (y / 2 ^ t)))) (fun t => y / 2 ^ t) := by
    intro t ht
    have e := hP t ht (y / 2 ^ (t + 1)) ⟨j, by beta_reduce; rw [hy]⟩
    rw [hc] at e
    simp only
    rw [e, div_succ]
    unfold sibP
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ t) with h0 | h1
    · rw [if_pos h0, if_pos h0, vhT_nm_right]
      have q2 : 2 * (y / 2 ^ t / 2) + 1 = y / 2 ^ t + 1 := by omega
      have q1 : 2 * (y / 2 ^ t / 2) = y / 2 ^ t := by omega
      rw [q2, q1]
    · rw [if_neg (by omega), if_neg (by omega), vhT_nm_left]
      have q1 : 2 * (y / 2 ^ t / 2) + 1 = y / 2 ^ t := by omega
      have q2 : 2 * (y / 2 ^ t / 2) = y / 2 ^ t - 1 := by omega
      rw [q1, q2]
  have hf := fold_of_path hH (pathOfV V sh.a y) 0 (by simp [pathOfV]) (fun i hi => by
    simp [pathOfV])
  simp only [pow_zero, Nat.div_one, Nat.sub_zero, Nat.zero_add, pathOfV, List.length_ofFn] at hf
  have hleaf : V sh.a y = Merkle.leafHash Fmt.formatHash sh start y
      ((sl[j]).words.toList.map wordOf, salts j) := by
    rw [← h.leaf j, ← hy]; exact hlf j
  have hroot : V 0 (y / 2 ^ sh.a) = root := by
    have := htop j
    rw [hy, Nat.sub_self] at this
    rw [← this, hT0, Merkle.GridRowT.rootOfT, dif_pos Nat.one_pos]
    exact h.root
  rw [hleaf, Nat.sub_self] at hf
  simp only [Arm.pathOKB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨?_, by simp [pathOfV]⟩, fun x hx => ?_⟩, hlt⟩, ?_⟩
  · rw [← h.leaf j]; exact size_digestOf _
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
    exact size_nm _
  · show (foldPath (Merkle.GridRowT.vhT cfg) y _ (pathOfV V sh.a y)).data = root.data
    unfold pathOfV
    rw [hf, hroot]

/-! ## Part 2: K12's base part — the leaves, `opensOK` and the columns -/

open FlashVerify.Lane.Prox.K12ChunkBaseRead (Saved openSaved inputOf views)

theorem toList_eq_map_finRange {α : Type} {N : ℕ} (v : Vector α N) :
    v.toList = (List.finRange N).map fun j => v[j] := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp

/-- A plan of one repeated slot, as long as the leaves, each leaf passing it. -/
theorem forall₂_const (X : Arm.BCtx) (p : Arm.Slot) :
    ∀ (L : List ℕ) (ls : List OpenedLeaf), L.length = ls.length →
      (∀ l ∈ ls, Arm.slotOK X p l = true) →
      List.Forall₂ (fun p l => Arm.slotOK X p l = true) (L.map fun _ => p) ls
  | [], [], _, _ => .nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | _ :: L, l :: ls, hl, h =>
    .cons (h l (by simp)) (forall₂_const X p L ls (by simpa using hl)
      (fun l' hl' => h l' (by simp [hl'])))

/-- The leaf of slot `j`: the slot's key, position and words, its salt, and a path. -/
def leafOf {W N : ℕ} (sl : Vector (ColCells W (F P)) N) (salts : Fin N → ByteArray)
    (path : Fin N → List ByteArray) (j : Fin N) : OpenedLeaf :=
  ⟨(sl[j]).key.val, (sl[j]).pos.val, (sl[j]).words.toList.map wordOf, salts j, path j⟩

/-- The leaves of the present slots, in order. -/
def leavesOf {W N : ℕ} (sl : Vector (ColCells W (F P)) N) (salts : Fin N → ByteArray)
    (path : Fin N → List ByteArray) : List OpenedLeaf :=
  ((List.finRange N).filter fun j => flagOf (sl[j]).present).map (leafOf sl salts path)

theorem cols_leavesOf {W N : ℕ} (sl : Vector (ColCells W (F P)) N) (salts : Fin N → ByteArray)
    (path : Fin N → List ByteArray) :
    (leavesOf sl salts path).map Arm.colOfLeaf = colsOf sl.toList := by
  rw [toList_eq_map_finRange sl, colsOf, List.filter_map, List.map_map, leavesOf, List.map_map]
  rfl

/-- **K12's base part, route (i): the tree reader's fact, START FROM CELLS, gives the guard's
`opensOK` and column tie.** Rounds `[d1, d2]`, `d1` opening nothing, `d2` opening the own tree
`slot`. The tree fact is Head's `treeSC`'s spec (`RoundChannel/SlotStart.lean`) on the saved cells,
the roots and four start word cells `st`: the leaf start is a CELL value, never a static circuit
parameter. `hrun` ties the context's run value to those cells; it is per-proof on both sides (class
(b), the cut carries the run value: `docs/lane-notes/PROX-GATEC-STATE.md`, `StartTie`). The old
static-`sw` form (`openCircuit … sw …` with `hrun : X.run = wordsBA sw`) is deleted: it matched a
per-proof value with a family parameter. -/
theorem opens_of_open (lab ft : Nat) (d1 d2 : Fmt.DeclaredRound) (o : Saved d1 d2 (F P))
    (h1 : d1.stored = [] ∧ d1.opens = [])
    (R : Nat) (slot : Fin R) (sh : Fmt.Shape) (s8 nb : Nat)
    [NeZero d2.entry.poss] (cv : Vector UInt8 32)
    (hN : d2.entry.poss < P) (han : sh.a ≤ nb) (hnb : 2 ^ nb < P)
    (hA : 2 ^ (sh.a + 1) < P) (hkey : sh.tree - ft < P)
    (h2 : d2.stored = [] ∧ d2.opens = [(sh, .own slot.val)])
    (roots : Vector (Digest32 (F P)) R)
    (tree : TIn sh.W s8 sh.a nb d2.entry.poss (F P))
    (st : Vector (FlashVerify.Narrow.Word (F P)) 4)
    (ht : TreeSpecS sh s8 (sh.tree - ft) nb d2.entry.poss cv
      ⟨K12ChunkRead.openInput slot (openSaved o roots tree), st⟩)
    (X : Arm.BCtx) (rts : List ByteArray) (cols : List VerifiableInference.Desc.OpenedColumn)
    (hcfg : X.cfg = baOf cv)
    (hrun : X.run = FlashVerify.Transcript.Call.wordsBA (st.toList.map wordOf))
    (hsalt : X.saltB = 8 * s8)
    (hroot : (rts ++ (inputOf o cols).rounds.flatMap (fun w => rootsOf w.1))[slot.val]? =
      some (digestOf roots[slot])) :
    ∃ leaves : List OpenedLeaf,
      Arm.opensOK X rts [d1, d2] ((views lab o).map (·.drawn)) (inputOf o cols).rounds leaves =
        true ∧ leaves.map Arm.colOfLeaf = colsOf tree.slots.toList := by
  obtain ⟨hs, hto⟩ := treeS_sound hN han hnb hA hkey
    (⟨K12ChunkRead.openInput slot (openSaved o roots tree), st⟩ :
      TInS sh.W s8 sh.a nb d2.entry.poss (F P)) ht
  obtain ⟨path, hpath⟩ := pathOK_of_opened hto
  have hm := treeMatch ft (sh, .own slot.val)
    (viewOf (rvals d2 o.second) (rmsg lab d2 o.second)).drawn tree.slots.toList hs
  let salts : Fin d2.entry.poss → ByteArray := fun j =>
    FlashVerify.Transcript.Call.wordsBA ((tree.salts[j]).toList.map wordOf)
  refine ⟨leavesOf tree.slots salts path, ?_, cols_leavesOf _ _ _⟩
  have hlen : (leavesOf tree.slots salts path).length =
      (Fmt.listOf ((viewOf (rvals d2 o.second) (rmsg lab d2 o.second)).drawn.poss.map
        (· % 2 ^ sh.a))).length := by
    have e1 := congrArg List.length (cols_leavesOf tree.slots salts path)
    have e2 := congrArg List.length hm
    simp only [List.length_map, treeWant, readPositions] at e1 e2
    rw [e1, e2]
  have hroot' : (rts ++ rootsOf (rvals d1 o.first) ++ rootsOf (rvals d2 o.second))[slot.val]? =
      some (digestOf roots[slot]) := by
    simpa only [inputOf, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] using hroot
  apply K12OpensSplit.opensOK_of_forall₂'
  simp only [views, inputOf, List.map_cons, List.map_nil, Arm.slotPlan, h1.1, h1.2, h2.1, h2.2,
    List.flatMap_nil, List.flatMap_cons, List.nil_append, List.append_nil]
  refine forall₂_const X _ _ _ hlen.symm (fun l hl => ?_)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  simp only [Arm.slotOK, hroot', Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp [leafOf, salts, hsalt, FlashVerify.Transcript.Call.size_wordsBA]
  · rw [hcfg, hrun]
    exact hpath j

/-- **The root tie from a carry cut**: if the open circuit's `roots` are the cells of a cut `x` of
the after-carry `c'` (whose roots are `rts ++ more`, as `commit_read` reports), with `slot` among
the active roots, `opens_of_open`'s `hroot` holds. -/
theorem hroot_of_cut {R : ℕ} (x : CarryCut R (F P)) (c' : ChainCarry) (slot : Fin R)
    (rts more : List ByteArray) (hc : x.Holds c') (ha : slot.val < x.nRoots.val)
    (hr : c'.roots = rts ++ more) :
    (rts ++ more)[slot.val]? = some (digestOf x.roots[slot]) := by
  rw [← hr]
  exact K12ChunkRead.own_root x c' slot hc ha

end FlashVerify.Lane.Prox.K12OpensBridge
