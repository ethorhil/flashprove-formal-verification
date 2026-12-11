import FlashVerify.Lane.Head.MerkleGrid.Ensemble

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2W (2): the honest grid row and its hint rows

Card RC-2W (Head lane). What `gridInput` (`MerkleGrid/GenInput.lean`) fills, on values, and why the
row circuit accepts it.

* `gridRow a T d cfg lv p mult`: the grid row of position `p` (tree `p / 2^d`, leaf `p % 2^d`) of the
  known forest with leaf digests `lv x i` under configuration `cfg`: the message cells (bits of `p`,
  the leaf, the siblings = the path, the roots), the parents `par[t]` = the tree's node above,
  `sel` one-hot at the tree, `en = 1`, `mult = 0`, `mults[0] = mult`, links and inverses 0.
* **`gridRow_proverReq`**: that row is `RowHonest`, i.e. it meets the grid circuit's prover
  assumptions (`rowC`'s `ProverAssumptions`), so by `rowCompleteness` its constraints hold, and the
  vertex facts it pulls are true (`Slice.VertexOK`: the vertex table's rows answer them).
* `gridRow_msg`: the opening it pushes (`slotMsg 0`) is the honest 1-slot opening of `p`
  (`openingOf`): what a puller (K2's `LeafCol`, a route-B reader's `oneMsg`) pulls.
* `gridRow_par`: its parent cells are the cells of the hint row `hintRowOf` (column `1 + 32 t + q`),
  which `gridHintRows` sorts by key for the generator's binary search.
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open FlashVerify.Merkle.GridRow (posN BitsN plN)
open FlashVerify.Merkle.Proto (vec_ext)

/-! ## Bytes and bits as cells -/

/-- A byte string's first 32 bytes as cells. -/
def cellsOf (x : ByteArray) : Vector (F P) 32 :=
  Vector.ofFn fun i => (((x.get! i.val).toNat : ℕ) : F P)

theorem byte_lt_P (u : UInt8) : u.toNat < P := lt_trans u.toNat_lt (by rw [P_eq']; norm_num)

theorem cellsOf_get (x : ByteArray) (i : ℕ) (hi : i < 32) :
    (cellsOf x)[i] = (((x.get! i).toNat : ℕ) : F P) := by
  simp [cellsOf]

theorem cellsOf_val (x : ByteArray) (i : ℕ) (hi : i < 32) : ((cellsOf x)[i]).val = (x.get! i).toNat := by
  rw [cellsOf_get x i hi]
  exact ZMod.val_natCast_of_lt (byte_lt_P _)

theorem allBytes_cellsOf (x : ByteArray) : FlashVerify.Bytes.AllBytes (cellsOf x) := fun i => by
  rw [Fin.getElem_fin, cellsOf_val x i.val i.isLt]
  exact (x.get! i.val).toNat_lt

theorem toBA_cellsOf {x : ByteArray} (h : x.size = 32) : FlashVerify.Bytes.toBA (cellsOf x) = x := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [FlashVerify.Bytes.toBA, Vector.size_toArray]
    exact h.symm
  · intro i h1 h2
    have hi : i < 32 := by simpa only [FlashVerify.Bytes.toBA, Vector.size_toArray] using h1
    simp only [FlashVerify.Bytes.toBA, Vector.toArray_map, Array.getElem_map, Vector.getElem_toArray]
    unfold FlashVerify.Bytes.u8
    rw [cellsOf_val x i hi, UInt8.ofNat_toNat]
    simp [ByteArray.get!, getElem!_pos x.data i h2]

/-- The `a` bits of `p`, low first. -/
def bitsOf (a p : ℕ) : Vector (F P) a := Vector.ofFn fun i => ((p / 2 ^ i.val % 2 : ℕ) : F P)

theorem bitsOf_get (a p t : ℕ) (ht : t < a) : (bitsOf a p)[t] = ((p / 2 ^ t % 2 : ℕ) : F P) := by
  simp [bitsOf]

theorem bitsN_bitsOf (a p : ℕ) : BitsN (bitsOf a p) := fun i => by
  rw [Fin.getElem_fin, bitsOf_get _ _ _ i.isLt]
  rcases Nat.mod_two_eq_zero_or_one (p / 2 ^ i.val) with h | h <;> rw [h] <;> simp

theorem plN_bitsOf {a : ℕ} (p : ℕ) : ∀ n t, t + n ≤ a → plN (bitsOf a p) n t = p / 2 ^ t % 2 ^ n
  | 0, t, _ => by show 0 = _; rw [pow_zero, Nat.mod_one]
  | n + 1, t, h => by
    simp only [plN]
    rw [dif_pos (by omega), bitsOf_get _ _ _ (by omega),
      ZMod.val_natCast_of_lt (lt_trans (Nat.mod_lt _ (by norm_num)) (by rw [P_eq']; norm_num)),
      plN_bitsOf p n (t + 1) (by omega), div_succ, pow_succ', Nat.mod_mul]

theorem posN_bitsOf {a p : ℕ} (hp : p < 2 ^ a) : posN (bitsOf a p) = p := by
  show plN (bitsOf a p) a 0 = p
  rw [plN_bitsOf p a 0 (by omega), pow_zero, Nat.div_one, Nat.mod_eq_of_lt hp]

/-! ## The known forest and its honest row -/

/-- Node `i` at height `h` of tree `x` of the forest (`lv x i`: tree `x`'s leaf digests). -/
def nodeOf (cfg : ByteArray) (lv : ℕ → ℕ → ByteArray) (x h i : ℕ) : ByteArray :=
  treeNode (vtx cfg) (lv x) h i

theorem size_nodeOf (cfg : ByteArray) (lv : ℕ → ℕ → ByteArray) (hlv : ∀ x i, (lv x i).size = 32)
    (x : ℕ) : ∀ h i, (nodeOf cfg lv x h i).size = 32
  | 0, i => hlv x i
  | _ + 1, _ => size_vtx (vhSized cfg) _ _

/-- **The honest grid row** of position `p` (tree `p / 2^d`, leaf `p % 2^d`) of the forest `lv`
under `cfg`, pushing its opening `mult` times (`mults[0]`). -/
def gridRow (a T d : ℕ) (cfg : ByteArray) (lv : ℕ → ℕ → ByteArray) (p : ℕ) (mult : F P) :
    SlotRow 1 a T d (F P) :=
  ⟨cellsOf cfg, Vector.ofFn fun y : Fin T => cellsOf (treeRoot (vtx cfg) d (lv y.val)),
    #v[⟨bitsOf a p, cellsOf (lv (p / 2 ^ d) (p % 2 ^ d)),
      Vector.ofFn fun t : Fin d =>
        cellsOf (nodeOf cfg lv (p / 2 ^ d) t.val (Octopus.sibOf (p % 2 ^ d / 2 ^ t.val))),
      Vector.ofFn fun t : Fin d =>
        cellsOf (nodeOf cfg lv (p / 2 ^ d) (t.val + 1) (p % 2 ^ d / 2 ^ (t.val + 1)))⟩],
    #v[Vector.replicate a 0], #v[Vector.replicate a 0],
    #v[Vector.ofFn fun y : Fin T => if p / 2 ^ d = y.val then 1 else 0], 1, 0, #v[mult]⟩

/-- The honest 1-slot opening of `p` (what a puller holds): configuration, bits, leaf, roots, path. -/
def openingOf (a T d : ℕ) (cfg : ByteArray) (lv : ℕ → ℕ → ByteArray) (p : ℕ) : OMsgP 1 a T d (F P) :=
  ⟨⟨cellsOf cfg, #v[bitsOf a p], #v[cellsOf (lv (p / 2 ^ d) (p % 2 ^ d))],
      Vector.ofFn fun y : Fin T => cellsOf (treeRoot (vtx cfg) d (lv y.val))⟩,
    #v[Vector.ofFn fun t : Fin d =>
      cellsOf (nodeOf cfg lv (p / 2 ^ d) t.val (Octopus.sibOf (p % 2 ^ d / 2 ^ t.val)))]⟩

/-- **The honest row pushes the honest opening.** -/
theorem gridRow_msg (a T d : ℕ) (cfg : ByteArray) (lv : ℕ → ℕ → ByteArray) (p : ℕ) (mult : F P) :
    (gridRow a T d cfg lv p mult).slotMsg 0 = openingOf a T d cfg lv p := rfl

/-- The honest row's slot cells. -/
theorem slotIn_gridRow (a T d : ℕ) (cfg : ByteArray) (lv : ℕ → ℕ → ByteArray) (p : ℕ) (mult : F P) :
    slotIn (gridRow a T d cfg lv p mult) 0 =
      ⟨cellsOf cfg, Vector.ofFn fun y : Fin T => cellsOf (treeRoot (vtx cfg) d (lv y.val)),
        bitsOf a p, cellsOf (lv (p / 2 ^ d) (p % 2 ^ d)),
        Vector.ofFn fun t : Fin d =>
          cellsOf (nodeOf cfg lv (p / 2 ^ d) t.val (Octopus.sibOf (p % 2 ^ d / 2 ^ t.val))),
        Vector.ofFn fun t : Fin d =>
          cellsOf (nodeOf cfg lv (p / 2 ^ d) (t.val + 1) (p % 2 ^ d / 2 ^ (t.val + 1))),
        bitsOf a p, cellsOf (lv (p / 2 ^ d) (p % 2 ^ d)),
        Vector.ofFn fun t : Fin d =>
          cellsOf (nodeOf cfg lv (p / 2 ^ d) t.val (Octopus.sibOf (p % 2 ^ d / 2 ^ t.val))),
        Vector.ofFn fun t : Fin d =>
          cellsOf (nodeOf cfg lv (p / 2 ^ d) (t.val + 1) (p % 2 ^ d / 2 ^ (t.val + 1))),
        Vector.replicate a 0, Vector.replicate a 0,
        Vector.ofFn fun y : Fin T => if p / 2 ^ d = y.val then 1 else 0, 1, 0⟩ := by
  simp [slotIn, predOf, gateOf, gridRow]

/-- The node cells of the honest row at height `t ≤ d`: tree node `(t, place)`. -/
theorem nodeV_gridRow {d : ℕ} (cfg : ByteArray) (lv : ℕ → ℕ → ByteArray) (x i : ℕ) {t : ℕ}
    (ht : t ≤ d) :
    nodeV (cellsOf (lv x i))
        (Vector.ofFn fun s : Fin d => cellsOf (nodeOf cfg lv x (s.val + 1) (i / 2 ^ (s.val + 1)))) t =
      cellsOf (nodeOf cfg lv x t (i / 2 ^ t)) := by
  unfold nodeV
  by_cases h0 : t = 0
  · subst h0; simp [nodeOf, treeNode]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [if_neg (Nat.succ_ne_zero s), dif_pos (by omega)]
    simp only [Nat.add_sub_cancel, Vector.getElem_ofFn]

theorem lV_zero (n s : Vector (F P) 32) : lV n s 0 = n := vec_ext fun q => by simp [lV]
theorem rV_zero (n s : Vector (F P) 32) : rV n s 0 = s := vec_ext fun q => by simp [rV]
theorem lV_one (n s : Vector (F P) 32) : lV n s 1 = s := vec_ext fun q => by simp [lV]
theorem rV_one (n s : Vector (F P) 32) : rV n s 1 = n := vec_ext fun q => by simp [rV]

/-- One true vertex fact on byte cells. -/
theorem vertexOK_cells (cfg l r : ByteArray) (hc : cfg.size = 32) (hl : l.size = 32)
    (hr : r.size = 32) :
    Slice.VertexOK ⟨cellsOf cfg, cellsOf l, cellsOf r, cellsOf (vtx cfg l r)⟩ := by
  refine ⟨allBytes_cellsOf _, allBytes_cellsOf _, allBytes_cellsOf _, allBytes_cellsOf _, ?_⟩
  show FlashVerify.Bytes.toBA (cellsOf (vtx cfg l r)) = Fmt.formatHash 166 0 0
    (FlashVerify.Bytes.toBA (cellsOf cfg))
    (FlashVerify.Bytes.toBA (cellsOf l) ++ FlashVerify.Bytes.toBA (cellsOf r))
  rw [toBA_cellsOf (size_vtx (vhSized cfg) l r), toBA_cellsOf hc, toBA_cellsOf hl, toBA_cellsOf hr]
  show Merkle.GridRowT.vhT cfg l r = Merkle.Proto.vh cfg l r
  exact Merkle.GridRowT.vhT_eq hl hr

/-- **The honest grid row meets the circuit's prover assumptions** (`RowHonest`, `rowC`'s
`ProverAssumptions`): for a known forest of `T` trees of depth `d` with 32-byte leaf digests under a
32-byte configuration, and a position `p < 2^a` in it (`p / 2^d < T`). So `rowCompleteness` gives its
constraints, its `vertex` pulls are true facts (the vertex table answers them), and it pushes the
honest opening `openingOf … p` (`gridRow_msg`). -/
theorem gridRow_proverReq {a T d : ℕ} (hd : d ≤ a) (cfg : ByteArray) (hc : cfg.size = 32)
    (lv : ℕ → ℕ → ByteArray) (hlv : ∀ x i, (lv x i).size = 32) (p : ℕ) (hpT : p / 2 ^ d < T)
    (hpa : p < 2 ^ a) (mult : F P) : RowHonest (gridRow a T d cfg lv p mult) := by
  have hS := size_nodeOf cfg lv hlv (p / 2 ^ d)
  have hpos := posN_bitsOf hpa
  refine ⟨Or.inr rfl, fun h => absurd rfl h, fun _ _ => rfl, fun k => ?_⟩
  obtain rfl : k = 0 := Fin.fin_one_eq_zero k
  rw [slotIn_gridRow]
  refine ⟨Or.inr rfl, bitsN_bitsOf a p, Or.inl rfl, fun hg => absurd hg zero_ne_one,
    fun hg => absurd hg zero_ne_one, fun hg => absurd hg zero_ne_one,
    fun hg => absurd hg zero_ne_one, fun _ t => ?_, fun i => ?_, fun _ => ?_⟩
  · -- the vertex fact of level `t`
    have ht := t.isLt
    simp only [vMsg]
    rw [nodeV_gridRow cfg lv _ _ ht.le]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    have hbit : bitV (bitsOf a p) t.val =
        (((p % 2 ^ d / 2 ^ t.val) % 2 : ℕ) : F P) := by
      rw [show bitV (bitsOf a p) t.val = (bitsOf a p)[t.val]'(by omega) by
        simp [bitV, show t.val < a by omega], bitsOf_get _ _ _ (by omega), mod_div_bit p d t ht]
    rw [hbit]
    have hq := tree_hashed (vtx cfg) (lv (p / 2 ^ d)) d (fun s => p % 2 ^ d / 2 ^ s)
      (fun s _ => div_succ _ _) t.val ht
    simp only at hq
    have hpar : nodeOf cfg lv (p / 2 ^ d) (t.val + 1) (p % 2 ^ d / 2 ^ (t.val + 1)) =
        treeNode (vtx cfg) (lv (p / 2 ^ d)) (t.val + 1) (p % 2 ^ d / 2 ^ (t.val + 1)) := rfl
    rw [hpar, hq]
    rcases Nat.mod_two_eq_zero_or_one (p % 2 ^ d / 2 ^ t.val) with h0 | h1
    · rw [h0, if_pos rfl, Nat.cast_zero, lV_zero, rV_zero]
      exact vertexOK_cells _ _ _ hc (hS _ _) (hS _ _)
    · rw [h1, if_neg (by norm_num), Nat.cast_one, lV_one, rV_one]
      exact vertexOK_cells _ _ _ hc (hS _ _) (hS _ _)
  · -- the selector
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, hpos, true_and]
  · -- the top: the tree's root
    refine ⟨by rw [hpos]; exact hpT, ?_⟩
    rw [nodeV_gridRow cfg lv _ _ le_rfl]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, hpos]
    rw [Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]
    simp only [nodeOf, treeRoot]

/-! ## The hint rows -/

/-- **One grid hint row**: the key `keyN tag p`, then the `d` parents' bytes of position `p` (tree
`p / 2^d`, column `1 + 32 t + q` = byte `q` of the node above level `t`). -/
def hintRowOf (d : ℕ) (cfg : ByteArray) (lv : ℕ → ℕ → ByteArray) (tag p : ℕ) : List ℕ :=
  keyN tag p :: (List.range d).flatMap fun t =>
    (List.range 32).map fun q =>
      ((nodeOf cfg lv (p / 2 ^ d) (t + 1) (p % 2 ^ d / 2 ^ (t + 1))).get! q).toNat

/-- **The honest row's parents are the hint row's cells** (what `gridInput` reads, once its search
finds the row). -/
theorem getElem?_flatMap_range32 (f : ℕ → ℕ → ℕ) (t q : ℕ) (hq : q < 32) :
    ∀ n : ℕ, t < n → ((List.range n).flatMap fun t => (List.range 32).map (f t))[32 * t + q]? =
      some (f t q) := by
  have hlen : ∀ n : ℕ, ((List.range n).flatMap fun t => (List.range 32).map (f t)).length = 32 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ (n := n), List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
      ring
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ (n := n), List.flatMap_append]
    by_cases htn : t < n
    · rw [List.getElem?_append_left (by rw [hlen]; omega)]
      exact ih htn
    · have : t = n := by omega
      subst this
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      simp [show 32 * t + q - 32 * t = q by omega, hq]

/-- The honest row's parent cells (definitionally). -/
theorem gridRow_par_eq (a T d : ℕ) (cfg : ByteArray) (lv : ℕ → ℕ → ByteArray) (p : ℕ) (mult : F P) :
    (gridRow a T d cfg lv p mult).s[0].par = Vector.ofFn fun t : Fin d =>
      cellsOf (nodeOf cfg lv (p / 2 ^ d) (t.val + 1) (p % 2 ^ d / 2 ^ (t.val + 1))) := rfl

/-- **The honest row's parents are the hint row's cells** (what `gridInput` reads, once its search
finds the row). -/
theorem gridRow_par (a T d : ℕ) (cfg : ByteArray) (lv : ℕ → ℕ → ByteArray) (p : ℕ) (mult : F P)
    (tag : ℕ) (t : Fin d) (q : Fin 32) :
    ((gridRow a T d cfg lv p mult).s[0].par[t.val])[q.val] =
      (((hintRowOf d cfg lv tag p).getD (1 + 32 * t.val + q.val) 0 : ℕ) : F P) := by
  rw [gridRow_par_eq, Vector.getElem_ofFn, cellsOf_get _ _ q.isLt]
  simp only [hintRowOf]
  rw [show 1 + 32 * t.val + q.val = (32 * t.val + q.val) + 1 by omega, List.getD_cons_succ,
    List.getD_eq_getElem?_getD,
    getElem?_flatMap_range32 (fun t q => ((nodeOf cfg lv (p / 2 ^ d) (t + 1)
      (p % 2 ^ d / 2 ^ (t + 1))).get! q).toNat) t.val q.val q.isLt d t.isLt]
  rfl

/-- **The grid's hint tables** from the openings' hint rows (`hintRowOf`, `hintRowOfOpening`; any
forests of one shape): sorted by key, repeats dropped. The row-count table `hintN a T d` is
`[[rows.length]]`; the row table may be padded with zero rows after them. -/
def gridHintRows (rows : List (List ℕ)) : List (List ℕ) :=
  (rows.mergeSort fun x y => x.headD 0 ≤ y.headD 0).eraseDups

/-- The parents of an opening at position `p`, folded from its leaf digest and path (sibling
digests, level 0 first) under `vtx cfg`: what a consumer that holds only its openings computes. -/
def parentsOf (cfg : ByteArray) : ℕ → ByteArray → List ByteArray → List ByteArray
  | _, _, [] => []
  | j, x, s :: ss =>
    let y := if j % 2 = 0 then vtx cfg x s else vtx cfg s x
    y :: parentsOf cfg (j / 2) y ss

/-- **A grid hint row from an opening** (`tag` = `tagN` of root 0, `p` the position below the
depth, `lf` the leaf digest, `path` the siblings): the key, then the parents' bytes. -/
def hintRowOfOpening (cfg : ByteArray) (tag p : ℕ) (lf : ByteArray) (path : List ByteArray) :
    List ℕ :=
  keyN tag p :: (parentsOf cfg p lf path).flatMap fun x => (List.range 32).map fun q => (x.get! q).toNat

end FlashVerify.Lane.Head.MerkleGrid
