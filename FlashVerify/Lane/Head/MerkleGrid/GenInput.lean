import FlashVerify.Lane.Head.MerkleGrid.RowCircuit

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2W (1): the grid row's witness program

Card RC-2W (Head lane). How the prover fills a grid row (`SlotRow 1 a T d`, one slot per row) when a
puller's 1-slot opening on `slotChannelOf a T d` is unanswered (`gridCompT`'s demand input):

* the message cells (configuration, roots, the slot's bits, leaf, path) are copied from the message;
* the parents `par[t]` (BLAKE2b vertex outputs, which the IR cannot compute cheaply) come from the
  prover's **hint table** `hintRow a T d`: one row per opened (forest, position), sorted by its key
  `keyN tag pos` (`tag` = the first three bytes of root 0, which tells forests of one shape apart;
  `pos` = the slot's position), with the key in column 0 and the `d` parents' 32 bytes after it
  (`rowW d = 1 + 32 d` cells). The row count is in the one-cell table `hintN a T d`. The program finds
  the row by a binary search of `searchSteps` = 20 halvings (up to 2^20 rows), as `let`-steps;
* the tree selector `sel[i]` is `1` exactly when the place above the depth is `i`; `en = 1`,
  `mult = 0`; the slot's push multiplicity `mults[0]` is the generator's multiplicity cell (one row
  per distinct opening, counting its pulls); link and inverse cells are 0 (slot 0's gate is off).

`gridRow` and `gridRow_honest` (`MerkleGrid/Gen.lean`) state the row this program fills when the hint
holds the forest's nodes, and prove it meets the circuit's prover assumptions (`RowHonest`).
`gridHintRows` (there) computes the hint rows.
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open Air.Flat.WitnessGeneration (Cell)
open FlashVerify.Merkle.GridRow (plE placeE)

/-- Message cells as witness cells. -/
def cl {m : ℕ} (v : Vector (Expression (F P)) m) : Vector (Cell (F P)) m := v.map Slice.cell

/-- Zero cells. -/
def zc (M : TypeMap) [ProvableType M] : M (Cell (F P)) :=
  ProvableType.fromElements (Vector.replicate (ProvableType.size M) 0)

/-! ## Hint tables -/

/-- The one-cell hint table holding the number of grid hint rows at shape `(a, T, d)`. -/
def hintN (a T d : ℕ) : String := s!"mg{a}.{T}.{d}:n"

/-- The grid hint table at shape `(a, T, d)`: per opening, its key and its `d` parents' bytes. -/
def hintRow (a T d : ℕ) : String := s!"mg{a}.{T}.{d}:row"

/-- A grid hint row's width: the key, then `32 d` parent bytes (`par[t][q]` at `1 + 32 t + q`). -/
def rowW (d : ℕ) : ℕ := 1 + 32 * d

/-- The binary search's halvings: up to `2^20` hint rows per shape. -/
def searchSteps : ℕ := 20

/-- An opening's search key: `tag · 2^32 + pos` (`tag < 2^24`, `pos < 2^32`). -/
def keyN (tag pos : ℕ) : ℕ := tag * 2 ^ 32 + pos

/-- A forest's tag: the first three bytes of root 0 (little-endian). -/
def tagN (r0 : ByteArray) : ℕ :=
  (r0.get! 0).toNat + 2 ^ 8 * (r0.get! 1).toNat + 2 ^ 16 * (r0.get! 2).toNat

/-! ## The program -/

/-- A cell's value as a `u64`. -/
def bval (e : Expression (F P)) : Witgen.U64Expr (F P) := .val (.expr e)

/-- The tag of the message's root list (0 without roots). -/
def tagE {T : ℕ} (R : ProvableVector (fields 32) T (Expression (F P))) : Witgen.U64Expr (F P) :=
  if h : 0 < T then
    .add (bval (R[0]'h)[0]) (.add (.shiftL (bval (R[0]'h)[1]) (.const 8))
      (.shiftL (bval (R[0]'h)[2]) (.const 16)))
  else .const 0

/-- The message's search key. -/
def keyE {a T d : ℕ} (m : Var (OMsgP 1 a T d) (F P)) : Witgen.U64Expr (F P) :=
  .add (.shiftL (tagE m.base.R) (.const 32)) (bval (plE m.base.b[0] a 0))

/-- The key of hint row `c`. -/
def keyAt (a T d : ℕ) (c : Witgen.U64Expr (F P)) : Witgen.U64Expr (F P) :=
  .val (.hintGet (hintRow a T d) (rowW d) c ⟨0, by simp [rowW]⟩)

/-- **The binary search** (`i` halvings from `lo`): the last row `c < n` whose key is `≤ key`. -/
def search (a T d : ℕ) (key n : Witgen.U64Expr (F P)) :
    ℕ → Witgen.U64Expr (F P) → Witgen.M (F P) (Witgen.U64Expr (F P))
  | 0, lo => pure lo
  | i + 1, lo => do
    let c : Witgen.U64Expr (F P) := .add lo (.const (UInt64.ofNat (2 ^ i)))
    let lo' ← Witgen.letU (.ite (.and (.lt c n) (.not (.lt key (keyAt a T d c)))) c lo)
    search a T d key n i lo'

theorem parIdx_lt {d : ℕ} (t : Fin d) (q : Fin 32) : 1 + 32 * t.val + q.val < rowW d := by
  have := t.isLt; have := q.isLt; unfold rowW; omega

/-- The parent cells, read from hint row `idx`. -/
def parCells (a T d : ℕ) (idx : Witgen.U64Expr (F P)) : ProvableVector (fields 32) d (Cell (F P)) :=
  Vector.ofFn fun t => Vector.ofFn fun q =>
    .witness (.hintGet (hintRow a T d) (rowW d) idx ⟨1 + 32 * t.val + q.val, parIdx_lt t q⟩)

/-- The tree selector: `1` where the place above the depth is the tree's number. -/
def selCells {a : ℕ} (T d : ℕ) (b : Vector (Expression (F P)) a) : Vector (Cell (F P)) T :=
  Vector.ofFn fun i => .witness (.ite (.feq (.expr (placeE d b)) (.const ((i.val : ℕ) : F P)))
    (.const 1) (.const 0))

/-- **The grid row's demand input** for a pulled 1-slot opening `m`: the message's cells, the
parents from the hint row the search finds, the selector, `en = 1`, `mult = 0`, `mults[0]` the
multiplicity cell, zero links. -/
def gridInput {a T d : ℕ} (m : Var (OMsgP 1 a T d) (F P)) :
    Witgen.M (F P) (SlotRow 1 a T d (Cell (F P))) := do
  let key ← Witgen.letU (keyE m)
  let n ← Witgen.letU (.val (.hintGet (hintN a T d) 1 (.const 0) ⟨0, by norm_num⟩))
  let idx ← search a T d key n searchSteps (.const 0)
  pure ⟨cl m.base.cfg, m.base.R.map cl,
    #v[⟨cl m.base.b[0], cl m.base.lf[0], m.paths[0].map cl, parCells a T d idx⟩],
    zc _, zc _, #v[selCells T d m.base.b[0]], 1, 0, #v[.multiplicity]⟩

end FlashVerify.Lane.Head.MerkleGrid
