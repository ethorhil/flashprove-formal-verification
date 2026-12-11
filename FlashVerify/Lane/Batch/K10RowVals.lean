import FlashVerify.Lane.Batch.K10RowCut
import Johnson.Desc.First.Shape.Ones
import Johnson.Desc.First.Shape.Forms

/-!
# K10-C: the run-row read as skeleton plus values (chunk D's `RunRowsRead` and `FoldReadAt`)

Replaces `K10RowRead`'s full stream (every item of every run row and every fold operand, ~6.5-8k
compressions per side per link) by the lead's "skeleton plus values" form (step4-status, "K10-C
run-row reads"). The handle cells and the shape of the cut relation are `K10RowCut`'s (8 cells in
the core, read at phase 0); only the handle's meaning changes (`relRV`, `rowHandleV`).

**The split** (field by field in docs/lane-notes/K10-rowvals.md):

* **(a) shape, a plan constant.** Of an item (`K10RowCheck.rowV`), everything but the pair bits:
  oracles, parts, indices, runs, and of each tensor its variable count, slice start, vector size and
  dense variables. This is upstream's row make (`First.Shape.rowMk`, Shape/Rows.lean:86, "all but
  its coefficients and its target") read through `rowSk`. **`skel_of_forms`**: the items' skeleton
  is `itemsSk (runRowsS (formsOf s.st) g members)`, a function of the statement's row makes alone
  (upstream `runRows_mk`, Shape/Forms.lean:317). The circuit lays it as constants (`RowK.items`).
* **(b) recipe.** The fold operands (`K10Vals.foldTests` of the batched row): on rows in order,
  they are `foldTestsS` of the batched row's make (**`foldTests_order`**), and that make is
  upstream's `batchS` of the run rows' makes (`batch_mk`, Shape/Rows.lean:497; `batch_order`,
  Shape/Ones.lean:197): `foldK s`, a function of the item skeleton, the layout, the row bits, the
  codes' lengths and the table bits. Also laid as constants (`RowK.fold`). The marker words (the
  pairs at dense variables) are constant tests (`markOne`) once the rows are in order.
* **(c) values.** Only the pair bits `pairs[d]? == some (1, 1)` (upstream's one test on values,
  `onesT`, Shape/FoldMake.lean:64), one per dense variable of each run-row tensor (`bitsS`). They
  are not in the claim-value blob (claims hold no tensors) and not in this link's `Δ_i`
  (`K10Delta`: the folded door tensors of *this* closing, read by later chunks).

**The handle** (`rowHandleV K s`): the cut hash of `1 :: bits` as cells, if the state's skeleton is
`K` (`Gate K s`), else of the empty string. **The reader** (chunk D) does not hash: the item
circuits force every pair-bit cell to 1 (`K10RowItems.TenDSpec`), so the only stream that passes is
`1 :: 1 … 1` (`nb K` ones), a constant; its digest `rowConst K` is a constant of the circuit, and the
step compares the 8 handle cells with it. **`read_of_const`**: that equality, the item cells
covering `onesK K` (the skeleton with all bits 1) and the fold cells reading `K.fold` give
`K10Wire.Covers` and `K10Vals.FoldRead` at every draw, or a `HashCollision`.

**Cost** (`rowBytesV_size`): reader 0 compressions per link; the producer hashes `nb K + 1` cells,
`⌈(nb K + 1) / 16⌉` compressions, or writes the constant `rowConst K` where it knows the rows are in
order (upstream's tensor makers test it at creation). `nb K` = the number of dense variables over all
run-row tensors (`nb_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10RowVals

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open FlashVerify.Contract
open FlashVerify.Lane.Batch.K10RowCheck (ItemV TenV RunV TermV FormV RowV itemsOf rowV tenV formItems)
open FlashVerify.Lane.Batch.K10Wire (ItemCell ItemReads Covers)
open FlashVerify.Lane.Batch.K10Vals (Tests FoldCells readTests foldTests FoldRead join eqT leT
  collect elemTests distinctTests markerTests tensorTests formTests keptTests inputOf)
open FlashVerify.Lane.Batch.K10RowRead (b2n itemsS)
open ProofFile.Honest.K10.YesFree (baseData BaseData)

/-! ## 1. Skeleton and bits of an item -/

/-- **The skeleton of an item**: a tensor's pair bits replaced by `false` (their number kept). -/
def skelI : ItemV → ItemV
  | .ten t => .ten { t with pairOk := t.pairOk.map fun _ => false }
  | it => it

/-- **The values of an item**: a tensor's pair bits. -/
def bitsI : ItemV → List Bool
  | .ten t => t.pairOk
  | _ => []

/-- How many bits an item holds. -/
def nBits : ItemV → ℕ
  | .ten t => t.pairOk.length
  | _ => 0

/-- Put bits back into an item. -/
def fillI : ItemV → List Bool → ItemV
  | .ten t, bs => .ten { t with pairOk := bs }
  | it, _ => it

/-- Put bits back into a list of items, each taking its own number of bits. -/
def fillL : List ItemV → List Bool → List ItemV
  | [], _ => []
  | it :: I, bs => fillI it (bs.take (nBits it)) :: fillL I (bs.drop (nBits it))

theorem nBits_skel (it : ItemV) : nBits (skelI it) = (bitsI it).length := by
  cases it <;> simp [nBits, skelI, bitsI]

theorem fill_skelI (it : ItemV) : fillI (skelI it) (bitsI it) = it := by
  cases it <;> rfl

/-- **Skeleton and bits give the items back.** -/
theorem fill_skel : ∀ (I : List ItemV) (r : List Bool),
    fillL (I.map skelI) (I.flatMap bitsI ++ r) = I
  | [], _ => rfl
  | it :: I, r => by
    simp only [List.map_cons, List.flatMap_cons, fillL, List.append_assoc]
    rw [nBits_skel, List.take_left, List.drop_left, fill_skelI, fill_skel I r]

theorem fill_skel' (I : List ItemV) : fillL (I.map skelI) (I.flatMap bitsI) = I := by
  have h := fill_skel I []
  rwa [List.append_nil] at h

/-! ## 2. The skeleton is a function of the row makes (class (a)) -/

/-- A tensor's make read as an item's tensor (bits `false`). -/
def tenSk (v : First.Shape.TensorSh) : TenV :=
  ⟨v.pairs, v.first, v.values, v.denseVars, v.denseVars.map fun _ => false⟩

/-- **A row make read as `RowV`** (`rowV` with every pair bit `false`). -/
def rowSk (r : First.Shape.RowMk) : RowV :=
  ⟨r.terms.map fun t => ⟨t.oracle, K10RowIn.partN t.part, tenSk t.v⟩,
    r.units.map fun u => (u.oracle, K10RowIn.partN u.part, u.index),
    r.runs.map fun w => ⟨w.oracle, K10RowIn.partN w.part, w.first, w.step, w.size⟩,
    r.forms.map fun f => ⟨f.oracle, f.c.tensors.map tenSk, f.c.entries⟩⟩

/-- The items' skeleton of a list of row makes. -/
def itemsSk (rs : List First.Shape.RowMk) : List ItemV := rs.flatMap fun r => itemsOf (rowSk r)

/-- Erase the bits of a `RowV`. -/
def eraseT (t : TenV) : TenV := { t with pairOk := t.pairOk.map fun _ => false }

def eraseR (x : RowV) : RowV :=
  ⟨x.terms.map fun t => ⟨t.o, t.p, eraseT t.t⟩, x.units, x.runs,
    x.forms.map fun f => ⟨f.o, f.tens.map eraseT, f.ents⟩⟩

theorem items_erase (x : RowV) : (itemsOf x).map skelI = itemsOf (eraseR x) := by
  simp only [itemsOf, eraseR, formItems, List.map_append, List.map_flatMap, List.flatMap_map,
    List.map_cons, List.map_nil, List.map_map]
  rfl

theorem erase_rowV (r : Row) : eraseR (rowV r) = rowSk (First.Shape.rowMk r) := by
  simp only [eraseR, rowV, rowSk, First.Shape.rowMk, First.Shape.termMk, First.Shape.unitMk,
    First.Shape.runMk, First.Shape.mainMk, First.Shape.formSh, List.map_map, Function.comp_def,
    eraseT, tenV, tenSk, First.Shape.tensorSh]
  rfl

/-- **(a) The skeleton from the plan's makes**: at the frame's group `G`, the run-row items'
skeleton is `itemsSk` of upstream's `runRowsS` on the statement's row makes (`formsOf`) and the
group's members: no field element, a function of the statement's shape. -/
theorem skel_of_forms (s : First.S) {G : Group}
    (hG : s.st.groups[(K9.recOf s).frame.group]? = some G) :
    (itemsS s).map skelI =
      itemsSk (First.Shape.runRowsS (First.Shape.formsOf s.st) (K9.recOf s).frame.group
        G.members.toList) := by
  have hm := First.Shape.runRows_mk s.st (K9.recOf s).frame.group G hG
  unfold itemsS itemsSk
  rw [hG]
  dsimp only
  rw [← hm]
  simp only [List.map_flatMap, List.flatMap_map, items_erase, erase_rowV]

/-! ## 3. The fold operands on rows in order (class (b)) -/

theorem collect_cons {α : Type} (a : α) (l : List α) (f : α → Tests) :
    collect (a :: l) f = join (f a) (collect l f) := rfl

theorem collect_congr {α : Type} {f g : α → Tests} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) →
    collect l f = collect l g
  | [], _ => rfl
  | a :: l, h => by
    rw [collect_cons, collect_cons, h a List.mem_cons_self,
      collect_congr fun b hb => h b (List.mem_cons_of_mem a hb)]

theorem collect_map {α β : Type} (l : List α) (g : α → β) (f : β → Tests) :
    collect (l.map g) f = collect l (f ∘ g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, collect_cons, collect_cons, ih]
    all_goals rfl

/-- The marker test of a dense variable whose pair is `(1, 1)`. -/
def markOne : Tests := join (elemTests oneE oneE) (elemTests oneE oneE)

/-- `tensorTests` on a tensor's make (the marker tests constant). -/
def tensorTestsS (v : First.Shape.TensorSh) : Tests :=
  join (leT v.pairs 63)
    (join (if v.denseVars.isEmpty then {} else leT (v.first + 2 ^ v.denseVars.length) v.values)
      (join (collect v.denseVars fun _ => markOne) (distinctTests v.denseVars)))

def formTestsS (f : First.Shape.FormSh) (vars : ℕ) : Tests :=
  join (collect f.tensors fun v => join (eqT v.pairs vars) (tensorTestsS v))
    (collect f.entries fun e => leT (e + 1) (2 ^ vars))

def keptTestsS (S : Statement) (F : FoldShape) (k : ℕ × First.Shape.FormSh) : Tests :=
  join (eqT (if (match F.layout.members.idxOf? k.1 with
    | some i => F.layout.kept.getD i false
    | none => false) then 1 else 0) 1) (formTestsS k.2 (S.tableBits k.1 .main))

/-- **`foldTests` on the batched row's make.** -/
def foldTestsS (S : Statement) (F : FoldShape) (M : First.Shape.GroupMk) : Tests :=
  join (formTestsS M.c (F.layout.k + ceilLog2 (S.codes.base.getD F.code default).ell))
    (join (eqT M.d ((S.codes.mask.getD F.maskCode default).ell * 2 ^ F.layout.h))
      (collect M.kept (keptTestsS S F)))

theorem tensorTests_order {v : Tensor} (h : v.InOrder) :
    tensorTests v = tensorTestsS (First.Shape.tensorSh v) := by
  have hm : collect v.denseVars (markerTests v) = collect v.denseVars fun _ => markOne := by
    apply collect_congr
    intro d hd
    unfold markerTests
    rw [h.2 d hd]
    all_goals rfl
  unfold tensorTests
  rw [hm]
  all_goals rfl

theorem formTests_order {f : Form} (h : Slice.ProxRun.OrderForm f) (vars : ℕ) :
    formTests f vars = formTestsS (First.Shape.formSh f) vars := by
  have h1 : collect f.tensors (fun v => join (eqT v.pairs.length vars) (tensorTests v)) =
      collect (f.tensors.map First.Shape.tensorSh)
        (fun v => join (eqT v.pairs vars) (tensorTestsS v)) := by
    rw [collect_map]
    exact collect_congr fun v hv =>
      congrArg (join (eqT v.pairs.length vars)) (tensorTests_order (h v hv))
  have h2 : collect f.entries (fun e => leT (e.1 + 1) (2 ^ vars)) =
      collect (f.entries.map (·.1)) (fun e => leT (e + 1) (2 ^ vars)) := by
    rw [collect_map]
    all_goals rfl
  unfold formTests formTestsS First.Shape.formSh
  rw [h1, h2]

/-- **(b) On a batched row in order, the fold operands are a function of its make.** -/
theorem foldTests_order {S : Statement} {F : FoldShape} {row : GroupRow}
    (h : First.Shape.OrderG row) :
    foldTests S F row = foldTestsS S F (First.Shape.groupMk row) := by
  have hk : collect row.kept.toList (keptTests S F) =
      collect (row.kept.toList.map First.Shape.keptMk) (keptTestsS S F) := by
    rw [collect_map]
    apply collect_congr
    intro k hk
    show keptTests S F k = keptTestsS S F (k.oracle, First.Shape.formSh k.c)
    unfold keptTests keptTestsS
    rw [formTests_order (h.2 k hk)]
    all_goals rfl
  unfold foldTests foldTestsS First.Shape.groupMk
  rw [formTests_order h.1, hk]

/-- **The fold operands' recipe on the state's makes**: `foldTestsS` of `batchS` of the run rows'
makes (`{}` where there is no base data or the batching on makes returns nothing). -/
def foldK (s : First.S) : Tests :=
  match baseData (K9.recOf s) with
  | some D =>
    ((First.Shape.batchS (D.S1 (K9.recOf s)).rowBits (K9.recOf s).frame.group
        (inputOf (K9.recOf s) D).layout
        ((inputOf (K9.recOf s) D).rows.toList.map First.Shape.rowMk)).map
      (foldTestsS (spent (D.S1 (K9.recOf s)) D.m) (D.F (K9.recOf s)))).getD {}
  | none => {}

theorem group_of_base {r : Rec} {D : BaseData} (h : baseData r = some D) :
    r.st.groups[r.frame.group]? = some D.G := by
  unfold baseData at h
  split at h
  · injection h with h
    subst h
    assumption
  · cases h

/-! ## 4. The handle and the read -/

/-- **The plan's constants**: the run-row items' skeleton and the fold operands. -/
structure RowK where
  items : List ItemV
  fold : Tests

/-- The number of bits the skeleton asks for. -/
def nb (K : RowK) : ℕ := (K.items.map nBits).sum

/-- **The skeleton with every bit 1**: what chunk D's item cells read. -/
def onesK (K : RowK) : List ItemV := fillL K.items (List.replicate (nb K) true)

/-- **The constant side condition on `K`** (decided when the circuit is built): every tensor of
the skeleton names its dense variables once. -/
def KOk (K : RowK) : Prop := ∀ t, ItemV.ten t ∈ K.items → t.dense.Nodup

/-- **The state's skeleton is `K`.** -/
def Gate (K : RowK) (s : First.S) : Prop := (itemsS s).map skelI = K.items ∧ foldK s = K.fold

/-- **The values (class (c))**: every run-row tensor's pair bits. -/
def bitsS (s : First.S) : List Bool := (itemsS s).flatMap bitsI

/-- The value stream as cells: a leading 1, then the bits. -/
def valCells (s : First.S) : List (F P) := (1 : F P) :: (bitsS s).map fun b => ((b2n b : ℕ) : F P)

open Classical in
/-- **The run-row blob**: the value cells, 8 bytes each, if the skeleton is `K`; else empty. -/
noncomputable def rowBytesV (K : RowK) (s : First.S) : ByteArray :=
  if Gate K s then FlashVerify.Contract.Ledger.cellListBytes (valCells s) else ByteArray.empty

/-- **The handle the entry cut carries** (`relRV`). -/
noncomputable def rowHandleV (K : RowK) (s : First.S) : ByteArray := stateHash (rowBytesV K s)

/-- **The reader's constant**: the digest of `1 :: 1 … 1` (`nb K` ones). -/
noncomputable def rowConst (K : RowK) : ByteArray :=
  stateHash (FlashVerify.Contract.Ledger.cellListBytes ((1 : F P) :: List.replicate (nb K) (1 : F P)))

/-- **The item cells' duty**: every item of `onesK K` is read by some item cell. (Laid as
constants: one cell per number of the skeleton, the pair-bit cells forced to 1 by `tenCD`.) -/
def CoversK (K : RowK) (cs : List ItemCell) : Prop := ∀ it ∈ onesK K, ∃ c ∈ cs, ItemReads c it

theorem bits_true {n : ℕ} {l : List Bool}
    (h : (1 : F P) :: List.replicate n (1 : F P) = (1 : F P) :: l.map fun b => ((b2n b : ℕ) : F P)) :
    l = List.replicate n true := by
  have h' := (List.cons.inj h).2
  apply List.eq_replicate_iff.2
  refine ⟨?_, fun b hb => ?_⟩
  · have := congrArg List.length h'
    simpa using this.symm
  · have hm : ((b2n b : ℕ) : F P) ∈ List.replicate n (1 : F P) := by
      rw [h']
      exact List.mem_map.2 ⟨b, hb, rfl⟩
    have h1 := List.eq_of_mem_replicate hm
    cases b
    · exfalso
      simp [b2n] at h1
    · rfl

/-- **The gate from the constant**: a handle equal to the reader's constant means the skeleton is
`K` and every bit is 1, or there is a collision. -/
theorem gate_of_const {K : RowK} {s : First.S} (h : rowConst K = rowHandleV K s) :
    (Gate K s ∧ bitsS s = List.replicate (nb K) true) ∨ HashCollision := by
  by_cases hc : HashCollision
  · exact Or.inr hc
  left
  have hb : FlashVerify.Contract.Ledger.cellListBytes ((1 : F P) :: List.replicate (nb K) (1 : F P)) = rowBytesV K s := by
    by_contra hne
    exact hc ⟨_, _, hne, h⟩
  unfold rowBytesV at hb
  split at hb
  · rename_i hg
    exact ⟨hg, bits_true (l := bitsS s) (FlashVerify.Contract.Ledger.cellListBytes_inj hb)⟩
  · exfalso
    have h1 := congrArg ByteArray.size hb
    rw [FlashVerify.Contract.Ledger.cellListBytes_size] at h1
    have h0 : ByteArray.empty.size = 0 := rfl
    rw [h0] at h1
    simp at h1

/-- Under the gate with all bits 1, the state's items are `onesK K`. -/
theorem items_eq {K : RowK} {s : First.S} (hg : Gate K s)
    (hb : bitsS s = List.replicate (nb K) true) : itemsS s = onesK K := by
  rw [← fill_skel' (itemsS s)]
  unfold onesK
  rw [hg.1, ← hb]
  all_goals rfl

theorem mem_itemsS {s : First.S} {G : Group}
    (hG : s.st.groups[(K9.recOf s).frame.group]? = some G) {row : Row}
    (hrow : row ∈ (Slice.runRows s.st G).toList) {it : ItemV} (hit : it ∈ itemsOf (rowV row)) :
    it ∈ itemsS s := by
  unfold itemsS
  rw [hG]
  exact List.mem_flatMap.2 ⟨row, hrow, hit⟩

/-- A run row's tensors (terms and forms) are among its items. -/
theorem ten_mem (row : Row) :
    (∀ t ∈ row.terms.toList, ItemV.ten (tenV t.v) ∈ itemsOf (rowV row)) ∧
      ∀ f ∈ row.forms.toList, ∀ v ∈ f.c.tensors, ItemV.ten (tenV v) ∈ itemsOf (rowV row) := by
  constructor
  · intro t ht
    unfold itemsOf
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    refine List.mem_flatMap.2 ⟨⟨t.oracle, K10RowIn.partN t.part, tenV t.v⟩, ?_, ?_⟩
    · exact List.mem_map.2 ⟨t, ht, rfl⟩
    · simp
  · intro f hf v hv
    unfold itemsOf
    refine List.mem_append_right _ ?_
    refine List.mem_flatMap.2 ⟨⟨f.oracle, f.c.tensors.map tenV, f.c.entries.map (·.1)⟩, ?_, ?_⟩
    · exact List.mem_map.2 ⟨f, hf, rfl⟩
    · unfold formItems
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      refine List.mem_flatMap.2 ⟨tenV v, List.mem_map.2 ⟨v, hv, rfl⟩, ?_⟩
      simp

/-- A tensor whose item has every bit 1 and distinct dense variables is in order. -/
theorem inOrder_of {v : Tensor} (hb : ∀ b ∈ (tenV v).pairOk, b = true)
    (hn : (tenV v).dense.Nodup) : v.InOrder := by
  refine ⟨hn, fun d hd => ?_⟩
  have h := hb _ (List.mem_map_of_mem (f := fun d => v.pairs[d]? == some (oneE, oneE)) hd)
  exact beq_iff_eq.1 h

/-- **The rows are in order**: under the gate with all bits 1 (and `KOk K`), every run row at the
frame's group is in order (upstream `OrderRow`). -/
theorem order_rows {K : RowK} {s : First.S} (hK : KOk K) (hg : Gate K s)
    (hb : bitsS s = List.replicate (nb K) true) {G : Group}
    (hG : s.st.groups[(K9.recOf s).frame.group]? = some G) :
    ∀ row ∈ (Slice.runRows s.st G).toList, Slice.ProxRun.OrderRow row := by
  intro row hrow
  have hv : ∀ v : Tensor, ItemV.ten (tenV v) ∈ itemsOf (rowV row) → v.InOrder := by
    intro v hit
    have hi := mem_itemsS hG hrow hit
    refine inOrder_of (fun b hbm => ?_) ?_
    · have hm : b ∈ bitsS s := List.mem_flatMap.2 ⟨_, hi, hbm⟩
      rw [hb] at hm
      exact List.eq_of_mem_replicate hm
    · have hs : skelI (ItemV.ten (tenV v)) ∈ K.items := by
        rw [← hg.1]
        exact List.mem_map_of_mem hi
      exact hK { tenV v with pairOk := (tenV v).pairOk.map fun _ => false } hs
  exact ⟨fun t ht => hv t.v ((ten_mem row).1 t ht),
    fun f hf v hvf => hv v ((ten_mem row).2 f hf v hvf)⟩

/-- **The read**: the handle equal to the reader's constant, the item cells covering `onesK K` and
the fold cells reading `K.fold` give every item of every run row read by an item cell
(`K10Wire.Covers`) and the fold operands of every batched row, at every draw (`K10Vals.FoldRead`);
or there is a collision. -/
theorem read_of_const {e l n : ℕ} {cs : List ItemCell} {x : FoldCells e l n (F P)} {K : RowK}
    {s : First.S} (hK : KOk K) (hcov : CoversK K cs) (hx : readTests x = K.fold)
    (h : rowConst K = rowHandleV K s) :
    (Covers s cs ∧ ∀ (D : BaseData) (y : E) (row : GroupRow), baseData (K9.recOf s) = some D →
      Own.batch (D.S1 (K9.recOf s)) (K9.recOf s).frame.group (inputOf (K9.recOf s) D) y =
        some row →
      FoldRead (spent (D.S1 (K9.recOf s)) D.m) (D.F (K9.recOf s)) row x) ∨ HashCollision := by
  rcases gate_of_const h with ⟨hg, hb⟩ | hc
  · left
    refine ⟨fun G hG row hrow it hit => hcov it ?_, fun D y row hD hbat => ?_⟩
    · rw [← items_eq hg hb]
      exact mem_itemsS hG hrow hit
    · have hG : s.st.groups[(K9.recOf s).frame.group]? = some D.G := group_of_base hD
      have ho := First.Shape.batch_order (order_rows hK hg hb hG) hbat
      have hm := First.Shape.batch_mk (D.S1 (K9.recOf s)) (K9.recOf s).frame.group
        (inputOf (K9.recOf s) D) y
      rw [hbat, Option.map_some] at hm
      unfold FoldRead
      rw [hx, ← hg.2, foldTests_order ho]
      unfold foldK
      rw [hD]
      dsimp only
      rw [← hm]
      all_goals rfl
  · exact Or.inr hc

/-! ## 5. Chunk D's cut relation with this handle -/

section Cut
open FlashVerify.Pilot
open Air.Flat
open VerifiableInference.Desc.First (S)

variable (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → Serial.FirstCore) (n : ℕ)
  (Q : First.Close.Par) (ft : ℕ) (K : RowK)

/-- **Chunk D's cut relation, skeleton-plus-values form**: `K10RowCut.relR`'s cells and shape, with
the handle read at phase 0 as `rowHandleV K s`. -/
def relRV : StateRelR (K10Chunk.seqD Q ft).σ where
  Cells := (K10RowCut.relV CC absCore n Q ft).Cells
  Rel x s := (K10RowCut.relV CC absCore n Q ft).Rel x s ∧
    (x.2 = 0 → K10RowCut.absHandle (K10RowCut.handleCells CC n x) = rowHandleV K s)
  unique x s s' h h' := (K10RowCut.relV CC absCore n Q ft).unique x s s' h.1 h'.1

theorem toViewV {x : (relRV CC absCore n Q ft K).Cells (F P)} {s : S}
    (h : (relRV CC absCore n Q ft K).Rel x s) : (K10RowCut.relV CC absCore n Q ft).Rel x s := h.1

/-- **The tie**: at entry the handle cells read the state's handle. -/
theorem handle_tieV {x : (relRV CC absCore n Q ft K).Cells (F P)} {s : S}
    (h : (relRV CC absCore n Q ft K).Rel x s) (h0 : x.2 = 0) :
    K10RowCut.absHandle (K10RowCut.handleCells CC n x) = rowHandleV K s := h.2 h0

/-- **The producer's duty** (Lookup K8-C, beside `entry_of_view`): represent the state with its
view and write `rowHandleV K s` (the hash of `valCells s`, `nb K + 1` cells, where `Gate K s`). -/
theorem entry_of_rowsV {x : (relRV CC absCore n Q ft K).Cells (F P)} {s : S}
    (h : (K10RowCut.relV CC absCore n Q ft).Rel x s)
    (hh : K10RowCut.absHandle (K10RowCut.handleCells CC n x) = rowHandleV K s) :
    (relRV CC absCore n Q ft K).Rel x s := ⟨h, fun _ => hh⟩

theorem exit_of_viewV {x : (relRV CC absCore n Q ft K).Cells (F P)} {s : S}
    (h : (K10RowCut.relV CC absCore n Q ft).Rel x s) (h1 : x.2 = 1) :
    (relRV CC absCore n Q ft K).Rel x s :=
  ⟨h, fun h0 => absurd (h1.symm.trans h0) one_ne_zero⟩

theorem relRV_size : ProvableType.size (relRV CC absCore n Q ft K).Cells =
    ProvableType.size CC + 65 + 17 * n :=
  K10RowCut.relR_size CC absCore n Q ft

/-- **The read at the cut** (what chunk D's step uses): the handle cells equal to the reader's
constant, at a state the cells represent at phase 0. -/
theorem read_at_cut {e l n' : ℕ} {cs : List ItemCell} {x : FoldCells e l n' (F P)}
    {c : (relRV CC absCore n Q ft K).Cells (F P)} {s : S}
    (hr : (relRV CC absCore n Q ft K).Rel c s) (h0 : c.2 = 0) (hKo : KOk K) (hcov : CoversK K cs)
    (hx : readTests x = K.fold)
    (hh : K10RowCut.absHandle (K10RowCut.handleCells CC n c) = rowConst K) :
    (Covers s cs ∧ ∀ (D : BaseData) (y : E) (row : GroupRow), baseData (K9.recOf s) = some D →
      Own.batch (D.S1 (K9.recOf s)) (K9.recOf s).frame.group (inputOf (K9.recOf s) D) y =
        some row →
      FoldRead (spent (D.S1 (K9.recOf s)) D.m) (D.F (K9.recOf s)) row x) ∨ HashCollision :=
  read_of_const hKo hcov hx (hh.symm.trans (handle_tieV CC absCore n Q ft K hr h0))

end Cut

/-! ## 6. Cost -/

/-- The bits are one per dense variable of each run-row tensor item. -/
theorem nb_eq {K : RowK} {s : First.S} (hg : Gate K s) : nb K = (bitsS s).length := by
  unfold nb bitsS
  rw [← hg.1, List.map_map]
  generalize itemsS s = I
  induction I with
  | nil => rfl
  | cons it I ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih,
      Function.comp_apply, nBits_skel]

/-- **The producer's stream**: `nb K + 1` cells, `8 (nb K + 1)` bytes. -/
theorem rowBytesV_size {K : RowK} {s : First.S} (hg : Gate K s) :
    (rowBytesV K s).size = 8 * (nb K + 1) := by
  unfold rowBytesV
  rw [if_pos hg, FlashVerify.Contract.Ledger.cellListBytes_size, nb_eq hg]
  simp [valCells]

end FlashVerify.Lane.Batch.K10RowVals
