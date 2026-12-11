import FlashVerify.Lane.Enc.K2RecordSplit
import FlashVerify.Lane.Enc.K2ChunkCloseCirc
import FlashVerify.Lane.Enc.Target

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-CT1: the projection core `π` of K2's record

The K2 record (`K2RecordSplit.k2Parts`) holds 5,272 handle limb cells and a 102-cell core; the
close's ties read numbers of the state that sit behind the rest-blob handle. **`piK w s`** is a
list of cells that is a plain function of the record `s`, appended to the core
(`k2PartsPi`: `coreK ts ++ piK w`). `Parts.bind`/`RecForm` need nothing of the core, so the
record stays bound by the same blobs; a cell at a fixed offset of the record is then a fact of `s`
(class **b**, through the record hash and `cell_piK`).

`π` is **instance-independent**: it takes capacities `w : PiSz` (members `mM`, tree slots `nT`,
parts per tree `NP`, groups per part `G`, gamma entries `kk`, kept members `K`) and no per-switch
plan constant (the tree slot keys are the record's own: the opened trees of the old rows,
`treeKeys`). So one record form serves every K2 block, and the close that writes `s'` writes
`π(s')` with the same function (Q7).

**The segments** (offsets in `piK`, lengths by `rfl`/`omega`):
* `live` at `oLive = 0`, `nLive w = 15 + 11·mM + nT·(6 + NP·(3 + G))` cells: SW-3d's record part
  `LiveR` (`K2ChunkCloseCirc`) of the old rows `s.check.frame.rows`, statement `s.st`, book
  `s.book` (`liveF`); `liveR_eq`: reading `nLive` cells from `lo` gives `liveF` back;
* `gamma` at `oGam = nLive`, `3·kk` cells: component `c` of `old.gamma[t]` at `oGam + 3t + c`;
* flags at `oFlag = oGam + 3·kk`: `here = between`, `firstDue`, `firstFront` ok, its `plain = 0`;
* numbers at `oNum = oFlag + 4`: the old main code's `logN`, `st.oracles.size`, the target's
  `kept.size`;
* target view at `oTV = oNum + 3`, `24 + 11·K` cells: `Target.view K s.st old (targetOf s)`
  (`tvF`), read back by `tv_eq`.

`piK_length`: **`|π| = 46 + 11·mM + nT·(6 + NP·(3 + G)) + 3·kk + 11·K`** (`nPi w`).

**Q2 (range check).** `rc_eq_of_handle`: the entry's hash tie gives `rc = bf.cells s` (or a
collision) with no range hypothesis: the canonical bytes are 8 per cell (`cellListBytes`), one to
one on all of `F P`. `limbs_lt`: the handle limb cells of any `Parts` record are `< 2^32` already
(`limbCells_lt`). So `RV` is needed neither for the record's injectivity nor for the limbs'
bounds once `rc` is bound; the entry's `RV` can be the empty assertion (or restricted to the
16 + 8·nG limb cells, if some later reader wants it before binding). The `π` cells need no `RV`.
-/

namespace FlashVerify.Lane.Enc.K2RecordCore

open FlashVerify.Contract
open FlashVerify.Contract.Ledger (cellListBytes cellListBytes_inj limbCells limbCells_lt)
open OnBytes
open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Enc.ReadOld.Live (ScalC MemC SlotC PartC TreeC bn mainRowsOf maskRowsOf
  answersOf groupsOf treeAt partAt)
open FlashVerify.Lane.Enc.K2ChunkCloseCirc (LiveR)
open FlashVerify.Lane.Enc.K2RecordSplit (coreK coreK_length ofSplit d0OfS genOfS eraseS rebuildS
  serBlob offK)
open FlashVerify.Lane.Enc.SwitchState (CanonD)
open FlashVerify.Lane.Enc.SwitchSizes (nSeg nCarried nPosRows nPosRows_eq)

/-! ## 1. Capacities -/

/-- The capacities `π` is laid out for (constants of the K2 plan; the same for every block). -/
structure PiSz where
  mM : ℕ
  nT : ℕ
  NP : ℕ
  G : ℕ
  kk : ℕ
  K : ℕ

variable (w : PiSz)

/-! ## 2. The live record (SW-3d's `LiveR`) -/

/-- A number as a cell. -/
abbrev c (n : ℕ) : F P := (n : F P)

/-- The old rows: what the last closing returned. -/
abbrev oldOf (s : S) : SingleRows := s.check.frame.rows

/-- The scalars of the old rows (`ScalRep`). -/
def scalF (o : SingleRows) : ScalC (F P) :=
  ⟨c o.masks, c o.layout.k, c o.layout.h, c o.gamma.length, c o.layout.members.size,
    c o.layout.kept.size, c o.layout.mainFirst.size, c o.layout.maskFirst.size, c o.keptRows⟩

/-- Member `j`'s layout entries (`MemRep`). -/
def memF (L : GroupLayout) (j : ℕ) : MemC (F P) :=
  ⟨c (bn (L.kept.getD j false)), c (bn (L.mainFirst.getD j none).isSome),
    c ((L.mainFirst.getD j none).getD 0), c (bn (L.maskFirst.getD j none).isSome),
    c ((L.maskFirst.getD j none).getD 0)⟩

/-- A read message's slot (`SlotRep`). -/
def slotF (St : Statement) (B : TreeBook) (o : ℕ) : SlotC (F P) :=
  ⟨c o, c (bn (B.place[o]?).isSome), c ((B.place[o]?).getD (0, 0)).1, c (bn (St.oracles[o]?).isSome),
    c (mainRowsOf St o), c (maskRowsOf St o)⟩

/-- A part slot (`PartRep`), `G` groups. -/
def partF (G : ℕ) (St : Statement) (o : ℕ) : PartC G (F P) :=
  ⟨c o, c (answersOf St o), c (groupsOf St o).length,
    Vector.ofFn fun j : Fin G => c ((groupsOf St o).getD j.val 0)⟩

/-- A tree slot at key `t` (`TreeRep`), `NP` parts of `G` groups. -/
def treeF (NP G : ℕ) (St : Statement) (B : TreeBook) (t : ℕ) : TreeC NP G (F P) :=
  ⟨c t, c (bn (B.trees[t]?).isSome), c (treeAt B t).parts.size, c (bn (treeAt B t).oneList),
    c (treeAt B t).lists, c (treeAt B t).shape.logN,
    Vector.ofFn fun p : Fin NP => partF G St (partAt (treeAt B t) p.val)⟩

/-- The read messages' places in the book (`ReadOld.Live.plOf` at the record). -/
def plS (s : S) : Array (ℕ × ℕ) :=
  (singleRowsOracles (oldOf s)).map fun o => (s.book.place[o]?).getD (0, 0)

/-- **The tree slots' keys**: the trees the old rows' messages sit in, each once, increasing
(`ReadOld.treesOf`), read from the record itself (no plan constant). -/
def treeKeys (s : S) : List ℕ := ReadOld.treesOf (plS s)

/-- **SW-3d's record part at the record** (members, fresh slot and trees padded to the
capacities). -/
def liveF (s : S) : LiveR w.mM w.nT w.NP w.G (F P) :=
  ⟨scalF (oldOf s),
    Vector.ofFn fun j : Fin w.mM => memF (oldOf s).layout j.val,
    Vector.ofFn fun j : Fin w.mM => slotF s.st s.book ((oldOf s).layout.members.getD j.val 0),
    slotF s.st s.book (oldOf s).fresh,
    Vector.ofFn fun t : Fin w.nT => treeF w.NP w.G s.st s.book ((treeKeys s).getD t.val 0)⟩

/-- The live segment's length. -/
abbrev nLive : ℕ := ProvableType.size (LiveR w.mM w.nT w.NP w.G)

/-- The live segment. -/
def liveCells (s : S) : List (F P) := (ProvableType.toElements (liveF w s)).toList

theorem liveCells_length (s : S) : (liveCells w s).length = nLive w := by
  simp [liveCells]

/-! ## 3. Gamma, flags, numbers -/

/-- Component `k` (0, 1, 2) of an element as a cell. -/
def compF (x : E) (k : ℕ) : F P :=
  if k = 0 then Slice.toF x.c0 else if k = 1 then Slice.toF x.c1 else Slice.toF x.c2

/-- The gamma segment: entry `t`'s component `k` at `3t + k`, `kk` entries. -/
def gamCells (s : S) : List (F P) :=
  List.ofFn fun i : Fin (3 * w.kk) => compF ((oldOf s).gamma.getD (i.val / 3) zeroE) (i.val % 3)

theorem gamCells_length (s : S) : (gamCells w s).length = 3 * w.kk := by
  simp [gamCells]

/-- The switch's front at the record. -/
def frontOf (s : S) : Except String Tw.K2.Front := Tw.K2.firstFront s.st s.check.frame

/-- The four flags: `here = between`, the first message due, the front builds, its `plain = 0`. -/
def flagCells (s : S) : List (F P) :=
  [c (match s.here with | .between => 1 | _ => 0),
   c (bn (Johnson.Desc.First.Walk.firstDue s.check)),
   c (match frontOf s with | .ok _ => 1 | .error _ => 0),
   c (match frontOf s with | .ok x => bn (x.plain == 0) | .error _ => 0)]

/-- The switch target of the present link (`G.target` of `firstFront`). -/
def targetOf (s : S) : SwitchTarget :=
  ((s.check.frame.groups[s.check.frame.link]?).map (·.target)).getD default

/-- The three numbers: the old main code's `logN`, the statement's oracle count, the target's kept
count. -/
def numCells (s : S) : List (F P) :=
  [c (s.st.codes.base.getD (oldOf s).code default).logN, c s.st.oracles.size,
   c (targetOf s).kept.size]

/-! ## 4. The target view (SW-4's `TV K`) -/

/-- The view's scalars as cells. -/
def tsF (v : Target.TS ℕ) : Target.TS (F P) :=
  ⟨c v.masks, c v.oCode, c v.oMaskCode, c v.nBase, c v.nMask, c v.gCode, c v.gMainRows,
    c v.gMainDeg, c v.gMaskRows, c v.gMaskCode, c v.gAnswers, c v.gEllB, c v.gEllM, c v.ellO,
    c v.powEllO, c v.mainPart, c v.mainFirst, c v.powMain, c v.restPart, c v.restFirst,
    c v.powRest, c v.restLen, c v.restSize, c v.keptT⟩

/-- A kept member's view as cells. -/
def kvF (k : Target.KV ℕ) : Target.KV (F P) :=
  ⟨c k.oMaskRows, c k.oMainRows, c k.oMainDeg, c k.oAnswers, c k.oEll, c k.nMaskRows, c k.nCode,
    c k.nMainRows, c k.nMainDeg, c k.nAnswers, c k.nEll⟩

/-- **The target view at the record** (`K` kept slots). -/
def tvF (s : S) : Target.TV w.K (F P) :=
  let v := Target.view w.K s.st (oldOf s) (targetOf s)
  ⟨tsF v.s, v.kept.map kvF⟩

/-- The target view's segment. -/
def tvCells (s : S) : List (F P) := (ProvableType.toElements (tvF w s)).toList

theorem tvCells_length (s : S) : (tvCells w s).length = ProvableType.size (Target.TV w.K) := by
  simp [tvCells]

/-! ## 5. `π` and its offsets -/

/-- **The projection core.** -/
def piK (s : S) : List (F P) :=
  liveCells w s ++ (gamCells w s ++ (flagCells s ++ (numCells s ++ tvCells w s)))

abbrev oLive : ℕ := 0
abbrev oGam : ℕ := nLive w
abbrev oFlag : ℕ := oGam w + 3 * w.kk
abbrev oNum : ℕ := oFlag w + 4
abbrev oTV : ℕ := oNum w + 3

/-- `|π|` as a closed formula. -/
abbrev nPi : ℕ := 46 + 11 * w.mM + w.nT * (6 + w.NP * (3 + w.G)) + 3 * w.kk + 11 * w.K

theorem size_scal : ProvableType.size ScalC = 9 := rfl
theorem size_mem : ProvableType.size MemC = 5 := rfl
theorem size_slot : ProvableType.size SlotC = 6 := rfl

theorem nLive_eq : nLive w = 15 + 11 * w.mM + w.nT * (6 + w.NP * (3 + w.G)) := by
  simp [nLive, ProvableType.size, ProvableStruct.combinedSize, ProvableStruct.combinedSize']
  ring

theorem size_tv : ProvableType.size (Target.TV w.K) = 24 + 11 * w.K := by
  simp [ProvableType.size, ProvableStruct.combinedSize, ProvableStruct.combinedSize']
  ring

theorem piK_length (s : S) : (piK w s).length = nPi w := by
  simp only [piK, List.length_append, liveCells_length, gamCells_length, tvCells_length, size_tv,
    nLive_eq, flagCells, numCells, List.length_cons, List.length_nil]
  have hP : nPi w = 46 + 11 * w.mM + w.nT * (6 + w.NP * (3 + w.G)) + 3 * w.kk + 11 * w.K := rfl
  omega

/-! ## 6. Reading `π` -/

theorem getD_app_right {α : Type} (l l' : List α) (n : ℕ) (d : α) :
    (l ++ l').getD (l.length + n) d = l'.getD n d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem getD_app_left {α : Type} (l l' : List α) (n : ℕ) (d : α) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- `π`'s live cells. -/
theorem pi_live (s : S) (k : ℕ) (hk : k < nLive w) :
    (piK w s).getD k 0 = (liveCells w s).getD k 0 :=
  getD_app_left _ _ _ _ (by rw [liveCells_length]; exact hk)

/-- `π`'s gamma cells: entry `t`'s component `k` at `oGam + 3t + k`. -/
theorem pi_gam (s : S) (t k : ℕ) (ht : t < w.kk) (hk : k < 3) :
    (piK w s).getD (oGam w + (3 * t + k)) 0 = compF ((oldOf s).gamma.getD t zeroE) k := by
  have h1 : oGam w + (3 * t + k) = (liveCells w s).length + (3 * t + k) := by
    rw [liveCells_length]
  have hlt : 3 * t + k < 3 * w.kk := by omega
  have hd : (3 * t + k) / 3 = t := by omega
  have hm : (3 * t + k) % 3 = k := by omega
  rw [h1, piK, getD_app_right, getD_app_left _ _ _ _ (by rw [gamCells_length]; omega),
    gamCells, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hlt]
  simp only [Option.getD_some, hd, hm]

/-- `π`'s flag cell `i`. -/
theorem pi_flag (s : S) (i : ℕ) (hi : i < 4) :
    (piK w s).getD (oFlag w + i) 0 = (flagCells s).getD i 0 := by
  rw [piK, show oFlag w + i = (liveCells w s).length + ((gamCells w s).length + i) by
    rw [liveCells_length, gamCells_length]; exact Nat.add_assoc (nLive w) (3 * w.kk) i,
    getD_app_right, getD_app_right,
    getD_app_left _ _ _ _ (by simp [flagCells]; omega)]

/-- `π`'s number cell `i`. -/
theorem pi_num (s : S) (i : ℕ) (hi : i < 3) :
    (piK w s).getD (oNum w + i) 0 = (numCells s).getD i 0 := by
  rw [piK, show oNum w + i = (liveCells w s).length + ((gamCells w s).length +
    ((flagCells s).length + i)) by
      rw [liveCells_length, gamCells_length, show (flagCells s).length = 4 from rfl]
      exact (Nat.add_assoc (nLive w + 3 * w.kk) 4 i).trans
        (Nat.add_assoc (nLive w) (3 * w.kk) (4 + i)),
    getD_app_right, getD_app_right, getD_app_right,
    getD_app_left _ _ _ _ (by simp [numCells]; omega)]

/-- `π`'s target-view cells. -/
theorem pi_tv (s : S) (i : ℕ) :
    (piK w s).getD (oTV w + i) 0 = (tvCells w s).getD i 0 := by
  rw [piK, show oTV w + i = (liveCells w s).length + ((gamCells w s).length +
    ((flagCells s).length + ((numCells s).length + i))) by
      rw [liveCells_length, gamCells_length, show (flagCells s).length = 4 from rfl,
        show (numCells s).length = 3 from rfl]
      exact (Nat.add_assoc (nLive w + 3 * w.kk + 4) 3 i).trans
        ((Nat.add_assoc (nLive w + 3 * w.kk) 4 (3 + i)).trans
          (Nat.add_assoc (nLive w) (3 * w.kk) (4 + (3 + i)))),
    getD_app_right, getD_app_right, getD_app_right, getD_app_right]

theorem flag_here (s : S) : (piK w s).getD (oFlag w + 0) 0 =
    c (match s.here with | .between => 1 | _ => 0) := by
  rw [pi_flag w s 0 (by omega)]; rfl

theorem flag_due (s : S) : (piK w s).getD (oFlag w + 1) 0 =
    c (bn (Johnson.Desc.First.Walk.firstDue s.check)) := by
  rw [pi_flag w s 1 (by omega)]; rfl

theorem flag_front (s : S) : (piK w s).getD (oFlag w + 2) 0 =
    c (match frontOf s with | .ok _ => 1 | .error _ => 0) := by
  rw [pi_flag w s 2 (by omega)]; rfl

theorem flag_plain (s : S) : (piK w s).getD (oFlag w + 3) 0 =
    c (match frontOf s with | .ok x => bn (x.plain == 0) | .error _ => 0) := by
  rw [pi_flag w s 3 (by omega)]; rfl

theorem num_logN (s : S) : (piK w s).getD (oNum w + 0) 0 =
    c (s.st.codes.base.getD (oldOf s).code default).logN := by
  rw [pi_num w s 0 (by omega)]; rfl

theorem num_oracles (s : S) : (piK w s).getD (oNum w + 1) 0 = c s.st.oracles.size := by
  rw [pi_num w s 1 (by omega)]; rfl

theorem num_kept (s : S) : (piK w s).getD (oNum w + 2) 0 = c (targetOf s).kept.size := by
  rw [pi_num w s 2 (by omega)]; rfl

/-! ## 7. K2's record with `π` (the form CT6 switches to) -/

section Rec

variable (d0Blob : Ledger.BlobFor CanonD) (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
  (ts : Fin 3 → ℕ)

/-- The core with `π`: `K2Record.get`'s six fields, the 96 root cells, then `π`. -/
def coreKP (s : S) : List (F P) := coreK ts s ++ piK w s

/-- **K2's record split with `π` in the core** (`k2Parts` with `coreKP`). -/
def k2PartsPi : Parts stateHashI S :=
  ofSplit (d0OfS) (genOfS nSeg nCarried nPosRows) (eraseS nSeg nCarried nPosRows)
    (rebuildS nSeg nCarried nPosRows tailOf) stateHashI (coreKP w ts) d0Blob
    (serBlob (Option OnBytes.Row))

theorem nG_pi : (k2PartsPi w d0Blob tailOf ts).nG = 657 := nPosRows_eq

/-- The record's cell count with `π`. -/
abbrev LrKP : ℕ := 5374 + nPi w

theorem cells_lengthKP (s : S) : ((k2PartsPi w d0Blob tailOf ts).cells s).length = LrKP w := by
  rw [Parts.cells_length, nG_pi]
  show 16 + 8 * 657 + (coreK ts s ++ piK w s).length = 5374 + nPi w
  rw [List.length_append, coreK_length, piK_length]
  omega

/-- `π`'s first cell in the record. -/
abbrev offPi : ℕ := offK + 102

theorem offPi_eq : offPi = 5374 := rfl

theorem cells_dropP (s : S) :
    ((k2PartsPi w d0Blob tailOf ts).cells s).drop offK = coreK ts s ++ piK w s := by
  have := Parts.cells_core (k2PartsPi w d0Blob tailOf ts) s
  rw [nG_pi] at this
  exact this

/-- The old core cells stay where they were (`cell_iRK` … carry over). -/
theorem cell_coreP (s : S) (k : ℕ) (hk : k < 102) :
    ((k2PartsPi w d0Blob tailOf ts).cells s).getD (offK + k) 0 = (coreK ts s).getD k 0 := by
  rw [← getD_app_left (coreK ts s) (piK w s) k 0 (by rw [coreK_length]; exact hk),
    ← cells_dropP w d0Blob tailOf ts s]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **`cell_piK`: the record's cell `offPi + k` is `π`'s cell `k`.** -/
theorem cell_piK (s : S) (k : ℕ) :
    ((k2PartsPi w d0Blob tailOf ts).cells s).getD (offPi + k) 0 = (piK w s).getD k 0 := by
  have h1 : ((k2PartsPi w d0Blob tailOf ts).cells s).getD (offPi + k) 0 =
      (coreK ts s ++ piK w s).getD ((coreK ts s).length + k) 0 := by
    rw [← cells_dropP w d0Blob tailOf ts s, coreK_length]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, offPi, Nat.add_assoc]
  rw [h1, getD_app_right]

/-- **The live record read back.** If the cells `rc` are the record's, the `nLive` cells from
`offPi` are SW-3d's record part `liveF` (the close's `liveR` at `lo = offPi`). -/
theorem liveR_eq {n : ℕ} (rc : Vector (F P) n) (s : S)
    (hrc : rc.toList = (k2PartsPi w d0Blob tailOf ts).cells s) (hn : offPi + nLive w ≤ n) :
    (ProvableType.fromElements (Vector.ofFn fun j : Fin (nLive w) => rc[offPi + j.val]'(by omega)) :
      LiveR w.mM w.nT w.NP w.G (F P)) = liveF w s := by
  have hv : (Vector.ofFn fun j : Fin (nLive w) => rc[offPi + j.val]'(by omega)) =
      ProvableType.toElements (liveF w s) := by
    ext j hj
    rw [Vector.getElem_ofFn]
    have e1 : rc[offPi + j]'(by omega) = rc.toList.getD (offPi + j) 0 := by
      rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList]; simp [Vector.getElem?_eq_getElem, hn, show offPi + j < n by omega]
    rw [e1, hrc, cell_piK, pi_live w s j hj, liveCells, List.getD_eq_getElem?_getD,
      Vector.getElem?_toList]
    simp [hj]
  rw [hv, ProvableType.fromElements_toElements]

/-- **The target view read back** (`24 + 11·K` cells from `offPi + oTV`). -/
theorem tv_eq {n : ℕ} (rc : Vector (F P) n) (s : S)
    (hrc : rc.toList = (k2PartsPi w d0Blob tailOf ts).cells s)
    (hn : offPi + oTV w + ProvableType.size (Target.TV w.K) ≤ n) :
    (ProvableType.fromElements (Vector.ofFn fun j : Fin (ProvableType.size (Target.TV w.K)) =>
      rc[offPi + oTV w + j.val]'(by omega)) : Target.TV w.K (F P)) = tvF w s := by
  have hv : (Vector.ofFn fun j : Fin (ProvableType.size (Target.TV w.K)) =>
      rc[offPi + oTV w + j.val]'(by omega)) = ProvableType.toElements (tvF w s) := by
    ext j hj
    rw [Vector.getElem_ofFn]
    have e1 : rc[offPi + oTV w + j]'(by omega) = rc.toList.getD (offPi + (oTV w + j)) 0 := by
      rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList,
        Vector.getElem?_eq_getElem (show offPi + (oTV w + j) < n by omega), Option.getD_some]
      all_goals simp only [Nat.add_assoc]
    rw [e1, hrc, cell_piK, pi_tv, tvCells, List.getD_eq_getElem?_getD, Vector.getElem?_toList]
    simp [hj]
  rw [hv, ProvableType.fromElements_toElements]

end Rec

/-! ## 8. Q2: the record binds with no range check -/

/-- **The entry's hash tie binds the record cells with no range hypothesis**: the handle of `rc`
(8 canonical bytes per cell, `cellListBytes`, one to one on all of `F P`) equal to the record's
handle gives `rc = bf.cells s`, or a collision. -/
theorem rc_eq_of_handle {H : CutHashI} {T : Type} (bf : RecForm H T) {n : ℕ} (rc : fields n (F P))
    (s : T) (h : (Ledger.BlobFor.ofProvable (fields n)).handle H rc = H.hash (K2ChunkRounds.encS bf s)) :
    rc.toList = bf.cells s ∨ H.Collision := by
  have h' : H.hash (cellListBytes (ProvableType.toElements rc).toList) =
      H.hash (cellListBytes (bf.cells s)) := h
  rcases H.eq_or_collision cellListBytes_inj h' with e | e
  · exact Or.inl e
  · exact Or.inr e

/-- **The handle limbs of any blob record are below `2^32`**: the first `16 + 8·nG` cells (the
`d[0]`, rest and row handles) are `limbCells` of 32-byte handles. -/
theorem limbs_lt {H : CutHashI} {T : Type} (p : Parts H T) (s : T) (k : ℕ)
    (hk : k < 16 + 8 * p.nG) : ((p.cells s).getD k 0).val < 2 ^ 32 := by
  have hpre : ∀ x ∈ p.d0Cells s ++ (p.restCells s ++ (List.ofFn (p.genCells s)).flatten),
      x.val < 2 ^ 32 := by
    intro x hx
    simp only [List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
    rcases hx with hx | hx | ⟨l, ⟨j, rfl⟩, hx⟩
    · exact limbCells_lt _ x hx
    · exact limbCells_lt _ x hx
    · exact limbCells_lt _ x hx
  have hlen : (p.d0Cells s ++ (p.restCells s ++ (List.ofFn (p.genCells s)).flatten)).length =
      16 + 8 * p.nG := by
    simp only [List.length_append, p.d0Cells_length, p.restCells_length,
      length_flatten_ofFn _ (p.genCells_length s)]
    omega
  have hc : p.cells s =
      (p.d0Cells s ++ (p.restCells s ++ (List.ofFn (p.genCells s)).flatten)) ++ p.coreOf s := by
    simp only [Parts.cells, List.append_assoc]
  rw [hc, getD_app_left _ _ _ _ (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact hpre _ (List.getElem_mem _)

end FlashVerify.Lane.Enc.K2RecordCore

section AxCheck  -- axiom listing for the card check (CT1)
open FlashVerify.Lane.Enc.K2RecordCore
#print axioms liveCells_length
#print axioms gamCells_length
#print axioms tvCells_length
#print axioms nLive_eq
#print axioms size_tv
#print axioms piK_length
#print axioms pi_live
#print axioms pi_gam
#print axioms pi_flag
#print axioms pi_num
#print axioms pi_tv
#print axioms flag_here
#print axioms flag_due
#print axioms flag_front
#print axioms flag_plain
#print axioms num_logN
#print axioms num_oracles
#print axioms num_kept
#print axioms nG_pi
#print axioms cells_lengthKP
#print axioms cells_dropP
#print axioms cell_coreP
#print axioms cell_piK
#print axioms liveR_eq
#print axioms tv_eq
#print axioms rc_eq_of_handle
#print axioms limbs_lt
end AxCheck
