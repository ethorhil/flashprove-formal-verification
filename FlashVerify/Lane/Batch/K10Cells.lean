import Johnson.Desc.K10.Honest.OnShape
import FlashVerify.Serial.WholeCut

/-!
# K10-C: the cells chunk D reads its shape checks from (layout decision and tie)

**Layout decision (lane-internal, K10-C, 9 Nov).** Chunk D's entry state is cut by
`Serial.wholeSplit partD`: a `Parting` of the first chain's state whose **touched part** is the
small shape view `shapeV (recOf s)` below (core cells), and whose rest is the whole state in the
side log (`other := id`, so `Parting.inj` is free and 4.4's `FirstChainRel` can swap the rest for its
own parting without touching the view). The view holds exactly the numbers `closeShapeB` reads,
in the order upstream's `closeShapeB_eq` / `closeG` read them (Johnson/Desc/K10/Honest/OnShape.lean):

* frame: nothing owed, `next = laterOrClose`, the link's shape / group / mask present, the moment and
  `reqMoments L`, the request group's `k`, `h`, the two codes' numbers, the group's number, the mask;
* statement shape (`stSh`): the group present, its `inRun`, the number of oracles, the run count
  (`runCountS`), the layout's `k`, `h` (`layoutS`), the two codes' entries (`logN`, `ell`), the
  sizes of the layout's `kept` / `mainFirst` / `maskFirst`;
* per member `i < n` (`n` = the group's member count, a plan constant per closing): its oracle
  number, whether the oracle is there, the oracle shape's main/mask rows and codes, its kept mark and
  its two first-row slots (each an option: a there-bit and a value), read at the **begun** shape
  `begunS` exactly as `foldShapeFitsS` reads them;
* the mask message at the begun shape: there, main/mask rows, mask code, answers, sampled, spent;
* per member, its two tables at the statement itself (`tabV`: has main/mask rows, `tableBits`,
  `2 ^ tableBits`), and the group's two codes (K10RowIn.lean's `groupOkB` / `rowInB` read them;
  6 n + 2 cells, added 9 Nov).

Every number is a cell; a Bool is the cell `0`/`1`; an option is a there-bit and a value
(default `0`). Large per-row data (run rows' summands and tensors, for `rowInB`/`closeOrdB`/
`closeValsB`) is NOT in the view: it is read in order from the run-row blob (Contract/Blob.lean,
Log/Absorb.lean `readSeq`), see K10Checks.lean section 4.

* `shapeV r`: the view of a record (`r = K9.recOf s` at chunk D's entry);
* `partD`: the parting (`get := shapeV ∘ recOf`, `other := id`);
* `ShapeCells n`, `absShape`: the core cells and their reading (`ZMod.val` everywhere);
* `relShape n`: the cut's `LogStateFor` (`Serial.wholeLogState`);
* **`tie_of_abs`**: cells read as the view of the state give, per field, `cell.val = number`
  (so every number is below `P`): the tie the gadgets' soundness uses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10Cells

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open VerifiableInference.Desc.Ground.Sh
open ProofFile.Honest.K10.YesFree (closeG foldShapeFitsS foldMaskFitsS)
open FlashVerify.Pilot
open FlashVerify.Contract

/-- A Bool as a number. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

/-- One member of the group, read at the begun shape `a` through the fold's layout `L`. -/
structure MemV where
  id : ℕ
  there : ℕ
  mainRows : ℕ
  maskRows : ℕ
  code : ℕ
  maskCode : ℕ
  kept : ℕ
  mfThere : ℕ
  mf : ℕ
  kfThere : ℕ
  kf : ℕ
deriving DecidableEq, Repr

/-- Member `i` as `foldShapeFitsS` reads it. -/
def memV (a : StSh) (L : GroupLayout) (i : ℕ) : MemV where
  id := L.members.getD i noId
  there := bit (a.oracles[L.members.getD i noId]?).isSome
  mainRows := ((a.oracles[L.members.getD i noId]?).map (·.shape.mainRows)).getD 0
  maskRows := ((a.oracles[L.members.getD i noId]?).map (·.shape.maskRows)).getD 0
  code := ((a.oracles[L.members.getD i noId]?).map (·.shape.code)).getD 0
  maskCode := ((a.oracles[L.members.getD i noId]?).map (·.shape.maskCode)).getD 0
  kept := bit (L.kept.getD i false)
  mfThere := bit (L.mainFirst.getD i none).isSome
  mf := (L.mainFirst.getD i none).getD 0
  kfThere := bit (L.maskFirst.getD i none).isSome
  kf := (L.maskFirst.getD i none).getD 0

/-- Member `i`'s two tables at the statement itself (`placeOk` / `rowInB` read them): whether the
oracle has main / mask rows, the tables' index bits (`Statement.tableBits`) and `2 ^` those bits. -/
structure TabV where
  hasMain : ℕ
  hasMask : ℕ
  tbMain : ℕ
  tbMask : ℕ
  pwMain : ℕ
  pwMask : ℕ
deriving DecidableEq, Repr

/-- Member `i`'s tables, read off the statement `S` at the layout's member `i`. -/
def tabV (S : Statement) (L : GroupLayout) (i : ℕ) : TabV where
  hasMain := bit (S.has (L.members.getD i noId) .main)
  hasMask := bit (S.has (L.members.getD i noId) .mask)
  tbMain := S.tableBits (L.members.getD i noId) .main
  tbMask := S.tableBits (L.members.getD i noId) .mask
  pwMain := 2 ^ S.tableBits (L.members.getD i noId) .main
  pwMask := 2 ^ S.tableBits (L.members.getD i noId) .mask

/-- **The shape view** chunk D's shape check reads. -/
structure ShapeV where
  owedNone : ℕ
  next : ℕ
  linkThere : ℕ
  moment : ℕ
  reqMom : ℕ
  gqThere : ℕ
  gk : ℕ
  gh : ℕ
  maskThere : ℕ
  m : ℕ
  code : ℕ
  maskCode : ℕ
  grpThere : ℕ
  inRun : ℕ
  nOrc : ℕ
  runCount : ℕ
  lk : ℕ
  lh : ℕ
  cThere : ℕ
  cLogN : ℕ
  zkThere : ℕ
  zkLogN : ℕ
  zkEll : ℕ
  nMem : ℕ
  keptSize : ℕ
  mfSize : ℕ
  kfSize : ℕ
  mems : List MemV
  mThere : ℕ
  mMain : ℕ
  mMask : ℕ
  mMaskCode : ℕ
  mAnswers : ℕ
  mSampled : ℕ
  mSpent : ℕ
  tabs : List TabV
  gCode : ℕ
  gMaskCode : ℕ
deriving DecidableEq, Repr

/-- A group shape standing in where the frame's group is not there. -/
def noGrp : GrpSh := ⟨0, 0, [], [], [], false⟩

/-- The statement's group shape at the frame's group (or `noGrp`). -/
def grpOf (r : Rec) : GrpSh := ((stSh r.st).groups[r.frame.group]?).getD noGrp

/-- The request group's `k` (0 when absent). -/
def gkOf (r : Rec) : ℕ := ((r.frame.groups[r.frame.link]?).map (·.k)).getD 0
/-- The request group's `h` (0 when absent). -/
def ghOf (r : Rec) : ℕ := ((r.frame.groups[r.frame.link]?).map (·.h)).getD 0
/-- The mask's message (0 when absent). -/
def mOf (r : Rec) : ℕ := r.frame.mask.getD 0

/-- The begun shape. -/
def begunOf (r : Rec) : StSh := begunS (stSh r.st) r.frame.group (grpOf r)

/-- The fold's shape, as `closeG` builds it. -/
def stageOf (r : Rec) : Params.IoppStage :=
  { code := r.frame.shape.code, maskCode := r.frame.shape.maskCode, k := gkOf r, h := ghOf r }

/-- The fold's shape, as `closeG` builds it. -/
def foldOf (r : Rec) : FoldShape := ioppFoldShape (stageOf r) (layoutS (stSh r.st) (grpOf r))

/-- **The view of a record.** -/
def shapeV (r : Rec) : ShapeV where
  owedNone := bit r.owed.isNone
  next := bit (decide (r.frame.next = .laterOrClose))
  linkThere := bit (r.frame.shape.link[r.frame.link]?).isSome
  moment := r.frame.moment
  reqMom := ((r.frame.shape.link[r.frame.link]?).map reqMoments).getD 0
  gqThere := bit (r.frame.groups[r.frame.link]?).isSome
  gk := gkOf r
  gh := ghOf r
  maskThere := bit r.frame.mask.isSome
  m := mOf r
  code := r.frame.shape.code
  maskCode := r.frame.shape.maskCode
  grpThere := bit ((stSh r.st).groups[r.frame.group]?).isSome
  inRun := bit (grpOf r).inRun
  nOrc := (stSh r.st).oracles.length
  runCount := runCountS (stSh r.st) (grpOf r)
  lk := (layoutS (stSh r.st) (grpOf r)).k
  lh := (layoutS (stSh r.st) (grpOf r)).h
  cThere := bit ((begunOf r).codes.base[r.frame.shape.code]?).isSome
  cLogN := (((begunOf r).codes.base[r.frame.shape.code]?).map (·.logN)).getD 0
  zkThere := bit ((begunOf r).codes.mask[r.frame.shape.maskCode]?).isSome
  zkLogN := (((begunOf r).codes.mask[r.frame.shape.maskCode]?).map (·.logN)).getD 0
  zkEll := (((begunOf r).codes.mask[r.frame.shape.maskCode]?).map (·.ell)).getD 0
  nMem := (foldOf r).layout.members.size
  keptSize := (foldOf r).layout.kept.size
  mfSize := (foldOf r).layout.mainFirst.size
  kfSize := (foldOf r).layout.maskFirst.size
  mems := (List.range (foldOf r).layout.members.size).map (memV (begunOf r) (foldOf r).layout)
  mThere := bit ((begunOf r).oracles[mOf r]?).isSome
  mMain := (((begunOf r).oracles[mOf r]?).map (·.shape.mainRows)).getD 0
  mMask := (((begunOf r).oracles[mOf r]?).map (·.shape.maskRows)).getD 0
  mMaskCode := (((begunOf r).oracles[mOf r]?).map (·.shape.maskCode)).getD 0
  mAnswers := (((begunOf r).oracles[mOf r]?).map (·.shape.answers)).getD 0
  mSampled := bit ((((begunOf r).oracles[mOf r]?).map (·.sampled)).getD false)
  mSpent := bit ((((begunOf r).oracles[mOf r]?).map (·.spent)).getD false)
  tabs := (List.range (foldOf r).layout.members.size).map (tabV r.st (foldOf r).layout)
  gCode := (grpOf r).code
  gMaskCode := (grpOf r).maskCode

/-- **Chunk D's parting**: the shape view is touched, the whole state is the rest. -/
def partD : Serial.Parting First.S ShapeV First.S where
  get s := shapeV (K9.recOf s)
  other s := s
  inj _ _ _ h := h

/-! ## The core cells -/

/-- The frame's cells. -/
structure FrameCells (F : Type) where
  owedNone : F
  next : F
  linkThere : F
  moment : F
  reqMom : F
  gqThere : F
  gk : F
  gh : F
  maskThere : F
  m : F
  code : F
  maskCode : F
deriving ProvableStruct

/-- The statement shape's scalar cells. -/
structure StCells (F : Type) where
  grpThere : F
  inRun : F
  nOrc : F
  runCount : F
  lk : F
  lh : F
  cThere : F
  cLogN : F
  zkThere : F
  zkLogN : F
  zkEll : F
  nMem : F
  keptSize : F
  mfSize : F
  kfSize : F
deriving ProvableStruct

/-- The members' cells, one vector per field. -/
structure MemsCells (n : ℕ) (F : Type) where
  id : Vector F n
  there : Vector F n
  mainRows : Vector F n
  maskRows : Vector F n
  code : Vector F n
  maskCode : Vector F n
  kept : Vector F n
  mfThere : Vector F n
  mf : Vector F n
  kfThere : Vector F n
  kf : Vector F n
deriving ProvableStruct

/-- The mask message's cells. -/
structure MaskCells (F : Type) where
  there : F
  main : F
  mask : F
  maskCode : F
  answers : F
  sampled : F
  spent : F
deriving ProvableStruct

/-- The members' tables (`TabV`, one vector per field) and the group's two codes (for `groupOkB`,
`rowInB`; K10RowIn.lean). -/
structure TabsCells (n : ℕ) (F : Type) where
  hasMain : Vector F n
  hasMask : Vector F n
  tbMain : Vector F n
  tbMask : Vector F n
  pwMain : Vector F n
  pwMask : Vector F n
  gCode : F
  gMaskCode : F
deriving ProvableStruct

/-- **The shape cells** at `n` members. -/
structure ShapeCells (n : ℕ) (F : Type) where
  fr : FrameCells F
  st : StCells F
  mems : MemsCells n F
  ms : MaskCells F
  tb : TabsCells n F
deriving ProvableStruct

/-- 36 + 17 n cells. -/
theorem shapeCells_size (n : ℕ) : ProvableType.size (ShapeCells n) = 36 + 17 * n := by
  simp only [size, ProvableStruct.combinedSize, ProvableStruct.combinedSize']
  omega

/-- Member `i`'s reading. -/
def absMem {n : ℕ} (x : MemsCells n (F P)) (i : Fin n) : MemV :=
  ⟨x.id[i].val, x.there[i].val, x.mainRows[i].val, x.maskRows[i].val, x.code[i].val,
    x.maskCode[i].val, x.kept[i].val, x.mfThere[i].val, x.mf[i].val, x.kfThere[i].val, x.kf[i].val⟩

/-- Member `i`'s tables' reading. -/
def absTab {n : ℕ} (x : TabsCells n (F P)) (i : Fin n) : TabV :=
  ⟨x.hasMain[i].val, x.hasMask[i].val, x.tbMain[i].val, x.tbMask[i].val, x.pwMain[i].val,
    x.pwMask[i].val⟩

/-- **The cells' reading**: every cell by its value. -/
def absShape {n : ℕ} (x : ShapeCells n (F P)) : ShapeV :=
  ⟨x.fr.owedNone.val, x.fr.next.val, x.fr.linkThere.val, x.fr.moment.val, x.fr.reqMom.val,
    x.fr.gqThere.val, x.fr.gk.val, x.fr.gh.val, x.fr.maskThere.val, x.fr.m.val, x.fr.code.val,
    x.fr.maskCode.val, x.st.grpThere.val, x.st.inRun.val, x.st.nOrc.val, x.st.runCount.val,
    x.st.lk.val, x.st.lh.val, x.st.cThere.val, x.st.cLogN.val, x.st.zkThere.val, x.st.zkLogN.val,
    x.st.zkEll.val, x.st.nMem.val, x.st.keptSize.val, x.st.mfSize.val, x.st.kfSize.val,
    (List.finRange n).map (absMem x.mems), x.ms.there.val, x.ms.main.val, x.ms.mask.val,
    x.ms.maskCode.val, x.ms.answers.val, x.ms.sampled.val, x.ms.spent.val,
    (List.finRange n).map (absTab x.tb), x.tb.gCode.val, x.tb.gMaskCode.val⟩

/-- **Chunk D's cut** on the parting: the shape cells beside the rest's log cells. -/
def relShape (n : ℕ) : Ledger.LogStateFor First.S (ShapeV ⊕ First.S) 1 :=
  Serial.wholeLogState (ShapeCells n) absShape partD

/-- **The tie**: cells that the cut relates to a state read as the state's shape view. So every
field's cell value is the view's number (each below `P`), member by member. -/
theorem tie_of_rel {n : ℕ} {x : (relShape n).Cells (F P)} {s : First.S}
    (h : (relShape n).rel.Rel x s) : absShape x.1 = shapeV (K9.recOf s) := by
  have h1 := h.1
  exact (Sum.inl.inj h1).symm

/-- Member `i`'s cells are the view's member `i`. -/
theorem mem_tie {n : ℕ} {x : ShapeCells n (F P)} {v : ShapeV} (h : absShape x = v) (i : Fin n) :
    v.mems[i.val]? = some (absMem x.mems i) := by
  rw [← h]
  simp [absShape]

end FlashVerify.Lane.Batch.K10Cells
