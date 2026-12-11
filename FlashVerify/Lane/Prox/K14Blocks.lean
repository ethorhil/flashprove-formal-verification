import FlashVerify.Lane.Prox.K12Stages
import FlashVerify.Lane.Prox.K14LinPoint
import FlashVerify.Lane.Prox.K14Loc
import FlashVerify.Lane.Prox.K14LinZeta
import FlashVerify.Lane.Prox.K14LaysRec
import FlashVerify.Lane.Prox.K14Joins
import FlashVerify.Lane.Prox.K14Split
import FlashVerify.Lane.Prox.K14Second
import FlashVerify.Lane.Head.RoundChannel.Facts
import Johnson.Desc.K14.Blocks

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K14-8: whole blocks on the shared chain and the third chain

`shared` is the upstream front followed by `blocksOr`; `sharedComposite` preserves
its order using `Block.andThen`. `SharedSteps` has only whole-block step fields.
The two sends belong to Encoding K14-7/K1-1. Open record checks below are one
`RecordOk` per block, owned by PX-R, never bindings to predicate-valued cells.
RC-1 (Head) supplies `Fits`, `ColsMatch`, `StoredRead`, and `stepOfReady`.

The third-chain block has a different state type. `AcrossSteps` keeps the shared
suffix (K12 tests and close) and the third-chain start explicit; it never treats
the two chains as adjacent blocks or discards the suffix's state updates.
-/

namespace FlashVerify.Lane.Prox.K14Blocks

open VerifiableInference.Desc
open FlashVerify.Contract FlashVerify.Compose FlashVerify.E3
open FlashVerify.Lane.Head
open Desc.K14 (P14 St)
open K12Stages (Composed flatten bwit_append)


/-- Select from the actual upstream list. The fallback is unreachable when `withU` succeeds. -/
def blockAt (p : P14) (i : Nat) : Block St Unit :=
  ((Desc.K14.blocksOr p)[i]?).getD (roundlessBlock "missing K14 block" 2 none i .ok)

def shared (c : OnBytes.Model.Verify.Chains) (p : P14) : List (Block St Unit) :=
  Desc.K14.frontBlock c :: Desc.K14.blocksOr p

theorem blocksOr_eq (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) :
    Desc.K14.blocksOr p = [blockAt p 0, blockAt p 1, blockAt p 2, blockAt p 3,
      blockAt p 4, blockAt p 5, blockAt p 6, blockAt p 7] := by
  simp only [blockAt, Desc.K14.blocksOr, Desc.K14.blocks, hu,
    bind, Option.bind_some, pure, Option.getD_some]
  rfl

theorem shared_length (c : OnBytes.Model.Verify.Chains) (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) : (shared c p).length = 9 := by
  rw [shared, blocksOr_eq p u hu]
  rfl

/-- Six K14 blocks and two K1 sends on chain 2; the seventh K14 is on chain 3. -/
theorem shared_places (c : OnBytes.Model.Verify.Chains) (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) :
    (shared c p).map (·.place) =
      [⟨2, none, 0, .frame⟩, ⟨2, none, 1, .K14⟩, ⟨2, none, 2, .K1⟩,
       ⟨2, none, 3, .K14⟩, ⟨2, none, 4, .K14⟩, ⟨2, none, 5, .K1⟩,
       ⟨2, none, 6, .K14⟩, ⟨2, none, 7, .K14⟩, ⟨2, none, 8, .K14⟩] := by
  simp only [shared, Desc.K14.frontBlock, Desc.K14.blocksOr, Desc.K14.blocks, hu,
    bind, Option.bind_some, pure, Option.getD_some]
  rfl

/-- Generic whole-block composition; the proof is independent of all part predicates. -/
theorem fold_composed {S Cl : Type} {b : Block S Cl} {bs : List (Block S Cl)}
    (h : Composed b bs) (tail : List (Block S Cl)) :
    Composed (tail.foldl (fun a b => a.andThen "K14 blocks" b) b) (bs ++ tail) := by
  induction tail generalizing b bs with
  | nil => simpa using h
  | cons a tail ih =>
    simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using
      ih (.join "K14 blocks" h (.leaf a))

def sharedComposite (c : OnBytes.Model.Verify.Chains) (p : P14) : Block St Unit :=
  (Desc.K14.blocksOr p).foldl (fun a b => a.andThen "K14 blocks" b) (Desc.K14.frontBlock c)

theorem shared_composed (c : OnBytes.Model.Verify.Chains) (p : P14) :
    Composed (sharedComposite c p) (shared c p) :=
  fold_composed (.leaf (Desc.K14.frontBlock c)) (Desc.K14.blocksOr p)

theorem shared_steps (ft : Nat) (c : OnBytes.Model.Verify.Chains) (p : P14)
    (ws : List BWit) (s e : St) (h : steps ft (shared c p) ws s = some e) :
    blockStep ft (sharedComposite c p) s (flatten ws) = some e :=
  (shared_composed c p).steps h

theorem shared_steps_inv (ft : Nat) (c : OnBytes.Model.Verify.Chains) (p : P14)
    (w : BWit) (s e : St) (h : blockStep ft (sharedComposite c p) s w = some e) :
    ∃ ws, flatten ws = w ∧ steps ft (shared c p) ws s = some e :=
  (shared_composed c p).steps_inv h

theorem shared_witnesses_length (ft : Nat) (c : OnBytes.Model.Verify.Chains) (p : P14)
    (u : Array OnBytes.OracleNotice) (hu : Desc.K14.withU p.S = some u)
    (ws : List BWit) (s e : St) (h : steps ft (shared c p) ws s = some e) :
    ws.length = 9 := by
  rw [steps_length h, shared_length c p u hu]

/-- One whole step per block, at its actual incoming state. No part predicates. -/
structure SharedSteps (ft : Nat) (c : OnBytes.Model.Verify.Chains) (p : P14) (s : St) where
  frontWit : BWit
  pointWit : BWit
  sendUWit : BWit
  recWit : BWit
  locWit : BWit
  sendOmegaWit : BWit
  joinsWit : BWit
  zetaWit : BWit
  splitWit : BWit
  afterFront : St
  afterPoint : St
  afterSendU : St
  afterRec : St
  afterLoc : St
  afterSendOmega : St
  afterJoins : St
  afterZeta : St
  last : St
  front_step : blockStep ft (Desc.K14.frontBlock c) s frontWit = some afterFront
  point_step : blockStep ft (blockAt p 0) afterFront pointWit = some afterPoint
  /-- Encoding, K14-7 via K1-1. -/
  sendU_step : blockStep ft (blockAt p 1) afterPoint sendUWit = some afterSendU
  rec_step : blockStep ft (blockAt p 2) afterSendU recWit = some afterRec
  loc_step : blockStep ft (blockAt p 3) afterRec locWit = some afterLoc
  /-- Encoding, K14-7 via K1-1. -/
  sendOmega_step : blockStep ft (blockAt p 4) afterLoc sendOmegaWit = some afterSendOmega
  joins_step : blockStep ft (blockAt p 5) afterSendOmega joinsWit = some afterJoins
  zeta_step : blockStep ft (blockAt p 6) afterJoins zetaWit = some afterZeta
  split_step : blockStep ft (blockAt p 7) afterZeta splitWit = some last

def SharedSteps.wits {ft : Nat} {c : OnBytes.Model.Verify.Chains} {p : P14} {s : St}
    (h : SharedSteps ft c p s) : List BWit :=
  [h.frontWit, h.pointWit, h.sendUWit, h.recWit, h.locWit, h.sendOmegaWit,
    h.joinsWit, h.zetaWit, h.splitWit]

theorem SharedSteps.steps {ft : Nat} {c : OnBytes.Model.Verify.Chains} {p : P14} {s : St}
    (h : SharedSteps ft c p s) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) : steps ft (shared c p) h.wits s = some h.last := by
  rw [shared, blocksOr_eq p u hu]
  simp only [SharedSteps.wits, Compose.steps, h.front_step, h.point_step, h.sendU_step,
    h.rec_step, h.loc_step, h.sendOmega_step, h.joins_step, h.zeta_step, h.split_step,
    Option.bind_some]

theorem shared_step_of_blocks {ft : Nat} {c : OnBytes.Model.Verify.Chains} {p : P14} {s : St}
    (h : SharedSteps ft c p s) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) :
    blockStep ft (sharedComposite c p) s (flatten h.wits) = some h.last :=
  shared_steps ft c p h.wits s h.last (h.steps u hu)

/-- The front is a frame; its plan guard remains a separate plan obligation. -/
theorem front_blockStep (ft : Nat) (c : OnBytes.Model.Verify.Chains) (s : St) :
    blockStep ft (Desc.K14.frontBlock c) s ([], []) = some s := by
  rfl

/-- Reuse RC-1's whole-block adapter. -/
theorem blockStep_of_ready {S Cl : Type} (ft : Nat) (b : Block S Cl) (s e : S) (w : BWit)
    (hf : RoundChannel.Fits b.rounds w.1) (hc : RoundChannel.ColsMatch ft b.rounds w.1 w.2)
    (hd : b.decide s (w.1.map noDigest) (RoundChannel.groupedCols ft b.rounds w.1 w.2) = .ok e) :
    blockStep ft b s w = some e := RoundChannel.stepOfReady ft b s e w ⟨hf, hc⟩ hd

theorem why_of_some (l : VerifiableInference.Desc.Ground.Clauses) {x : Option St} {s : St}
    (h : x = some s) : Desc.K14.why l x = .ok s := by
  rw [h]; rfl

/-- Only `decide` is projected: the block itself is still the upstream block. -/
theorem point_decide (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) :
    (blockAt p 0).decide s rs gs = Desc.K14.why (Desc.K14.linPointL p.par s)
      (Desc.K14.linPoint p.par s rs) := by
  simp only [blockAt, Desc.K14.blocksOr, Desc.K14.blocks, hu, bind, Option.bind_some,
    pure, Option.getD_some]
  rfl

theorem rec_decide (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) :
    (blockAt p 2).decide s rs gs = Desc.K14.why (Desc.K14.laysRecL p.par s.loc)
      (Desc.K14.laysRec p.par s rs) := by
  simp only [blockAt, Desc.K14.blocksOr, Desc.K14.blocks, hu, bind, Option.bind_some,
    pure, Option.getD_some]
  rfl

theorem loc_decide (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) :
    (blockAt p 3).decide s rs gs = Desc.K14.why [] (Desc.K14.loc p.par s rs gs) := by
  simp only [blockAt, Desc.K14.blocksOr, Desc.K14.blocks, hu, bind, Option.bind_some,
    pure, Option.getD_some]
  rfl

theorem joins_decide (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) :
    (blockAt p 5).decide s rs gs = Desc.K14.why (Desc.K14.joinsL s)
      (Desc.K14.joins p.par s rs) := by
  simp only [blockAt, Desc.K14.blocksOr, Desc.K14.blocks, hu, bind, Option.bind_some,
    pure, Option.getD_some]
  rfl

theorem zeta_decide (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) :
    (blockAt p 6).decide s rs gs = Desc.K14.why [] (Desc.K14.linZeta s rs) := by
  simp only [blockAt, Desc.K14.blocksOr, Desc.K14.blocks, hu, bind, Option.bind_some,
    pure, Option.getD_some]
  rfl

theorem split_decide (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) :
    (blockAt p 7).decide s rs gs = Desc.K14.why
      (Desc.K14.foldL p.S s.loc ++
        (((Desc.K14.fold p.S s.loc (OnBytes.linLayOmega s.st.codes p.S)).map
          (Desc.K14.splitL s)).getD []))
      (Desc.K14.split p.par s rs) := by
  simp only [blockAt, Desc.K14.blocksOr, Desc.K14.blocks, hu, bind, Option.bind_some,
    pure, Option.getD_some]
  rfl

/-! ## Adapters: executable results and RC-1 readiness, with owned record obligations -/

theorem point_blockStep (ft : Nat) (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (w : BWit) (r : Fmt.RoundView)
    (codes : OnBytes.Codes) (n : Nat)
    (i : Vector (FlashVerify.E3.Ext (F FlashVerify.E3.P)) p.S.kCol)
    (o : K14LinPoint.Outputs p.S.kCol (F FlashVerify.E3.P))
    (hf : RoundChannel.Fits (blockAt p 0).rounds w.1) (hc : RoundChannel.ColsMatch ft (blockAt p 0).rounds w.1 w.2)
    (hv : w.1.map noDigest = [r]) (hcodes : s.st.codes = codes) (hn : s.st.groups.size = n)
    (hi : i.toList.map FlashVerify.E3.toE = (Desc.K14.drawn r).map K14LinPoint.tw)
    (hs : K14LinPoint.Spec p.par codes n i o) :
    blockStep ft (blockAt p 0) s w = some (K14LinPoint.next p.par s r) ∧
      K14LinPoint.Represents p.par o (K14LinPoint.next p.par s r) := by
  obtain ⟨hd, hr⟩ := K14LinPoint.linPoint_of_spec p.par codes n s r i o hcodes hn hi hs
  refine ⟨blockStep_of_ready ft _ _ _ w hf hc ?_, hr⟩
  rw [point_decide p u hu, hv]
  exact why_of_some _ hd

namespace Loc

/-- PX-R: admission of each computed row at the successive statements. -/
structure RecordOk (p : P14) (s : St) (r : Fmt.RoundView)
    (cols : List (Nat × List UInt64)) : Prop where
  group : Ground.ok (Ground.rowsL s.st s.loc.gU) = true
  rows : K14Loc.RowGuards s.loc.gU (K14Loc.rows p.par s r cols) s

end Loc

theorem loc_blockStep {k m : Nat} (ft : Nat) (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (w : BWit) (r : Fmt.RoundView)
    (cols : List (Nat × List UInt64))
    (i : K14Loc.Inputs k m (F FlashVerify.E3.P)) (o : Vector (FlashVerify.E3.Ext (F FlashVerify.E3.P)) m)
    (hf : RoundChannel.Fits (blockAt p 3).rounds w.1) (hc : RoundChannel.ColsMatch ft (blockAt p 3).rounds w.1 w.2)
    (hv : w.1.map noDigest = [r])
    (hg : RoundChannel.groupedCols ft (blockAt p 3).rounds w.1 w.2 = [cols])
    (hb : K14Loc.Bindings p.par s r cols i) (hrec : Loc.RecordOk p s r cols)
    (hs : K14Loc.Spec i o) :
    blockStep ft (blockAt p 3) s w = some (K14Loc.next p.par s r cols) ∧
      ∀ j : Fin m, OnBytes.Slice.readE ((K14Loc.rows p.par s r cols)[j.val]'(by
        rw [K14Loc.rows_length, hb.draws]; exact j.isLt)).target = FlashVerify.E3.toE o[j] := by
  obtain ⟨hd, hr⟩ := K14Loc.loc_of_spec p.par s r cols i o hb hs hrec.group hrec.rows
  refine ⟨blockStep_of_ready ft _ _ _ w hf hc ?_, hr⟩
  rw [loc_decide p u hu, hv, hg]
  exact why_of_some _ hd

namespace LaysRec

/-- PX-R: key, group, join, tensor slicing, and row admission; all are genuine
record predicates or decoded data, with no check-cell bindings. -/
abbrev RecordOk (p : P14) (s : St)
    (x : Nat → K14LaysRec.Input p.S.fold.index (F FlashVerify.E3.P))
    (tensors : Nat → List OnBytes.Tensor) (g : OnBytes.Group) :=
  K14LaysRec.Context p.par s x tensors g

end LaysRec

theorem rec_blockStep (ft : Nat) (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (w : BWit)
    (x : Nat → K14LaysRec.Input p.S.fold.index (F FlashVerify.E3.P))
    (tensors : Nat → List OnBytes.Tensor) (g : OnBytes.Group)
    (hf : RoundChannel.Fits (blockAt p 2).rounds w.1) (hc : RoundChannel.ColsMatch ft (blockAt p 2).rounds w.1 w.2)
    (hrec : LaysRec.RecordOk p s x tensors g)
    (hs : ∀ a ∈ s.loc.key.seeds.zipIdx,
      K14LaysRec.Spec (K14LaysRec.places p.S.fold.index) a.2 (x a.2)) :
    blockStep ft (blockAt p 2) s w = some (K14LaysRec.appendRows s.loc.gU
      (K14LaysRec.rowsFor p.par s x tensors) (K14LaysRec.joined s g)) := by
  apply blockStep_of_ready ft _ _ _ w hf hc
  rw [rec_decide p u hu]
  exact why_of_some _ (K14LaysRec.laysRec_of_spec p.par s _ x tensors g
    hrec.key hrec.group hrec.join hrec.slices hrec.bindings hs hrec.rows hrec.eachRow)

namespace Joins

/-- PX-R: the old joins assertion checks only verdict cells. Its genuine
record predicates remain this explicit obligation, not `K14Joins.Bindings`. -/
def RecordOk (p : P14) (s : St) : Prop := Ground.ok (K14Joins.clauses p.par s) = true

end Joins

theorem joins_blockStep (ft : Nat) (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (w : BWit)
    (hf : RoundChannel.Fits (blockAt p 5).rounds w.1) (hc : RoundChannel.ColsMatch ft (blockAt p 5).rounds w.1 w.2)
    (hrec : Joins.RecordOk p s) :
    blockStep ft (blockAt p 5) s w = some (K14Joins.next p.par s) := by
  apply blockStep_of_ready ft _ _ _ w hf hc
  rw [joins_decide p u hu]
  exact why_of_some _ ((K14Joins.joins_eq_some_iff p.par s _ _).2 ⟨hrec, rfl⟩)

theorem zeta_blockStep {n : Nat} (ft : Nat) (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (w : BWit) (r : Fmt.RoundView)
    (i o : K14LinZeta.Point n (F FlashVerify.E3.P))
    (hf : RoundChannel.Fits (blockAt p 6).rounds w.1) (hc : RoundChannel.ColsMatch ft (blockAt p 6).rounds w.1 w.2)
    (hv : w.1.map noDigest = [r]) (hb : K14LinZeta.DrawBinding i r)
    (hs : K14LinZeta.Spec i o) :
    blockStep ft (blockAt p 6) s w = some (K14LinZeta.next s r) ∧
      K14LinZeta.Represents o (K14LinZeta.next s r).loc.zFd := by
  obtain ⟨hd, hr⟩ := K14LinZeta.linZeta_of_spec s r i o hb hs
  refine ⟨blockStep_of_ready ft _ _ _ w hf hc ?_, hr⟩
  rw [zeta_decide p u hu, hv]
  exact why_of_some _ hd

namespace Split

/-- PX-R: split memberships, mask ledger, and both successive row admissions.
The tensor recipe is separate decoded data; the scalar sum is computed by `Spec`. -/
abbrev RecordOk (s : St) (row : OnBytes.Row) (members : Array Nat)
    (l : OnBytes.Ledger) (mu : OnBytes.E) := K14Split.Guards s row members l mu

/-- PX-R: the same block's no-split branch has just one row admission. -/
def UnsplitRecordOk (s : St) (row : OnBytes.Row) : Prop :=
  Ground.ok (Ground.rowL s.st s.loc.gU row) = true

end Split

theorem split_blockStep (ft : Nat) (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (w : BWit)
    (f : K14Split.FoldData p.par s) (members : Array Nat) (l : OnBytes.Ledger)
    (r : Fmt.RoundView) (x : Fmt.Ext3)
    (i : FlashVerify.E3.Ext (F FlashVerify.E3.P)) (o : FlashVerify.E3.Pair (F FlashVerify.E3.P))
    (hf : RoundChannel.Fits (blockAt p 7).rounds w.1) (hc : RoundChannel.ColsMatch ft (blockAt p 7).rounds w.1 w.2)
    (hv : w.1.map noDigest = [r]) (hsplit : p.S.sharedSplitNeeded = true)
    (hrec : Split.RecordOk s (K14Split.foldRow p.par s f) members l (OnBytes.E.ofTriple x))
    (hb : K14Split.RoundBinding i r x) (hs : K14Split.Spec i o) :
    blockStep ft (blockAt p 7) s w =
      some (K14Split.next s (K14Split.foldRow p.par s f) members l (OnBytes.E.ofTriple x)) ∧
    K14Split.Represents o
      (K14Split.omegaRow s (K14Split.foldRow p.par s f) members (K14Split.maskIndex l)
        (OnBytes.E.ofTriple x))
      (K14Split.uRow s (K14Split.foldRow p.par s f) members (K14Split.maskIndex l)
        (OnBytes.E.ofTriple x)) := by
  obtain ⟨hd, hr⟩ := K14Split.split_of_spec p.par s f members l r x hsplit hrec i o hb hs
  refine ⟨blockStep_of_ready ft _ _ _ w hf hc ?_, hr⟩
  rw [split_decide p u hu, hv]
  exact why_of_some _ hd

theorem split_unsplit_blockStep (ft : Nat) (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (s : St) (w : BWit)
    (f : K14Split.FoldData p.par s)
    (hf : RoundChannel.Fits (blockAt p 7).rounds w.1)
    (hc : RoundChannel.ColsMatch ft (blockAt p 7).rounds w.1 w.2)
    (hv : w.1.map noDigest = []) (hsplit : p.S.sharedSplitNeeded = false)
    (hrec : Split.UnsplitRecordOk s (K14Split.foldRow p.par s f)) :
    blockStep ft (blockAt p 7) s w = some
      { s with st := OnBytes.Slice.withRow s.st s.loc.gU (K14Split.foldRow p.par s f) } := by
  apply blockStep_of_ready ft _ _ _ w hf hc
  rw [split_decide p u hu, hv]
  exact why_of_some _ (K14Split.split_unsplit p.par s f hsplit hrec)

namespace Second

/-- PX-R: the genuine record and tensor-cut tests. None is encoded as an
assumed equality to an input verdict cell (`K14Second.Bindings.checks`). -/
structure RecordOk (p : Third.P₁₄) (s : Third.S₃) (c : K14Second.Context s) : Prop where
  lookups : K14Second.Lookups p s c
  roots : s.roots = 0
  firstTree : s.book.trees.size + 1 = s.loc.firstTree
  parts : c.tree.parts.size = 1
  point : c.border.shared.psi.length = p.S.kCol
  checks : (K14Second.checks p s c).all id = true

end Second

theorem second_blockStep (ft : Nat) (p : Third.P₁₄) (s : Third.S₃)
    (c : K14Second.Context s) (w : BWit) (i : K14Second.Inputs p.S.kCol (F FlashVerify.E3.P))
    (hf : RoundChannel.Fits (Third.batchLinearConstraintsSecondPart (Cl := Unit) p).rounds w.1)
    (hc : RoundChannel.ColsMatch ft (Third.batchLinearConstraintsSecondPart (Cl := Unit) p).rounds w.1 w.2)
    (hrec : Second.RecordOk p s c)
    (hb : i.psi.toList.map FlashVerify.E3.toE = c.border.shared.psi.map K14Second.tw)
    (hs : K14Second.Spec p i) :
    blockStep ft (Third.batchLinearConstraintsSecondPart (Cl := Unit) p) s w =
      some (K14Second.next p s c) ∧ K14Second.TensorRep p i c.border.shared.psi := by
  have hp := (K12Front.bit_eq_one _).1 hs.1
  have hd := K14Second.second_eq p s c hrec.lookups hp hrec.roots hrec.firstTree
    hrec.parts hrec.point hrec.checks
  refine ⟨blockStep_of_ready ft _ _ _ w hf hc ?_, K14Second.tensorRep_of_spec p i _ hb hs⟩
  exact hd

/-! ## RC-1 stored reads for LOC -/

/-- RC-1 §5b supplies the column shape and forest index facts together. -/
theorem stored_read_facts (cfg statement root : ByteArray) (read : Fmt.Stored)
    (dr : Fmt.Drawn) {N : Nat} (sl : Vector (ColCells read.sh.W (F FlashVerify.E3.P)) N)
    (salts : Fin N → ByteArray) (msg : RoundChannel.OpenMsgOf N read.sh.a (F FlashVerify.E3.P))
    (h : RoundChannel.StoredRead cfg statement root read dr sl salts msg) :
    (colsOf sl.toList).map RoundChannel.colShape = RoundChannel.storedWant read dr ∧
      ∀ x, x ∈ Fmt.listOf ((Fmt.partOf read dr.poss).map (· % 2 ^ read.sh.a)) ↔
        ∃ j : Fin N, Merkle.GridRow.posN msg.base.b[j] = x :=
  ⟨RoundChannel.storedMatch cfg statement root read dr sl salts msg h,
    RoundChannel.storedIdx cfg statement root read dr sl salts msg h⟩

theorem stored_colsMatch (ft : Nat) (d : Fmt.DeclaredRound) (r : Fmt.RoundView)
    (read : Fmt.Stored) (cols : List OpenedColumn)
    (hs : d.stored = [read]) (ho : d.opens = [])
    (hc : cols.map RoundChannel.colShape = RoundChannel.storedWant read r.drawn) :
    RoundChannel.ColsMatch ft [d] [r] cols := by
  have hg : groupsOf ft [d] [r.drawn] = [RoundChannel.storedWant read r.drawn] := by
    rw [RoundChannel.groupsCons, RoundChannel.storedGroups, hs, ho]
    rfl
  change cols.map RoundChannel.colShape = (groupsOf ft [d] [r.drawn]).flatMap id
  rw [hg]
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, id_eq] using hc

/-- A single stored group is handed to `decide` with all its words intact,
including the empty group. -/
theorem stored_groupedCols (ft : Nat) (d : Fmt.DeclaredRound) (r : Fmt.RoundView)
    (read : Fmt.Stored) (cols : List OpenedColumn)
    (hs : d.stored = [read]) (ho : d.opens = [])
    (hc : cols.map RoundChannel.colShape = RoundChannel.storedWant read r.drawn) :
    RoundChannel.groupedCols ft [d] [r] cols = [cols.map (fun c => (c.2.1, c.2.2))] := by
  have hg : groupsOf ft [d] [r.drawn] = [RoundChannel.storedWant read r.drawn] := by
    rw [RoundChannel.groupsCons, RoundChannel.storedGroups, hs, ho]
    rfl
  have hn : cols.length = (RoundChannel.storedWant read r.drawn).length := by
    simpa only [List.length_map] using congrArg List.length hc
  change regroup ((groupsOf ft [d] [r.drawn]).map (·.length)) cols = _
  rw [hg]
  simp only [List.map_cons, List.map_nil, ← hn, regroup, List.take_length]

theorem loc_rounds (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (e : Fmt.Entry)
    (he : (Desc.K14.entries p)[1]? = some e) :
    (blockAt p 3).rounds = [{ entry := e, stored := [Desc.K14.readsAtLoc p.S.fold p.item] }] := by
  have hr : (blockAt p 3).rounds = (((Desc.K14.entries p).drop 1).take 1).map
      (fun e => ({ entry := e, stored := [Desc.K14.readsAtLoc p.S.fold p.item] } :
        Fmt.DeclaredRound)) := by
    simp only [blockAt, Desc.K14.blocksOr, Desc.K14.blocks, hu, bind, Option.bind_some,
      pure, Option.getD_some]
    rfl
  rw [hr]
  cases h : Desc.K14.entries p with
  | nil => simp [h] at he
  | cons a es =>
    cases es with
    | nil => simp [h] at he
    | cons b es =>
      have hb : b = e := by simpa [h] using he
      subst b
      rfl

/-- The actual LOC block's match and group from an authenticated stored read.
Only the single planned entry is supplied; no column sum or predicate cell is assumed. -/
theorem loc_stored_ready (ft : Nat) (p : P14) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) (e : Fmt.Entry)
    (he : (Desc.K14.entries p)[1]? = some e) (r : Fmt.RoundView)
    (cfg statement root : ByteArray) {N : Nat}
    (sl : Vector (ColCells (Desc.K14.readsAtLoc p.S.fold p.item).sh.W (F FlashVerify.E3.P)) N)
    (salts : Fin N → ByteArray)
    (msg : RoundChannel.OpenMsgOf N (Desc.K14.readsAtLoc p.S.fold p.item).sh.a (F FlashVerify.E3.P))
    (h : RoundChannel.StoredRead cfg statement root (Desc.K14.readsAtLoc p.S.fold p.item)
      r.drawn sl salts msg)
    (hf : RoundChannel.Fits (blockAt p 3).rounds [r]) :
    RoundChannel.StepReady ft (blockAt p 3).rounds ([r], colsOf sl.toList) ∧
      RoundChannel.groupedCols ft (blockAt p 3).rounds [r] (colsOf sl.toList) =
        [(colsOf sl.toList).map (fun c => (c.2.1, c.2.2))] := by
  have hm := RoundChannel.storedMatch cfg statement root _ r.drawn sl salts msg h
  rw [loc_rounds p u hu e he] at hf ⊢
  exact ⟨⟨hf, stored_colsMatch ft _ r _ _ rfl rfl hm⟩,
    stored_groupedCols ft _ r _ _ rfl rfl hm⟩

/-- LOC directly on RC-1's stored columns. Gamma/word bindings describe data;
the targets are computed by the LOC spec, and PX-R owns row admission. -/
theorem loc_blockStep_of_stored {k m : Nat} (ft : Nat) (p : P14)
    (u : Array OnBytes.OracleNotice) (hu : Desc.K14.withU p.S = some u)
    (e : Fmt.Entry) (he : (Desc.K14.entries p)[1]? = some e) (s : St) (r : Fmt.RoundView)
    (cfg statement root : ByteArray) {N : Nat}
    (sl : Vector (ColCells (Desc.K14.readsAtLoc p.S.fold p.item).sh.W (F FlashVerify.E3.P)) N)
    (salts : Fin N → ByteArray)
    (msg : RoundChannel.OpenMsgOf N (Desc.K14.readsAtLoc p.S.fold p.item).sh.a (F FlashVerify.E3.P))
    (hread : RoundChannel.StoredRead cfg statement root (Desc.K14.readsAtLoc p.S.fold p.item)
      r.drawn sl salts msg)
    (hf : RoundChannel.Fits (blockAt p 3).rounds [r])
    (i : K14Loc.Inputs k m (F FlashVerify.E3.P)) (o : Vector (FlashVerify.E3.Ext (F FlashVerify.E3.P)) m)
    (hb : K14Loc.Bindings p.par s (noDigest r)
      ((colsOf sl.toList).map (fun c => (c.2.1, c.2.2))) i)
    (hrec : Loc.RecordOk p s (noDigest r)
      ((colsOf sl.toList).map (fun c => (c.2.1, c.2.2))))
    (hs : K14Loc.Spec i o) :
    blockStep ft (blockAt p 3) s ([r], colsOf sl.toList) = some
      (K14Loc.next p.par s (noDigest r) ((colsOf sl.toList).map (fun c => (c.2.1, c.2.2)))) := by
  obtain ⟨hr, hg⟩ := loc_stored_ready ft p u hu e he r cfg statement root sl salts msg hread hf
  exact (loc_blockStep ft p u hu s _ (noDigest r) _ i o hr.1 hr.2 rfl hg hb hrec hs).1

/-! ## Across chains: keep the K12 tests, close and actual third-chain start explicit -/

def thirdParams (p : P14) : Third.P₁₄ :=
  { codes := p.codes, S := p.S, samples := p.set.samples }

/-- The shared end fields read by the third-chain start: upstream's `Third.sharedOfEnd` of
`Desc.K14.ended`, so nothing unless the shared chain is `tested`. -/
def sharedOut (s : St) : Option Third.SharedOut :=
  (Desc.K14.ended s).map Third.sharedOfEnd

/-- The third chain's start, written as upstream's `fileDescBy.start₃`
(Johnson/Desc/ProofFile/Frames1.lean:218-222) with `B.start = Third.startAtEnds`: it refuses
unless the first chain stands at its end (`First.S.fin`) and the shared chain has ended
(`Desc.K14.ended`, which asks `Desc.K14.tested`). Same error strings as upstream. -/
def startThird (p : P14) (s₁ : First.S) (e₂ : St) : Except String Third.S₃ :=
  if !s₁.fin then .error "the first chain does not stand at its end"
  else
    match Desc.K14.ended e₂ with
    | none => .error "the shared chain has not ended"
    | some e => Third.startAtEnds (thirdParams p) () s₁ e

/-- Past both gates, `startThird` is upstream's `start₃F` at `firstOfS` and `sharedOfEnd`. -/
theorem startThird_eq_upstream (p : P14) (s₁ : First.S) (e₂ : St) (e : OnBytes.Proof.SharedEnd)
    (hfin : s₁.fin = true) (he : Desc.K14.ended e₂ = some e) :
    startThird p s₁ e₂ =
      Third.start₃F (thirdParams p) Third.firstOfS Third.sharedOfEnd () s₁ e := by
  simp [startThird, hfin, he, Third.startAtEnds]

/-- The same, unfolded to `start₃E` at the first chain's record and `sharedOut`. -/
theorem startThird_eq_start₃E (p : P14) (s₁ : First.S) (e₂ : St) (f : Third.FirstEnd₃)
    (o : Third.SharedOut) (hfin : s₁.fin = true) (hf : Third.firstOfS s₁ = some f)
    (ho : sharedOut e₂ = some o) :
    startThird p s₁ e₂ =
      Third.start₃E p.codes p.S f.st f.book f.roots f.w f.own f.mask f.pending o := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp ho
  rw [startThird_eq_upstream p s₁ e₂ e hfin he]
  simp [Third.start₃F, hf, thirdParams]

/-- A yes of `startThird` passed both upstream gates: the first chain stands at its end, the
shared chain is tested, and the start is upstream's `startAtEnds` at the shared chain's end. -/
theorem startThird_ok_gates {p : P14} {s₁ : First.S} {e₂ : St} {s₃ : Third.S₃}
    (h : startThird p s₁ e₂ = .ok s₃) :
    s₁.fin = true ∧ Desc.K14.tested e₂ = true ∧
      ∃ e, Desc.K14.ended e₂ = some e ∧ Third.startAtEnds (thirdParams p) () s₁ e = .ok s₃ := by
  unfold startThird at h
  cases hf : s₁.fin
  · simp [hf] at h
  · simp only [hf, Bool.not_true, Bool.false_eq_true, if_false] at h
    cases he : Desc.K14.ended e₂ with
    | none => simp [he] at h
    | some e =>
      simp only [he] at h
      refine ⟨rfl, ?_, e, rfl, h⟩
      cases ht : Desc.K14.tested e₂
      · simp [Desc.K14.ended, ht] at he
      · rfl

/-- Whole suffix steps and the actual start, owned by arm integration (4.7).
The second part remains a whole-block field until its PX-R obligations are supplied.
`s₁` is the first chain's end state, as upstream's `start₃` reads it (`get s₁`); by the value law
it reaches the c23 boundary through the first chain's end (docs/step4-status.md). -/
structure AcrossSteps (ft₂ ft₃ : Nat) (c : OnBytes.Model.Verify.Chains) (p : P14) (s : St)
    (suffix : List (Block St Unit)) (s₁ : First.S) where
  blocks : SharedSteps ft₂ c p s
  suffixWits : List BWit
  sharedEnd : St
  suffix_steps : steps ft₂ suffix suffixWits blocks.last = some sharedEnd
  thirdStart : Third.S₃
  thirdEnd : Third.S₃
  start_eq : startThird p s₁ sharedEnd = .ok thirdStart
  secondWit : BWit
  second_step : blockStep ft₃ (Third.batchLinearConstraintsSecondPart (Cl := Unit)
    (thirdParams p)) thirdStart secondWit = some thirdEnd

/-- A heterogeneous executable composition, because chains 2 and 3 carry different records. -/
def across (ft₂ ft₃ : Nat) (c : OnBytes.Model.Verify.Chains) (p : P14)
    (suffix : List (Block St Unit)) (s₁ : First.S)
    (s : St) (ws : List BWit) (w₃ : BWit) : Option (St × Third.S₃) := do
  let e₂ ← steps ft₂ (shared c p ++ suffix) ws s
  let s₃ ← (startThird p s₁ e₂).toOption
  let e₃ ← blockStep ft₃ (Third.batchLinearConstraintsSecondPart (Cl := Unit)
    (thirdParams p)) s₃ w₃
  pure (e₂, e₃)

theorem k14_steps {ft₂ ft₃ : Nat} {c : OnBytes.Model.Verify.Chains} {p : P14} {s : St}
    {suffix : List (Block St Unit)} {s₁ : First.S}
    (h : AcrossSteps ft₂ ft₃ c p s suffix s₁) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) :
    across ft₂ ft₃ c p suffix s₁ s (h.blocks.wits ++ h.suffixWits) h.secondWit =
      some (h.sharedEnd, h.thirdEnd) := by
  have ht := steps_append_of (h.blocks.steps u hu) h.suffix_steps
  simp only [across, ht, bind, Option.bind_some, h.start_eq, Except.toOption,
    h.second_step, pure]

/-- A successful cross-chain execution retains the exact suffix end and start.
In particular, the second part cannot be supplied with an unrelated shared record. -/
theorem k14_steps_inv (ft₂ ft₃ : Nat) (c : OnBytes.Model.Verify.Chains) (p : P14)
    (suffix : List (Block St Unit)) (s₁ : First.S)
    (s : St) (ws : List BWit) (w₃ : BWit) (e₂ : St) (e₃ : Third.S₃)
    (h : across ft₂ ft₃ c p suffix s₁ s ws w₃ = some (e₂, e₃)) :
    ∃ s₃, steps ft₂ (shared c p ++ suffix) ws s = some e₂ ∧
      startThird p s₁ e₂ = .ok s₃ ∧
      blockStep ft₃ (Third.batchLinearConstraintsSecondPart (Cl := Unit)
        (thirdParams p)) s₃ w₃ = some e₃ := by
  obtain ⟨t₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s₃, hstart, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t₃, h₃, hp⟩ := Option.bind_eq_some_iff.mp h
  have he : (t₂, t₃) = (e₂, e₃) := Option.some.inj hp
  cases he
  exact ⟨s₃, h₂, Compose.toOption_eq_some.1 hstart, h₃⟩

theorem shared_chainAt {ft₂ ft₃ : Nat} {c : OnBytes.Model.Verify.Chains} {p : P14} {s : St}
    {suffix : List (Block St Unit)} {s₁ : First.S}
    (h : AcrossSteps ft₂ ft₃ c p s suffix s₁) (u : Array OnBytes.OracleNotice)
    (hu : Desc.K14.withU p.S = some u) :
    chainAt "K14 shared chain" ft₂ (shared c p ++ suffix) s
      (viewOf (h.blocks.wits ++ h.suffixWits)) = .ok h.sharedEnd := by
  apply chainAt_of_steps
  · simp [shared]
  · exact steps_append_of (h.blocks.steps u hu) h.suffix_steps

end FlashVerify.Lane.Prox.K14Blocks
