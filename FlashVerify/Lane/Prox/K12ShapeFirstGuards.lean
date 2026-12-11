import FlashVerify.Lane.Prox.K12ShapeFirstPlan
import FlashVerify.Lane.Prox.K12ShapeOkMakers

/-! Public guards at all 25 real first-chain closings. The positive guard
comes from upstream's kernel-checked public shape-table run, not acceptance
of the live closing's form check. No new large closed evaluation is needed.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Model VerifiableInference.Desc
open VerifiableInference.Desc.First.Shape
open Johnson.AtFull.Shape
open ProofFile.Honest.K10.YesFree
open Johnson.Desc.First.Walk.Tied (Reach)

private theorem except_of_some {α ε : Type} {e : Except ε α} {a : α}
    (h : e.toOption = some a) : e = .ok a := by
  cases e with
  | error _ => cases h
  | ok b => exact congrArg Except.ok (Option.some.inj h)

/-- Public code width at each of the 25 closing locations. This definition
has no live state, challenge, symbol, seed or coefficient argument. -/
def firstClosedWidthPlan (Zp : ProofFile.Pub) (B : ProofFile.PureBase) : ShapePlan :=
  fun link => ((firstShapeAt Zp B (LPFK10.ixK10 link)).map fun a =>
    ceilLog2 (a.1.core.st.codes.base.getD a.1.live.frame.shape.code default).ell).getD 0

variable {D : OnBytes.Maker.WholeD} {run : LPFD.Full.RunPF}
  {Zp : ProofFile.Pub} {Np : H2U.Places4}
  {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place} {B : ProofFile.PureBase}

theorem first_public_step
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {border : Nat} (hb : border < 358) {s : First.S}
    (hr : Reach 0 cF.blocksInOrder (ProofFile.startS Zp) border (pub, s)) :
    ∃ out, Tab.g Zp B.G₀ border (shA s) = .ok out := by
  let Zs := firstZA (Tab.g Zp B.G₀) (Tab.vals Zp B.G₀)
  have hshape := firstShapeAt_reached h hB hq (Nat.le_of_lt hb) hr
  have hrun : Zs.run border startShA = .ok (shA s) := by
    change (Zs.run border startShA).toOption = some (shA s) at hshape
    exact except_of_some hshape
  obtain ⟨out, hout⟩ := ProofFile.Honest.run_front Zs startShA 358 (border + 1)
    (by omega) (ShapeLines.runOnShapes_yes_underHead h hB)
  change ((Zs.run border startShA).bind (Zs.g border)) = .ok out at hout
  rw [hrun] at hout
  exact ⟨out, hout⟩

theorem first_closing_public_guard
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {link : Nat} (hl : link < 25) {s : First.S}
    (hr : Reach 0 cF.blocksInOrder (ProofFile.startS Zp)
      (LPFK10.ixK10 link) (pub, s)) :
    closeValsF (shA s) = true := by
  obtain ⟨out, hout⟩ := first_public_step h hB hq
    (Nat.lt_of_le_of_lt (ixK10_le link hl) (by decide)) hr
  have hcell : Tab.cells Zp B.G₀ (LPFK10.ixK10 link) = Tab.close Zp link := by
    rw [close_no]
    split
    · rename_i he
      subst he
      exact cells_head Zp B.G₀ 13 (by decide) rfl
    · rename_i he
      exact cells_link Zp B.G₀ link 11 (by omega) (by decide) rfl
  rw [cell_g hcell] at hout
  unfold Tab.close at hout
  split at hout
  · rename_i Q hQ
    have he : closeGF Q (shA s) = some out := optE_ok.mp hout
    unfold closeGF at he
    split at he
    · assumption
    · cases he
  · cases hout

/-- The complete fold-row guard, including mask length and kept membership,
at all real first-chain closing locations. Its positive result comes from
the independently checked public table, not from this live guard's success. -/
theorem first_closing_fold_guard
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {link : Nat} (hl : link < 25) {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map Sound.below) (ProofFile.startS Zp)
      (LPFK10.ixK10 link) (pub, s))
    (data : BaseData) (hd : baseData (K9.recOf s) = some data)
    (chi : E) (row : GroupRow)
    (hb : Own.batch (data.S1 (K9.recOf s)) (K9.recOf s).frame.group
      ⟨Own.layoutOf s.st data.G, OnBytes.Slice.runRows s.st data.G⟩ chi = some row) :
    Own.foldRowFits s.st
      (ioppFoldShape
        { code := (K9.recOf s).frame.shape.code,
          maskCode := (K9.recOf s).frame.shape.maskCode, k := data.Gq.k, h := data.Gq.h }
        (Ground.Sh.layoutS (Ground.Sh.stSh s.st) (Ground.Sh.grpSh data.G))) row = true := by
  have hv := first_closing_public_guard h hB hq hl
    (Johnson.Desc.First.Walk.Tied.reach_raw hr)
  change closeValsF (chainF s) = true at hv
  rw [valsF_eq hd] at hv
  have hm := batched_eq hd chi
  change Own.batch (data.S1 (K9.recOf s)) (K9.recOf s).frame.group
    ⟨Own.layoutOf (K9.recOf s).st data.G, OnBytes.Slice.runRows (K9.recOf s).st data.G⟩
    chi = some row at hb
  rw [hb, Option.map_some] at hm
  change some (groupMk row) = batchedS (formsOf s.st) (Ground.Sh.stSh s.st)
    (K9.recOf s).frame.group (Ground.Sh.grpSh data.G) at hm
  unfold closeValsS at hv
  rw [← hm] at hv
  obtain ⟨_, _, _, hg⟩ := baseData_some hd
  have hord := First.Shape.batch_order
    (storeOrder_runRows (first_chain_closing_storeOrder h hl hr)
      (K9.recOf s).frame.group data.G hg) hb
  rw [foldRowFits_eq hord]
  have hbits : mainBitsS (Ground.Sh.stSh s.st) = (fun o => s.st.tableBits o .main) :=
    funext (mainBitsS_eq s.st)
  rw [hbits] at hv
  exact hv

/-- At EVERY first-chain closing, for EVERY batch challenge, its real
batched c and kept forms satisfy the envelope. The positive numeric guard
comes from the public table; order comes from the producer/store induction.
In particular no success of this closing's foldRowFits is a premise. -/
theorem first_closing_batch_safe
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {link : Nat} (hl : link < 25) {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map Sound.below) (ProofFile.startS Zp)
      (LPFK10.ixK10 link) (pub, s))
    (data : BaseData) (hd : baseData (K9.recOf s) = some data)
    (chi : E) (row : GroupRow)
    (hb : Own.batch (data.S1 (K9.recOf s)) (K9.recOf s).frame.group
      ⟨Own.layoutOf s.st data.G, OnBytes.Slice.runRows s.st data.G⟩ chi = some row) :
    Safe (data.Gq.k + ceilLog2 (s.st.codes.base.getD
      (K9.recOf s).frame.shape.code default).ell) row.c ∧
      ∀ k ∈ row.kept.toList, Safe (s.st.tableBits k.oracle .main) k.c := by
  have hv := first_closing_public_guard h hB hq hl
    (Johnson.Desc.First.Walk.Tied.reach_raw hr)
  change closeValsF (chainF s) = true at hv
  rw [valsF_eq hd] at hv
  have hm := batched_eq hd chi
  change Own.batch (data.S1 (K9.recOf s)) (K9.recOf s).frame.group
    ⟨Own.layoutOf (K9.recOf s).st data.G, OnBytes.Slice.runRows (K9.recOf s).st data.G⟩
    chi = some row at hb
  rw [hb, Option.map_some] at hm
  change some (groupMk row) = batchedS (formsOf s.st) (Ground.Sh.stSh s.st)
    (K9.recOf s).frame.group (Ground.Sh.grpSh data.G) at hm
  unfold closeValsS at hv
  rw [← hm] at hv
  change First.Shape.foldRowFitsS _ _ _ _ (groupMk row) = true at hv
  unfold First.Shape.foldRowFitsS at hv
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  obtain ⟨_, _, _, hg⟩ := baseData_some hd
  have ho := first_chain_closing_storeOrder h hl hr
  have hord := First.Shape.batch_order
    (storeOrder_runRows ho (K9.recOf s).frame.group data.G hg) hb
  refine ⟨⟨(formOk_iff _ _).mpr hv.1.1, hord.1⟩, ?_⟩
  intro k hk
  have hmem : (k.oracle, shape k.c) ∈ (groupMk row).kept :=
    List.mem_map.mpr ⟨k, hk, rfl⟩
  have hfit := (hv.2 _ hmem).2
  rw [mainBitsS_eq] at hfit
  exact ⟨(formOk_iff _ _).mpr hfit, hord.2 k hk⟩

/-- The actual fixLow maker can now be used at the planned coordinate
count, even for dense door forms and an arbitrary number of surviving terms. -/
theorem first_closing_fixed_safe
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {link : Nat} (hl : link < 25) {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map Sound.below) (ProofFile.startS Zp)
      (LPFK10.ixK10 link) (pub, s))
    (data : BaseData) (hd : baseData (K9.recOf s) = some data)
    (chi : E) (row : GroupRow)
    (hb : Own.batch (data.S1 (K9.recOf s)) (K9.recOf s).frame.group
      ⟨Own.layoutOf s.st data.G, OnBytes.Slice.runRows s.st data.G⟩ chi = some row)
    (gamma : List E) (eps : E) (hg : gamma.length = data.Gq.k) :
    Safe (ceilLog2 (s.st.codes.base.getD (K9.recOf s).frame.shape.code default).ell)
      (row.c.fixLow gamma eps) := by
  have hs := (first_closing_batch_safe h hB hq hl hr data hd chi row hb).1
  have hf := safe_fixLow hs gamma eps (by rw [hg]; omega)
  simpa only [hg, Nat.add_sub_cancel_left] using hf

/-- Omission-tolerant validity and coefficient order of the ACTUAL c left
by every one of the 25 closings. The source table's positive numeric guard
is proved independently by first_closing_public_guard above. -/
theorem first_closing_safe
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {link : Nat} (hl : link < 25) {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map Sound.below) (ProofFile.startS Zp)
      (LPFK10.ixK10 link) (pub, s))
    (P : First.Close.Par) (s' : First.Close.Rec) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64)))
    (hc : (First.Close.kind (Cl := ProofFile.Cl) P).decide (K9.recOf s) rs cols = .ok s') :
    Safe (ceilLog2 (s.st.codes.base.getD (K9.recOf s).frame.shape.code default).ell)
      s'.frame.rows.c := by
  obtain ⟨data, hd, rB, rE, rR, chi, row, sum, eps, gamma, claim, _, _, hb, _, _, hg, he⟩ :=
    yes_left hc
  have hshape := ((close_yes_split (Cl := ProofFile.Cl) P (K9.recOf s) rs cols).mp ⟨s', hc⟩).2.2.1
  unfold closeShapeB at hshape
  rw [hd] at hshape
  simp only [shapeAtB, Bool.and_eq_true, beq_iff_eq, and_assoc] at hshape
  obtain ⟨_, _, _, _, _, _, _, hcount, _, _, _⟩ := hshape
  have hs := first_closing_fixed_safe h hB hq hl hr data hd (E.ofTriple chi) row hb
    gamma eps (hg.trans hcount)
  rw [he]
  exact hs

theorem first_closing_shapeOk
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {link : Nat} (hl : link < 25) {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map Sound.below) (ProofFile.startS Zp)
      (LPFK10.ixK10 link) (pub, s))
    (P : First.Close.Par) (s' : First.Close.Rec) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64)))
    (hc : (First.Close.kind (Cl := ProofFile.Cl) P).decide (K9.recOf s) rs cols = .ok s') :
    ShapeOk (firstClosedWidthPlan Zp B) link (shape s'.frame.rows.c) ∧
      OnBytes.Slice.ProxRun.OrderForm s'.frame.rows.c := by
  have hs := first_closing_safe h hB hq hl hr P s' rs cols hc
  refine ⟨?_, hs.2⟩
  change FormOk (firstClosedWidthPlan Zp B link) _
  unfold firstClosedWidthPlan
  rw [firstShapeAt_reached h hB hq ((ixK10_le link hl).trans (by decide))
    (Johnson.Desc.First.Walk.Tied.reach_raw hr)]
  simp only [Option.map_some, Option.getD_some]
  have he := congrArg (fun f : First.Shape.FrameSh => f.shape.code) (live_frame s)
  change (shA s).1.live.frame.shape.code = (K9.recOf s).frame.shape.code at he
  rw [he]
  exact hs.1

end FlashVerify.Lane.Prox.K12Shape
