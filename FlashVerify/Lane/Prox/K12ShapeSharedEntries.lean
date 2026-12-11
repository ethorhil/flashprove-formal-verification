import FlashVerify.Lane.Prox.K12ShapeSharedEnd
import FlashVerify.Lane.Prox.K12ShapeLinkEntry

/-! Both shared seats, including the first test in the second seat's
actual prefix. Only public producer plans and code lengths are premises. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc H2K.JointK

theorem sharedPre_sourceReady (Cl : Type) (c : Model.Verify.Chains)
    (Q : _root_.Desc.K14.P14) (N : H2U.Places4)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs) (hp : ∀ b ∈ bs, b.planOk = true)
    (hl : Q.codes.lengthsOk = true)
    (ft : Nat) (key : TableKey) (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks ft (sharedPre Cl c Q N)
      (_root_.Desc.K14.first Q.codes key) rs cols = .ok out) : SourceReady out.1.st := by
  have hs := sharedPre_sourceValid Cl c Q N bs hb hp ft key rs cols out hf
  have he : sharedPre Cl c Q N =
      ((_root_.Desc.K14.frontBlock c).retype (Cl' := Cl)).asBare ::
        bs.map (fun b => (b.retype (Cl' := Cl)).asBare) := by
    simp [sharedPre, _root_.Desc.K14.chainOf, _root_.Desc.K14.blocksOr,
      hb, Chain.retype, Block.retype]
  rw [he] at hf
  obtain ⟨a, n, _, hfront, ht⟩ := foldBlocks_cons ft _ _ _ rs cols out hf
  have hd := ((step_iff ft _ _ a _ cols n).mp hfront).2.1
  change (Except.ok (_root_.Desc.K14.first Q.codes key) : Except String _) = .ok a at hd
  cases hd
  rw [fold_retype_bare] at ht
  have hc : out.1.st.codes = Q.codes :=
    (Keeps.foldBlocks_keeps (Ground.By Grows (fun s : _root_.Desc.K14.St => s.st))
      (fun _ => Grows.refl _) (fun _ _ _ h k => h.trans k) ft bs
      (_root_.Desc.K14.blocks_keep Ground.groundKeeps_grows Q bs hb)
      _ _ _ out ht).1
  exact ⟨hs, by rw [hc]; exact hl⟩

theorem sharedOmegaPre_sourceReady (Cl : Type) (c : Model.Verify.Chains)
    (Q : _root_.Desc.K14.P14) (N : H2U.Places4)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs) (hp : ∀ b ∈ bs, b.planOk = true)
    (hl : Q.codes.lengthsOk = true)
    (ft : Nat) (key : TableKey) (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks ft (sharedPre Cl c Q N ++ [guEntry Cl N])
      (_root_.Desc.K14.first Q.codes key) rs cols = .ok out) : SourceReady out.1.st := by
  obtain ⟨a, r, cs, hpre, hend⟩ :=
    Johnson.Desc.First.Walk.Tied.fold_split ft [guEntry Cl N] (sharedPre Cl c Q N)
      _ rs cols out hf
  have hs := sharedPre_sourceReady Cl c Q N bs hb hp hl ft key rs cols (a, r, cs) hpre
  obtain ⟨e, n, _, hstep, hnil⟩ := foldBlocks_cons ft _ [] a r cs out hend
  have ht := shared_seat_sourceReady _ (pGu N) (·.gU) (·.firstMask)
    (guEntry_sits Cl N) ft a e _ cs n hstep hs.1 hs.2
  have ho := foldBlocks_nil ft e _ _ out hnil
  rw [ho]
  exact ht

theorem shared_enter_st (g : _root_.Desc.K14.Lin → Nat)
    (mask : _root_.Desc.K14.Lin → Option Nat) (s : _root_.Desc.K14.St) (t : K12.T12)
    (he : K12.Seat.enter g mask s = .ok t) : t.st = s.st := by cases he; rfl

/-- The first of a shared pair. This covers proofFolded and keyFolded
with their own stored stage lists. -/
theorem shared_gu_zeroCellAt (Cl : Type) (c : Model.Verify.Chains)
    (Q : _root_.Desc.K14.P14) (N : H2U.Places4)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs) (hp : ∀ b ∈ bs, b.planOk = true)
    (hl : Q.codes.lengthsOk = true)
    (i : StoredInstance) (hi : (pGu N).nums.stages = storedStages i)
    (hearly : (pGu N).early = true) (hanswers : (pGu N).answers = 1)
    (ft : Nat) (key : TableKey) (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks ft (sharedPre Cl c Q N)
      (_root_.Desc.K14.first Q.codes key) rs cols = .ok out)
    (t : K12.T12) (he : K12.Seat.enter (·.gU) (·.firstMask) out.1 = .ok t) :
    ZeroCellAt (pGu N) t := by
  have hs := sharedPre_sourceReady Cl c Q N bs hb hp hl ft key rs cols out hf
  have hst := shared_enter_st _ _ _ _ he
  apply zeroCellAt_of_sources _ hearly hanswers i hi t
  · rw [hst]; exact hs.1
  · rw [hst]; exact hs.2

/-- The second of the pair uses the actual first test in its prefix;
no source certificate for that test is supplied by the caller. -/
theorem shared_omega_zeroCellAt (Cl : Type) (c : Model.Verify.Chains)
    (Q : _root_.Desc.K14.P14) (N : H2U.Places4) (nO : H2U.PlaceNums)
    (hO : N.O = some nO)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs) (hp : ∀ b ∈ bs, b.planOk = true)
    (hl : Q.codes.lengthsOk = true)
    (i : StoredInstance) (hi : (pGomega nO).nums.stages = storedStages i)
    (hearly : (pGomega nO).early = true) (hanswers : (pGomega nO).answers = 1)
    (ft : Nat) (key : TableKey) (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks ft (sharedPre Cl c Q N ++ [guEntry Cl N])
      (_root_.Desc.K14.first Q.codes key) rs cols = .ok out)
    (t : K12.T12) (he : K12.Seat.enter (·.gOmega) (fun _ => none) out.1 = .ok t) :
    ZeroCellAt (pGomega nO) t := by
  have hs := sharedOmegaPre_sourceReady Cl c Q N bs hb hp hl ft key rs cols out hf
  have hst := shared_enter_st _ _ _ _ he
  apply zeroCellAt_of_sources _ hearly hanswers i hi t
  · rw [hst]; exact hs.1
  · rw [hst]; exact hs.2

end FlashVerify.Lane.Prox.K12Shape
