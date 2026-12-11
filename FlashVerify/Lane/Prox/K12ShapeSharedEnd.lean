import FlashVerify.Lane.Prox.K12ShapeRunEntry
import Johnson.Desc.Key.SharedChainIsChainOf

/-! The complete two-test shared chain, including the stored retyping and
bare wrappers and the final identity block. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open H2K.Out

theorem shared_seat_sourceReady {Cl : Type} (b : Block _root_.Desc.K14.St Cl)
    (p : K12.P12) (g : _root_.Desc.K14.Lin → Nat)
    (mask : _root_.Desc.K14.Lin → Option Nat)
    (hsit : H2K.JointK.Sits b
      (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit)
      (K12.Seat.enter g mask) K12.Seat.leave)
    (ft : Nat) (s s' : _root_.Desc.K14.St) (rs : List Fmt.RoundView)
    (cols : List OpenedColumn) (n : Nat) (h : b.step ft s rs cols = .ok (s', n))
    (hs : SourceValid s.st) (hl : s.st.codes.lengthsOk = true) :
    SourceValid s'.st ∧ s'.st.codes.lengthsOk = true := by
  obtain ⟨t, t', he, ht, hf⟩ := hsit.step ft s s' rs cols n h
  have heq : t.st = s.st := by cases he; rfl
  have hfq : t'.st = s'.st := by cases hf; rfl
  have hd := ((step_iff ft _ t t' rs cols n).mp ht).2.1
  have hlen : t.st.codes.lengthsOk = true := by rw [heq]; exact hl
  have hin : SourceValid t.st := by rw [heq]; exact hs
  have hsrc := guarded_sourceValid p t t' _ _ hd hlen hin
  have hcodes := trace_codes (k12_calls p t t' _ _ hd [] [])
  change t'.st.codes = t.st.codes at hcodes
  rw [← hfq]
  exact ⟨hsrc, by rw [hcodes, heq]; exact hl⟩

theorem shared_pair_end_sources (Q : _root_.Desc.K14.P14)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs) (hp : ∀ b ∈ bs, b.planOk = true)
    (p q : K12.P12) (ft : Nat) (key : TableKey)
    (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hl : Q.codes.lengthsOk = true)
    (hf : foldBlocks ft (bs ++
      [K12.Seat.onGu (K12.proximityTestKind K12.guardedProximityTestParts p),
       K12.Seat.onGomega (K12.proximityTestKind K12.guardedProximityTestParts q)])
      (_root_.Desc.K14.first Q.codes key) rs cols = .ok out) :
    SourceValid out.1.st ∧ out.1.st.codes.lengthsOk = true := by
  obtain ⟨a, r, c, ha, ht⟩ := Johnson.Desc.First.Walk.Tied.fold_split ft _ _ _ rs cols out hf
  have hs := shared_eight_sourceValid Q bs hb hp ft key rs cols (a, r, c) ha
  have hc : a.st.codes = Q.codes :=
    (Keeps.foldBlocks_keeps (Ground.By Grows (fun s : _root_.Desc.K14.St => s.st))
      (fun _ => Grows.refl _) (fun _ _ _ h k => h.trans k) ft bs
      (_root_.Desc.K14.blocks_keep Ground.groundKeeps_grows Q bs hb)
      _ rs cols (a, r, c) ha).1
  have hla : a.st.codes.lengthsOk = true := by rw [hc]; exact hl
  obtain ⟨b, n, _, hU, ht⟩ := foldBlocks_cons ft _ _ a r c out ht
  have hb' := shared_seat_sourceReady _ p (·.gU) (·.firstMask)
    (H2K.JointK.sits_inside _ _ _)
    ft a b _ c n hU hs hla
  obtain ⟨e, m, _, hO, ht⟩ := foldBlocks_cons ft _ _ b _ _ out ht
  have he' := shared_seat_sourceReady _ q (·.gOmega) (fun _ => none)
    (H2K.JointK.sits_inside _ _ _) ft b e _ _ m hO hb'.1 hb'.2
  have ho := foldBlocks_nil ft e _ _ out ht
  rw [ho]
  exact he'

theorem shared_whole_sourceReady (Cl : Type) (c : Model.Verify.Chains)
    (Q : _root_.Desc.K14.P14) (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs) (hp : ∀ b ∈ bs, b.planOk = true)
    (p q : K12.P12) (ft : Nat) (key : TableKey)
    (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hl : Q.codes.lengthsOk = true)
    (hf : foldBlocks ft
      ((_root_.Desc.K14.chainOf c Q
        [K12.Seat.onGu (K12.proximityTestKind K12.guardedProximityTestParts p),
         K12.Seat.onGomega (K12.proximityTestKind K12.guardedProximityTestParts q)]
        K12.Seat.last).retype (Cl' := Cl)).blocksInOrder
      (_root_.Desc.K14.first Q.codes key) rs cols = .ok out) :
    SourceValid out.1.st ∧ out.1.st.codes.lengthsOk = true := by
  let tests : List (Block _root_.Desc.K14.St Unit) :=
    [K12.Seat.onGu (K12.proximityTestKind K12.guardedProximityTestParts p),
     K12.Seat.onGomega (K12.proximityTestKind K12.guardedProximityTestParts q)]
  have he : ((_root_.Desc.K14.chainOf c Q tests K12.Seat.last).retype
      (Cl' := Cl)).blocksInOrder =
      ((_root_.Desc.K14.frontBlock c) ::
        (bs ++ tests ++ [K12.Seat.last (bs ++ tests)])).map
          (fun b => (b.retype (Cl' := Cl)).asBare) := by
    simp [Chain.flat_eq, Chain.retype, _root_.Desc.K14.chainOf,
      _root_.Desc.K14.blocksOr, hb, List.map_append, Function.comp_def]
  change foldBlocks ft ((_root_.Desc.K14.chainOf c Q tests K12.Seat.last).retype
    (Cl' := Cl)).blocksInOrder _ rs cols = .ok out at hf
  rw [he, fold_retype_bare] at hf
  obtain ⟨a, n, _, hfront, ht⟩ := foldBlocks_cons ft _ _ _ rs cols out hf
  have hd := ((step_iff ft _ _ a _ cols n).mp hfront).2.1
  change (Except.ok (_root_.Desc.K14.first Q.codes key) : Except String _) = .ok a at hd
  cases hd
  obtain ⟨b, r, cs, hpre, hend⟩ :=
    Johnson.Desc.First.Walk.Tied.fold_split ft [K12.Seat.last (bs ++ tests)]
      (bs ++ tests) _ _ _ out ht
  have hs := shared_pair_end_sources Q bs hb hp p q ft key _ _ (b, r, cs) hl hpre
  obtain ⟨e, m, _, hlast, hnil⟩ := foldBlocks_cons ft _ [] b r cs out hend
  have hdec := ((step_iff ft _ b e _ cs m).mp hlast).2.1
  have heq : e = b := by
    unfold K12.Seat.last at hdec
    exact (ChainEnd.chainEnd_decide_iff _ _ _ _ _ _ _ _ _).mp hdec |>.1
  have hout := foldBlocks_nil ft e _ _ out hnil
  rw [hout, heq]
  exact hs

end FlashVerify.Lane.Prox.K12Shape
