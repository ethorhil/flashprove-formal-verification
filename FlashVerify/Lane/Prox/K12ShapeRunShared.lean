import FlashVerify.Lane.Prox.K12ShapeShared
import Johnson.Desc.K15.FoldInv

/-! Producer validity at the actual stored shared-chain prefix, including
its front block, retyping and asBare wrappers. Uniform in proof/key plans. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc

theorem fold_retype_bare {S Cl Cl' : Type} (ft : Nat) (bs : List (Block S Cl))
    (s : S) (rs : List Fmt.RoundView) (cols : List OpenedColumn) :
    foldBlocks ft (bs.map fun b => (b.retype (Cl' := Cl')).asBare) s rs cols =
      foldBlocks ft bs s rs cols := by
  induction bs generalizing s rs cols with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons]
    unfold foldBlocks
    change (let (mine, rest) := rs.splitAt b.rounds.length
      if mine.length ≠ b.rounds.length then Except.error (b.name ++ ": the stretch is short") else
      match b.step ft s mine cols with
      | .error e => Except.error (b.name ++ ": " ++ e)
      | .ok (s', k) => foldBlocks ft (bs.map fun b : Block S Cl => (b.retype (Cl' := Cl')).asBare)
          s' rest (cols.drop k) : Except String (S × List Fmt.RoundView × List OpenedColumn)) = _
    dsimp only
    split
    · rfl
    · split
      · rename_i e heq
        rw [heq]
      · rename_i s' k heq
        rw [heq]
        exact ih _ _ _

theorem sharedPre_sourceValid (Cl : Type) (c : Model.Verify.Chains)
    (Q : _root_.Desc.K14.P14) (N : H2U.Places4)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs) (hp : ∀ b ∈ bs, b.planOk = true)
    (ft : Nat) (key : TableKey) (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks ft (H2K.JointK.sharedPre Cl c Q N)
      (_root_.Desc.K14.first Q.codes key) rs cols = .ok out) : SourceValid out.1.st := by
  have he : H2K.JointK.sharedPre Cl c Q N =
      ((_root_.Desc.K14.frontBlock c).retype (Cl' := Cl)).asBare ::
        bs.map (fun b => (b.retype (Cl' := Cl)).asBare) := by
    simp [H2K.JointK.sharedPre, _root_.Desc.K14.chainOf,
      _root_.Desc.K14.blocksOr, hb, Chain.retype, Block.retype]
  rw [he] at hf
  obtain ⟨s, k, _, hs, ht⟩ := foldBlocks_cons ft _ _ _ rs cols out hf
  have hd := ((step_iff ft _ _ s _ cols k).mp hs).2.1
  change (Except.ok (_root_.Desc.K14.first Q.codes key) : Except String _) = .ok s at hd
  cases hd
  rw [fold_retype_bare] at ht
  exact shared_eight_sourceValid Q bs hb hp ft key _ _ out ht

end FlashVerify.Lane.Prox.K12Shape
