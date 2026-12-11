import FlashVerify.Lane.Prox.K12ShapeLinkSources
import FlashVerify.Lane.Prox.K12ShapeSeatPlans
import Johnson.Top.H0.StepLaws.StepLaws

/-! Actual stored link prefix and entry, without full K12 trace imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc _root_.Desc.K15

theorem fold_bare {S Cl : Type} (ft : Nat) (bs : List (Block S Cl))
    (s : S) (rs : List Fmt.RoundView) (cols : List OpenedColumn) :
    foldBlocks ft (bs.map Block.asBare) s rs cols = foldBlocks ft bs s rs cols := by
  induction bs generalizing s rs cols with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons]
    unfold foldBlocks
    change (let (mine, rest) := rs.splitAt b.rounds.length
      if mine.length ≠ b.rounds.length then Except.error (b.name ++ ": the stretch is short") else
      match b.step ft s mine cols with
      | .error e => Except.error (b.name ++ ": " ++ e)
      | .ok (s', k) => foldBlocks ft (bs.map Block.asBare) s' rest (cols.drop k) :
        Except String (S × List Fmt.RoundView × List OpenedColumn)) = _
    dsimp only
    split
    · rfl
    · split
      · rename_i e heq; rw [heq]
      · rename_i s' k heq; rw [heq]; exact ih _ _ _

theorem link_prefix_length (P : P15) (bs : List (Block St Unit))
    (hb : linkBlocksBeforeTest P = some bs) : bs.length = 5 := by
  unfold linkBlocksBeforeTest at hb
  obtain ⟨es, _, hb⟩ := Option.bind_eq_some_iff.mp hb
  cases hb; rfl

theorem link_first_six (P : P15) (bs : List (Block St Unit))
    (hb : linkBlocksBeforeTest P = some bs) :
    (linkProtocolChain P).blocksInOrder.take 6 =
      (frontBlock P).asBare :: bs.map Block.asBare := by
  have he : (linkProtocolChain P).blocksInOrder =
      ((frontBlock P).asBare :: bs.map Block.asBare) ++
        [(testBlock P).asBare, (linkProtocolChain P).last.asBare] := by
    simp [Chain.flat_eq, linkProtocolChain, blocksOrV, hb, List.map_append]
  have hn : ((frontBlock P).asBare :: bs.map Block.asBare).length = 6 := by
    simp [link_prefix_length P bs hb]
  rw [he, ← hn, List.take_left]

theorem stored_link_entry_sources (key : TableKey × TableKey)
    (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks 0 ((linkProtocolChain frP).blocksInOrder.take 6)
      (first frP.codes key) rs cols = .ok out) : SourceReady out.1.st := by
  obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.mp link_prefix_present
  have hp : ∀ b ∈ bs, b.planOk = true := by
    have h := link_prefix_public
    rw [blocksOrV, hb, Option.getD_some, List.all_eq_true] at h
    exact h
  rw [link_first_six frP bs hb] at hf
  obtain ⟨a, n, _, hfront, ht⟩ := foldBlocks_cons 0 _ _ _ rs cols out hf
  have hd := ((step_iff 0 _ _ a _ cols n).mp hfront).2.1
  change (Except.ok (first frP.codes key) : Except String _) = .ok a at hd
  cases hd
  rw [fold_bare] at ht
  exact link_prefix_sourceReady frP bs hb hp link_codes_public 0 key _ _ out ht

theorem stored_link_enter_sources (key : TableKey × TableKey)
    (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks 0 ((linkProtocolChain frP).blocksInOrder.take 6)
      (first frP.codes key) rs cols = .ok out)
    (t : K12.T12) (he : enter out.1 = .ok t) : SourceReady t.st := by
  have ht : t.st = out.1.st := by cases he; rfl
  rw [ht]
  exact stored_link_entry_sources key rs cols out hf

end FlashVerify.Lane.Prox.K12Shape
