-- Imported from Codex 4.6 prep (build server codex/4-6-lanes @ 9a6362d, Job1/Shapes.lean).
import Johnson.Desc.K1.Send
import Johnson.Top.H0.Tw.K2C.Kind
import Johnson.Desc.First.K4.Block
import Johnson.Desc.First.Att.K5AttentionKind
import Johnson.Desc.Kinds.HeadKind
import Johnson.Desc.First.K8.Whole
import Johnson.Desc.First.Batch.Kind
import Johnson.Desc.First.Close.Kind
import Johnson.Desc.First.Fork.MergeKind
import Johnson.Desc.K13.Kind
import Johnson.Desc.K12.Frame

/-! Generic shape facts, not full-file layout or block soundness proofs. -/
set_option autoImplicit false
namespace FlashVerify.Lane.Prep.Kinds
open VerifiableInference.Desc

theorem k1_rounds (p : K1.Par) : (K1.rounds p).length = 2 := rfl

theorem k2_rounds (p : First.K2.P2) : (First.K2.rounds p).length = 2 := rfl

theorem k2_bare (p : First.K2.P2) :
    (First.K2.codeSwitchKind (Cl := Unit) p).claims = [] ∧
    (First.K2.codeSwitchKind (Cl := Unit) p).after = [] := ⟨rfl, rfl⟩

theorem k4_sites {S : Type} (seat : OnBytes.Desc.First.K4.Seat S)
    (p : OnBytes.Desc.First.K4.Par) :
    ((OnBytes.Desc.First.K4.block seat p).claims.map (·.1)) = ["front", "back"] ∧
    ((OnBytes.Desc.First.K4.block seat p).after.map (·.1)) = ["free-slot"] := ⟨rfl, rfl⟩

theorem k4_masked_length (k first y ends : Nat) :
    (OnBytes.Desc.First.K4.masked k first y ends).length = k + 3 := by
  simp [OnBytes.Desc.First.K4.masked]

theorem k9_draw_shape {T : Type} (seat : K9.Lens T) (p : K9.Where) :
    (K9.drawAlone (Cl := Unit) seat p).rounds.length = 1 ∧
    (K9.oneEquation (Cl := Unit) seat p).rounds.length = 0 := ⟨rfl, rfl⟩

theorem k10_rounds (p : First.Close.Par) :
    (First.Close.entries p).length = p.k + 2 := by
  simp [First.Close.entries]

theorem k10_bare (p : First.Close.Par) :
    (First.Close.kind (Cl := Unit) p).claims = [] ∧
    (First.Close.kind (Cl := Unit) p).after = [] := ⟨rfl, rfl⟩

theorem k11_rounds (k n work : Nat) :
    (Johnson.Desc.First.ForkMerge.mergeEntries k n work).length = k + 4 := by
  simp [Johnson.Desc.First.ForkMerge.mergeEntries]

theorem k11_sites (p : Johnson.Desc.First.ForkMerge.HeadMergeP) :
    (Johnson.Desc.First.ForkMerge.headClaimMergeKind p).claims.map (·.1) = ["the merge"] ∧
    (Johnson.Desc.First.ForkMerge.headClaimMergeKind p).after = [] := ⟨rfl, rfl⟩

theorem k12_round_formula (stages : List Fmt.M1.Stage) :
    K12.roundsIn stages = 1 + (stages.dropLast.map (·.k + 3)).sum + 2 := rfl

theorem k13_rounds (p : K13.Where) :
    (K13.battRounds p).length = p.lin.kCol + 2 := by
  simp [K13.battRounds]

theorem k13_bare {T : Type} (seat : K13.Lens T) (p : K13.Where) :
    (K13.claimCombinationBlock (Cl := Unit) seat p).claims = [] ∧
    (K13.claimCombinationBlock (Cl := Unit) seat p).after = [] := ⟨rfl, rfl⟩

end FlashVerify.Lane.Prep.Kinds
