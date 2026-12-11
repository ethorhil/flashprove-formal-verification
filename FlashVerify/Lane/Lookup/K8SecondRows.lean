import FlashVerify.Lane.Lookup.K8Pieces

/-! A single shared-source circuit for all piece and plane weights (`weightRules`). The whole second
self-test is discharged from a circuit by `K8SecondShape.secondP_soundness` (it derives
`rkSelfTestP = .ok ()` under `hP`, `hS` and `SecondBindingR`). The former `Remaining` premise and
`rk_of_weight_rows`/`rk_iff_weight_rows`, which assumed the executable's own guards, were retired
(Lead 5 ruling 234); nothing consumed them. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Weights
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2 Arith Checks
open VerifiableInference.Desc.First.TailClaims
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option Elab.async false

def weightRules {n : Nat} (tl : HTailF2) (W : List Want) (jo k : Nat)
    (planes : Planes (Term n)) (pieces : Want → PieceValues (Term n)) : List (Rule n) :=
  planesRules planes jo k ++ W.flatMap fun w => pieceRules (pieces w) w
    ((tl.zOf w.call).pieces.getD w.i {}).off ((tl.zOf w.call).pieces.getD w.i {}).CP jo

theorem weightRules_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true)
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (W : List Want) (jo : Nat)
    (planes : Planes (Term n)) (pieces : Want → PieceValues (Term n))
    (bp : planes.word xs = planesData tl F g)
    (bw : ∀ w ∈ W, (pieces w).word xs = pieceData tl F g w) :
    Holds (weightRules tl W jo (F.trees.getD tl.ix.BZ {}).K planes pieces) (xs.map Self.readExt) ↔
      tl.planesWeightsHeld F g jo = true ∧
        W.all (tl.pieceWeightsHeld F g (t2fKappaByText F.theta jo)) = true := by
  rw [weightRules, holds_append, planes_rows_iff xs hx planes tl F g jo bp,
    holds_flatMap, List.all_eq_true]
  apply and_congr_right
  intro _
  exact forall_congr' fun w => imp_congr_right fun hw =>
    piece_rows_iff xs hx (pieces w) tl F g w jo (bw w hw)

end FlashVerify.Lane.Lookup.K8Claims.Weights
