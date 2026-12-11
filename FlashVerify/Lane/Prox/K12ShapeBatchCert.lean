import FlashVerify.Lane.Prox.K12ShapeBegin

/-! The batch-checkpoint interface, without first-chain reach imports.
K12ShapeCalls constructs this interface from actual source provenance at
every call checkpoint. The declaration is moved here without changing it. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc

/-- At a beginRun checkpoint all hypotheses left for the form envelope
refer to public layout metadata or to the actual batch maker. -/
def BeginShapeCertificate (d : _root_.Desc.Plain.DState Unit) : Prop :=
  ∀ (g : Nat) (input : RunInput) (d' : _root_.Desc.Plain.DState Unit),
    Ground.beginRunP d g = some (input, d') →
    (∀ i, input.layout.kept.getD i false = false) →
    input.layout.k + input.layout.logEll ≤ 63 →
    ∀ (chi : E) (row : GroupRow), Own.batch d'.st g input chi = some row →
      Safe (input.layout.k + input.layout.logEll) row.c ∧
        ∀ k ∈ row.kept.toList, Safe (d'.st.tableBits k.oracle .main) k.c

end FlashVerify.Lane.Prox.K12Shape
