import FlashVerify.Lane.Prox.K12ShapeOkPlan
import Johnson.Desc.K12.Law.PlacesKeyFull
import Johnson.Desc.K12.Law.PlaceKeyRangesFull

/-! Closed parameters for the nine actual K12 seats. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc

def storedParams : StoredInstance → K12.P12
  | .proofFirst => H2K.Member.piLFull
  | .proofFolded => H2K.Member.piUFull
  | .proofOmega => H2K.Member.piOFull
  | .proofOwn => H2K.Member.piWFull
  | .keyRanges => H2K.Member.piKRFull
  | .keyFolded => H2K.Member.piKUFull
  | .keyOmega => H2K.Member.piKOFull
  | .keyOwn => H2K.Member.piKWFull
  | .link => K12Instances.linkParams

theorem storedParams_stages (i : StoredInstance) :
    (storedParams i).nums.stages = storedStages i := by
  cases i <;> decide +kernel

theorem storedParams_controls (i : StoredInstance) :
    (storedParams i).early = true ∧ (storedParams i).answers = 1 := by
  cases i <;> decide +kernel

theorem link_prefix_present : (_root_.Desc.K15.linkBlocksBeforeTest _root_.Desc.K15.frP).isSome = true := by
  decide +kernel

theorem link_prefix_public :
    (_root_.Desc.K15.blocksOrV _root_.Desc.K15.frP).all (·.planOk) = true := by
  decide +kernel

theorem link_codes_public : _root_.Desc.K15.frP.codes.lengthsOk = true := by
  decide +kernel

end FlashVerify.Lane.Prox.K12Shape
