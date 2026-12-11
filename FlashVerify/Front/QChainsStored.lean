import FlashVerify.Front.QChains
import FlashVerify.Arm.StoredTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The chains' public parameters at the stored files: proof file and link chain (ruling 257, plan P2)

`chainsStored …` is a `ChainsPub` whose proof-file fields ARE the stored proof description's
(`Arm.Stored.FdStored`, cast along `Arm.Stored.FStored_types`), whose link list IS
`Census.linkBlocks`, with `KB.cfg = cStored` and the format's proof labels; and
`chainsStored_storedB` proves `ChainsPub.StoredB` of it. So the proof-file half of `qChains`'s
instantiation obligation is discharged.

**Still parameters (named instantiation obligations, owner Front run stack):** the key file's three
block lists, `KT`, `labT`, `ftT₃` (no stored key description yet: plan P4); `KL`, `labL`, `ftL` (the link
label is not found, the link arm's tie to `linkBlocks` is not traced: plan P5); `saltB` of the proof
file (binding salt or plan salt, not settled: plan P6). Each is public by the provenance trace
(`docs/lane-notes/qchains-plan.md` §0); none may be set from per-proof data.
-/

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract
open VerifiableInference.Desc (Block Claim)
open FlashVerify.Arm.Stored (FdStored FStored FStored_types)

/-- The stored proof description's chain-1 block type is `Block First.S Claim`. -/
theorem tyB₁ : List (Block FdStored.S₁ FdStored.Cl) =
    List (Block VerifiableInference.Desc.First.S Claim) := by
  obtain ⟨h1, -, -, h4⟩ := FStored_types
  show List (Block FStored.S₁ FStored.Cl) = _
  rw [h1, h4]

/-- The shared chain's block type is `Block K14.St Claim`. -/
theorem tyB₂ : List (Block FdStored.S₂ FdStored.Cl) = List (Block _root_.Desc.K14.St Claim) := by
  obtain ⟨-, h2, -, h4⟩ := FStored_types
  show List (Block FStored.S₂ FStored.Cl) = _
  rw [h2, h4]

/-- The last chain's block type is `Block Third.S₃ Claim`. -/
theorem tyB₃ : List (Block FdStored.S₃ FdStored.Cl) =
    List (Block VerifiableInference.Desc.Third.S₃ Claim) := by
  obtain ⟨-, -, h3, h4⟩ := FStored_types
  show List (Block FStored.S₃ FStored.Cl) = _
  rw [h3, h4]

/-- **The chains' parameters with the proof file and the link chain at the stored files.** The
arguments are the fields still open (module doc). -/
noncomputable def chainsStored {ClT : Type} (KT KL : Arm.BCfg) (saltB : ℕ) (labT : Ch → ℕ)
    (labL ftT₃ ftL : ℕ) (bsT₁ : List (Block VerifiableInference.Desc.Key.FirstState ClT))
    (bsT₂ : List (Block _root_.Desc.K14.St ClT))
    (bsT₃ : List (Block VerifiableInference.Desc.Third.S₃ ClT)) : ChainsPub ClT Unit Claim where
  KT := KT
  KL := KL
  KB := ⟨cStored, saltB⟩
  labT := labT
  labL := labL
  labB := fun c => match c with
    | .one => 0x46524d01
    | .two => 0x46524d03
    | .three => 0x46524d04
  ftT₃ := ftT₃
  ftL := ftL
  ftB₃ := FdStored.lastChainFirstTreeNumber
  bsT₁ := bsT₁
  bsT₂ := bsT₂
  bsT₃ := bsT₃
  bsL := FlashVerify.Census.linkBlocks
  bsB₁ := cast tyB₁ FdStored.first.blocksInOrder
  bsB₂ := cast tyB₂ FdStored.shared.blocksInOrder
  bsB₃ := cast tyB₃ FdStored.second.blocksInOrder

set_option maxRecDepth 4096 in
/-- **The proof-file and link half of the instantiation obligation holds** at `chainsStored`. -/
theorem chainsStored_storedB {ClT : Type} (KT KL : Arm.BCfg) (saltB : ℕ) (labT : Ch → ℕ)
    (labL ftT₃ ftL : ℕ) (bsT₁ : List (Block VerifiableInference.Desc.Key.FirstState ClT))
    (bsT₂ : List (Block _root_.Desc.K14.St ClT))
    (bsT₃ : List (Block VerifiableInference.Desc.Third.S₃ ClT)) :
    (chainsStored KT KL saltB labT labL ftT₃ ftL bsT₁ bsT₂ bsT₃).StoredB where
  cfgB := by dsimp only [chainsStored]
  bsB₁ := by dsimp only [chainsStored]; exact cast_heq _ _
  bsB₂ := by dsimp only [chainsStored]; exact cast_heq _ _
  bsB₃ := by dsimp only [chainsStored]; exact cast_heq _ _
  ftB₃ := by dsimp only [chainsStored]
  labB := by dsimp only [chainsStored]; exact ⟨rfl, rfl, rfl⟩
  bsL := by dsimp only [chainsStored]; exact HEq.rfl

end FlashVerify.Front.RunSt
