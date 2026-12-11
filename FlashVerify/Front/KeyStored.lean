import FlashVerify.Front.QChainsStored

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The stored key description and the key file's chain lists (Front run stack (4), plan P4)

Upstream `FlashProve.kseat_name` (`Johnson/Goal/Description/KeySeat.lean:27-35`) gives, at public
files that are live, `X₀ m X N P` with `descAt X₀ lay fixedDigest = .ok (descriptionFromSource X N P)`
and `theKeyRun = ((descriptionFromSource X N P).pull keyInstanceOfOutOfDomainSample).run`. Unlike the
proof file (`Arm.Stored.FStored`, a `.choose` of a whole description, whose state types needed
`Arm/StoredTypes.lean`), here the five witnesses are chosen ONE BY ONE and the description is
`descriptionFromSource XS NS PS` itself, so its state types are `Key.FirstState`, `K14.St`, `Third.S₃`
and its claim type `Key.Claim := Aff ⊕ PlaneClaim` (upstream `Desc/Key/Link.lean:59`; NOT the proof file's
`Desc.Claim`) **by definition** (upstream `Johnson/Desc/Key/Desc.lean:55`): no type tie is needed. So the
key chains' `ClT` is `Key.Claim`.

* `KStored`, `KdStored` (pulled to the key instance, as the run uses it): the stored key description.
* `KdStored_spec`: what `kseat_name` says of it (the `descAt` equation, the plan test, the run).
* `ChainsPub.StoredT P`: the key-file half of `qChains`'s instantiation obligation: `P`'s key-file
  block lists ARE `KdStored`'s, `ftT₃` is its `lastChainFirstTreeNumber`, the labels are the format's
  key labels (upstream `Fmt/Parsed.lean:315,322`: `0x46524d02, 0x4c494e01, 0x4c494e02`).
* `ChainsPub.StoredCfg`: one configuration digest and one salt length for the three files, the link label
  and first tree (P5/P6).
* `chainsStoredK saltB`, `chainsStoredK_stored`: a `ChainsPub` with every settled field at the stored
  files, and `StoredT`, `StoredB`, `StoredCfg` proved.

**Still a parameter (named instantiation obligation, owner Front run stack):** the leaf-salt length
`saltB`, one value for all three files (plan P6: `plan.salt` or `32 + plan.salt`, bits/bytes composition
open). **Not proved here (P5):** that the executable link arm walks `Census.linkBlocks` (traced as a
definitional function of `linkProtocolChain frP`, no theorem).
The label assignment chain-to-label (`.one ↦ 0x46524d02`, `.two ↦ 0x4c494e01`, `.three ↦ 0x4c494e02`)
copies the order in which `Fmt/Parsed.lean:315` lists them; that `chainSeq`'s `lab` is the label
`startChainW` reads is INFERRED, as for the proof file.

**Non-vacuity.** `StoredT` would be false of any `P` whose key lists were not the stored key
description's (e.g. the proof file's, or an empty list: `KdStored`'s chain 1 is the key's first chain
over the stored `X`, upstream `Desc.lean:51`).

**First caller (ruling 216): none yet.** Owed by Lookup and range's arm_lemma (`ArmLemmaQ`: its `StoredB`/
`StoredT` hypotheses can be discharged by `chainsStoredK_stored`); noted by Front run stack.
-/

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract
open VerifiableInference.Desc (Block Claim FileDescription)
open VerifierAndGoals (storedPublicFiles)

/-- `kseat_name` at the stored files. -/
local notation "kseatStored" => FlashProve.kseat_name storedPublicFiles Front.liveStored

/-- The five witnesses of `kseat_name` at the stored files, chosen one by one. -/
noncomputable def X₀S := (kseatStored).choose
noncomputable def mS := (kseatStored).choose_spec.choose
noncomputable def XS := (kseatStored).choose_spec.choose_spec.choose
noncomputable def NS := (kseatStored).choose_spec.choose_spec.choose_spec.choose
noncomputable def PS := (kseatStored).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- **The stored key description** (upstream `descriptionFromSource`, at the chosen witnesses). -/
noncomputable abbrev KStored : FileDescription VerifiableInference.Desc.Key.Xi :=
  VerifiableInference.Desc.Key.descriptionFromSource XS NS PS

/-- The stored key description on the key instance, as the key run uses it. -/
noncomputable abbrev KdStored :=
  KStored.pull VerifiableInference.Desc.Key.keyInstanceOfOutOfDomainSample


/-- **What `kseat_name` says of `KStored`**: it is the `descAt` value at the stored files, its plan
tests pass, and the key run is `KdStored`'s. -/
theorem KdStored_spec :
    VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction storedPublicFiles.pol
        storedPublicFiles.KL (some storedPublicFiles.lay) = .ok X₀S ∧
      VerifiableInference.Desc.Key.descAt X₀S storedPublicFiles.lay
        VerifiableInference.Desc.Key.fixedDigest = .ok KStored ∧
      KStored.planOk = true ∧
      FlashProve.theKeyRun (VerifierAndGoals.asDescriptionFiles storedPublicFiles) = KdStored.run := by
  obtain ⟨h1, -, h3, h4, -, -, -, -, h9⟩ :=
    (kseatStored).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨h1, h3, h4, h9⟩

/-- **`P` is the stored files' key file** (the key-file half of the instantiation obligation;
module doc). Equalities, not `HEq`: the types agree by definition. -/
structure ChainsPub.StoredT {ClL ClB : Type} (P : ChainsPub VerifiableInference.Desc.Key.Claim ClL ClB) :
    Prop where
  bsT₁ : P.bsT₁ = KdStored.first.blocksInOrder
  bsT₂ : P.bsT₂ = KdStored.shared.blocksInOrder
  bsT₃ : P.bsT₃ = KdStored.second.blocksInOrder
  ftT₃ : P.ftT₃ = KdStored.lastChainFirstTreeNumber
  labT : P.labT .one = 0x46524d02 ∧ P.labT .two = 0x4c494e01 ∧ P.labT .three = 0x4c494e02

/-- The format's key labels, by chain. -/
def labTStored : Ch → ℕ
  | .one => 0x46524d02
  | .two => 0x4c494e01
  | .three => 0x4c494e02

/-- **The configuration and salt fields at the stored files** (plans P5/P6, `qchains-plan.md` § P5/P6):
the three files share ONE configuration digest (upstream `cB Z`, `Vals/FastFull.lean:145`, passed to
`armTAt`/`armLAt`/`armBAt`) and ONE leaf-salt length (`pAt (saltG G)`, `FastFull.lean:154, 206-282`, plan data);
the link chain's label is `Params.labelLink = 0x4c4e4b01` (`OnBytes/Params/Chains.lean:48`) and its first own
tree is `0` (`Desc/Link/OneChainFileDescription.lean` `runEnd`). The salt's VALUE is not fixed here (bits/bytes
composition open, `qchains-plan.md` § P6); only that the three files share it. -/
structure ChainsPub.StoredCfg {ClT ClL ClB : Type} (P : ChainsPub ClT ClL ClB) : Prop where
  cfgT : P.KT.cfg = cStored
  cfgL : P.KL.cfg = cStored
  saltT : P.KT.saltB = P.KB.saltB
  saltL : P.KL.saltB = P.KB.saltB
  labL : P.labL = 0x4c4e4b01
  ftL : P.ftL = 0

/-- **The chains' parameters at the stored files**: the proof file, the link list and the key file's
lists, the shared configuration digest, the link label and first tree. The one argument left is the
leaf-salt length (module doc). -/
noncomputable def chainsStoredK (saltB : ℕ) : ChainsPub VerifiableInference.Desc.Key.Claim Unit Claim :=
  chainsStored ⟨cStored, saltB⟩ ⟨cStored, saltB⟩ saltB labTStored 0x4c4e4b01
    KdStored.lastChainFirstTreeNumber 0
    KdStored.first.blocksInOrder KdStored.shared.blocksInOrder KdStored.second.blocksInOrder

/-- The key-file half at `chainsStoredK`. -/
theorem chainsStoredK_T (saltB : ℕ) : (chainsStoredK saltB).StoredT where
  bsT₁ := rfl
  bsT₂ := rfl
  bsT₃ := rfl
  ftT₃ := rfl
  labT := ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
/-- The proof-file and link half at `chainsStoredK` (`chainsStored_storedB`). -/
theorem chainsStoredK_B (saltB : ℕ) : (chainsStoredK saltB).StoredB :=
  chainsStored_storedB (ClT := VerifiableInference.Desc.Key.Claim) ⟨cStored, saltB⟩ ⟨cStored, saltB⟩ saltB
    labTStored 0x4c4e4b01 KdStored.lastChainFirstTreeNumber 0
    KdStored.first.blocksInOrder KdStored.shared.blocksInOrder KdStored.second.blocksInOrder

/-- The shared configuration and salt, link label and first tree at `chainsStoredK`. -/
theorem chainsStoredK_cfg (saltB : ℕ) : (chainsStoredK saltB).StoredCfg where
  cfgT := by dsimp only [chainsStoredK, chainsStored]
  cfgL := by dsimp only [chainsStoredK, chainsStored]
  saltT := rfl
  saltL := rfl
  labL := rfl
  ftL := rfl

/-- **Every settled part of the instantiation obligation holds** at `chainsStoredK`: the key file's
(`StoredT`), the proof file's and link list's (`StoredB`), and the shared configuration/salt, link label
and first tree (`StoredCfg`). -/
theorem chainsStoredK_stored (saltB : ℕ) :
    (chainsStoredK saltB).StoredT ∧ (chainsStoredK saltB).StoredB ∧ (chainsStoredK saltB).StoredCfg :=
  ⟨chainsStoredK_T saltB, chainsStoredK_B saltB, chainsStoredK_cfg saltB⟩

end FlashVerify.Front.RunSt
