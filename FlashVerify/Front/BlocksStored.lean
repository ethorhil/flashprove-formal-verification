import FlashVerify.Arm.StoredTypes
import FlashVerify.Contract.ChainSeq
import Johnson.Desc.ProofFile.Law.FirstSame
import Johnson.Desc.First.Link.Law.Shape
import Johnson.LPFK9R.SubsOfPub
import Johnson.Goal.Files.FilesReadProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `BlocksDecomp` for the stored chain 1 (Front run stack (4), ruling 125/260 Q6, plan P3)

`ChainSeq.BlocksDecomp c n linkOf` (`Contract/ChainSeq.lean`) is a named hypothesis that the chain's
links are `linkOf 0 … linkOf (n-1)`. This file proves it for the stored proof description's first
chain `Arm.Stored.FStored.first`, **from upstream's driver**, with `n = 25` and each `linkOf j` the
driver's segment `First.linkAt H j (IM.subW j)` behind the reply guard.

Route (upstream file:line, `docs/lane-notes/qchains-plan.md` § P3):
1. `onlineDescription … = .ok FStored` (`pseat_name`) unfolds through `onlineDescriptionAfterTests`
   (`Johnson/Desc/ProofFile/OnlineDescriptionFromBlockTables.lean:299-306`) to
   `chainBy Z base frames road = .ok c` and `FStored = fileDescBy … c`, whose `.first` is `c`
   (`Frames1.lean:224`).
2. `ProofFile.Law.chainBy_first_fill` (`Law/FirstSame.lean:43`): `firstChain H (subsOf Z) several = some c`
   for `H = fill …`.
3. `LPFK9.subs_of_pub` (`LPFK9R/SubsOfPub.lean:71`) at the stored files (`filesRead.full`):
   `subsOf Z = IM.linksW = (List.range 25).map IM.subW`.
4. `Shape.firstChain_shape` (`First/Link/Law/Shape.lean:117`): `c = c₀.guarded H.same hearsReply` with
   `c₀.links.map some = links.zipIdx.map (fun x => linkAt H x.2 x.1)`.

**Non-vacuity.** `BlocksDecomp c n (fun j => c.links.getD j d)` holds for ANY list of the right length,
so the decomposition alone carries only `n = 25`. What carries content is the per-link equation
exported beside it (`linkOf j = Lk.guarded …` with `First.linkAt H j (IM.subW j) = some Lk`) and the
driver equation `First.firstChain H IM.linksW several = some c`: they would be false of a chain whose
link `j` were not the driver's segment at number `j` and sort `subW j`. **`H` is existential** (it is
`fill` of the stored base blocks, upstream's `chainBy_first_fill`); a consumer that needs `H`'s blocks
gets them only through `First.linkAt H`/`First.blockAt H`, as `Lane/Head/K6Stored.lean` does.

**First caller (ruling 216): none yet.** Owed by Head (`Lane/Head/K6Stored.lean`'s `hD : BlocksDecomp …`,
now bindable to `blocksDecomp_stored`) and by Lookup's arm_lemma; wiring is the consumer's, noted by Front run stack.
-/

namespace FlashVerify.Front.RunSt

open VerifiableInference.Desc (Block Link Chain Claim FileDescription)
open VerifiableInference.Desc.First (Blocks linkAt firstChain hearsReply)
open FlashVerify.Arm.Stored (FStored)

/-- **After the tests**: an `.ok` value's first chain is `chainBy`'s chain. -/
theorem afterTests_chain {Z : ProofFile.Pub} {T : ProofFile.PureSeat} {P : ProofFile.PureParts}
    {F : FileDescription ProofFile.Inst} (h : ProofFile.onlineDescriptionAfterTests Z T P = .ok F) :
    ∃ (base : List (Block VerifiableInference.Desc.First.S Claim))
      (c : Chain VerifiableInference.Desc.First.S Claim),
      ProofFile.chainBy Z base P.frames P.road = .ok c ∧ HEq F.first c := by
  unfold ProofFile.onlineDescriptionAfterTests at h
  simp only [Except.bind] at h
  split at h
  · cases h
  · rename_i base _
    split at h
    · cases h
    · rename_i c hc
      split at h
      · cases h
        exact ⟨base, c, hc, HEq.rfl⟩
      · cases h

/-- **From the public part**: the tests passed, so it is `afterTests_chain`'s case. -/
theorem fromPublicPart_chain {Z : ProofFile.Pub} {T : ProofFile.PureSeat}
    {F : FileDescription ProofFile.Inst} (h : ProofFile.onlineDescriptionFromPublicPart Z T = .ok F) :
    ∃ (P : ProofFile.PureParts) (base : List (Block VerifiableInference.Desc.First.S Claim))
      (c : Chain VerifiableInference.Desc.First.S Claim),
      ProofFile.chainBy Z base P.frames P.road = .ok c ∧ HEq F.first c := by
  unfold ProofFile.onlineDescriptionFromPublicPart at h
  generalize hb : ProofFile.baseOf Z T = bb at h
  cases bb with
  | error e => cases h
  | ok B =>
    simp only [Except.bind] at h
    split_ifs at h
    exact ⟨_, afterTests_chain h⟩

/-- **The proof description's first chain is `chainBy`'s**, with the public part `Z` it read. -/
theorem onlineDescription_chain {pol lay KL : ByteArray} {F : FileDescription ProofFile.Inst}
    (h : ProofFile.onlineDescription OnBytes.secondHashFunction pol lay KL = .ok F) :
    ∃ (Z : ProofFile.Pub) (P : ProofFile.PureParts)
      (base : List (Block VerifiableInference.Desc.First.S Claim))
      (c : Chain VerifiableInference.Desc.First.S Claim),
      ProofFile.pubPlain OnBytes.secondHashFunction pol lay KL = .ok Z ∧
      ProofFile.chainBy Z base P.frames P.road = .ok c ∧ HEq F.first c := by
  unfold ProofFile.onlineDescription ProofFile.onlineDescriptionFromBlockTables at h
  generalize hz : ProofFile.pureRoad.pub OnBytes.secondHashFunction pol lay KL = zz at h
  cases zz with
  | error e => cases h
  | ok Z =>
    obtain ⟨P, base, c, hc, hF⟩ := fromPublicPart_chain h
    exact ⟨Z, P, base, c, hz, hc, hF⟩

/-- A list is the `range`-map of its own `getD`. -/
theorem list_eq_range_getD {α : Type} (l : List α) (d : α) :
    l = (List.range l.length).map fun j => l.getD j d := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- **The stored chain 1 is the driver's**: `FStored.first` is (`HEq`) a chain `c` that upstream's
driver `firstChain` lays over some record `H` at the 25 written segment sorts `IM.linksW`. -/
theorem chain1_driver :
    ∃ (H : Blocks VerifiableInference.Desc.First.S Claim) (several : Bool)
      (c : Chain VerifiableInference.Desc.First.S Claim),
      HEq FStored.first c ∧ firstChain H IM.linksW several = some c := by
  obtain ⟨Z, P, base, c, hZ, hc, hF⟩ :=
    onlineDescription_chain
      (FlashProve.pseat_name VerifierAndGoals.storedPublicFiles Front.liveStored).choose_spec.1
  obtain ⟨hS, pp, hR, -⟩ := VerifierAndGoals.filesRead.full
  have hsubs : ProofFile.subsOf Z = IM.linksW := LPFK9.subs_of_pub hS hR hZ
  obtain ⟨join, Fr, z, -, hfc, -, -⟩ := ProofFile.Law.chainBy_first_fill hc
  rw [hsubs] at hfc
  exact ⟨_, _, c, hF, hfc⟩

/-- **`BlocksDecomp` for the stored chain 1** (plan P3), with the per-link equation that carries its
content (module doc, non-vacuity): link `j < 25` is the driver's segment at number `j` and sort
`IM.subW j`, behind the reply guard. -/
theorem blocksDecomp_stored :
    ∃ (H : Blocks VerifiableInference.Desc.First.S Claim) (several : Bool)
      (c : Chain VerifiableInference.Desc.First.S Claim)
      (linkOf : ℕ → Link VerifiableInference.Desc.First.S Claim),
      HEq FStored.first c ∧ firstChain H IM.linksW several = some c ∧
      Contract.ChainSeq.BlocksDecomp c 25 linkOf ∧
      ∀ j < 25, ∃ Lk, linkAt H j (IM.subW j) = some Lk ∧ linkOf j = Lk.guarded H.same hearsReply := by
  obtain ⟨H, several, c, hF, hfc⟩ := chain1_driver
  obtain ⟨-, c₀, hshape, rfl⟩ := VerifiableInference.Desc.Shape.firstChain_shape hfc
  obtain ⟨-, -, hlinks, -, -⟩ := hshape
  -- `c₀.links.map some = (linksW.zipIdx).map …`; `linksW = (range 25).map subW`
  have hlen : c₀.links.length = 25 := by
    have := congrArg List.length hlinks
    simpa [IM.linksW] using this
  have hat : ∀ j (hj : j < 25), linkAt H j (IM.subW j) = some (c₀.links[j]'(hlen ▸ hj)) := by
    intro j hj
    have := congrArg (fun l => l[j]?) hlinks
    simp only [List.getElem?_map, List.getElem?_zipIdx, IM.linksW, List.getElem?_range hj,
      Option.map_some, List.getElem?_eq_getElem (hlen ▸ hj : j < c₀.links.length)] at this
    simpa using this.symm
  cases hc₀ : c₀.links with
  | nil => rw [hc₀] at hlen; simp at hlen
  | cons L₀ rest =>
    refine ⟨H, several, c₀.guarded H.same hearsReply,
      fun j => (c₀.links.getD j L₀).guarded H.same hearsReply, hF, hfc, ?_, ?_⟩
    · show (c₀.links.map (Link.guarded H.same hearsReply)) = _
      conv_lhs => rw [list_eq_range_getD c₀.links L₀]
      rw [hlen, List.map_map]
      rfl
    · intro j hj
      refine ⟨c₀.links[j]'(hlen ▸ hj), hat j hj, ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hj : j < c₀.links.length)]

end FlashVerify.Front.RunSt
