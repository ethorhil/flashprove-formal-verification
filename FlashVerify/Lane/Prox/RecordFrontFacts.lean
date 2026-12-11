import FlashVerify.Lane.Prox.RecordFrontScan

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem refuse_of_ok (cs : Ground.Clauses) (h : Ground.ok cs = true) :
    Ground.refuse cs = .ok () := by
  unfold Ground.refuse
  have hf : cs.find? (!·.2) = none := by
    apply List.find?_eq_none.mpr
    intro c hc
    have hv := List.all_eq_true.mp h c hc
    simp [hv]
  rw [hf]

theorem openClaims_of_rows (t : T12) (G : OnBytes.Group)
    (hg : t.st.groups[t.g]? = some G)
    (hr : ∀ r ∈ G.rows.toList, Ground.ok (Ground.rowL t.st t.g r) = true) :
    Ground.openClaimsE t.st t.g = .ok () := by
  unfold Ground.openClaimsE
  rw [hg]
  change G.rows.toList.forM (fun r => Ground.refuse (Ground.rowL t.st t.g r)) = .ok ()
  generalize G.rows.toList = rows at *
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change (Ground.refuse (Ground.rowL t.st t.g r) >>= fun _ =>
      rows.forM (fun r => Ground.refuse (Ground.rowL t.st t.g r))) = .ok ()
    rw [refuse_of_ok _ (hr r (by simp))]
    exact ih (fun r hr' => hr r (by simp [hr']))

/-- A proof-only collection of the data-read consequences. These facts are
produced by the front circuit, and are never cells or adapter assumptions. -/
structure FrontFacts (t : T12) where
  group : OnBytes.Group
  groupAt : t.st.groups[t.g]? = some group
  inRun : group.inRun = false
  nonempty : group.members.isEmpty = false
  kept : group.kept.size = group.members.size
  order : (List.range (group.members.size - 1)).all (fun k =>
    decide (group.members.getD k 0 < group.members.getD (k + 1) 0)) = true
  members : ∀ o ∈ group.members.toList, ∃ y, t.st.oracles[o]? = some y ∧
    y.sampled = true ∧ y.groups.contains t.g = true ∧
    y.sampleRows.size = y.shape.answers ∧
    (match Own.padMade t.st.codes y.shape with
    | none => false
    | some ps => y.pad == ps.map fun p => (p.part, p.index)) = true
  rows : group.rows.all (fun r => r.kind != .sample) = true
  mask : ∀ m, t.mask = some m → ∃ y, t.st.oracles[m]? = some y ∧
    y.sampled = false ∧ y.shape.answers = 0 ∧ y.spentAsMask = false ∧
    group.members.contains m = false
  book : t.st.oracles.size = t.book.place.size
  trees : ∀ o ∈ group.members.toList ++ t.mask.toList, ∃ tr,
    ((t.book.place[o]?).bind fun p => t.book.trees[p.1]?) = some tr ∧
      (!tr.oneList || tr.lists == 0) = true

theorem frontL_of_facts (t : T12) (h : FrontFacts t) :
    Ground.ok (frontL t.st t.book t.g t.mask) = true := by
  have every (f : Nat → OnBytes.Oracle → Bool)
      (hf : ∀ o ∈ h.group.members.toList, ∀ y, t.st.oracles[o]? = some y → f o y = true) :
      h.group.members.all (fun o => Ground.on t.st.oracles[o]? (f o)) = true := by
    apply Array.all_eq_true.mpr
    intro k hk
    obtain ⟨y, hy, _⟩ := h.members h.group.members[k] (by simp)
    simpa only [hy, Ground.on, Option.map_some, Option.getD_some] using
      hf _ (by simp) y hy
  have memberThere : h.group.members.all (fun o => (t.st.oracles[o]?).isSome) = true := by
    apply Array.all_eq_true.mpr
    intro k hk
    obtain ⟨y, hy, _⟩ := h.members h.group.members[k] (by simp)
    simp only [hy, Option.isSome_some]
  have sampled := every (fun _ y => y.sampled) (by
    intro o ho y hy
    obtain ⟨z, hz, hs, _⟩ := h.members o ho
    cases Option.some.inj (hz.symm.trans hy)
    exact hs)
  have knows := every (fun _ y => y.groups.contains t.g) (by
    intro o ho y hy
    obtain ⟨z, hz, _, hs, _⟩ := h.members o ho
    cases Option.some.inj (hz.symm.trans hy)
    exact hs)
  have answers := every (fun _ y => y.sampleRows.size == y.shape.answers) (by
    intro o ho y hy
    obtain ⟨z, hz, _, _, hs, _⟩ := h.members o ho
    cases Option.some.inj (hz.symm.trans hy)
    exact beq_iff_eq.mpr hs)
  have pads := every (fun _ y => match Own.padMade t.st.codes y.shape with
    | none => false
    | some ps => y.pad == ps.map fun p => (p.part, p.index)) (by
    intro o ho y hy
    obtain ⟨z, hz, _, _, _, hs⟩ := h.members o ho
    cases Option.some.inj (hz.symm.trans hy)
    exact hs)
  have treesThere : (h.group.members.toList ++ t.mask.toList).all (fun o =>
      ((t.book.place[o]?).bind fun p => t.book.trees[p.1]?).isSome) = true := by
    apply List.all_eq_true.mpr
    intro o ho
    obtain ⟨tr, ht, _⟩ := h.trees o ho
    simp only [ht, Option.isSome_some]
  have treesReady : (h.group.members.toList ++ t.mask.toList).all (fun o =>
      Ground.on ((t.book.place[o]?).bind fun p => t.book.trees[p.1]?)
        (fun tr => !tr.oneList || tr.lists == 0)) = true := by
    apply List.all_eq_true.mpr
    intro o ho
    obtain ⟨tr, ht, hr⟩ := h.trees o ho
    simpa only [ht, Ground.on, Option.map_some, Option.getD_some] using hr
  have ordered := h.order
  cases hm : t.mask with
  | none =>
    simp [Ground.ok, frontL, h.groupAt, Ground.on, h.inRun, h.nonempty, h.kept,
      h.order, memberThere, sampled, knows, answers, pads, h.rows, hm, h.book,
      hm ▸ treesThere, hm ▸ treesReady] at ordered sampled knows answers pads treesThere treesReady ⊢
    tauto
  | some m =>
    obtain ⟨y, hy, hs, ha, ht, hmem⟩ := h.mask m hm
    have hnot : m ∉ h.group.members := by simpa using hmem
    simp [Ground.ok, frontL, h.groupAt, Ground.on, h.inRun, h.nonempty, h.kept,
      h.order, memberThere, sampled, knows, answers, pads, h.rows, hm, hy,
      hs, ha, ht, hnot, h.book, hm ▸ treesThere, hm ▸ treesReady]
      at ordered sampled knows answers pads treesThere treesReady ⊢
    tauto

end FlashVerify.Lane.Prox.RecordFront
