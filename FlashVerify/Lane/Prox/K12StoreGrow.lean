import FlashVerify.Lane.Prox.K12LiveParts

/-! Stored-row invariants under statement growth. An effect that keeps every old
oracle's shape, adds no stored row, and keeps InOrder preserves all row-level
conjuncts of StateShape, StateOrder and StateBounds. Used by FOLD (receive,
spend, new group); no coefficient or transport proposition occurs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc

/-- Every stored row of `S'` was already stored in `S`. -/
def RowsSub (S S' : Statement) : Prop :=
  (∀ G' ∈ S'.groups.toList, ∀ r ∈ G'.rows.toList,
    ∃ (g : Nat) (G : OnBytes.Group), S.groups[g]? = some G ∧ r ∈ G.rows.toList) ∧
  (∀ x' ∈ S'.oracles.toList, ∀ r ∈ x'.sampleRows.toList,
    ∃ (o : Nat) (x : OnBytes.Oracle), S.oracles[o]? = some x ∧ r ∈ x.sampleRows.toList)

theorem RowsSub.trans {S S' S'' : Statement} (a : RowsSub S S') (b : RowsSub S' S'') :
    RowsSub S S'' := by
  refine ⟨fun G'' hG r hr => ?_, fun x'' hx r hr => ?_⟩
  · obtain ⟨g, G', hG', hr'⟩ := b.1 G'' hG r hr
    exact a.1 G' (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hG')) r hr'
  · obtain ⟨o, x', hx', hr'⟩ := b.2 x'' hx r hr
    exact a.2 x' (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx')) r hr'

theorem rowIn_tableBits {S S' : Statement} (hE : Extends S S') {G : Group} {o : Nat}
    {part : OnBytes.Part} {vars index : Nat}
    (hp : Blk.placeOk S G o part vars index = true) :
    S'.tableBits o part = S.tableBits o part :=
  hE.tableBits (lt_of_has ((placeOk_iff _ _ _ _ _ _).1 hp).2.1) part

theorem rowShape_extends {S S' : Statement} (hE : Extends S S') {G : Group} {r : Row}
    (hin : RowIn S G r) (h : RowShape S r) : RowShape S' r := by
  intro f hf
  have hb := rowIn_tableBits hE (hin.forms f hf).1
  have hh := h f hf
  simp only [K12Shape.ShapeOk] at hh ⊢
  rw [hb]
  exact hh

theorem rowBounds_extends {S S' : Statement} (hE : Extends S S') {G : Group} {r : Row}
    (hin : RowIn S G r) (h : RowBounds S r) : RowBounds S' r := by
  refine ⟨fun t ht => ?_, fun u hu => ?_, fun w hw => ?_⟩
  · rw [rowIn_tableBits hE (hin.terms t ht)]
    exact h.1 t ht
  · rw [rowIn_tableBits hE (hin.units u hu)]
    exact h.2.1 u hu
  · rw [rowIn_tableBits hE (hin.runs w hw).2.2]
    exact h.2.2 w hw

/-- Row-level invariant conjuncts survive any growth step. -/
theorem stored_grow {S S' : Statement} (hi : InOrder S) (hE : Extends S S')
    (hsub : RowsSub S S') (P : Statement → Row → Prop)
    (hP : ∀ G r, RowIn S G r → P S r → P S' r)
    (hg : ∀ G ∈ S.groups.toList, ∀ r ∈ G.rows.toList, P S r)
    (ho : ∀ x ∈ S.oracles.toList, ∀ r ∈ x.sampleRows.toList, P S r) :
    (∀ G' ∈ S'.groups.toList, ∀ r ∈ G'.rows.toList, P S' r) ∧
      (∀ x' ∈ S'.oracles.toList, ∀ r ∈ x'.sampleRows.toList, P S' r) := by
  refine ⟨fun G' hG' r hr => ?_, fun x' hx' r hr => ?_⟩
  · obtain ⟨g, G, hG, hrG⟩ := hsub.1 G' hG' r hr
    exact hP G r (hi.rows g G hG r hrG)
      (hg G (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hG)) r hrG)
  · obtain ⟨o, x, hx, hrx⟩ := hsub.2 x' hx' r hr
    exact hP _ r (hi.samples o x hx r hrx)
      (ho x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx)) r hrx)

/-- The row-level halves of the three stored-state invariants. -/
theorem stored_invariant_grow {t : K12.T12} {S' : Statement} (hi : InOrder t.st)
    (hE : Extends t.st S') (hsub : RowsSub t.st S')
    (hs : StateShape t) (ho : StateOrder t) (hb : StateBounds t) :
    ((∀ G' ∈ S'.groups.toList, ∀ r ∈ G'.rows.toList, RowShape S' r) ∧
      (∀ x' ∈ S'.oracles.toList, ∀ r ∈ x'.sampleRows.toList, RowShape S' r)) ∧
    ((∀ G' ∈ S'.groups.toList, ∀ r ∈ G'.rows.toList, OnBytes.Slice.ProxRun.OrderRow r) ∧
      (∀ x' ∈ S'.oracles.toList, ∀ r ∈ x'.sampleRows.toList,
        OnBytes.Slice.ProxRun.OrderRow r)) ∧
    ((∀ G' ∈ S'.groups.toList, ∀ r ∈ G'.rows.toList, RowBounds S' r) ∧
      (∀ x' ∈ S'.oracles.toList, ∀ r ∈ x'.sampleRows.toList, RowBounds S' r)) := by
  have hshape := stored_grow hi hE hsub (fun S r => RowShape S r)
    (fun _ _ hin h => rowShape_extends hE hin h) hs.1 hs.2.1
  have horder := stored_grow hi hE hsub (fun _ r => OnBytes.Slice.ProxRun.OrderRow r)
    (fun _ _ _ h => h) ho.1 ho.2.1
  have hbound := stored_grow hi hE hsub (fun S r => RowBounds S r)
    (fun _ _ hin h => rowBounds_extends hE hin h) hb.2.2.1 hb.2.2.2
  exact ⟨hshape, horder, hbound⟩

/-! ### The three growth effects of FOLD -/

theorem rowsSub_stSent (S : Statement) (sent : Array OracleNotice) :
    RowsSub S (OnBytes.Slice.stSent S sent) := by
  refine ⟨fun G hG r hr => ?_, fun x hx r hr => ?_⟩
  · obtain ⟨g, hg⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hG)
    exact ⟨g, G, hg, hr⟩
  · obtain ⟨o, hx'⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hx)
    by_cases ho : o < S.oracles.size
    · rw [OnBytes.Slice.stSent_old S sent o ho] at hx'
      exact ⟨o, x, hx', hr⟩
    · obtain ⟨i, rfl⟩ : ∃ i, o = S.oracles.size + i := ⟨o - S.oracles.size, by omega⟩
      rw [OnBytes.Slice.stSent_new] at hx'
      obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.1 hx'
      simp at hr

theorem rowsSub_modify (S : Statement) (o : Nat) (f : OnBytes.Oracle → OnBytes.Oracle)
    (hf : ∀ x, (f x).sampleRows = x.sampleRows) :
    RowsSub S { S with oracles := S.oracles.modify o f } := by
  refine ⟨fun G hG r hr => ?_, fun x hx r hr => ?_⟩
  · obtain ⟨g, hg⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hG)
    exact ⟨g, G, hg, hr⟩
  · obtain ⟨a, hx'⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hx)
    change (S.oracles.modify o f)[a]? = some x at hx'
    rw [Array.getElem?_modify] at hx'
    split at hx'
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx'
      rw [hf] at hr
      exact ⟨a, y, hy, hr⟩
    · exact ⟨a, x, hx', hr⟩

theorem rowsSub_withGroup (S : Statement) (a b : Nat) :
    RowsSub S (OnBytes.Slice.withGroup S a b) := by
  refine ⟨fun G hG r hr => ?_, fun x hx r hr => ?_⟩
  · obtain ⟨g, hg⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hG)
    change (S.groups.push { code := a, maskCode := b })[g]? = some G at hg
    rw [Array.getElem?_push] at hg
    split at hg
    · cases Option.some.inj hg
      simp at hr
    · exact ⟨g, G, hg, hr⟩
  · obtain ⟨o, ho⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hx)
    exact ⟨o, x, ho, hr⟩

theorem extends_modify (S : Statement) (o : Nat) (f : OnBytes.Oracle → OnBytes.Oracle)
    (hf : ∀ x, (f x).shape = x.shape) :
    Extends S { S with oracles := S.oracles.modify o f } :=
  Extends.of_shapes rfl fun o' => by
    change ((S.oracles.modify o f)[o']?).map (·.shape) = (S.oracles[o']?).map (·.shape)
    rw [Array.getElem?_modify]
    split
    · cases S.oracles[o']? <;> simp [hf]
    · rfl

end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
