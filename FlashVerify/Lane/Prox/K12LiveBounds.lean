import FlashVerify.Lane.Prox.K12BeginView
import FlashVerify.Lane.Prox.K12CheckpointBounds

/-! Live beginRun preservation: the checkpoint consumes rows and closes ledgers;
it changes no table width and creates no new source row. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc

theorem tableBits_of_shapes {S S' : Statement} (hc : S'.codes = S.codes)
    (hs : ∀ o : Nat, (S'.oracles[o]?).map (·.shape) = (S.oracles[o]?).map (·.shape))
    (o : Nat) (p : OnBytes.Part) : S'.tableBits o p = S.tableBits o p := by
  have hh := hs o
  unfold Statement.tableBits Statement.rowBits Statement.placeBits
  rw [hc]
  cases hx : S.oracles[o]? <;> cases hy : S'.oracles[o]? <;>
    simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq] at hh
  · rfl
  · cases hh
  · cases hh
  · simp only [hh]

theorem begun_tableBits (S : Statement) (g : Nat) (G : Group) (o : Nat) (p : OnBytes.Part) :
    (OnBytes.Slice.begun S g G).tableBits o p = S.tableBits o p :=
  tableBits_of_shapes (OnBytes.Slice.closeLedgers_codes G.members.toList S)
    (OnBytes.Slice.closeLedgers_shape G.members.toList S) o p

/-- A predicate on source rows is preserved by ledger closing, for every
oracle, including messages outside the group being batched. -/
theorem closeLedgers_samples (P : Row → Prop) (os : List Nat) (S : Statement)
    (h : ∀ o ∈ S.oracles.toList, ∀ r ∈ o.sampleRows.toList, P r) :
    ∀ o ∈ (OnBytes.Slice.closeLedgers S os).oracles.toList,
      ∀ r ∈ o.sampleRows.toList, P r := by
  unfold OnBytes.Slice.closeLedgers
  induction os generalizing S with
  | nil => exact h
  | cons o os ih =>
    apply ih
    rw [Array.toList_modify]
    exact list_modify_all (fun x : OnBytes.Oracle => ∀ r ∈ x.sampleRows.toList, P r)
      (fun x => { x with ledger := x.ledger.map fun l => { l with closed := true } })
      (fun _ hx => hx) _ h o

theorem begun_stored (P : Row → Prop) (S : Statement) (g : Nat) (G : Group)
    (hg : ∀ G ∈ S.groups.toList, ∀ r ∈ G.rows.toList, P r)
    (ho : ∀ o ∈ S.oracles.toList, ∀ r ∈ o.sampleRows.toList, P r) :
    (∀ G' ∈ (OnBytes.Slice.begun S g G).groups.toList,
      ∀ r ∈ G'.rows.toList, P r) ∧
    (∀ o ∈ (OnBytes.Slice.begun S g G).oracles.toList,
      ∀ r ∈ o.sampleRows.toList, P r) := by
  refine ⟨?_, closeLedgers_samples P G.members.toList S ho⟩
  simp only [OnBytes.Slice.begun, closeLedgers_groups, Array.toList_modify]
  exact list_modify_all (fun G : Group => ∀ r ∈ G.rows.toList, P r)
    (fun G => { G with inRun := true, rows := #[] })
    (fun _ _ r hr => nomatch hr) _ hg g

theorem begun_layout (S : Statement) (hi : InOrder S) (g : Nat) (G : Group) (a : Nat) :
    (OnBytes.Slice.begun S g G).layout a = S.layout a := by
  have he := extends_begun S g G
  have hgroups : (OnBytes.Slice.begun S g G).groups =
      S.groups.modify g (fun G => { G with inRun := true, rows := #[] }) := by
    simp only [OnBytes.Slice.begun, closeLedgers_groups]
  cases hx : S.groups[a]? with
  | none =>
    have hy : (OnBytes.Slice.begun S g G).groups[a]? = none := by
      rw [hgroups, Array.getElem?_modify, hx]
      split <;> rfl
    rw [← Own.layoutMade_eq, ← Own.layoutMade_eq]
    simp only [Own.layoutMade, hy, hx]
    rfl
  | some A =>
    by_cases hga : g = a
    · have hy : (OnBytes.Slice.begun S g G).groups[a]? =
          some { A with inRun := true, rows := #[] } := by
        rw [hgroups, Array.getElem?_modify, if_pos hga, hx]
        rfl
      rw [layout_eq _ _ _ hy, layout_eq _ _ _ hx,
        layoutOf_extends (G' := { A with inRun := true, rows := #[] })
          he (hi.groups a A hx) rfl rfl rfl rfl]
    · have hy : (OnBytes.Slice.begun S g G).groups[a]? = some A := by
        rw [hgroups, Array.getElem?_modify, if_neg hga, hx]
      rw [layout_eq _ _ _ hy, layout_eq _ _ _ hx,
        layoutOf_extends he (hi.groups a A hx) rfl rfl rfl rfl]

/-- The whole invariant on stored data is preserved before the pending
batched claim is installed. No output-safety or transport hypothesis occurs. -/
theorem begun_invariant {t : K12.T12} (hs : StateShape t) (ho : StateOrder t)
    (hi : StateRows t) (hb : StateBounds t) (g : Nat) (G : Group)
    (hG : t.st.groups[g]? = some G) :
    let u : K12.T12 := { t with st := OnBytes.Slice.begun t.st g G, pass := .nothing }
    StateShape u ∧ StateOrder u ∧ StateRows u ∧ StateBounds u := by
  have ht (o : Nat) (p : OnBytes.Part) := begun_tableBits t.st g G o p
  have shape := begun_stored (RowShape t.st) t.st g G hs.1 hs.2.1
  have order := begun_stored OnBytes.Slice.ProxRun.OrderRow t.st g G ho.1 ho.2.1
  have bounds := begun_stored (RowBounds t.st) t.st g G hb.2.2.1 hb.2.2.2
  have hshape (r : Row) : RowShape (OnBytes.Slice.begun t.st g G) r = RowShape t.st r := by
    simp only [RowShape, K12Shape.ShapeOk, ht]
  have hbound (r : Row) : RowBounds (OnBytes.Slice.begun t.st g G) r = RowBounds t.st r := by
    simp only [RowBounds, ht]
  refine ⟨⟨?_, ?_, trivial⟩, ⟨order.1, order.2, trivial⟩, hi.begun g G hG, ?_⟩
  · simpa only [hshape] using shape.1
  · simpa only [hshape] using shape.2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [ht] using hb.1
    · intro a L hL
      exact hb.2.1 a L ((begun_layout t.st hi g G a) ▸ hL)
    · simpa only [hbound] using bounds.1
    · simpa only [hbound] using bounds.2

/-- The actual beginRun checkpoint supplies both the stored-state invariant
and the pending claim's form envelopes/order. This is shared by BAT/BEHIND. -/
theorem batch_live_invariant {plan : List Fmt.M1.Stage}
    {E : K12.T12 → K12.T12 → Prop} {t t' : K12.T12} (h : PlanRel plan E t t')
    {d d' : _root_.Desc.Plain.DState Unit} (hst : d.st = t.st)
    {g : Nat} {input : RunInput} {chi : OnBytes.E} {row : GroupRow}
    (hb : Ground.beginRunP d g = some (input, d'))
    (hbatch : Own.batch d'.st g input chi = some row) :
    let u : K12.T12 := { t with st := d'.st, pass := .claim row input.layout }
    StateShape u ∧ StateOrder u ∧ StateRows u ∧ StateBounds u := by
  obtain ⟨G, hG, he, hout⟩ := beginRunP_inv hb
  have hf := batch_checkpoint_safe h hst hb hbatch
  have hu := begun_invariant h.2.1.1.2.1.1 h.2.1.1.2.1.2 h.2.1.2.1 h.2.2.1 g G (hst ▸ hG)
  have hs : d'.st = OnBytes.Slice.begun t.st g G := by rw [hout, hst]
  rw [hs] at hf ⊢
  exact ⟨⟨hu.1.1, hu.1.2.1, hf.1.1, fun k hk => (hf.2 k hk).1⟩,
    ⟨hu.2.1.1, hu.2.1.2.1, hf.1.2, fun k hk => (hf.2 k hk).2⟩,
    hu.2.2.1, hu.2.2.2⟩

end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
