import FlashVerify.Lane.Prox.K12ShapeProducers
import FlashVerify.Lane.Prox.K12ShapeFold

/-! Preservation of the coefficient order invariant through the statement makers.
These proofs do not use acceptance of a fold/G28/BASE form check. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm OrderRow)
open VerifiableInference.Desc.First.Shape

theorem array_modify_preserves {A : Type} (P : A → Prop) (a : Array A) (i : Nat)
    (f : A → A) (ha : ∀ x ∈ a.toList, P x) (hf : ∀ x, P x → P (f x)) :
    ∀ x ∈ (a.modify i f).toList, P x := by
  intro x hx
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hx)
  rw [Array.getElem?_modify] at hj
  split at hj
  · obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp hj
    cases he
    exact hf y (ha y (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hy)))
  · exact ha x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj))

theorem storeOrder_closeLedgers (S : Statement) (ho : StoreOrder S) (os : List Nat) :
    StoreOrder (OnBytes.Slice.closeLedgers S os) := by
  induction os generalizing S with
  | nil => exact ho
  | cons o os ih =>
    apply ih
    exact ⟨ho.1, array_modify_preserves _ _ o _ ho.2 (fun _ h => h)⟩

theorem storeOrder_begun (S : Statement) (ho : StoreOrder S) (g : Nat) (G : Group) :
    StoreOrder (OnBytes.Slice.begun S g G) := by
  have h := storeOrder_closeLedgers S ho G.members.toList
  refine ⟨array_modify_preserves _ _ g _ h.1 ?_, h.2⟩
  intro x hx r hr
  cases hr

theorem storeOrder_withGroup (S : Statement) (ho : StoreOrder S) (c z : Nat) :
    StoreOrder (Ground.withGroup S c z) := by
  refine ⟨?_, ho.2⟩
  intro G hG
  change G ∈ (S.groups.push _).toList at hG
  rw [Array.toList_push, List.mem_append] at hG
  rcases hG with hG | hG
  · exact ho.1 G hG
  · rw [List.mem_singleton.mp hG]
    intro r hr
    cases hr

theorem storeOrder_stSent (S : Statement) (ho : StoreOrder S) (sent : Array OracleNotice) :
    StoreOrder (OnBytes.Slice.stSent S sent) := by
  refine ⟨ho.1, ?_⟩
  intro x hx
  change x ∈ (S.oracles ++ sent.map _).toList at hx
  rw [Array.toList_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact ho.2 x hx
  · rw [Array.toList_map] at hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    intro r hr
    cases hr

theorem storeOrder_admitted (S : Statement) (ho : StoreOrder S) (o : Nat)
    (s : OracleShape) (places : List PadPlace) (rows : Array Row)
    (hr : ∀ r ∈ rows.toList, OrderRow r) :
    StoreOrder (OnBytes.Slice.admitted S o s places rows) :=
  ⟨ho.1, array_modify_preserves _ _ o _ ho.2 (fun _ _ => hr)⟩

theorem storeOrder_joined (S : Statement) (ho : StoreOrder S) (g o : Nat)
    (kept : Bool) (G : Group) :
    StoreOrder (OnBytes.Slice.withMessageInGroup S g o kept G) :=
  ⟨array_modify_preserves _ _ g _ ho.1 (fun _ h => h),
    array_modify_preserves _ _ o _ ho.2 (fun _ h => h)⟩

theorem storeOrder_withRow (S : Statement) (ho : StoreOrder S) (g : Nat) (r : Row)
    (hr : OrderRow r) : StoreOrder (OnBytes.Slice.withRow S g r) := by
  refine ⟨array_modify_preserves _ _ g _ ho.1 ?_, ho.2⟩
  intro G hG x hx
  change x ∈ (G.rows.push r).toList at hx
  rw [Array.toList_push, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hG x hx
  · rw [List.mem_singleton.mp hx]; exact hr

theorem storeOrder_withRows (S : Statement) (ho : StoreOrder S) (g : Nat) (rows : List Row)
    (hr : ∀ r ∈ rows, OrderRow r) : StoreOrder (OnBytes.Slice.withRows S g rows) := by
  induction rows generalizing S with
  | nil => exact ho
  | cons r rows ih =>
    exact ih (S := OnBytes.Slice.withRow S g r)
      (storeOrder_withRow S ho g r (hr r List.mem_cons_self))
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))

theorem storeOrder_ledgerShut (S : Statement) (ho : StoreOrder S) (T : SwitchTarget)
    (o : Nat) : StoreOrder (OnBytes.Slice.ledgerShut S T o) := by
  unfold OnBytes.Slice.ledgerShut
  split
  · exact storeOrder_closeLedgers S ho [o]
  · exact ho

theorem storeOrder_spent (S : Statement) (ho : StoreOrder S) (o : Nat) :
    StoreOrder { S with oracles := S.oracles.modify o fun x => {x with spentAsMask := true} } :=
  ⟨ho.1, array_modify_preserves _ _ o _ ho.2 (fun _ h => h)⟩

theorem storeOrder_beginRunP {L : Type} (d d' : _root_.Desc.Plain.DState L) (g : Nat)
    (input : RunInput) (ho : StoreOrder d.st)
    (h : Ground.beginRunP d g = some (input, d')) : StoreOrder d'.st := by
  unfold Ground.beginRunP at h
  split at h
  · obtain ⟨G, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact storeOrder_begun d.st ho g G
  · cases h

theorem storeOrder_foldD (ft : Nat) (d d' : _root_.Desc.Plain.DState Unit)
    (F : FoldShape) (row : GroupRow) (mask : Option Nat)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView) (out : SingleRows)
    (ho : StoreOrder d.st)
    (h : First.Close.foldD ft d F row mask es rs = .ok (out, d')) : StoreOrder d'.st := by
  obtain ⟨id, d1, hc, hs, _⟩ := ProofFile.Honest.Sh.foldD_asked ft d d' F row mask es rs out h
  have h1 : StoreOrder d1.st := by
    rcases hc with ⟨_, rfl⟩ | ⟨_, ids, hr, _⟩
    · exact ho
    · obtain ⟨lay, _, _, _, rfl⟩ := H2K.Sw.recvP_ok hr
      exact storeOrder_stSent d.st ho _
  unfold Ground.spendAsMaskP at hs
  split at hs
  · cases hs
    exact storeOrder_spent d1.st h1 id
  · cases hs

end FlashVerify.Lane.Prox.K12Shape
