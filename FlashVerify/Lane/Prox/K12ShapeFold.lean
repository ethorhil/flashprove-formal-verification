import FlashVerify.Lane.Prox.K12ShapeStores
import Johnson.Desc.First.Close.Law.Inv

/-! The actual fold's output shape and order, with its challenge count read from
the fold plan. Both possible arrivals of the fresh mask are covered. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm)
open VerifiableInference.Desc.First.Shape

theorem foldD_maker {L : Type} (ft : Nat) (d d' : _root_.Desc.Plain.DState L)
    (F : FoldShape) (row : GroupRow) (mask : Option Nat)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView) (out : SingleRows)
    (h : First.Close.foldD ft d F row mask es rs = .ok (out, d')) :
    ∃ (fresh : Nat) (eps : E) (gamma : List E) (claim : E),
      gamma.length = F.layout.k ∧ out = foldOutput d'.st F row fresh eps gamma claim := by
  cases es with
  | nil => cases h
  | cons eE eR =>
    cases rs with
    | nil => cases h
    | cons rE rR =>
      unfold First.Close.foldD at h
      obtain ⟨_, hstretch, h⟩ := First.Close.ok_bind h
      have hk := First.Close.need_ok hstretch
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨_, _, h⟩ := First.Close.ok_bind h
      obtain ⟨_, _, h⟩ := First.Close.ok_bind h
      let finish (fresh : Nat) (d1 : _root_.Desc.Plain.DState L) := do
        First.Close.need "K10.maskfits" (Own.foldMaskFits d1.st F fresh)
        First.Close.named (Ground.spendAsMaskL d1.st fresh)
        let d2 ← First.Close.got "K10.maskfits" (Ground.spendAsMaskP d1 fresh)
        match ← First.Close.heard "FOLD epsilon" 1 eE rE (d1.roots - d.roots) with
        | ([sum], eps) => do
          First.Close.need "K10.rowfits" (Own.foldRowFits d2.st F row)
          let (gamma, claim) ← First.Close.rounds eR rR (maddE sum eps row.target)
          pure (foldOutput d2.st F row fresh eps gamma claim, d2)
        | _ => .error "K10.items"
      have hm : ∃ fresh d1, finish fresh d1 = .ok (out, d') := by
        cases mask with
        | some fresh => exact ⟨fresh, d, h⟩
        | none =>
          dsimp only at h
          obtain ⟨_, _, h⟩ := First.Close.ok_bind h
          obtain ⟨pair, _, h⟩ := First.Close.ok_bind h
          rcases pair with ⟨ids, d1⟩
          obtain ⟨fresh, _, h⟩ := First.Close.ok_bind h
          exact ⟨fresh, d1, h⟩
      obtain ⟨fresh, d1, h⟩ := hm
      unfold finish at h
      obtain ⟨_, _, h⟩ := First.Close.ok_bind h
      obtain ⟨_, _, h⟩ := First.Close.ok_bind h
      obtain ⟨d2, _, h⟩ := First.Close.ok_bind h
      obtain ⟨heard, _, h⟩ := First.Close.ok_bind h
      rcases heard with ⟨items, eps⟩
      cases items with
      | nil => cases h
      | cons sum items =>
        cases items with
        | cons next items => cases h
        | nil =>
          obtain ⟨_, _, h⟩ := First.Close.ok_bind h
          obtain ⟨pair, hrounds, he⟩ := First.Close.ok_bind h
          rcases pair with ⟨gamma, claim⟩
          cases he
          obtain ⟨_, _, _, hlen⟩ := First.Close.rounds_inv eR rR _ gamma claim hrounds
          exact ⟨fresh, eps, gamma, claim, hlen.trans hk.2, rfl⟩

/-- Each actual closing/fold has exactly the plan's low-coordinate count. -/
theorem foldD_shape_order {L : Type} (ft : Nat) (d d' : _root_.Desc.Plain.DState L)
    (F : FoldShape) (row : GroupRow) (mask : Option Nat)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView) (out : SingleRows)
    (ho : OrderG row)
    (h : First.Close.foldD ft d F row mask es rs = .ok (out, d')) :
    shape out.c = (shape row.c).fixLow F.layout.k ∧ OrderForm out.c ∧
      (out.kept.toList.map fun k => (k.oracle, shape k.c)) = (groupMk row).kept ∧
      (∀ k ∈ out.kept.toList, OrderForm k.c) := by
  obtain ⟨fresh, eps, gamma, claim, hlen, rfl⟩ := foldD_maker ft d d' F row mask es rs out h
  refine ⟨?_, order_fixLow ho.1 gamma eps, ?_, ?_⟩
  · rw [shape_fold, hlen]
  · exact congrArg SingleSh.kept (foldOutput_mk d'.st F row fresh eps gamma claim)
  · intro k hk
    change k ∈ (row.kept.map _).toList at hk
    rw [Array.toList_map] at hk
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hk
    exact OnBytes.Slice.ProxRun.orderForm_scale (ho.2 old hold) _

/-- G28 and the extra BASE fix after the actual fold use its planned shape. -/
theorem foldD_checks {L : Type} (ft : Nat) (d d' : _root_.Desc.Plain.DState L)
    (F : FoldShape) (row : GroupRow) (mask : Option Nat)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView) (out : SingleRows)
    (ho : OrderG row)
    (h : First.Close.foldD ft d F row mask es rs = .ok (out, d')) (v : Nat) :
    Own.formFits out.c v = formFitsS ((shape row.c).fixLow F.layout.k) v ∧
      Own.formFits (out.c.fixLow [zeroE]) v =
        formFitsS (((shape row.c).fixLow F.layout.k).fixLow 1) v := by
  obtain ⟨hc, hord, _, _⟩ := foldD_shape_order ft d d' F row mask es rs out ho h
  rw [formFits_eq hord, base_formFits_eq hord, hc]
  exact ⟨rfl, rfl⟩

end FlashVerify.Lane.Prox.K12Shape
