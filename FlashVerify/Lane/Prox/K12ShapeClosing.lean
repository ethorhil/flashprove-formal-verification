import FlashVerify.Lane.Prox.K12ShapeG28
import Johnson.Desc.K10.Honest.AtMakes

/-! Attachment to the actual closing kind, and joint shape/order certificates for
the row makers. This file deliberately imports no replay/seating experiments. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Model VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm OrderRow)
open VerifiableInference.Desc.First.Shape
open VerifiableInference.Desc.Ground.Sh (stSh grpSh grp_get layoutS)

/-- A successful real K10 closing selects its recipe from incoming shape stores.
The fold count comes from the closing's parameter, not from a live gamma list. -/
theorem closing_kind_shape {Cl : Type} (P : First.Close.Par)
    (s s' : First.Close.Rec) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64)))
    (h : (First.Close.kind (Cl := Cl) P).decide s rs cols = .ok s') :
    ∃ p, storeClosing (stSh s.st) (formsOf s.st) s.frame.group P.k = some p ∧
      p.closed = some (shape s'.frame.rows.c) := by
  obtain ⟨D, M, hD, hb, hc, _⟩ := ProofFile.Honest.K10.YesFree.forms_behind h
  obtain ⟨_, _, _, hg⟩ := ProofFile.Honest.K10.YesFree.baseData_some hD
  refine ⟨⟨rowBitsS (stSh s.st), s.frame.group, layoutS (stSh s.st) (grpSh D.G),
    runRowsS (formsOf s.st) s.frame.group D.G.members.toList, P.k⟩, ?_, ?_⟩
  · unfold storeClosing
    rw [grp_get, hg]
    rfl
  · unfold ClosingPlan.closed ClosingPlan.batch
    have hb' : batchS (rowBitsS (stSh s.st)) s.frame.group
        (layoutS (stSh s.st) (grpSh D.G))
        (runRowsS (formsOf s.st) s.frame.group D.G.members.toList) = some M := hb
    rw [hb', Option.map_some]
    exact congrArg some hc.symm

/-- The maker-order invariant for both c and kept forms, at every successful K10
closing, derives from one incoming store invariant. -/
theorem closing_kind_order {Cl : Type} (P : First.Close.Par)
    (s s' : First.Close.Rec) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64))) (ho : StoreOrder s.st)
    (h : (First.Close.kind (Cl := Cl) P).decide s rs cols = .ok s') :
    OrderForm s'.frame.rows.c ∧ ∀ k ∈ s'.frame.rows.kept.toList, OrderForm k.c := by
  obtain ⟨D, hD, rB, rE, rR, t, row, sum, eps, gamma, claim, hrounds,
    _, hrow, _, _, _, he⟩ := ProofFile.Honest.K10.YesFree.yes_left h
  obtain ⟨_, _, _, hg⟩ := ProofFile.Honest.K10.YesFree.baseData_some hD
  have hord := First.Shape.batch_order (storeOrder_runRows ho s.frame.group D.G hg) hrow
  rw [he]
  refine ⟨order_fixLow hord.1 gamma eps, ?_⟩
  intro k hk
  change k ∈ (row.kept.map _).toList at hk
  rw [Array.toList_map] at hk
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hk
  exact OnBytes.Slice.ProxRun.orderForm_scale (hord.2 old hold) _

/-- Simultaneous actual-kind attachment of the recipe and the coefficient-only
invariant.  Neither is defined by the shape of the newly closed c. -/
theorem closing_kind_certificate {Cl : Type} (P : First.Close.Par)
    (s s' : First.Close.Rec) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64))) (ho : StoreOrder s.st)
    (h : (First.Close.kind (Cl := Cl) P).decide s rs cols = .ok s') :
    ∃ p, storeClosing (stSh s.st) (formsOf s.st) s.frame.group P.k = some p ∧
      p.closed = some (shape s'.frame.rows.c) ∧ OrderForm s'.frame.rows.c ∧
      (∀ v, Own.formFits s'.frame.rows.c v =
        (p.closed.map (fun sh => formFitsS sh v)).getD false) ∧
      (∀ v, Own.formFits (s'.frame.rows.c.fixLow [zeroE]) v =
        (p.closed.map (fun sh => formFitsS (sh.fixLow 1) v)).getD false) := by
  obtain ⟨p, hp, hc⟩ := closing_kind_shape P s s' rs cols h
  have hord := (closing_kind_order P s s' rs cols ho h).1
  refine ⟨p, hp, hc, hord, ?_, ?_⟩
  · intro v
    rw [hc]
    exact formFits_eq hord v
  · intro v
    rw [hc]
    exact base_formFits_eq hord v

theorem send_certificate (codes : Codes) (s : OracleShape) (o : Nat)
    (seed : SampleSeed) (answer : Nat) (row : Row)
    (h : Send.form codes s o seed answer = some row) :
    formMadeS codes s o seed.z.length = some (rowMk row) ∧ OrderRow row := by
  have hm := shape_send_form codes s o seed answer
  rw [h] at hm
  exact ⟨hm.symm, send_order codes s o seed answer row h⟩

theorem door_certificate {X : Type} (R : ReqRows) (f : ReqFrame) (q : K9.Equation)
    (d : K9.St X) (out : Row × K9.St X) (h : K9.asRow R f q d = .ok out) :
    K9.Shape.eqMk R.layout f (d.st.rowBits · .main) (d.st.placeBits · .main)
      (q.terms.toList.map K9.Shape.termShOf) q.onMasks.size = some (rowMk out.1) ∧
      OrderRow out.1 :=
  ⟨K9.Shape.asRow_mk R f q d out h, door_asRow_order R f q d out h⟩

/-- Numeric draw COUNT suffices for a switch's entire ordered row-shape list.
The order proof covers the actual coefficients, and permits duplicate draws. -/
theorem switch_certificate (S : Statement) (old : SingleRows) (T : SwitchTarget) (g : Nat)
    (anew : Array Nat) (pos : Positions) (y : Array E) (rows : List Row)
    (hc : OrderForm old.c) (hk : ∀ k ∈ old.kept.toList, OrderForm k.c)
    (hs : ∀ o ∈ S.oracles.toList, ∀ r ∈ o.sampleRows.toList, OrderRow r)
    (h : switchRows S old T g anew pos y = some rows) :
    swRowsS (stSh S) (formsOf S) (singleSh old) T g anew pos.draws.size =
      some (rows.map rowMk) ∧ (∀ r ∈ rows, OrderRow r) := by
  have h' : Own.swRows S old T g anew pos y = some rows := h
  exact ⟨swRows_mk h', swRows_order S old T g anew pos y rows hc hk hs h'⟩

end FlashVerify.Lane.Prox.K12Shape
