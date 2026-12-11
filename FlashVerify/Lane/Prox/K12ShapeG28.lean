import FlashVerify.Lane.Prox.K12ShapeProducers

/-! G28's form guard, separated from the K10 closing-kind attachment so
shape-only clients need not import K10.Honest.AtMakes. The theorem names
and statements previously in K12ShapeClosing are unchanged. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm OrderRow)
open VerifiableInference.Desc.First.Shape
open VerifiableInference.Desc.Ground.Sh (stSh grpSh)

def g28 (S : Statement) (G : Group) (row : Row) : Bool :=
  row.forms.all fun f => Own.placeFits S G f.oracle .main (S.tableBits f.oracle .main) 0 &&
    Own.formFits f.c (S.tableBits f.oracle .main)

def g28S (a : Ground.Sh.StSh) (G : Ground.Sh.GrpSh) (row : RowMk) : Bool :=
  row.forms.all fun f =>
    Ground.Sh.placeFitsS a G f.oracle .main (Ground.Sh.tableBitsS a f.oracle .main) 0 &&
      formFitsS f.c (Ground.Sh.tableBitsS a f.oracle .main)

theorem all_congr_mem {A : Type} (xs : List A) (p q : A → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem g28_eq (S : Statement) (G : Group) (row : Row) (ho : OrderRow row) :
    g28 S G row = g28S (stSh S) (grpSh G) (rowMk row) := by
  unfold g28 g28S rowMk
  dsimp only
  rw [List.all_map, ← Array.all_toList]
  apply all_congr_mem
  intro f hf
  dsimp only [Function.comp_apply, mainMk]
  rw [Ground.Sh.tableBitsS_eq, Ground.Sh.placeFitsS_eq, formFits_eq (ho.2 f hf)]

theorem switch_g28 (S : Statement) (old : SingleRows) (T : SwitchTarget) (g : Nat)
    (anew : Array Nat) (pos : Positions) (y : Array E) (rows : List Row) (G : Group)
    (hc : OrderForm old.c) (hk : ∀ k ∈ old.kept.toList, OrderForm k.c)
    (hs : ∀ o ∈ S.oracles.toList, ∀ r ∈ o.sampleRows.toList, OrderRow r)
    (h : Own.swRows S old T g anew pos y = some rows) :
    (rows.map fun row => g28 S G row) =
      (rows.map rowMk).map (g28S (stSh S) (grpSh G)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  exact g28_eq S G r (swRows_order S old T g anew pos y rows hc hk hs h r hr)

end FlashVerify.Lane.Prox.K12Shape
