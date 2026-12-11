import FlashVerify.Round.Psc
import OnBytes.Model.Merge
import Alg.Mle

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11-D, value level: the remainder `wsEpsT` as one flat product

`wsEpsT lay c rm` (OnBytes/Model/Weights.lean) is a fold over the unit's index groups, each group's
value on its column bits, times `1 − X` for the column bits no group takes. Read in the field
(`tw`), it is **one product** over three plan lists of the unit (`tw_wsEpsT`):

* `aGroups u`: the groups of class 'A' whose index went to the columns: their value is a dot
  product with an equality table (`wsDot R AV (eqTab …)`, token-derived data: the premise `ADot`
  of `K11Merge.lean`);
* `ePairs u`: for each group of class 'E', one `eq1(pt, X)` per taken bit (`wsEq1`);
* `tailBits lk u`: the free column bits, `1 − X = eq1(0, X)`.

The lists are plan data (the layout's unit), so the circuit has a fixed shape per unit.
-/

namespace FlashVerify.Lane.Head.K11Merge

open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_zero tw_one)
open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (WsLay WsClaim WsUnit WsGrp WsFac wsEpsT wsEq1)

theorem tw_foldl_mul {α : Type} (f : α → E) : ∀ (l : List α) (a : E),
    tw (l.foldl (fun p y => mulE p (f y)) a) = tw a * (l.map fun y => tw (f y)).prod
  | [], a => by simp
  | y :: l, a => by
    rw [List.foldl_cons, tw_foldl_mul f l, tw_mul, List.map_cons, List.prod_cons, mul_assoc]

theorem tw_wsEq1 (p x : E) : tw (wsEq1 p x) = Alg.eq1 (tw p) (tw x) := by
  simp only [wsEq1, Alg.eq1, tw_add, tw_mul, tw_sub, tw_one]

theorem eq1_zero (y : Cb.Gl.E) : Alg.eq1 0 y = 1 - y := by
  simp [Alg.eq1]

/-! ## One group -/

/-- A group's 'A' part: its column value if it is of class 'A' and taken, else 1. -/
def aPart (x : WsFac) (g : WsGrp) (X : ℕ → E) : Cb.Gl.E :=
  if (g.cls != 'E' && g.aTaken) = true then tw (x.onColumns g X) else 1

/-- A group's 'E' pairs: (pt index, column bit), one per taken bit. -/
def ePairsG (g : WsGrp) : List (ℕ × ℕ) :=
  if g.cls == 'E' then (List.range g.t).map fun i => (g.z - 1 - g.takenAt i, g.cb0 + i) else []

theorem tw_onColumns (x : WsFac) (g : WsGrp) (X : ℕ → E) :
    tw (x.onColumns g X) = aPart x g X *
      ((ePairsG g).map fun q => Alg.eq1 (tw (x.pt.getD q.1 zeroE)) (tw (X q.2))).prod := by
  unfold aPart ePairsG
  by_cases h : g.cls == 'E'
  · have hc : g.cls = 'E' := by simpa using h
    have h' : (g.cls != 'E' && g.aTaken) = false := by simp [hc]
    rw [if_pos h, h', if_neg (by simp), one_mul, WsFac.onColumns, if_pos h, tw_foldl_mul, tw_one,
      one_mul, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    exact tw_wsEq1 _ _
  · have hc : g.cls ≠ 'E' := by simpa using h
    rw [if_neg h, List.map_nil, List.prod_nil, mul_one]
    by_cases ha : g.aTaken = true
    · rw [if_pos (by simp [hc, ha])]
    · rw [if_neg (by simp [ha]), WsFac.onColumns, if_neg h, if_neg ha, tw_one]

/-! ## The unit's flat plan -/

/-- The factors (by index) of class 'A' that are taken. -/
def aGroups (u : WsUnit) : List ℕ :=
  (List.range u.g.length).filter fun gi =>
    ((u.g.getD gi default).cls != 'E' && (u.g.getD gi default).aTaken)

/-- The 'E' pairs of the unit: (factor index, pt index, column bit). -/
def ePairs (u : WsUnit) : List (ℕ × ℕ × ℕ) :=
  (List.range u.g.length).flatMap fun gi => (ePairsG (u.g.getD gi default)).map fun q => (gi, q.1, q.2)

/-- The free column bits. -/
def tailBits (lk : ℕ) (u : WsUnit) : List ℕ := (List.range (lk - u.ncb)).map (u.ncb + ·)

/-- Column bit `b`'s coordinate: `rm[lk − 1 − b]`. -/
def xOf (lk : ℕ) (rm : Array E) (b : ℕ) : E := rm.getD (lk - 1 - b) zeroE

theorem zip_map_range {α β γ : Type} (f : α × β → γ) (d1 : α) (d2 : β) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (l1.zip l2).map f = (List.range l1.length).map fun i => f (l1.getD i d1, l2.getD i d2)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    rw [List.zip_cons_cons, List.map_cons, zip_map_range f d1 d2 l1 l2 (by simpa using h),
      List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rfl

theorem prod_ite_filter {α : Type} (p : α → Bool) (x : α → Cb.Gl.E) : ∀ l : List α,
    (l.map fun i => if p i = true then x i else 1).prod = ((l.filter p).map x).prod
  | [] => by simp
  | i :: l => by
    rw [List.map_cons, List.prod_cons, prod_ite_filter p x l, List.filter_cons]
    by_cases h : p i = true
    · rw [if_pos h, if_pos h, List.map_cons, List.prod_cons]
    · rw [if_neg h, if_neg h, one_mul]

theorem prod_flatMap {α β : Type} (f : α → List β) (x : β → Cb.Gl.E) : ∀ l : List α,
    ((l.flatMap f).map x).prod = (l.map fun a => ((f a).map x).prod).prod
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, prod_flatMap f x l, List.map_cons,
      List.prod_cons]

/-- **`wsEpsT` in the field is one flat product** over the unit's plan lists: the taken 'A'
groups' column values, the 'E' pairs' `eq1(pt, X)` and the free bits' `eq1(0, X) = 1 − X`. -/
theorem tw_wsEpsT (lay : WsLay) (c : WsClaim) (rm : Array E) (u : WsUnit)
    (hu : lay.U[c.ui]? = some u) (hl : c.f.length = u.g.length) :
    tw (wsEpsT lay c rm) =
      ((aGroups u).map fun gi =>
          tw ((c.f.getD gi default).onColumns (u.g.getD gi default) (xOf lay.lk rm))).prod *
        ((ePairs u).map fun q => Alg.eq1 (tw ((c.f.getD q.1 default).pt.getD q.2.1 zeroE))
          (tw (xOf lay.lk rm q.2.2))).prod *
        ((tailBits lay.lk u).map fun b => Alg.eq1 0 (tw (xOf lay.lk rm b))).prod := by
  unfold wsEpsT
  rw [hu]
  simp only
  rw [tw_foldl_mul (fun i => subE oneE (rm.getD (lay.lk - 1 - (u.ncb + i)) zeroE)),
    tw_foldl_mul (fun y : WsFac × WsGrp => y.1.onColumns y.2 fun b => rm.getD (lay.lk - 1 - b) zeroE),
    tw_one, one_mul, zip_map_range _ default default c.f u.g hl, hl]
  have hsplit : ((List.range u.g.length).map fun i =>
      tw ((c.f.getD i default).onColumns (u.g.getD i default) (xOf lay.lk rm))) =
      (List.range u.g.length).map fun i =>
        aPart (c.f.getD i default) (u.g.getD i default) (xOf lay.lk rm) *
          ((ePairsG (u.g.getD i default)).map fun q =>
            Alg.eq1 (tw ((c.f.getD i default).pt.getD q.1 zeroE)) (tw (xOf lay.lk rm q.2))).prod :=
    List.map_congr_left fun i _ => tw_onColumns _ _ _
  have hA : ((List.range u.g.length).map fun i =>
      aPart (c.f.getD i default) (u.g.getD i default) (xOf lay.lk rm)).prod =
      ((aGroups u).map fun gi =>
        tw ((c.f.getD gi default).onColumns (u.g.getD gi default) (xOf lay.lk rm))).prod := by
    rw [aGroups, ← prod_ite_filter]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    rfl
  have hE : ((List.range u.g.length).map fun i =>
      ((ePairsG (u.g.getD i default)).map fun q =>
        Alg.eq1 (tw ((c.f.getD i default).pt.getD q.1 zeroE)) (tw (xOf lay.lk rm q.2))).prod).prod =
      ((ePairs u).map fun q => Alg.eq1 (tw ((c.f.getD q.1 default).pt.getD q.2.1 zeroE))
        (tw (xOf lay.lk rm q.2.2))).prod := by
    rw [ePairs, prod_flatMap]
    apply congrArg List.prod
    apply List.map_congr_left
    intro gi _
    rw [List.map_map]
    rfl
  have hT : ((List.range (lay.lk - u.ncb)).map fun i =>
      tw (subE oneE (rm.getD (lay.lk - 1 - (u.ncb + i)) zeroE))).prod =
      ((tailBits lay.lk u).map fun b => Alg.eq1 0 (tw (xOf lay.lk rm b))).prod := by
    rw [tailBits, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, eq1_zero, tw_sub, tw_one, xOf]
  have hX : ((List.range u.g.length).map fun i => tw ((c.f.getD i default).onColumns
      (u.g.getD i default) fun b => rm.getD (lay.lk - 1 - b) zeroE)) =
      ((List.range u.g.length).map fun i =>
        tw ((c.f.getD i default).onColumns (u.g.getD i default) (xOf lay.lk rm))) := rfl
  rw [hX, hsplit, List.prod_map_mul, hA, hE, hT]

end FlashVerify.Lane.Head.K11Merge
