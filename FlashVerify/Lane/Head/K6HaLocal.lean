import FlashVerify.Lane.Head.K11HaLocal
import FlashVerify.Pilot.K3Rounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K6-D: local HA-1 gadgets (generic in the sizes, no K6 import)

For HA-1 to lift (Layers lane). Same namespace as K11-D's `K11HaLocal` (`HaLocal`), new names only.

* **Point rounds `PointRounds n`**: `n` rounds of the shared gadget `Round.PscRound 2 0` (degree 2,
  summed at a point coordinate `z`: `MaskedSum.Var.point z 3`, moment cells `1, z, z`), chained in one
  circuit by a fold (12 cells per round). Each round's `z` is a cell of the round's input (a drawn
  element, a coordinate read from the record, or a constant such as 1/2). `point_soundness`;
  `point_tie`: it is the fold `MaskedSum.after` over `Var.point z 3` variables, read in the field.
* `after_tail`/**`sum_tie`**: a whole masked sumcheck of `HeadParts.heardBy` (point variables, then
  `Y` at 0 of degree 3) read in the field is `EndRound 2` after `PointRounds` after `Begin`.
* `cE`: a constant element as three constant cells (`toE_cE`).

The begin (G4) and the closing round (G5) are K11-D's `Begin`, `EndRound`.
-/

namespace FlashVerify.Lane.Head.HaLocal

open FlashVerify.E3
open FlashVerify.Round
open OnBytes (E)
open VerifiableInference.Desc.Part.MaskedSum (Var complete after valueAt)

/-! ## Constant cells -/

/-- A constant element of E as three constant cells. -/
def cE (x : Cb.Gl.E) : Var Ext (F P) := ⟨.const x.c0, .const x.c1, .const x.c2⟩

theorem toE_cE (env : Environment (F P)) (x : Cb.Gl.E) : toE (eval env (cE x)) = x := by
  simp only [cE, circuit_norm, explicit_provable_type, toE]

/-! ## Point rounds -/

/-- One point round's cells: the two sent coefficients, the challenge, the point's coordinate. -/
structure PRndC (F : Type) where
  sent : Vector (Ext F) 2
  r : Ext F
  z : Ext F
deriving ProvableStruct

/-- The chain's input: the running claim before the first round, the rounds. -/
structure PChainIn (n : ℕ) (F : Type) where
  claim : Ext F
  rs : Vector (PRndC F) n
deriving ProvableStruct

/-- The moments of `Var.point z 3` (`K3.momOf`): `1, z, z`. -/
def momP (z : Var Ext (F P)) : Var (ProvableVector Ext 3) (F P) := #v[⟨1, 0, 0⟩, z, z]

/-- A point round in the field: `roundM 0 [1, z, z]`. -/
def roundZ (s : List Cb.Gl.E) (c r z : Cb.Gl.E) : Cb.Gl.E := roundM 0 [1, z, z] s c r

/-- The rounds in the field, in order: (sent, challenge, coordinate). -/
def pointM (rs : List (List Cb.Gl.E × Cb.Gl.E × Cb.Gl.E)) (c : Cb.Gl.E) : Cb.Gl.E :=
  rs.foldl (fun c x => roundZ x.1 c x.2.1 x.2.2) c

/-- What round `k`'s cells mean. -/
def prndM (x : PRndC (F P)) : List Cb.Gl.E × Cb.Gl.E × Cb.Gl.E :=
  (x.sent.toList.map toE, toE x.r, toE x.z)

/-- What the rounds' cells mean. -/
def prndsM {n : ℕ} (v : Vector (PRndC (F P)) n) : List (List Cb.Gl.E × Cb.Gl.E × Cb.Gl.E) :=
  v.toList.map prndM

/-- The chain's spec. -/
def pchainSpec (n : ℕ) (i : PChainIn n (F P)) (o : Ext (F P)) : Prop :=
  toE o = pointM (prndsM i.rs) (toE i.claim)

instance : Inhabited (PRndC (Expression (F P))) := ⟨⟨#v[zeroV, zeroV], zeroV, zeroV⟩⟩

/-- **The point rounds**: a fold of `PscRound 2 0` over the rounds, from the claim. -/
def pointMain (n : ℕ) [NeZero n] (i : Var (PChainIn n) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  .foldl i.rs i.claim fun c rd => PscRound 2 0 (by norm_num) ⟨c, rd.sent, momP rd.z, rd.r⟩

instance pointElaborated (n : ℕ) [NeZero n] :
    ElaboratedCircuit (F P) (PChainIn n) Ext (pointMain n) := by
  elaborate_circuit

theorem eval_momP (env : Environment (F P)) (z : Var Ext (F P)) :
    (eval env (momP z)).toList.map toE = [1, toE (eval env z), toE (eval env z)] := by
  rw [eval_vector]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map]
  have hk : k < 3 := by simpa using h1
  interval_cases k
  · simp only [momP, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero]
    apply Code.Cubic.ext <;> simp [toE, circuit_norm, explicit_provable_type]
  · simp only [momP, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
      List.getElem_cons_zero]
  · simp only [momP, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
      List.getElem_cons_zero]

theorem pointM_take (l : List (List Cb.Gl.E × Cb.Gl.E × Cb.Gl.E)) (c : Cb.Gl.E) (i : ℕ)
    (hi : i < l.length) :
    pointM (l.take (i + 1)) c = roundZ (l[i]).1 (pointM (l.take i) c) (l[i]).2.1 (l[i]).2.2 := by
  unfold pointM
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

theorem point_soundness (n : ℕ) [NeZero n] :
    Soundness (F P) (pointMain n) (fun _ => True) (pchainSpec n) := by
  circuit_proof_start [pointMain, PscRound, roundSpec]
  obtain ⟨hc, hrs⟩ := h_input
  subst hrs
  obtain ⟨h0, hs⟩ := h_holds
  have hn := NeZero.pos n
  rw [if_pos hn]
  simp only [show (0 : ℕ) < 3 by norm_num, if_true] at h0 hs
  have hlen : (prndsM (eval env input_var_rs)).length = n := by simp [prndsM]
  have hR : ∀ k (hk : k < n), prndM (ProvableStruct.eval env input_var_rs[k]) =
      (prndsM (eval env input_var_rs))[k]'(by rw [hlen]; exact hk) := by
    intro k hk
    simp only [prndsM, List.getElem_map, Vector.getElem_toList]
    rw [← getElem_eval_vector env input_var_rs k hk, ProvableStruct.eval_eq_eval]
  have hZ : ∀ k (hk : k < n), (eval env (momP input_var_rs[k].z)).toList.map toE =
      [1, (prndsM (eval env input_var_rs))[k]'(by rw [hlen]; exact hk) |>.2.2,
        (prndsM (eval env input_var_rs))[k]'(by rw [hlen]; exact hk) |>.2.2] := by
    intro k hk
    rw [eval_momP, ← hR k hk]
    simp only [prndM, ProvableStruct.eval_eq_eval]
    rw [← ProvableStruct.eval_eq_eval]
    rfl
  have hcong : ∀ X Y : ℕ, X = Y → toE (ProvableStruct.eval env (cellAt X)) =
      toE (ProvableStruct.eval env (cellAt Y)) := by
    rintro X Y rfl; rfl
  have key : ∀ k (hk : k < n), toE (ProvableStruct.eval env
      (cellAt (i₀ + k * (3 + 3 * 3) + 3 + (3 - 1) * 3))) =
      pointM ((prndsM (eval env input_var_rs)).take (k + 1))
        (toE ⟨input_claim_c0, input_claim_c1, input_claim_c2⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [hcong _ (i₀ + 3 + (3 - 1) * 3) (by omega)]
      refine Eq.trans h0 ?_
      rw [hZ 0 hk, pointM_take _ _ 0 (by rw [hlen]; exact hk), List.take_zero, ← hR 0 hk]
      rfl
    | succ k ih =>
      intro hk
      refine Eq.trans (hs k hk) ?_
      rw [hZ (k + 1) hk, pointM_take _ _ (k + 1) (by rw [hlen]; exact hk), ← hR (k + 1) hk]
      show roundZ _ _ _ _ = _
      rw [← ih (by omega)]
      rfl
  unfold pchainSpec
  show toE (ProvableStruct.eval env (cellAt (i₀ + (n - 1) * (3 + 3 * 3) + 3 + 2 * 3))) = _
  rw [hcong _ (i₀ + (n - 1) * (3 + 3 * 3) + 3 + (3 - 1) * 3) (by omega), key (n - 1) (by omega),
    show n - 1 + 1 = n by omega, List.take_of_length_le (by rw [hlen])]

theorem point_completeness (n : ℕ) [NeZero n] :
    Completeness (F P) (pointMain n) (fun _ => True) := by
  circuit_proof_start [pointMain, PscRound]

/-- **The point rounds** (`n ≥ 1`): `n` rounds of `PscRound 2 0` at moments `1, z, z`, 12 cells each. -/
def PointRounds (n : ℕ) [NeZero n] : FormalCircuit (F P) (PChainIn n) Ext where
  main := pointMain n
  Spec := pchainSpec n
  soundness := point_soundness n
  completeness := point_completeness n

/-! ## Against upstream's `MaskedSum` -/

theorem after_cons (v : Var) (vs : List Var) (s : List E) (r : E) (rs : List (List E × E)) (c : E) :
    after (v :: vs) ((s, r) :: rs) c = after vs rs (valueAt (complete v s c) r) := rfl

theorem pointM_cons (x : List Cb.Gl.E × Cb.Gl.E × Cb.Gl.E) (l : List (List Cb.Gl.E × Cb.Gl.E × Cb.Gl.E))
    (c : Cb.Gl.E) : pointM (x :: l) c = pointM l (roundZ x.1 c x.2.1 x.2.2) := rfl

theorem momOf_point (z : E) (d : ℕ) :
    FlashVerify.Pilot.K3.momOf (Var.point z d) (2 + 1) = [1, tw z, tw z] := by
  simp [FlashVerify.Pilot.K3.momOf]

theorem fixedOf_point (z : E) (d : ℕ) : FlashVerify.Pilot.K3.fixedOf (Var.point z d) = 0 := rfl

/-- One point round against upstream. -/
theorem point_round (z : E) (s : List E) (c r : E) (h2 : s.length = 2) :
    tw (valueAt (complete (Var.point z 3) s c) r) = roundZ (s.map tw) (tw c) (tw r) (tw z) := by
  rw [FlashVerify.Pilot.K3.masked_round _ _ _ _ (by intro h; rw [h] at h2; simp at h2), h2,
    momOf_point, fixedOf_point]
  unfold roundZ
  rfl

/-- **The point rounds against upstream**: the fold `MaskedSum.after` over `Var.point z 3`
variables (two sent coefficients a round), read in the field, is `pointM`. -/
theorem point_tie : ∀ (zs : List E) (rs : List (List E × E)) (c : E), rs.length = zs.length →
    (∀ x ∈ rs, x.1.length = 2) →
    tw (after (zs.map (Var.point · 3)) rs c) =
      pointM ((rs.zip zs).map fun x => (x.1.1.map tw, tw x.1.2, tw x.2)) (tw c)
  | [], [], c, _, _ => rfl
  | z :: zs, (s, r) :: rs, c, hl, hs => by
    have h2 : s.length = 2 := hs (s, r) (by simp)
    rw [List.map_cons, after_cons, point_tie zs rs _ (by simpa using hl)
      (fun x hx => hs x (by simp [hx])), point_round z s c r h2, List.zip_cons_cons, List.map_cons,
      pointM_cons]
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

/-- The fold with one more variable behind. -/
theorem after_tail : ∀ (vs : List Var) (rs : List (List E × E)) (v : Var) (x : List E × E) (c : E),
    rs.length = vs.length →
    after (vs ++ [v]) (rs ++ [x]) c = valueAt (complete v x.1 (after vs rs c)) x.2
  | [], [], _, _, _, _ => rfl
  | w :: vs, (s, r) :: rs, v, x, c, hl => by
    show after (vs ++ [v]) (rs ++ [x]) (valueAt (complete w s c) r) = _
    rw [after_tail vs rs v x _ (by simpa using hl)]
    rfl
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl

/-- **A whole masked sumcheck of `heardBy`, read in the field**: point variables `zs`, then `Y`
(`Var.point 0 3`), from `mu + eps · T`, is the closing round `roundM 0 [1, 0, 0]` after the point
rounds after the begin. -/
theorem sum_tie (zs : List E) (rs : List (List E × E)) (y : List E) (beta mu eps T : E)
    (hl : rs.length = zs.length) (hs : ∀ x ∈ rs, x.1.length = 2) (hy : y.length = 2) :
    tw (after (zs.map (Var.point · 3) ++ [Var.point OnBytes.zeroE 3]) (rs ++ [(y, beta)])
        (OnBytes.addE mu (OnBytes.mulE eps T))) =
      roundM 0 (1 :: List.replicate 2 0) (y.map tw)
        (pointM ((rs.zip zs).map fun x => (x.1.1.map tw, tw x.1.2, tw x.2))
          (tw mu + tw eps * tw T)) (tw beta) := by
  rw [after_tail _ _ _ _ _ (by simpa using hl)]
  show tw (valueAt (complete (Var.point OnBytes.zeroE 3) y
    (after (zs.map (Var.point · 3)) rs (OnBytes.addE mu (OnBytes.mulE eps T)))) beta) = _
  rw [FlashVerify.Pilot.K3.masked_round _ _ _ _ (by intro h; rw [h] at hy; simp at hy), hy,
    point_tie zs rs _ hl hs, tw_add, tw_mul]
  show roundM 0 (1 :: List.replicate 2 (tw OnBytes.zeroE)) _ _ _ = _
  rw [tw_zero]

/-! ## A whole masked sumcheck: `PointSum n` -/

/-- A whole masked sumcheck's input: the begin's cells (`mu`, `eps`, the target `T`), the `n`
rounds, their point coordinates, Y's two coefficients and beta. -/
structure PSumIn (n : ℕ) (F : Type) where
  b : Triple F
  rs : Vector (RndC F) n
  zs : Vector (Ext F) n
  y : Vector (Ext F) 2
  beta : Ext F
deriving ProvableStruct

/-- The rounds with their coordinates, as point-round cells (no new cell). -/
def zipP {n : ℕ} (rs : Vector (RndC (Expression (F P))) n) (zs : Vector (Ext (Expression (F P))) n) :
    Vector (PRndC (Expression (F P))) n :=
  Vector.zipWith (fun r z => (⟨r.sent, r.r, z⟩ : PRndC (Expression (F P)))) rs zs

/-- What the rounds and coordinates mean. -/
def zipM {n : ℕ} (rs : Vector (RndC (F P)) n) (zs : Vector (Ext (F P)) n) :
    List (List Cb.Gl.E × Cb.Gl.E × Cb.Gl.E) :=
  (rs.toList.zip zs.toList).map fun x => (x.1.sent.toList.map toE, toE x.1.r, toE x.2)

/-- **A whole masked sumcheck** of `HeadParts.heardBy`: `Begin`, `PointRounds n`, `EndRound 2`. -/
def psumMain (n : ℕ) [NeZero n] (i : Var (PSumIn n) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let c0 ← Begin i.b
  let cR ← PointRounds n ⟨c0, zipP i.rs i.zs⟩
  EndRound 2 ⟨cR, i.y, i.beta⟩

instance psumElaborated (n : ℕ) [NeZero n] : ElaboratedCircuit (F P) (PSumIn n) Ext (psumMain n) := by
  elaborate_circuit

/-- The sumcheck's spec: the closing round after the point rounds after `mu + eps · T`. -/
def psumSpec (n : ℕ) (i : PSumIn n (F P)) (o : Ext (F P)) : Prop :=
  toE o = roundM 0 (1 :: List.replicate 2 0) (i.y.toList.map toE)
    (pointM (zipM i.rs i.zs) (toE i.b.a + toE i.b.s * toE i.b.x)) (toE i.beta)

theorem zipWith_map_zip {α β γ δ : Type} (f : α → β → γ) (g : γ → δ) :
    ∀ (a : List α) (b : List β), (List.zipWith f a b).map g = (a.zip b).map fun x => g (f x.1 x.2)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: a, y :: b => by
    simp only [List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons]
    rw [zipWith_map_zip f g a b]

theorem eval_zipP (env : Environment (F P)) {n : ℕ} (rs : Vector (RndC (Expression (F P))) n)
    (zs : Vector (Ext (Expression (F P))) n) :
    prndsM (eval env (zipP rs zs : Var (ProvableVector PRndC n) (F P))) =
      zipM (eval env (rs : Var (ProvableVector RndC n) (F P)))
        (eval env (zs : Var (ProvableVector Ext n) (F P))) := by
  rw [eval_vector, eval_vector, eval_vector]
  unfold prndsM zipM zipP
  rw [Vector.toList_map, Vector.toList_zipWith, List.map_map, zipWith_map_zip, Vector.toList_map,
    Vector.toList_map, List.zip_map, List.map_map]
  apply List.map_congr_left
  intro x _
  obtain ⟨⟨s1, r1⟩, z1⟩ := x
  simp only [Function.comp_apply, Prod.map]
  rw [ProvableStruct.eval_eq_eval (α := PRndC), ProvableStruct.eval_eq_eval (α := RndC)]
  rfl

/-- Three cells read off the environment. -/
theorem eval_cell (env : Environment (F P)) (X : ℕ) :
    ProvableStruct.eval env ({ c0 := var ⟨X⟩, c1 := var ⟨X + 1⟩, c2 := var ⟨X + 1 + 1⟩ } :
      Ext (Expression (F P))) = { c0 := env.get X, c1 := env.get (X + 1), c2 := env.get (X + 1 + 1) } := by
  simp [circuit_norm, explicit_provable_type]

theorem psum_soundness (n : ℕ) [NeZero n] :
    Soundness (F P) (psumMain n) (fun _ => True) (psumSpec n) := by
  circuit_proof_start [psumMain, Begin, PointRounds, EndRound, MAdd]
  obtain ⟨hB, hP, hE⟩ := h_holds
  obtain ⟨-, hrs, hzs, -, -⟩ := h_input
  have hn : 0 < n := NeZero.pos n
  rw [if_pos hn] at hP hE
  rw [if_pos (by norm_num : (0 : ℕ) < 3)] at hE
  unfold psumSpec
  unfold endSpec at hE
  unfold pchainSpec at hP
  unfold maddSpec at hB
  rw [eval_zipP, hrs, hzs] at hP
  rw [hP, hB, eval_cell, show (3 - 1) * 3 = 2 * 3 from rfl] at hE
  exact hE

theorem psum_completeness (n : ℕ) [NeZero n] :
    Completeness (F P) (psumMain n) (fun _ => True) := by
  circuit_proof_start [psumMain, Begin, PointRounds, EndRound, MAdd]

/-- **A whole masked sumcheck** (`n ≥ 1` point rounds): `3 + 12 n + 12` cells. -/
def PointSum (n : ℕ) [NeZero n] : FormalCircuit (F P) (PSumIn n) Ext where
  main := psumMain n
  Spec := psumSpec n
  soundness := psum_soundness n
  completeness := psum_completeness n

end FlashVerify.Lane.Head.HaLocal
