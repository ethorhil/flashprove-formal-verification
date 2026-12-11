import FlashVerify.Lane.Layers.HA.Powers

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G7 `HidingWalk`: the hiding polynomial's coefficients `u` and `P` at the challenges

`MaskedSum.hidingAt (vars.zip r)` (K3, K5) and `Psc.hidingWalk` (K4, the same reading, G0
`tw_hidingAt`) walk the variables from the last one back: the last variable `(v, r)` gives the `d`
coefficients `1, r, …, r^(d-1)` and `P = psi(r)`; an earlier one, with `P'` of the later ones, gives
the `d - 1` coefficients `P'·r, P'·r², …, P'·r^(d-1)` and `P = P'·psi(r)` (`psi(r) = r` for a plain
variable, `1` at a point).

**Rows are recipes (HA-1 finding 5).** A row is not computed in the step that hears it: the step
keeps its recipe (G8 `RowRecipe`), and the coefficients are computed with these gadgets where the
claim is used. So the walk is cut into **one block per variable**, each a geometric run:

* **`Geo n`**: start `s`, ratio `r`, and the `n` members from `s·r` on as **hint cells** (as G6
  `Powers`): checked by `n` products (`MulAssert`, 3 degree-2 constraints each, no witness cell).
  Output: the `n + 1` members `s, s·r, …, s·r^n`. Sound with no assumption.
* **`WalkVar n`**: one variable's block with a general later `P'` (`pin`): `s = P'·r` (one `E3.Mul`,
  3 cells), then `Geo n` (`n = d - 2`). Output `P'·r^(t+1)` for `t ≤ d - 2`. For a plain variable the
  new `P` is the block's first member (no cell); at a point it is `P'`.
* A **unit** block (`P' = 1`: every later variable is a point, so all of K3, and K4's eq2 sums) is
  `Geo (d - 2)` at `s = r`: `d - 2` products. The last variable's block is the constant `1` then
  `Geo (d - 2)` at `s = r`.

Spec side: `walkM` (the walk in the field, on `(plain?, d, r)`), `tw_hidingAt_walk` (`hidingAt`
read in the field is `walkM`, **for mixed point and plain variables**), `walkM_points` (all points:
`P = 1`), and the block ties `unit_tie`, `unitVar_tie` (K3), `walkVar_tie` (general `P'`), `last_tie`.
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3
open FlashVerify.Round (tw tw_mul tw_one tw_zero)
open OnBytes (E zeroE oneE mulE)
open VerifiableInference.Desc.Part.MaskedSum (Var powersFrom psiAt hidingAt)

/-! ## 1. `Geo n`: a geometric run from hint cells -/

/-- The input: start, ratio, the members from `s·r` on (hints). -/
structure GeoIn (n : ℕ) (F : Type) where
  s : Ext F
  r : Ext F
  m : Vector (Ext F) n
deriving ProvableStruct

/-- The checks `m₀ = s·r`, `m_b = m_{b-1}·r`. -/
def geoChecks {n : ℕ} (s r : Var Ext (F P)) (m : Vector (Var Ext (F P)) n) : Vector (Var MulIn (F P)) n :=
  Vector.ofFn fun b => ⟨if h : b.val = 0 then s else m[b.val - 1]'(by omega), r, m[b]⟩

/-- The members `s, m₀, …, m_{n-1}`. -/
def geoMembers {n : ℕ} (s : Var Ext (F P)) (m : Vector (Var Ext (F P)) n) :
    Vector (Var Ext (F P)) (n + 1) :=
  Vector.ofFn fun b => if h0 : b.val = 0 then s else m[b.val - 1]'(by omega)

def geoMain (n : ℕ) (i : Var (GeoIn n) (F P)) : Circuit (F P) (Var (ProvableVector Ext (n + 1)) (F P)) := do
  Circuit.forEach (geoChecks i.s i.r i.m) fun c => MulAssert c
  return geoMembers i.s i.m

instance geoElaborated (n : ℕ) :
    ElaboratedCircuit (F P) (GeoIn n) (ProvableVector Ext (n + 1)) (geoMain n) := by
  elaborate_circuit

/-- **Member `t` is `s · r^t`.** -/
def geoSpec (n : ℕ) (s r : Ext (F P)) (o : Vector (Ext (F P)) (n + 1)) : Prop :=
  ∀ t (ht : t < n + 1), toE o[t] = toE s * toE r ^ t

/-- The hints are the run from `s·r` on. -/
def geoHints (n : ℕ) (i : GeoIn n (F P)) : Prop := ∀ b (hb : b < n), toE i.m[b] = toE i.s * toE i.r ^ (b + 1)

theorem eval_geoMembers {n : ℕ} (env : Environment (F P)) (s : Var Ext (F P))
    (m : Vector (Var Ext (F P)) n) (t : ℕ) (ht : t < n + 1) :
    toE (eval env (geoMembers s m) : Vector (Ext (F P)) (n + 1))[t] =
      if h0 : t = 0 then toE (ProvableStruct.eval env s)
        else toE (ProvableStruct.eval env (m[t - 1]'(by omega))) := by
  rw [eval_vector, Vector.getElem_map]
  simp only [geoMembers, Vector.getElem_ofFn]
  split_ifs with h0
  · rw [ProvableStruct.eval_eq_eval]
  · rw [ProvableStruct.eval_eq_eval]

/-- The value-level chain. -/
theorem chain_geo (S R : Cb.Gl.E) (M : ℕ → Cb.Gl.E) (n : ℕ)
    (h0 : 0 < n → M 0 = S * R) (hs : ∀ b, b + 1 < n → M (b + 1) = M b * R) :
    ∀ b, b < n → M b = S * R ^ (b + 1)
  | 0, hb => by rw [h0 hb]; ring
  | b + 1, hb => by rw [hs b hb, chain_geo S R M n h0 hs b (by omega)]; ring

/-- Hint `b` read in the field (0 past the end). -/
def geoHintM {n : ℕ} (env : Environment (F P)) (mv : Vector (Var Ext (F P)) n) (b : ℕ) : Cb.Gl.E :=
  if h : b < n then toE (ProvableStruct.eval env mv[b]) else 0

theorem eval_geoCheck {n : ℕ} (env : Environment (F P)) (sv rv : Var Ext (F P))
    (mv : Vector (Var Ext (F P)) n) (b : ℕ) (hb : b < n) :
    (ProvableStruct.eval env (geoChecks sv rv mv)[b] : MulIn (F P)) =
      ⟨ProvableStruct.eval env (if h : b = 0 then sv else mv[b - 1]'(by omega)),
        ProvableStruct.eval env rv, ProvableStruct.eval env mv[b]⟩ := by
  rw [eval_mulIn]
  simp only [geoChecks, Vector.getElem_ofFn, Fin.getElem_fin]

theorem geo_check_at {n : ℕ} (env : Environment (F P)) (sv rv : Var Ext (F P))
    (mv : Vector (Var Ext (F P)) n) (b : ℕ) (hb : b < n)
    (h : toE (ProvableStruct.eval env (geoChecks sv rv mv)[b]).c =
      toE (ProvableStruct.eval env (geoChecks sv rv mv)[b]).a *
        toE (ProvableStruct.eval env (geoChecks sv rv mv)[b]).b) :
    geoHintM env mv b = (if b = 0 then toE (ProvableStruct.eval env sv) else geoHintM env mv (b - 1)) *
      toE (ProvableStruct.eval env rv) := by
  rw [eval_geoCheck env sv rv mv b hb] at h
  change toE (ProvableStruct.eval env mv[b]) = _ * _ at h
  unfold geoHintM
  rw [dif_pos hb, h]
  congr 1
  by_cases h0 : b = 0
  · subst h0; simp
  · rw [if_neg h0, dif_neg h0, dif_pos (by omega)]

/-- **The checks make the members the run** (value level). -/
theorem geo_of_checks {n : ℕ} (env : Environment (F P)) (sv rv : Var Ext (F P))
    (mv : Vector (Var Ext (F P)) n)
    (h : ∀ i : Fin n, toE (ProvableStruct.eval env (geoChecks sv rv mv)[i.val]).c =
      toE (ProvableStruct.eval env (geoChecks sv rv mv)[i.val]).a *
        toE (ProvableStruct.eval env (geoChecks sv rv mv)[i.val]).b) :
    geoSpec n (ProvableStruct.eval env sv) (ProvableStruct.eval env rv) (eval env (geoMembers sv mv)) := by
  set S := toE (ProvableStruct.eval env sv)
  set R := toE (ProvableStruct.eval env rv)
  have hM := chain_geo S R (geoHintM env mv) n
    (fun hk => by have := geo_check_at env sv rv mv 0 hk (h ⟨0, hk⟩); simpa using this)
    (fun b hb => by
      have := geo_check_at env sv rv mv (b + 1) hb (h ⟨b + 1, hb⟩)
      simpa using this)
  intro t ht
  rw [eval_geoMembers env sv mv t ht]
  split_ifs with h0
  · subst h0; simp
  · have e := hM (t - 1) (by omega)
    unfold geoHintM at e
    rw [dif_pos (by omega)] at e
    rw [e, show t - 1 + 1 = t by omega]

theorem geo_soundness (n : ℕ) : GeneralFormalCircuit.Soundness (Input := GeoIn n)
    (Output := ProvableVector Ext (n + 1)) (F P) (geoMain n) (fun _ _ => True)
    (fun i o _ => geoSpec n i.s i.r o) := by
  intro i₀ env i_var i h_input _ h_holds
  simp only [geoMain, MulAssert, circuit_norm] at h_holds ⊢
  have hs : i.s = ProvableStruct.eval env i_var.s := by
    rw [← h_input]; simp only [circuit_norm, explicit_provable_type]
  have hr : i.r = ProvableStruct.eval env i_var.r := by
    rw [← h_input]; simp only [circuit_norm, explicit_provable_type]
  rw [hs, hr]
  exact geo_of_checks env i_var.s i_var.r i_var.m h_holds

/-- Hints that are the run make every check hold (value level). -/
theorem geo_checks_of_hints {n : ℕ} (env : Environment (F P)) (sv rv : Var Ext (F P))
    (mv : Vector (Var Ext (F P)) n)
    (h : ∀ b (hb : b < n), toE (ProvableStruct.eval env mv[b]) =
      toE (ProvableStruct.eval env sv) * toE (ProvableStruct.eval env rv) ^ (b + 1)) :
    ∀ i : Fin n, toE (ProvableStruct.eval env (geoChecks sv rv mv)[i.val]).c =
      toE (ProvableStruct.eval env (geoChecks sv rv mv)[i.val]).a *
        toE (ProvableStruct.eval env (geoChecks sv rv mv)[i.val]).b := by
  intro ⟨b, hb⟩
  show toE (ProvableStruct.eval env (geoChecks sv rv mv)[b]).c = _
  rw [eval_geoCheck env sv rv mv b hb]
  show toE (ProvableStruct.eval env mv[b]) = _ * _
  rw [h b hb]
  by_cases h0 : b = 0
  · subst h0; simp only [dif_pos]; ring
  · rw [dif_neg h0, h (b - 1) (by omega), show b - 1 + 1 = b by omega]; ring

theorem geo_completeness (n : ℕ) : GeneralFormalCircuit.Completeness (Input := GeoIn n)
    (Output := ProvableVector Ext (n + 1)) (F P) (geoMain n) (fun i _ _ => geoHints n i)
    (fun i o _ => geoSpec n i.s i.r o) := by
  intro i₀ env i_var _ i h_input h_ass
  have hs : i.s = ProvableStruct.eval env.toEnvironment i_var.s := by
    rw [← h_input]; simp only [circuit_norm, explicit_provable_type]
  have hr : i.r = ProvableStruct.eval env.toEnvironment i_var.r := by
    rw [← h_input]; simp only [circuit_norm, explicit_provable_type]
  have hmv : i.m = (eval env.toEnvironment i_var.m : Vector (Ext (F P)) n) := by
    rw [← h_input]; simp only [circuit_norm, explicit_provable_type]
  have hm : ∀ b (hb : b < n), i.m[b] = ProvableStruct.eval env.toEnvironment i_var.m[b] := by
    intro b hb
    rw [hmv, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  have hc := geo_checks_of_hints env.toEnvironment i_var.s i_var.r i_var.m (fun b hb => by
    rw [← hm b hb, ← hs, ← hr]; exact h_ass b hb)
  simp only [geoMain, MulAssert, circuit_norm]
  refine ⟨hc, ?_⟩
  rw [hs, hr]
  exact geo_of_checks env.toEnvironment i_var.s i_var.r i_var.m hc

/-- **G7 `Geo n`**: the run `s, s·r, …, s·r^n` from `n` hint cells checked by `n` products
(`3 n` degree-2 constraints, no witness cell). -/
def Geo (n : ℕ) : GeneralFormalCircuit (F P) (GeoIn n) (ProvableVector Ext (n + 1)) where
  main := geoMain n
  elaborated := geoElaborated n
  Spec i o _ := geoSpec n i.s i.r o
  ProverAssumptions i _ _ := geoHints n i
  ProverSpec i o _ := geoSpec n i.s i.r o
  soundness := geo_soundness n
  completeness := geo_completeness n

/-! ## 2. `WalkVar n`: one variable's block with a general `P'` -/

/-- The input: the later variables' `P'`, the challenge, the `n` hints `P'·r^(b+2)`. -/
structure WalkIn (n : ℕ) (F : Type) where
  pin : Ext F
  r : Ext F
  m : Vector (Ext F) n
deriving ProvableStruct

def walkMain (n : ℕ) (i : Var (WalkIn n) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext (n + 1)) (F P)) := do
  let s ← E3.Mul ⟨i.pin, i.r⟩
  Geo n ⟨s, i.r, i.m⟩

instance walkElaborated (n : ℕ) :
    ElaboratedCircuit (F P) (WalkIn n) (ProvableVector Ext (n + 1)) (walkMain n) := by
  elaborate_circuit

/-- **Member `t` is `P' · r^(t+1)`.** -/
def walkSpec (n : ℕ) (i : WalkIn n (F P)) (o : Vector (Ext (F P)) (n + 1)) : Prop :=
  ∀ t (ht : t < n + 1), toE o[t] = toE i.pin * toE i.r ^ (t + 1)

def walkHints (n : ℕ) (i : WalkIn n (F P)) : Prop :=
  ∀ b (hb : b < n), toE i.m[b] = toE i.pin * toE i.r ^ (b + 2)

theorem walk_soundness (n : ℕ) : GeneralFormalCircuit.Soundness (Input := WalkIn n)
    (Output := ProvableVector Ext (n + 1)) (F P) (walkMain n) (fun _ _ => True)
    (fun i o _ => walkSpec n i o) := by
  circuit_proof_start [walkMain, E3.Mul, mulSpec, Geo, geoSpec]
  obtain ⟨hs, hg⟩ := h_holds
  intro t ht
  show _ = toE ⟨input_pin_c0, input_pin_c1, input_pin_c2⟩ * toE ⟨input_r_c0, input_r_c1, input_r_c2⟩ ^ (t + 1)
  rw [hg t ht, hs]
  ring

theorem walk_completeness (n : ℕ) : GeneralFormalCircuit.Completeness (Input := WalkIn n)
    (Output := ProvableVector Ext (n + 1)) (F P) (walkMain n) (fun i _ _ => walkHints n i)
    (fun i o _ => walkSpec n i o) := by
  circuit_proof_start [walkMain, E3.Mul, mulSpec, Geo, geoSpec, geoHints]
  obtain ⟨hs, hg⟩ := h_env
  have hh : ∀ (b : ℕ) (hb : b < n), toE input_m[b] =
      toE ⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ *
        toE ⟨input_r_c0, input_r_c1, input_r_c2⟩ ^ (b + 1) := by
    intro b hb
    rw [h_assumptions b hb, hs]
    show _ = toE ⟨input_pin_c0, input_pin_c1, input_pin_c2⟩ * _ * _
    ring
  refine ⟨hh, fun t ht => ?_⟩
  show _ = toE ⟨input_pin_c0, input_pin_c1, input_pin_c2⟩ * toE ⟨input_r_c0, input_r_c1, input_r_c2⟩ ^ (t + 1)
  rw [hg hh t ht, hs]
  ring

/-- **G7 `WalkVar n`**: one variable's block `P'·r, …, P'·r^(n+1)` (`d = n + 2`): one `E3.Mul`
(3 cells) and `n` checked hints. -/
def WalkVar (n : ℕ) : GeneralFormalCircuit (F P) (WalkIn n) (ProvableVector Ext (n + 1)) where
  main := walkMain n
  elaborated := walkElaborated n
  Spec i o _ := walkSpec n i o
  ProverAssumptions i _ _ := walkHints n i
  ProverSpec i o _ := walkSpec n i o
  soundness := walk_soundness n
  completeness := walk_completeness n

/-! ## 3. The walk in the field -/

/-- `psi(r)` in the field: `r` for a plain variable, `1` at a point. -/
def psiM (pl : Bool) (r : Cb.Gl.E) : Cb.Gl.E := if pl then r else 1

/-- **The walk in the field**, on `(plain?, d, r)` per variable (rounds' order): the coefficients
`u` (by variable, then by degree) and `P`. -/
def walkM : List (Bool × ℕ × Cb.Gl.E) → List Cb.Gl.E × Cb.Gl.E
  | [] => ([], 1)
  | [(pl, d, r)] => ((List.range d).map (fun t => r ^ t), psiM pl r)
  | (pl, d, r) :: q :: rest =>
    ((List.range (d - 1)).map (fun t => (walkM (q :: rest)).2 * r ^ (t + 1)) ++ (walkM (q :: rest)).1,
      (walkM (q :: rest)).2 * psiM pl r)

/-- Whether a variable is summed plainly. -/
def isPlain : Var → Bool
  | .plain _ => true
  | .point _ _ => false

/-- A variable and its challenge, as the walk reads them. -/
def varM (x : Var × E) : Bool × ℕ × Cb.Gl.E := (isPlain x.1, x.1.d, tw x.2)

theorem tw_powersFrom_map (x : E) : ∀ (n : ℕ) (c : E),
    (powersFrom x n c).map tw = (List.range n).map (fun t => tw c * tw x ^ t)
  | 0, _ => rfl
  | n + 1, c => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show tw c :: (powersFrom x n (mulE c x)).map tw = _
    rw [tw_powersFrom_map x n (mulE c x)]
    refine congrArg₂ _ (by ring) ?_
    · apply List.map_congr_left
      intro t _
      simp only [Function.comp, tw_mul, pow_succ]
      ring

theorem tw_psiAt (v : Var) (r : E) : tw (psiAt v r) = psiM (isPlain v) (tw r) := by
  cases v with
  | plain d => rfl
  | point z d => exact tw_one

/-- **The hiding walk, read in the field, is `walkM`**, for any mix of plain and point variables
(`MaskedSum.hidingAt`; `Psc.hidingWalk` reads the same, G0 `tw_hidingAt`). -/
theorem tw_hidingAt_walk : ∀ (l : List (Var × E)),
    (hidingAt l).1.map tw = (walkM (l.map varM)).1 ∧ tw (hidingAt l).2 = (walkM (l.map varM)).2
  | [] => ⟨rfl, tw_one⟩
  | [(v, r)] => by
    refine ⟨?_, tw_psiAt v r⟩
    show (powersFrom r v.d oneE).map tw = (List.range v.d).map (fun t => tw r ^ t)
    rw [tw_powersFrom_map, tw_one]
    simp
  | (v, r) :: q :: rest => by
    obtain ⟨i1, i2⟩ := tw_hidingAt_walk (q :: rest)
    have e : ((v, r) :: q :: rest).map varM = varM (v, r) :: varM q :: rest.map varM := rfl
    rw [e]
    constructor
    · show (powersFrom r (v.d - 1) (mulE (hidingAt (q :: rest)).2 r) ++ (hidingAt (q :: rest)).1).map tw = _
      rw [List.map_append, i1, tw_powersFrom_map, tw_mul, i2]
      show _ = (List.range (v.d - 1)).map (fun t => (walkM ((q :: rest).map varM)).2 * tw r ^ (t + 1)) ++ _
      congr 1
      apply List.map_congr_left
      intro t _
      ring
    · show tw (mulE (hidingAt (q :: rest)).2 (psiAt v r)) = _
      rw [tw_mul, i2, tw_psiAt]
      rfl

/-- **All variables at points: `P = 1`** (all of K3; K4's eq2 sums). -/
theorem walkM_points : ∀ (l : List (Bool × ℕ × Cb.Gl.E)), (∀ x ∈ l, x.1 = false) → (walkM l).2 = 1
  | [], _ => rfl
  | [(pl, d, r)], h => by
    have : pl = false := h (pl, d, r) (by simp)
    simp [walkM, psiM, this]
  | (pl, d, r) :: q :: rest, h => by
    have hp : pl = false := h (pl, d, r) (by simp)
    show (walkM (q :: rest)).2 * psiM pl r = 1
    rw [walkM_points (q :: rest) (fun x hx => h x (by simp [hx])), hp]
    simp [psiM]

/-! ## 4. The blocks against the walk -/

/-- **A `Geo` block at `s = r` is a unit block**: member `t` is `r^(t+1)` (and the last variable's
block is `1` in front of it: `last_tie`). -/
theorem unit_tie {n : ℕ} {i : GeoIn n (F P)} {o : Vector (Ext (F P)) (n + 1)} (h : geoSpec n i.s i.r o)
    (hs : toE i.s = toE i.r) : ∀ t (ht : t < n + 1), toE o[t] = toE i.r ^ (t + 1) := by
  intro t ht
  rw [h t ht, hs, pow_succ]
  ring

/-- **A later variable's block** (`walkM`, `(pl, n + 2, r) :: q :: rest`): its `n + 1` coefficients are
`WalkVar`'s outputs at `pin` meaning `P'` of the later variables; a unit block where `P' = 1`. -/
theorem walkVar_tie {n : ℕ} {i : WalkIn n (F P)} {o : Vector (Ext (F P)) (n + 1)} (h : walkSpec n i o)
    (pl : Bool) (q : Bool × ℕ × Cb.Gl.E) (rest : List (Bool × ℕ × Cb.Gl.E))
    (hp : toE i.pin = (walkM (q :: rest)).2) :
    (walkM ((pl, n + 2, toE i.r) :: q :: rest)).1 = o.toList.map toE ++ (walkM (q :: rest)).1 ∧
      (walkM ((pl, n + 2, toE i.r) :: q :: rest)).2 = (if pl then toE o[0] else toE i.pin) := by
  constructor
  · show (List.range (n + 2 - 1)).map (fun t => (walkM (q :: rest)).2 * toE i.r ^ (t + 1)) ++ _ = _
    congr 1
    apply List.ext_getElem (by simp)
    intro t h1 h2
    simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList]
    rw [h t (by simpa using h2), hp]
  · show (walkM (q :: rest)).2 * psiM pl (toE i.r) = _
    cases pl
    · simp [psiM, hp]
    · simp only [psiM, if_true]
      rw [h 0 (by omega), hp, pow_one]

/-- **A later variable's unit block** (`P' = 1`, K3): `Geo` at `s = r`, no product for `P'`. -/
theorem unitVar_tie {n : ℕ} {i : GeoIn n (F P)} {o : Vector (Ext (F P)) (n + 1)} (h : geoSpec n i.s i.r o)
    (hs : toE i.s = toE i.r) (pl : Bool) (q : Bool × ℕ × Cb.Gl.E) (rest : List (Bool × ℕ × Cb.Gl.E))
    (hp : (walkM (q :: rest)).2 = 1) :
    (walkM ((pl, n + 2, toE i.r) :: q :: rest)).1 = o.toList.map toE ++ (walkM (q :: rest)).1 ∧
      (walkM ((pl, n + 2, toE i.r) :: q :: rest)).2 = psiM pl (toE i.r) := by
  constructor
  · show (List.range (n + 2 - 1)).map (fun t => (walkM (q :: rest)).2 * toE i.r ^ (t + 1)) ++ _ = _
    congr 1
    apply List.ext_getElem (by simp)
    intro t h1 h2
    simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList]
    rw [unit_tie h hs t (by simpa using h2), hp, one_mul]
  · show (walkM (q :: rest)).2 * psiM pl (toE i.r) = _
    rw [hp, one_mul]

/-- **The last variable's block** (`walkM [(pl, n + 2, r)]`): `1`, then a unit block. -/
theorem last_tie {n : ℕ} {i : GeoIn n (F P)} {o : Vector (Ext (F P)) (n + 1)} (h : geoSpec n i.s i.r o)
    (hs : toE i.s = toE i.r) (pl : Bool) :
    (walkM [(pl, n + 2, toE i.r)]).1 = 1 :: o.toList.map toE ∧
      (walkM [(pl, n + 2, toE i.r)]).2 = psiM pl (toE i.r) := by
  refine ⟨?_, rfl⟩
  show (List.range (n + 2)).map (fun t => toE i.r ^ t) = _
  rw [List.range_succ_eq_map, List.map_cons, pow_zero]
  congr 1
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList]
  rw [unit_tie h hs t (by simpa using h2)]

end FlashVerify.Lane.Layers.HA
