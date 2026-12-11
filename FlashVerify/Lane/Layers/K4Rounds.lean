import FlashVerify.Round.Psc
import OnBytes.Desc.First.P1.FlSpec

/-!
# Step 4.6 K4-1: K4's sumcheck rounds through the shared round gadget

K4's text (`OnBytes/Desc/First/K4/Engine.lean`) runs every sumcheck round through the engine's
`roundIn`, which `OnBytes/Desc/First/K4/Plain.lean:60` fills with the flat `Fl.roundIn`
(`OnBytes/K/Kc/Flat.lean:244`): the weight `weightT form z degree` (plain or equality), then
`Fl.pscRound` (`Flat.lean:233`), whose new claim is `polyAt (w.complete sent claim) r`. The
further round of `pscEnds` is `Fl.pscRound` at `Weight.atZero`. So K4 is a **plain Psc sumcheck**
(not `MaskedSum`): `Round.round_tie` applies directly, with `fixedInv = 1` for every weight K4 can
take (`weightT_fixedInv`).

* `pscRound_out`, `roundIn_out`: one flat round's output claim and challenges.
* `pscAfter`: the fold of the claim over a list of weights; `pscSeq_runs`: a whole run of
  `Round.pscSeq` is that fold, the challenges stored at their positions.
* `tscLoop_out`, `levelRounds_out`, `foldRounds_out` (the fold of `plainRounds`): K4's three round
  loops give `pscAfter` of their weights, generic over the round count.
-/

namespace FlashVerify.Lane.Layers.K4

open FlashVerify.Round
open OnBytes (E)
open OnBytes.K.Kc
open OnBytes.Desc.First.P1 (bind_some pure_some must_some need_some)

/-! ## 1. One round -/

theorem onTape_some {α : Type} {g : Tape → Option (α × Tape)} {a : α} {F G : OnBytes.Model.Fork}
    {t u : Tape} (h : Fl.onTape g F t = some (a, G, u)) : g t = some (a, u) ∧ G = F := by
  unfold Fl.onTape at h
  cases e : g t with
  | none => rw [e] at h; simp at h
  | some x =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    exact ⟨rfl, rfl⟩

/-- **One flat round**: some `w.d − 1` coefficients were read, and the new claim is the completed
polynomial at the challenge. -/
theorem pscRound_out {p q : OnBytes.Model.Psc} {w : OnBytes.Psc.Weight}
    {draw : Tape → Option (E × Tape)} {F G : OnBytes.Model.Fork} {t u : Tape} {r : E}
    (h : Fl.pscRound p w draw F t = some ((r, q), G, u)) :
    ∃ sent : List E, sent.length + 1 = w.d ∧
      q.claim = OnBytes.Psc.polyAt (w.complete sent p.claim) r ∧
      q.r = p.r.push r ∧ q.vars = p.vars.push w := by
  unfold Fl.pscRound at h
  obtain ⟨_, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨sent, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨_, _, _, hm, h⟩ := bind_some.mp h
  obtain ⟨r', _, _, _, h⟩ := bind_some.mp h
  obtain ⟨_, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨e, _, _⟩ := pure_some.mp h
  have hl := (must_some.mp hm).1
  simp only [beq_iff_eq] at hl
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨sent.toList, by simpa using hl, rfl, rfl, rfl⟩

/-- **Every weight K4's rounds take has `fixedInv = 1`** (plain or equality). -/
theorem weightT_fixedInv {form : OnBytes.Model.RoundForm} {z : E} {d : ℕ} {w : OnBytes.Psc.Weight}
    (h : weightT form z d = some w) : w.fixedInv = OnBytes.oneE := by
  unfold weightT at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    split <;> rfl
  · simp at h

theorem roundIn_out {form : OnBytes.Model.RoundForm} {p q : OnBytes.Model.Psc} {z : E} {d : ℕ}
    {F G : OnBytes.Model.Fork} {t u : Tape} {r : E}
    (h : Fl.roundIn form p z d F t = some ((r, q), G, u)) :
    ∃ (w : OnBytes.Psc.Weight) (sent : List E), weightT form z d = some w ∧ sent.length + 1 = w.d ∧
      q.claim = OnBytes.Psc.polyAt (w.complete sent p.claim) r ∧
      q.r = p.r.push r ∧ q.vars = p.vars.push w := by
  unfold Fl.roundIn at h
  obtain ⟨_, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨w, _, _, hw, h⟩ := bind_some.mp h
  obtain ⟨sent, hs, rest⟩ := pscRound_out h
  exact ⟨w, sent, (need_some.mp hw).1, hs, rest⟩

/-- A flat round read in the field is the gadget's `roundM`. -/
theorem roundIn_tie {form : OnBytes.Model.RoundForm} {p q : OnBytes.Model.Psc} {z : E} {d : ℕ}
    {F G : OnBytes.Model.Fork} {t u : Tape} {r : E}
    (h : Fl.roundIn form p z d F t = some ((r, q), G, u)) :
    ∃ (w : OnBytes.Psc.Weight) (sent : List E), weightT form z d = some w ∧ sent.length + 1 = w.d ∧
      tw q.claim = roundM w.fixed (w.moment.map tw) (sent.map tw) (tw p.claim) (tw r) := by
  obtain ⟨w, sent, hw, hs, hc, _⟩ := roundIn_out h
  exact ⟨w, sent, hw, hs, by rw [hc]; exact round_tie w (weightT_fixedInv hw) sent p.claim r⟩

/-! ## 2. The fold, and `pscSeq` runs it -/

/-- The running claim after rounds `(sent, r)` summed by the weights in order. -/
def pscAfter : List OnBytes.Psc.Weight → List (List E × E) → E → E
  | w :: ws, (s, r) :: rs, c => pscAfter ws rs (OnBytes.Psc.polyAt (w.complete s c) r)
  | _, _, c => c

/-- Rounds fit the weights: same number, each sending `d − 1` coefficients. -/
def Fit (ws : List OnBytes.Psc.Weight) (rs : List (List E × E)) : Prop :=
  rs.length = ws.length ∧ ∀ k (hk : k < ws.length) (hk' : k < rs.length), (rs[k]).1.length + 1 = ws[k].d

theorem runFrom_pscSeq (ws : List OnBytes.Psc.Weight) (rs : List (List E × E)) (hf : Fit ws rs) :
    ∀ (n k : ℕ) (c : E) (v : Vector E ws.length) (hkn : k + n = ws.length),
      ∃ v', (pscSeq (fun j => ws.getD j default) ws.length).runFrom
          (fun j => rs.getD j ([], OnBytes.zeroE)) k n (c, v) =
          some (pscAfter (ws.drop k) (rs.drop k) c, v') ∧
        (∀ j (hj : j < k), v'.get ⟨j, by omega⟩ = v.get ⟨j, by omega⟩) ∧
        (∀ j (hj : j < ws.length), k ≤ j → v'.get ⟨j, hj⟩ = (rs.getD j ([], OnBytes.zeroE)).2)
  | 0, k, c, v, h => by
    refine ⟨v, ?_, fun _ _ => rfl, fun j hj hk => by omega⟩
    rw [Nat.add_zero] at h
    subst h
    show some (c, v) = _
    rw [List.drop_length, show rs.drop ws.length = [] by rw [← hf.1]; exact List.drop_length]
    rfl
  | n + 1, k, c, v, h => by
    have hk : k < ws.length := by omega
    have hk' : k < rs.length := by rw [hf.1]; exact hk
    have hd := hf.2 k hk hk'
    have hg : ws.getD k default = ws[k] := List.getD_eq_getElem _ _ hk
    have step : (pscSeq (fun j => ws.getD j default) ws.length).step k (c, v)
        (rs.getD k ([], OnBytes.zeroE)) =
        some (OnBytes.Psc.polyAt (ws[k].complete rs[k].1 c) rs[k].2, v.set k rs[k].2 hk) := by
      show (if h : k < ws.length ∧ _ + 1 = (ws.getD k default).d then _ else none) = _
      simp only [List.getD_eq_getElem _ _ hk', hg]
      rw [dif_pos ⟨hk, hd⟩]
    obtain ⟨v', hv, hlo, hhi⟩ := runFrom_pscSeq ws rs hf n (k + 1)
      (OnBytes.Psc.polyAt (ws[k].complete rs[k].1 c) rs[k].2) (v.set k rs[k].2 hk) (by omega)
    refine ⟨v', ?_, ?_, ?_⟩
    · show ((pscSeq _ _).step k (c, v) _).bind _ = _
      rw [step]
      show (pscSeq _ _).runFrom _ (k + 1) n _ = _
      rw [hv, List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons hk']
      rfl
    · intro j hj
      rw [hlo j (by omega)]
      simp only [Vector.get, Vector.set]
      simp [Array.getElem_set, show k ≠ j by omega]
    · intro j hj hkj
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · rw [hlo k (by omega), List.getD_eq_getElem _ _ hk']
        simp [Vector.get, Vector.set]
      · exact hhi j hj (by omega)

/-- **A whole run of `pscSeq` is the fold `pscAfter`**, the challenges stored at their positions. -/
theorem pscSeq_runs (ws : List OnBytes.Psc.Weight) (rs : List (List E × E)) (hf : Fit ws rs) (c : E)
    (v : Vector E ws.length) :
    ∃ v', (pscSeq (fun j => ws.getD j default) ws.length).Runs (c, v) (pscAfter ws rs c, v') ∧
      ∀ j (hj : j < ws.length), v'.get ⟨j, hj⟩ = (rs.getD j ([], OnBytes.zeroE)).2 := by
  obtain ⟨v', hv, _, hhi⟩ := runFrom_pscSeq ws rs hf ws.length 0 c v (by simp)
  exact ⟨v', ⟨_, by simpa using hv⟩, fun j hj => hhi j hj (Nat.zero_le j)⟩

/-! ## 3. K4's round loops are the fold -/

theorem fit_cons {w : OnBytes.Psc.Weight} {ws : List OnBytes.Psc.Weight} {s : List E} {r : E}
    {rs : List (List E × E)} (h0 : s.length + 1 = w.d) (h : Fit ws rs) :
    Fit (w :: ws) ((s, r) :: rs) := by
  refine ⟨by simp [h.1], fun k hk hk' => ?_⟩
  cases k with
  | zero => exact h0
  | succ k => exact h.2 k (by simpa using hk) (by simpa using hk')

/-- **`tscLoop`** (one `eq2` round per coordinate): its claim is `pscAfter` of the weights, for
any number of rounds. -/
theorem tscLoop_out : ∀ (zs : List E) (r r' : Array E) (p q : OnBytes.Model.Psc)
    (F G : OnBytes.Model.Fork) (t u : Tape),
    Fl.tscLoop zs r p F t = some ((r', q), G, u) →
    ∃ ws rs, Fit ws rs ∧ ws.length = zs.length ∧
      (∀ k (hk : k < ws.length) (hz : k < zs.length), weightT .eq2 zs[k] 0 = some ws[k]) ∧
      q.claim = pscAfter ws rs p.claim ∧ r'.toList = r.toList ++ rs.map (·.2)
  | [], r, r', p, q, F, G, t, u, h => by
    obtain ⟨e, _, _⟩ := pure_some.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], [], ⟨rfl, fun k hk _ => by simp at hk⟩, rfl, fun k hk _ => by simp at hk, rfl, by simp⟩
  | z :: zs, r, r', p, q, F, G, t, u, h => by
    obtain ⟨⟨x, p1⟩, G1, u1, h1, h⟩ := bind_some.mp h
    obtain ⟨w, s, hw, hs, hc, _⟩ := roundIn_out h1
    obtain ⟨ws, rs, hf, hl, hws, hq, hr⟩ := tscLoop_out zs (r.push x) r' p1 q G1 G u1 u h
    refine ⟨w :: ws, (s, x) :: rs, fit_cons hs hf, by simp [hl], fun k hk hz => ?_, ?_, ?_⟩
    · cases k with
      | zero => exact hw
      | succ k => exact hws k (by simpa using hk) (by simpa using hz)
    · rw [hq, hc]; rfl
    · rw [hr]; simp

/-- **`levelRounds`** (a product-tree layer: `eq2` rounds in the given order, challenges stored at
`mu − 1 − v`): its claim is `pscAfter` of the weights. -/
theorem levelRounds_out (mu : ℕ) (rho : Array E) : ∀ (order : List ℕ) (r r' : Array E)
    (p q : OnBytes.Model.Psc) (F G : OnBytes.Model.Fork) (t u : Tape),
    Fl.levelRounds mu rho order r p F t = some ((r', q), G, u) →
    ∃ ws rs, Fit ws rs ∧ ws.length = order.length ∧
      (∀ k (hk : k < ws.length) (ho : k < order.length),
        weightT .eq2 (rho.getD (mu - 1 - order[k]) OnBytes.zeroE) 0 = some ws[k]) ∧
      q.claim = pscAfter ws rs p.claim
  | [], r, r', p, q, F, G, t, u, h => by
    obtain ⟨e, _, _⟩ := pure_some.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], [], ⟨rfl, fun k hk _ => by simp at hk⟩, rfl, fun k hk _ => by simp at hk, rfl⟩
  | v :: order, r, r', p, q, F, G, t, u, h => by
    unfold Fl.levelRounds at h
    obtain ⟨_, G0, u0, h0, h⟩ := bind_some.mp h
    obtain ⟨_, rfl, rfl⟩ := must_some.mp h0
    obtain ⟨⟨x, p1⟩, G1, u1, h1, h⟩ := bind_some.mp h
    obtain ⟨w, s, hw, hs, hc, _⟩ := roundIn_out h1
    obtain ⟨ws, rs, hf, hl, hws, hq⟩ := levelRounds_out mu rho order _ r' p1 q G1 G u1 u h
    refine ⟨w :: ws, (s, x) :: rs, fit_cons hs hf, by simp [hl], fun k hk hz => ?_, ?_⟩
    · cases k with
      | zero => exact hw
      | succ k => exact hws k (by simpa using hk) (by simpa using hz)
    · rw [hq, hc]; rfl

/-- **The fold of `plainRounds`** (`OnBytes/Desc/First/K4/Engine.lean:75`, with `Fl.roundIn` as
`Plain.lean:60` fills it): for any list of inputs and any form, the claim is `pscAfter`. -/
theorem foldRounds_out (form : OnBytes.Model.RoundForm) : ∀ (zs : List (E × ℕ)) (r r' : Array E)
    (p q : OnBytes.Model.Psc) (F G : OnBytes.Model.Fork) (t u : Tape),
    (zs.foldlM (fun (s : Array E × OnBytes.Model.Psc) (z : E × ℕ) => do
      let (r, q) ← Fl.roundIn form s.2 z.1 z.2
      pure (s.1.push r, q)) (r, p) : Fl (Array E × OnBytes.Model.Psc)) F t = some ((r', q), G, u) →
    ∃ ws rs, Fit ws rs ∧ ws.length = zs.length ∧
      (∀ k (hk : k < ws.length) (hz : k < zs.length), weightT form zs[k].1 zs[k].2 = some ws[k]) ∧
      q.claim = pscAfter ws rs p.claim ∧ r'.toList = r.toList ++ rs.map (·.2)
  | [], r, r', p, q, F, G, t, u, h => by
    obtain ⟨e, _, _⟩ := pure_some.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], [], ⟨rfl, fun k hk _ => by simp at hk⟩, rfl, fun k hk _ => by simp at hk, rfl, by simp⟩
  | z :: zs, r, r', p, q, F, G, t, u, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨⟨r1, p1⟩, G1, u1, h1, h⟩ := bind_some.mp h
    obtain ⟨⟨x, p0⟩, G0, u0, h0, h1⟩ := bind_some.mp h1
    obtain ⟨e, rfl, rfl⟩ := pure_some.mp h1
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨w, s, hw, hs, hc, _⟩ := roundIn_out h0
    obtain ⟨ws, rs, hf, hl, hws, hq, hr⟩ := foldRounds_out form zs _ r' p0 q G0 G u0 u h
    refine ⟨w :: ws, (s, x) :: rs, fit_cons hs hf, by simp [hl], fun k hk hz => ?_, ?_, ?_⟩
    · cases k with
      | zero => exact hw
      | succ k => exact hws k (by simpa using hk) (by simpa using hz)
    · rw [hq, hc]; rfl
    · rw [hr]; simp

/-- **Every K4 loop's claim is a `pscSeq` run**, and every weight in it has `fixedInv = 1`, so each
row is a `PscRound` row (`pscSeq_step_of_spec`). Stated for `tscLoop`; the other two loops are the
same two lines over `levelRounds_out`, `foldRounds_out`. -/
theorem tscLoop_runs (zs : List E) (r r' : Array E) (p q : OnBytes.Model.Psc)
    (F G : OnBytes.Model.Fork) (t u : Tape) (h : Fl.tscLoop zs r p F t = some ((r', q), G, u)) :
    ∃ ws rs, Fit ws rs ∧ ws.length = zs.length ∧
      (∀ k (hk : k < ws.length), ws[k].fixedInv = OnBytes.oneE) ∧
      r'.toList = r.toList ++ rs.map (·.2) ∧
      ∀ v : Vector E ws.length, ∃ v',
        (pscSeq (fun j => ws.getD j default) ws.length).Runs (p.claim, v) (q.claim, v') := by
  obtain ⟨ws, rs, hf, hl, hws, hq, hr⟩ := tscLoop_out zs r r' p q F G t u h
  refine ⟨ws, rs, hf, hl, fun k hk => weightT_fixedInv (hws k hk (by omega)), hr, fun v => ?_⟩
  obtain ⟨v', hv, _⟩ := pscSeq_runs ws rs hf p.claim v
  exact ⟨v', hq ▸ hv⟩

end FlashVerify.Lane.Layers.K4
