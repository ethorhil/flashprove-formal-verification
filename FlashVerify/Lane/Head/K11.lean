import FlashVerify.Lane.Layers.K4Rounds
import Johnson.Desc.First.Fork.MergeKind

/-!
# Step 4.6 K11-1: K11, the merge of the head's claim on the weights

The kind is `Johnson/Desc/First/Fork/MergeKind.lean` (`headClaimMergeKind`): one step, lk + 4 rounds
(22 at lk = 18), one claim site. `mergeHear` is general in the number of claims; the head's link has
one, so the driver is specialised to it.

* `hear1`: the driver, a flat program: the size test, the batching round of one row (coefficient 1,
  `batch_one`), the start `1 · slot(sv)`, `pscBeginAt`, `lk` merge rounds, `pscEnds p 1 1`, `shown`.
* `mergeHear_one`: `mergeHear lay #[c] #[sv]` accepts exactly when `hear1` runs, same result.
* `wsForkRounds_out` / `wsForkRounds_runs`: the merge rounds are the fold `pscAfter` of the
  weight `w2` (plain, degree 2) and one `pscSeq` run of the shared round gadget (`pscSeq_runs`).
* `pscEnds_out`: the closing round (weight `wY = atZero 2`) is the gadget's `roundM`
  (`round_tie`), beta is appended to `p.r`.
* `hear1_out`, `hear1_claim_tie`: everything a driver run leaves (start, public part, claim chain,
  `beta` = last of `p.r`, the one remainder `1 · wsEpsT`).
* `k11_decide`: `headMergeDecide` accepts iff the state checks, the tape, the driver, the used-up
  stretch and `F.next = nMsg` hold; the new record keeps `Fm := a.F` apart from the new `F`.
* `k11_claim`, `pscRow_out`: the one claim is `pscRow`'s `rowForm` on the merge's sumcheck.
* `k11_rounds_22`, `k11_planOk`, `k11_one_claim`: the kind's shape.

Not here: the CLean circuit rows and the chunk (K11-C); `claimFits`/`wsEpsT` are carried as the
driver's checks, not re-derived from K6/K4's layout facts.
-/

namespace FlashVerify.Lane.Head.K11

open FlashVerify.Round
open FlashVerify.Lane.Layers.K4
open OnBytes (E)
open OnBytes.K.Kc
open OnBytes.Model (Fork Psc Aff WsLay WsClaim WsForkOut wsForkStart wsRowPart wsEpsT)
open OnBytes.Desc.First.P1 (bind_some pure_some must_some need_some)

/-! ## 1. The weights -/

/-- The weight of a merge round (`.sum2`: plain, 3 values). -/
def w2 : OnBytes.Psc.Weight := OnBytes.Psc.Weight.plain 3

/-- The weight of the further round of `pscEnds p 1 1`. -/
def wY : OnBytes.Psc.Weight := OnBytes.Psc.Weight.atZero 2

theorem weightT_sum2 : weightT .sum2 OnBytes.zeroE 0 = some w2 := rfl
theorem w2_fixedInv : w2.fixedInv = OnBytes.oneE := rfl
theorem wY_fixedInv : wY.fixedInv = OnBytes.oneE := rfl
theorem w2_d : w2.d = 3 := rfl
theorem wY_d : wY.d = 2 := rfl

/-- With one row the batching coefficients are `#[1]`, whatever is drawn. -/
theorem powers_one (x : E) : OnBytes.Model.powers x 1 = #[OnBytes.oneE] := rfl

/-! ## 2. One flat round, as a record update -/

theorem pscRound_eq {p q : Psc} {w : OnBytes.Psc.Weight}
    {draw : Tape → Option (E × Tape)} {F G : Fork} {t u : Tape} {r : E}
    (h : Fl.pscRound p w draw F t = some ((r, q), G, u)) :
    ∃ sent : List E, sent.length + 1 = w.d ∧
      q = { p with claim := OnBytes.Psc.polyAt (w.complete sent p.claim) r,
                   vars := p.vars.push w, r := p.r.push r } := by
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
  exact ⟨sent.toList, by simpa using hl, rfl⟩

theorem roundIn_sum2 {p q : Psc} {F G : Fork} {t u : Tape} {r : E}
    (h : Fl.roundIn .sum2 p OnBytes.zeroE 0 F t = some ((r, q), G, u)) :
    p.ended = false ∧ ∃ sent : List E, sent.length + 1 = w2.d ∧
      q = { p with claim := OnBytes.Psc.polyAt (w2.complete sent p.claim) r,
                   vars := p.vars.push w2, r := p.r.push r } := by
  unfold Fl.roundIn at h
  obtain ⟨_, _, _, hm, h⟩ := bind_some.mp h
  obtain ⟨w, _, _, hw, h⟩ := bind_some.mp h
  have hw' := (need_some.mp hw).1
  rw [weightT_sum2, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨_, _, _⟩ := must_some.mp hm
  refine ⟨by simpa using (must_some.mp hm).1, pscRound_eq h⟩

/-! ## 3. The 18 (any number of) merge rounds: the fold `pscAfter`, a `pscSeq` run -/

theorem fit_replicate : ∀ (n : ℕ) (rs : List (List E × E)), rs.length = n →
    (∀ x ∈ rs, x.1.length + 1 = w2.d) → Fit (List.replicate n w2) rs := by
  intro n rs hl hs
  refine ⟨by simp [hl], fun k hk hk' => ?_⟩
  simp only [List.getElem_replicate]
  exact hs _ (List.getElem_mem hk')

/-- **The merge rounds** (`Fl.wsForkRounds n`): n rounds of weight `w2`; the claim is the fold
`pscAfter`, the challenges are appended to both `rm` and `p.r`, and every other field stays. -/
theorem wsForkRounds_out : ∀ (n : ℕ) (rm rm' : Array E) (p q : Psc) (F G : Fork) (t u : Tape),
    Fl.wsForkRounds n rm p F t = some ((rm', q), G, u) →
    ∃ rs : List (List E × E), rs.length = n ∧ (∀ x ∈ rs, x.1.length + 1 = w2.d) ∧
      q = { p with claim := pscAfter (List.replicate n w2) rs p.claim,
                   vars := p.vars ++ (List.replicate n w2).toArray,
                   r := p.r ++ (rs.map (·.2)).toArray } ∧
      rm' = rm ++ (rs.map (·.2)).toArray
  | 0, rm, rm', p, q, F, G, t, u, h => by
    obtain ⟨e, _, _⟩ := pure_some.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], rfl, by simp, by simp [pscAfter], by simp⟩
  | n + 1, rm, rm', p, q, F, G, t, u, h => by
    unfold Fl.wsForkRounds at h
    obtain ⟨⟨x, p1⟩, G1, u1, h1, h⟩ := bind_some.mp h
    obtain ⟨_, s, hs, rfl⟩ := roundIn_sum2 h1
    obtain ⟨rs, hl, hrs, rfl, rfl⟩ := wsForkRounds_out n _ rm' _ q G1 G u1 u h
    refine ⟨(s, x) :: rs, by simp [hl], ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hs
      · exact hrs y hy
    · cases p
      simp only [pscAfter, List.replicate_succ, Psc.mk.injEq, true_and, and_true]
      constructor <;> (apply Array.toList_inj.mp; simp)
    · apply Array.toList_inj.mp; simp

/-- The merge rounds as one `pscSeq` run of the shared round gadget (every weight has
`fixedInv = 1`, so each row is a `PscRound` row). -/
theorem wsForkRounds_runs (n : ℕ) (rm rm' : Array E) (p q : Psc) (F G : Fork) (t u : Tape)
    (h : Fl.wsForkRounds n rm p F t = some ((rm', q), G, u)) (v : Vector E n) :
    ∃ rs : List (List E × E), Fit (List.replicate n w2) rs ∧
      rm' = rm ++ (rs.map (·.2)).toArray ∧
      ∃ v' : Vector E (List.replicate n w2).length,
        (pscSeq (fun j => (List.replicate n w2).getD j default) (List.replicate n w2).length).Runs
          (p.claim, v.cast (by simp)) (q.claim, v') ∧
        ∀ j (hj : j < (List.replicate n w2).length), v'.get ⟨j, hj⟩ = (rs.getD j ([], OnBytes.zeroE)).2 := by
  obtain ⟨rs, hl, hs, rfl, hrm⟩ := wsForkRounds_out n rm rm' p q F G t u h
  have hf := fit_replicate n rs hl hs
  obtain ⟨v', hv, hj⟩ := pscSeq_runs _ rs hf p.claim (v.cast (by simp))
  exact ⟨rs, hf, hrm, v', hv, hj⟩

/-! ## 4. The closing round and the end value (`Fl.pscEnds p 1 1`) -/

/-- **`pscEnds p 1 1`**: one round of weight `wY` (one coefficient, challenge beta), its claim is
the gadget's `roundM`, beta is appended to `p.r`, and the sumcheck is marked ended. -/
theorem pscEnds_out {p q : Psc} {F G : Fork} {t u : Tape} {e : ℕ}
    (h : Fl.pscEnds p 1 1 F t = some ((e, q), G, u)) :
    p.ended = false ∧ ∃ (sent : List E) (beta : E), sent.length = 1 ∧
      q = { p with claim := OnBytes.Psc.polyAt (wY.complete sent p.claim) beta,
                   vars := p.vars.push wY, r := p.r.push beta, ended := true } ∧
      tw q.claim = roundM wY.fixed (wY.moment.map tw) (sent.map tw) (tw p.claim) (tw beta) := by
  unfold Fl.pscEnds at h
  obtain ⟨_, _, _, hm, h⟩ := bind_some.mp h
  obtain ⟨⟨beta, p1⟩, _, _, h1, h⟩ := bind_some.mp h
  obtain ⟨sent, hs, rfl⟩ := pscRound_eq h1
  obtain ⟨_, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨_, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨_, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨_, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨_, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨e', _, _⟩ := pure_some.mp h
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  have hm' := (must_some.mp hm).1
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm'
  refine ⟨hm'.1.1, sent, beta, by have : (OnBytes.Psc.Weight.atZero (1 + 1)).d = 2 := rfl; omega, rfl, ?_⟩
  exact round_tie wY wY_fixedInv sent p.claim beta

/-! ## 5. The driver: `mergeHear` at one claim -/

open Johnson.Desc.First.ForkMerge (claimFits mergeHear headMergeDecide headMergeClaim
  headClaimMergeKind mergeEntries HeadMergeP)

/-- **The driver of K11's merge at one claim**, as a flat program: the one size test, the batching
round of one row (coefficient 1), the start `1 · slot(sv)`, the beginning, `lk` merge rounds, the
closing round and the end value, and the claim's remainder. -/
def hear1 (lay : WsLay) (c : WsClaim) (sv : ℕ) : Fl WsForkOut := do
  Fl.must (decide (c.ui < lay.U.size) && claimFits lay c)
  let rho ← Fl.batch 1
  let C := wsForkStart #[sv] rho
  let v ← Fl.publicPart C
  let p ← Fl.pscBeginAt v
  let p := { p with start := C, started := true }
  let (rm, p) ← Fl.wsForkRounds lay.lk (Array.emptyWithCapacity lay.lk) p
  let (sFv, p) ← Fl.pscEnds p 1 1
  let fvp ← Fl.shown sFv
  pure ({ fvp := fvp, beta := p.r.back?.getD OnBytes.zeroE, rm := rm, p := p, sFv := sFv
          recs := (#[c].zip rho).toList.map fun y =>
            wsRowPart lay y.1 (OnBytes.mulE y.2 (wsEpsT lay y.1 rm)) })

theorem fl_bind {α β : Type} (x : Fl α) (f : α → Fl β) (F : Fork) (t : Tape) :
    (x >>= f) F t = (match x F t with | some (a, G, u) => f a G u | none => none) := rfl

theorem fl_pure {α : Type} (a : α) (F : Fork) (t : Tape) : (pure a : Fl α) F t = some (a, F, t) :=
  rfl

theorem fl_must (b : Bool) (F : Fork) (t : Tape) :
    Fl.must b F t = if b then some ((), F, t) else none := rfl


/-! ## 6. Small readers -/

theorem ask_some {α : Type} {f : Fork → Option α} {a : α} {F G : Fork} {t u : Tape}
    (h : Fl.ask f F t = some (a, G, u)) : f F = some a ∧ G = F ∧ u = t := by
  unfold Fl.ask at h
  cases e : f F with
  | none => rw [e] at h; simp at h
  | some x =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩

/-- The batching round of one row: the coefficients are `#[1]` and the ledger stays. -/
theorem batch_one {rho : Array E} {F G : Fork} {t u : Tape} (h : Fl.batch 1 F t = some (rho, G, u)) :
    rho = #[OnBytes.oneE] ∧ G = F := by
  unfold Fl.batch at h
  obtain ⟨hg, rfl⟩ := onTape_some h
  unfold Fl.batchOn at hg
  simp only [show ((1 : ℕ) != 0) = true from rfl, if_true] at hg
  obtain ⟨y, _, hy⟩ := Option.map_eq_some_iff.mp hg
  simp only [Prod.mk.injEq] at hy
  exact ⟨hy.1.symm.trans (powers_one y.1), rfl⟩

theorem pscBeginAt_eq {v : E} {p : Psc} {F G : Fork} {t u : Tape}
    (h : Fl.pscBeginAt v F t = some (p, G, u)) :
    ∃ (first : ℕ) (mu eps : E),
      p = { target := v, first := first, eps := eps, claim := OnBytes.addE mu (OnBytes.mulE eps v) } := by
  unfold Fl.pscBeginAt at h
  obtain ⟨first, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨mu, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨eps, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨e, _, _⟩ := pure_some.mp h
  exact ⟨first, mu, eps, e.symm⟩

/-! ## 7. What the driver leaves -/

/-- **What a run of the driver leaves**: the size test held; the start is `1 · slot(sv)` and its
public part `v` was read from the ledger; the running claim after the beginning is `mu + eps · v`,
then `lk` merge rounds (the fold `pscAfter`, challenges `rm`), then the closing round with challenge
`beta`; `beta` is the last of `p.r`, and the one remainder is `1 · wsEpsT` at `rm`. -/
theorem hear1_out {lay : WsLay} {c : WsClaim} {sv : ℕ} {F G : Fork} {t u : Tape} {wo : WsForkOut}
    (h : hear1 lay c sv F t = some (wo, G, u)) :
    c.ui < lay.U.size ∧ claimFits lay c = true ∧
    ∃ (v mu eps beta : E) (first : ℕ) (rs : List (List E × E)) (sent : List E),
      F.publicPart (wsForkStart #[sv] #[OnBytes.oneE]) = some v ∧
      Fit (List.replicate lay.lk w2) rs ∧ sent.length = 1 ∧
      wo.rm = (rs.map (·.2)).toArray ∧ wo.beta = beta ∧ wo.p.r = wo.rm.push beta ∧
      wo.p.start = wsForkStart #[sv] #[OnBytes.oneE] ∧ wo.p.started = true ∧ wo.p.ended = true ∧
      wo.p.rowMade = false ∧ wo.p.first = first ∧ wo.p.eps = eps ∧ wo.p.target = v ∧
      wo.p.vars = (List.replicate lay.lk w2).toArray.push wY ∧
      wo.p.claim = OnBytes.Psc.polyAt (wY.complete sent
        (pscAfter (List.replicate lay.lk w2) rs (OnBytes.addE mu (OnBytes.mulE eps v)))) beta ∧
      wo.recs = [wsRowPart lay c (OnBytes.mulE OnBytes.oneE (wsEpsT lay c wo.rm))] := by
  unfold hear1 at h
  obtain ⟨_, _, _, hm, k1⟩ := bind_some.mp h
  clear h
  obtain ⟨hm', rfl, rfl⟩ := must_some.mp hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm'
  obtain ⟨rho, G1, u1, hb, k2⟩ := bind_some.mp k1
  clear k1
  obtain ⟨hrho, hG1⟩ := batch_one hb
  clear hb
  subst hrho hG1
  obtain ⟨v, G2, u2, hv, k3⟩ := bind_some.mp k2
  clear k2
  obtain ⟨hv', rfl, rfl⟩ := ask_some (f := fun F => F.publicPart (wsForkStart #[sv] #[OnBytes.oneE])) hv
  obtain ⟨p0, G3, u3, hp0, k4⟩ := bind_some.mp k3
  clear k3
  obtain ⟨first, mu, eps, rfl⟩ := pscBeginAt_eq hp0
  obtain ⟨⟨rm, p1⟩, G4, u4, h4, k5⟩ := bind_some.mp k4
  clear k4
  obtain ⟨rs, hl, hs, rfl, rfl⟩ := wsForkRounds_out _ _ _ _ _ _ _ _ _ h4
  obtain ⟨⟨sFv, p2⟩, G5, u5, h5, k6⟩ := bind_some.mp k5
  clear k5
  obtain ⟨_, sent, beta, hsent, rfl, _⟩ := pscEnds_out h5
  obtain ⟨fvp, G6, u6, h6, k7⟩ := bind_some.mp k6
  clear k6
  obtain ⟨rfl, rfl, rfl⟩ := pure_some.mp k7
  refine ⟨hm'.1, hm'.2, v, mu, eps, beta, first, rs, sent, hv', fit_replicate _ rs hl hs, hsent,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | rfl | simp

/-- The claim's value read in the field: the closing round is the gadget's `roundM` of the merge
rounds' fold (`round_tie` at `wY`). -/
theorem hear1_claim_tie {lay : WsLay} {c : WsClaim} {sv : ℕ} {F G : Fork} {t u : Tape}
    {wo : WsForkOut} (h : hear1 lay c sv F t = some (wo, G, u)) :
    ∃ (c0 beta : E) (rs : List (List E × E)) (sent : List E),
      Fit (List.replicate lay.lk w2) rs ∧ sent.length = 1 ∧ wo.beta = beta ∧
      tw wo.p.claim = roundM wY.fixed (wY.moment.map tw) (sent.map tw)
        (tw (pscAfter (List.replicate lay.lk w2) rs c0)) (tw beta) := by
  obtain ⟨_, _, v, mu, eps, beta, _, rs, sent, _, hf, hs, _, hb, _, _, _, _, _, _, _, _, _, hc, _⟩ :=
    hear1_out h
  exact ⟨_, beta, rs, sent, hf, hs, hb, by rw [hc]; exact round_tie wY wY_fixedInv _ _ _⟩

/-! ## 8. The driver is `mergeHear` at one claim -/

theorem ex_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem need_ok {n : String} {b : Bool} {a : Unit} :
    VerifiableInference.Desc.need n b = .ok a ↔ b = true := by
  cases b <;> simp [VerifiableInference.Desc.need]

theorem named_ok {α : Type} {n : String} {o : Option α} {a : α} :
    VerifiableInference.Desc.named n o = .ok a ↔ o = some a := by
  cases o <;> simp [VerifiableInference.Desc.named]

theorem ex_pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem all_one {α : Type} (f : α → Bool) (a : α) : #[a].all f = f a := by
  first | rfl | simp

/-- **The driver is `mergeHear` at one claim**: `mergeHear` accepts the one claim `c` with slot `sv`
exactly when the driver runs, with the same result. -/
theorem mergeHear_one (lay : WsLay) (c : WsClaim) (sv : ℕ) (F : Fork) (t : Tape)
    (r : WsForkOut × Fork × Tape) :
    mergeHear lay #[c] #[sv] F t = .ok r ↔ hear1 lay c sv F t = some r := by
  obtain ⟨r1, r2, r3⟩ := r
  constructor
  · intro h
    unfold mergeHear at h
    obtain ⟨_, _, h⟩ := ex_bind_ok.mp h
    obtain ⟨_, h1, h⟩ := ex_bind_ok.mp h
    obtain ⟨_, h2, h⟩ := ex_bind_ok.mp h
    obtain ⟨⟨rho, F1, t1⟩, hb, h⟩ := ex_bind_ok.mp h
    obtain ⟨⟨v, F2, t2⟩, hv, h⟩ := ex_bind_ok.mp h
    obtain ⟨⟨p, F3, t3⟩, hp, h⟩ := ex_bind_ok.mp h
    obtain ⟨⟨⟨rm, p'⟩, F4, t4⟩, hr, h⟩ := ex_bind_ok.mp h
    obtain ⟨⟨⟨sFv, p''⟩, F5, t5⟩, he, h⟩ := ex_bind_ok.mp h
    obtain ⟨⟨fvp, F6, t6⟩, hs, h⟩ := ex_bind_ok.mp h
    rw [named_ok] at hb hv hp hr he hs
    rw [need_ok, all_one] at h1 h2
    rw [ex_pure_ok] at h
    rw [← h]
    have hb' : Fl.batch 1 F t = some (rho, F1, t1) := hb
    unfold hear1
    simp only [fl_bind, fl_must, fl_pure, h1, h2, decide_eq_true_eq, Bool.and_self,
      decide_true, if_true, hb', hv, hp, hr, he, hs]
    all_goals first | rfl | simp_all
  · intro h
    unfold hear1 at h
    obtain ⟨_, _, _, hm, h⟩ := bind_some.mp h
    obtain ⟨hm', rfl, rfl⟩ := must_some.mp hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm'
    obtain ⟨rho, F1, t1, hb, h⟩ := bind_some.mp h
    obtain ⟨v, F2, t2, hv, h⟩ := bind_some.mp h
    obtain ⟨p, F3, t3, hp, h⟩ := bind_some.mp h
    obtain ⟨⟨rm, p'⟩, F4, t4, hr, h⟩ := bind_some.mp h
    obtain ⟨⟨sFv, p''⟩, F5, t5, he, h⟩ := bind_some.mp h
    obtain ⟨fvp, F6, t6, hs, h⟩ := bind_some.mp h
    obtain ⟨rfl, rfl, rfl⟩ := pure_some.mp h
    have hb' : Fl.batch #[sv].size F t = some (rho, F1, t1) := hb
    unfold mergeHear
    simp only [VerifiableInference.Desc.need, VerifiableInference.Desc.named, all_one, hm'.1,
      hm'.2, decide_true, hb', hv, hp, hr, he, hs, bind, Except.bind, pure, Except.pure]
    all_goals first | rfl | simp_all

/-! ## 9. The block's decision and its claim -/

open VerifiableInference.Desc.First (S HeadOwn)

/-- **K11's decision, accepted**: `headMergeDecide` accepts exactly when the head is open, nothing is
owed, the tape is the merge's stretch, the claim and the heard value are laid, the driver runs on
them, the stretch is used up and the next free slot is the plan's; the new record is then this. -/
theorem k11_decide (P : HeadMergeP) (s s' : S) (rs : List Fmt.RoundView) :
    headMergeDecide P s rs = .ok s' ↔
    ∃ (a : HeadOwn) (t u : Tape) (c : WsClaim) (x : _) (wo : WsForkOut) (G : Fork),
      s.here = .head a ∧ a.opened = true ∧ s.noneWaits = true ∧
      Johnson.Desc.First.ForkMerge.mergeTapeE rs (mergeEntries P.lay.lk 1 P.work) = .ok t ∧
      a.claim = some c ∧ a.x = some x ∧ hear1 P.lay c x.sV a.F t = some (wo, G, u) ∧
      u.isEmpty = true ∧ G.next = P.nMsg ∧
      s' = { s with rowsOwed := none
                    here := .head { a with wo := some wo, F := { G with planClaimsF := P.nLin },
                                           Fm := a.F, slot := some G.next } } := by
  unfold headMergeDecide
  constructor
  · intro h
    split at h
    next a ha =>
      obtain ⟨_, h1, h⟩ := ex_bind_ok.mp h
      obtain ⟨_, h2, h⟩ := ex_bind_ok.mp h
      obtain ⟨t, ht, h⟩ := ex_bind_ok.mp h
      obtain ⟨c, hc, h⟩ := ex_bind_ok.mp h
      obtain ⟨x, hx, h⟩ := ex_bind_ok.mp h
      obtain ⟨⟨wo, G, u⟩, hw, h⟩ := ex_bind_ok.mp h
      obtain ⟨_, h3, h⟩ := ex_bind_ok.mp h
      obtain ⟨_, h4, h⟩ := ex_bind_ok.mp h
      rw [need_ok] at h1 h2 h3 h4
      rw [named_ok] at hc hx
      rw [mergeHear_one] at hw
      rw [ex_pure_ok] at h
      exact ⟨a, t, u, c, x, wo, G, ha, h1, h2, ht, hc, hx, hw, h3, by simpa using h4, h.symm⟩
    next => simp at h
  · rintro ⟨a, t, u, c, x, wo, G, ha, h1, h2, ht, hc, hx, hw, h3, h4, rfl⟩
    rw [ha]
    simp only [VerifiableInference.Desc.need, VerifiableInference.Desc.named, h1, h2, ht, hc, hx,
      (mergeHear_one _ _ _ _ _ _).mpr hw, h3, h4, beq_self_eq_true, bind, Except.bind, pure,
      Except.pure, if_true]
    all_goals first | rfl | simp_all

/-- **K11's claim**: the one claim is the form `pscRow` leaves on the merge's sumcheck. -/
theorem k11_claim (n : ℕ) (s : S) (cs : List VerifiableInference.Desc.Claim) (s' : S) :
    headMergeClaim n s = .ok (cs, s') ↔
    ∃ (a : HeadOwn) (wo : WsForkOut) (f : Aff) (q : Psc) (G : Fork) (u : Tape),
      s.here = .head a ∧ a.wo = some wo ∧ Fl.pscRow wo.p wo.fvp {} a.F [] = some ((f, q), G, u) ∧
      cs = [{ form := f }] ∧ s' = { s with here := .head { a with F := G } } := by
  unfold headMergeClaim
  constructor
  · intro h
    split at h
    next a ha =>
      obtain ⟨wo, hw, h⟩ := ex_bind_ok.mp h
      obtain ⟨⟨⟨f, q⟩, G, u⟩, hr, h⟩ := ex_bind_ok.mp h
      rw [named_ok] at hw hr
      rw [ex_pure_ok] at h
      simp only [Prod.mk.injEq] at h
      exact ⟨a, wo, f, q, G, u, ha, hw, hr, h.1.symm, h.2.symm⟩
    next => simp at h
  · rintro ⟨a, wo, f, q, G, u, ha, hw, hr, rfl, rfl⟩
    rw [ha]
    simp only [VerifiableInference.Desc.named, hw, hr, bind, Except.bind, pure, Except.pure]

/-- `pscRow` on the merge's sumcheck: the form is `rowForm`, the row is marked made. -/
theorem pscRow_out {p q : Psc} {S0 : E} {f : Aff} {F G : Fork} {t u : Tape}
    (h : Fl.pscRow p S0 {} F t = some ((f, q), G, u)) :
    f = p.rowForm S0 {} ∧ q = { p with rowMade := true } := by
  unfold Fl.pscRow at h
  obtain ⟨_, _, _, _, h⟩ := bind_some.mp h
  obtain ⟨_, _, u1, hc, h⟩ := bind_some.mp h
  obtain ⟨e, _, _⟩ := pure_some.mp h
  simp only [Prod.mk.injEq] at e
  exact ⟨e.1.symm, e.2.symm⟩

/-! ## 10. The kind's shape at the instance (lk = 18) -/

theorem k11_rounds (P : HeadMergeP) : (headClaimMergeKind P).rounds.length = P.lay.lk + 4 := by
  simp [headClaimMergeKind, mergeEntries]

theorem k11_rounds_22 (P : HeadMergeP) (h : P.lay.lk = 18) :
    (headClaimMergeKind P).rounds.length = 22 := by
  rw [k11_rounds, h]

theorem k11_planOk (P : HeadMergeP) : (headClaimMergeKind P).planOk = (P.ncl == 1) := rfl

theorem k11_one_claim (P : HeadMergeP) :
    (headClaimMergeKind P).claims.length = 1 ∧ (headClaimMergeKind P).after = [] := ⟨rfl, rfl⟩

end FlashVerify.Lane.Head.K11
