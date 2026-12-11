import FlashVerify.Lane.Layers.K4Rounds
import FlashVerify.Lane.Layers.K4Decide
import OnBytes.Desc.First.K4.HearParts
import OnBytes.Desc.First.K4.HearCalls
import OnBytes.Desc.First.K4.StackTape
import OnBytes.Desc.First.P1.TscKit
import Johnson.Desc.First.K4.Returns.Whole

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Step 4.6 K4-C prep: K4's whole HEAR (`hearFl`) as begin / `pscSeq` runs / end / row

K4's HEAR (`OnBytes/Desc/First/K4/Hear.lean`, over the plain engine `engFl`, `Plain.lean`) runs
seven masked sumchecks. Each is `Fl.pscBegin`, a loop of rounds, `Fl.pscEnds` (the further
variable), and for five of them `Fl.pscRow`:

| # | where            | loop                     | weights        | end degree | row here |
|---|------------------|--------------------------|----------------|------------|----------|
| 1 | norms' layer     | `Fl.levelRounds`         | `levelWs`      | 2          | yes      |
| 2 | row products     | `Fl.tscLoop`             | `tscWs`        | 2          | no (CLAIMS) |
| 3 | terms (`tT`)     | `Fl.tscLoop`             | `tscWs`        | 1          | yes, `S0 = 0` |
| 4 | batched (`K`)    | fold of `plainRounds`    | `plainWs lamS` | 2          | yes      |
| 5 | gated layer      | `Fl.levelRounds`         | `levelWs`      | 2          | yes      |
| 6 | routed layer     | `Fl.levelRounds`         | `levelWs`      | 2          | yes      |
| 7 | merge (`wo`)     | `Fl.wsForkRounds`        | `plainWs lk`   | 1          | no (CLAIMS) |

* `PscRun ws rs c0 c1`: K4Rounds' `Fit` and `pscAfter`, all `fixedInv = 1`, and the `pscSeq`
  run (`pscSeq_runs`) from `c0` to `c1`, challenges at their places. `pscRun_ms`: upstream's
  rounds (`Rnd`, `claimAfter`) are such a run.
* `Sc F C ws rs dY q`: one sumcheck, begun at form `C` on ledger `F` (claim `mu + eps·T`,
  `T = F.publicPart C`), a `PscRun` over `ws`, then the end round `atZero (dY+1)`; the record `q`
  behind with its start, target, eps, first slot, vars and challenges.
* `levelIn_run`, `tscIn_run`, `hearStack_run`, `hearGated_run`, `flatForkEnd_run`: each call of
  HEAR that holds a sumcheck, generic in its round count (no unrolling).
* **`hearFl_runs`**: where `hearFl … = some (o, G, rest)`, `covers P` and `HearRuns`: the seven
  sumchecks of `o`, each an `Sc` with its weights, its row (`pscRow_out`) and, for the layers, the
  challenge places (`levelR_at`).
* **`hearFl_some_runs`** (the other direction): under upstream's sufficient conditions
  (`Rt.hear_returns`: plan tests, room, a tape of K4's table, the lookup's hand-over, the
  pure-function readings `HearPub`, and the two value tests "internal-g-merged-point" and
  "coin-zero"), `hearFl` returns `some (o, G, [])` and `HearRuns` holds of `o`.
* `decide_runs`: K4's `decide` at the live seat says yes only where `HearRuns` holds.
-/

namespace FlashVerify.Lane.Layers.K4

open FlashVerify.Round
open OnBytes (E)
open OnBytes.K.Kc
open OnBytes.Model hiding layerObject stackRounds wsForkLin
open OnBytes.Model.Layer hiding shownRun hearNorms hearTerms joinStart hearStack hearGated
  claimsNorms claimRowBatch claimsTerms claimsEnds claimsGated claimsOneHot claimsPlanes
  claimEmbedding freeSlotTest
open OnBytes.Desc.First.K4 (hearFl hear engFl hearNorms hearTerms hearStack hearGated joinStart
  covers)
open OnBytes.Desc.First.P1 (bind_some pure_some must_some need_some ask_some Rnd claimAfter runP
  stepP runP_cons runP_claim runP_vars runP_r runP_same levelWs levelR levelRounds_spec
  pscBegin_spec pscEnds_spec pscRound_spec tscLoop_spec tscWs claimsIn_ledger plainWs batch_spec)

/-! ## 1. A run of `pscSeq`, from upstream's rounds -/

/-- K4Rounds' pairs (what was sent, the challenge) of upstream's rounds. -/
def rsOf (ms : List Rnd) : List (List E × E) := ms.map fun m => (m.2.1, m.2.2)

theorem rsOf_snd (ms : List Rnd) : (rsOf ms).map (·.2) = ms.map (·.2.2) := by
  simp [rsOf]

theorem claimAfter_pscAfter : ∀ (ms : List Rnd) (c : E),
    claimAfter ms c = pscAfter (ms.map (·.1)) (rsOf ms) c
  | [], _ => rfl
  | m :: ms, c => claimAfter_pscAfter ms (OnBytes.Psc.polyAt (m.1.complete m.2.1 c) m.2.2)

theorem fit_rsOf : ∀ (ms : List Rnd), (∀ m ∈ ms, m.2.1.length + 1 = m.1.d) →
    Fit (ms.map (·.1)) (rsOf ms)
  | [], _ => ⟨rfl, fun k hk _ => by simp at hk⟩
  | m :: ms, h => fit_cons (h m List.mem_cons_self)
      (fit_rsOf ms fun m' hm => h m' (List.mem_cons_of_mem _ hm))

/-- **A run of `pscSeq`** over the weights `ws` from claim `c0` to claim `c1`, by the rounds `rs`
(what was sent, the challenge): the rounds fit (K4Rounds' `Fit`), every weight has `fixedInv = 1`
(so every row is a `PscRound` row, `pscSeq_step_of_spec`), `c1` is K4Rounds' fold `pscAfter`, and
from any challenge vector `pscSeq` runs from `c0` to `c1`, the challenges at their places. -/
def PscRun (ws : List OnBytes.Psc.Weight) (rs : List (List E × E)) (c0 c1 : E) : Prop :=
  Fit ws rs ∧ (∀ k (hk : k < ws.length), ws[k].fixedInv = OnBytes.oneE) ∧
    c1 = pscAfter ws rs c0 ∧
    ∀ v : Vector E ws.length, ∃ v',
      (pscSeq (fun j => ws.getD j default) ws.length).Runs (c0, v) (c1, v') ∧
      ∀ j (hj : j < ws.length), v'.get ⟨j, hj⟩ = (rs.getD j ([], OnBytes.zeroE)).2

theorem pscRun_of {ws : List OnBytes.Psc.Weight} {rs : List (List E × E)} (hf : Fit ws rs)
    (hw : ∀ k (hk : k < ws.length), ws[k].fixedInv = OnBytes.oneE) (c0 : E) :
    PscRun ws rs c0 (pscAfter ws rs c0) :=
  ⟨hf, hw, rfl, fun v => pscSeq_runs ws rs hf c0 v⟩

/-- **Upstream's rounds are a `pscSeq` run**: rounds `ms` that each sent `d − 1` values under
weights with `fixedInv = 1` run `pscSeq` from `c0` to `claimAfter ms c0`. -/
theorem pscRun_ms (ms : List Rnd) (hd : ∀ m ∈ ms, m.2.1.length + 1 = m.1.d)
    (hw : ∀ m ∈ ms, m.1.fixedInv = OnBytes.oneE) (c0 : E) :
    PscRun (ms.map (·.1)) (rsOf ms) c0 (claimAfter ms c0) := by
  rw [claimAfter_pscAfter]
  refine pscRun_of (fit_rsOf ms hd) (fun k hk => ?_) c0
  simp only [List.getElem_map]
  exact hw _ (by simp)

theorem equality_fixedInv (z : E) (d : ℕ) :
    (OnBytes.Psc.Weight.equality z d).fixedInv = OnBytes.oneE := rfl

theorem plain_fixedInv (d : ℕ) : (OnBytes.Psc.Weight.plain d).fixedInv = OnBytes.oneE := rfl

theorem runP_started : ∀ (ms : List Rnd) (p : Psc), (runP p ms).started = p.started
  | [], _ => rfl
  | m :: ms, p => runP_started ms (stepP p m)

/-! ## 2. One sumcheck: begin, rounds, end -/

/-- **One K4 sumcheck, begun to ended** (`Fl.pscBegin C` on ledger `F`, rounds, `Fl.pscEnds` of
degree `dY`): the start claim is `mu + eps·T` with `T` the public part of `C` at `F`
(K4Decide's `pscBegin_out`); the rounds `rs` are a `PscRun` over `ws` from it to `c1`; the end
round sends `dY` values under `atZero (dY + 1)` and draws `beta`. The record `q` behind: that
claim, start `C`, target `T`, the drawn `eps`, first slot `F.next`, started and ended, the
variables `ws` then the end round's, the challenges of `rs` then `beta`. -/
def Sc (F : Fork) (C : Aff) (ws : List OnBytes.Psc.Weight) (rs : List (List E × E)) (dY : ℕ)
    (q : Psc) : Prop :=
  ∃ (T mu eps c1 beta : E) (sentY : List E),
    F.publicPart C = some T ∧ PscRun ws rs (OnBytes.addE mu (OnBytes.mulE eps T)) c1 ∧
    sentY.length = dY ∧
    q.claim = OnBytes.Psc.polyAt ((OnBytes.Psc.Weight.atZero (dY + 1)).complete sentY c1) beta ∧
    q.start = C ∧ q.target = T ∧ q.eps = eps ∧ q.first = F.next ∧ q.started = true ∧
    q.ended = true ∧ q.vars.toList = ws ++ [OnBytes.Psc.Weight.atZero (dY + 1)] ∧
    q.r.toList = rs.map (·.2) ++ [beta]

/-- The record `Fl.pscBegin C` leaves on ledger `F` (`pscBegin_spec`). -/
def beginP (F : Fork) (C : Aff) (T mu eps : E) : Psc :=
  { target := T, first := F.next, eps := eps, claim := OnBytes.addE mu (OnBytes.mulE eps T), start := C, started := true }

/-- The record `Fl.pscEnds` leaves behind its round `y` (`pscEnds_spec`). -/
def endedP (p : Psc) (y : Rnd) : Psc := { stepP p y with ended := true }

/-- What `endedP` keeps and lays. -/
theorem endedP_same (p : Psc) (w : OnBytes.Psc.Weight) (s : List E) (b : E) :
    (endedP p (w, s, b)).start = p.start ∧ (endedP p (w, s, b)).target = p.target ∧
      (endedP p (w, s, b)).eps = p.eps ∧ (endedP p (w, s, b)).first = p.first ∧
      (endedP p (w, s, b)).started = p.started ∧ (endedP p (w, s, b)).ended = true ∧
      (endedP p (w, s, b)).claim = OnBytes.Psc.polyAt (w.complete s p.claim) b ∧
      (endedP p (w, s, b)).vars = p.vars.push w ∧ (endedP p (w, s, b)).r = p.r.push b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The record that `pscBegin`, rounds `ms` and `pscEnds` leave is an `Sc`. -/
theorem sc_endP {F : Fork} {C : Aff} {T mu eps beta : E} {ms : List Rnd} {sentY : List E}
    {dY : ℕ} (hT : F.publicPart C = some T) (hd : ∀ m ∈ ms, m.2.1.length + 1 = m.1.d)
    (hw : ∀ m ∈ ms, m.1.fixedInv = OnBytes.oneE) (hs : sentY.length = dY) :
    Sc F C (ms.map (·.1)) (rsOf ms) dY
      (endedP (runP (beginP F C T mu eps) ms) (OnBytes.Psc.Weight.atZero (dY + 1), sentY, beta)) := by
  obtain ⟨s1, s2, s3, s4⟩ := runP_same ms (beginP F C T mu eps)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ :=
    endedP_same (runP (beginP F C T mu eps) ms) (OnBytes.Psc.Weight.atZero (dY + 1)) sentY beta
  refine ⟨T, mu, eps, claimAfter ms (OnBytes.addE mu (OnBytes.mulE eps T)), beta, sentY, hT,
    pscRun_ms ms hd hw _, hs, ?_, ?_, ?_, ?_, ?_, ?_, e6, ?_, ?_⟩
  · rw [e7, runP_claim]
    all_goals rfl
  · rw [e1, s1]
    all_goals rfl
  · rw [e2, s2]
    all_goals rfl
  · rw [e3, s3]
    all_goals rfl
  · rw [e4, s4]
    all_goals rfl
  · rw [e5, runP_started]
    all_goals rfl
  · rw [e8, Array.toList_push, runP_vars]
    all_goals simp [beginP]
  · rw [e9, Array.toList_push, runP_r, rsOf_snd]
    all_goals simp [beginP]

/-! ## 3. The calls of HEAR that hold a sumcheck -/

/-- **A layer of a product tree** (`Fl.levelIn`): an `Sc` over `levelWs` with end degree 2, its
row the record's form at the product of the two end values, and its challenge vector `levelR`
of the rounds' challenges, round `k`'s at place `mu − 1 − order[k]` (K4Decide's `levelR_at`). -/
def LevelRun (mu : ℕ) (rho : Array E) (C : Aff) (order : List ℕ) (L : Level) : Prop :=
  order.length = mu ∧ ∃ (F : Fork) (rs : List (List E × E)) (q : Psc) (shL shR : E) (G : Fork),
    Sc F C (levelWs mu rho order) rs 2 q ∧
    G.shown L.sL = some shL ∧ G.shown L.sR = some shR ∧ L.sR = L.sL + 1 ∧
    L.row = q.rowForm (OnBytes.mulE shL shR) {} ∧
    L.r = levelR mu order (rs.map (·.2)) (Array.replicate mu OnBytes.zeroE) ∧
    (order.Nodup → ∀ k (hk : k < order.length) (hr : k < rs.length),
      L.r[mu - 1 - order[k]]? = some rs[k].2)

theorem levelIn_run {mu : ℕ} {rho : Array E} {C : Aff} {order : List ℕ} {F G : Fork}
    {t u : Tape} {L : Level} (h : Fl.levelIn mu rho C order F t = some (L, G, u)) :
    LevelRun mu rho C order L := by
  unfold Fl.levelIn at h
  obtain ⟨_, G0, u0, h0, k1⟩ := bind_some.mp h
  obtain ⟨ho, rfl, rfl⟩ := must_some.mp h0
  obtain ⟨p0, G1, u1, h1, k2⟩ := bind_some.mp k1
  obtain ⟨T, mu0, eps, hT, rfl, rfl⟩ := pscBegin_spec h1
  obtain ⟨x, G2, u2, h2, k3⟩ := bind_some.mp k2
  obtain ⟨r, p1⟩ := x
  have hlt := levelRounds_lt mu rho order _ _ _ _ _ _ _ _ h2
  obtain ⟨ms, a1, -, a3, rfl, rfl, rfl⟩ := levelRounds_spec h2
  obtain ⟨x, G3, u3, h3, k4⟩ := bind_some.mp k3
  obtain ⟨sL, p2⟩ := x
  obtain ⟨-, sentY, beta, v, b1, -, rfl, rfl, -⟩ := pscEnds_spec h3
  obtain ⟨tau, G4, u4, h4, k5⟩ := bind_some.mp k4
  obtain ⟨-, rfl⟩ := onTape_some h4
  obtain ⟨shL, G5, u5, h5, k6⟩ := bind_some.mp k5
  obtain ⟨hL, rfl, rfl⟩ := ask_some.mp h5
  obtain ⟨shR, G6, u6, h6, k7⟩ := bind_some.mp k6
  obtain ⟨hR, rfl, rfl⟩ := ask_some.mp h6
  obtain ⟨x, G7, u7, h7, k8⟩ := bind_some.mp k7
  obtain ⟨row, p3⟩ := x
  obtain ⟨hrow, -, -, -, -⟩ := pscRow_out h7
  obtain ⟨rfl, rfl, rfl⟩ := pure_some.mp k8
  have hw : ∀ m ∈ ms, m.1.fixedInv = OnBytes.oneE := by
    intro m hm
    have hm' : m.1 ∈ levelWs mu rho order := a1 ▸ List.mem_map_of_mem hm
    obtain ⟨w, -, hv⟩ := List.mem_map.mp hm'
    rw [← hv]
    rfl
  have hl : ms.length = order.length := by
    have := congrArg List.length a1
    simpa [levelWs] using this
  have hsc := sc_endP (mu := mu0) (eps := eps) (beta := beta) hT a3 hw b1
  rw [a1] at hsc
  refine ⟨by simpa using ho, _, rsOf ms, _, shL, shR, _, hsc, hL, hR, rfl, hrow, ?_, ?_⟩
  · show levelR mu order (ms.map (·.2.2)) _ = _
    rw [rsOf_snd]
  · intro hn k hk hr
    have := levelR_at mu order (ms.map (·.2.2)) (Array.replicate mu OnBytes.zeroE) hn hlt
      (by simp) (by simp [hl]) k hk (by simpa [hl] using hk)
    simpa [rsOf] using this

/-- **A token sumcheck** (`Fl.tscIn`): its claimed sum's slot, then an `Sc` from that slot's form
over `tscWs` of the first `lt` coordinates, end degree `dY`; the rounds' challenges are `o.r`. -/
def TscRun (P : Array E) (lt dY : ℕ) (o : Tsc) : Prop :=
  lt ≤ P.size ∧ ∃ (F : Fork) (rs : List (List E × E)),
    Sc F (Aff.slot o.sCl) (tscWs (P.toList.take lt)) rs dY o.p ∧ o.r.toList = rs.map (·.2)

theorem tscIn_run {P : Array E} {lt n dY : ℕ} {F G : Fork} {t u : Tape} {o : Tsc}
    (h : Fl.tscIn P lt n dY F t = some (o, G, u)) : TscRun P lt dY o ∧ o.sCl = F.next := by
  unfold Fl.tscIn at h
  obtain ⟨o1, G1, u1, h1, k1⟩ := bind_some.mp h
  obtain ⟨x, G2, u2, h2, k2⟩ := bind_some.mp k1
  obtain ⟨sEnd, p2⟩ := x
  obtain ⟨rfl, rfl, rfl⟩ := pure_some.mp k2
  unfold Fl.tscRounds at h1
  obtain ⟨_, G3, u3, h3, k3⟩ := bind_some.mp h1
  obtain ⟨hlt, rfl, rfl⟩ := must_some.mp h3
  obtain ⟨sCl, G4, u4, h4, k4⟩ := bind_some.mp k3
  obtain ⟨rfl, -⟩ := claimsIn_ledger h4
  obtain ⟨p0, G5, u5, h5, k5⟩ := bind_some.mp k4
  obtain ⟨T, mu0, eps, hT, rfl, rfl⟩ := pscBegin_spec h5
  obtain ⟨x, G6, u6, h6, k6⟩ := bind_some.mp k5
  obtain ⟨r, p1⟩ := x
  obtain ⟨ms, a1, -, a3, rfl, a5, rfl⟩ := tscLoop_spec h6
  obtain ⟨rfl, rfl, rfl⟩ := pure_some.mp k6
  obtain ⟨-, sentY, beta, v, b1, -, rfl, rfl, -⟩ := pscEnds_spec h2
  have hw : ∀ m ∈ ms, m.1.fixedInv = OnBytes.oneE := by
    intro m hm
    have hm' : m.1 ∈ tscWs (P.toList.take lt) := a1 ▸ List.mem_map_of_mem hm
    obtain ⟨w, -, hv⟩ := List.mem_map.mp hm'
    rw [← hv]
    rfl
  have hsc := sc_endP (mu := mu0) (eps := eps) (beta := beta) hT a3 hw b1
  rw [a1] at hsc
  refine ⟨⟨by simpa using hlt, _, rsOf ms, hsc, ?_⟩, rfl⟩
  show r.toList = _
  rw [a5, rsOf_snd]
  all_goals simp

/-- **The batched sumcheck** (`hearStack`): an `Sc` from the start form `C` over `plainWs lamS`
(the fold of `plainRounds`), end degree 2; its row the record's form at `As·Bs`; its challenges
`K.rs` in the reverse order of the rounds. -/
def StackRun (lamS : ℕ) (C : Aff) (F : Fork) (K : HeardStack) : Prop :=
  ∃ (rs : List (List E × E)) (q : Psc), Sc F C (plainWs lamS) rs 2 q ∧
    K.rowS = q.rowForm (OnBytes.mulE K.fin.As K.fin.Bs) {} ∧ K.rs.toList = (rs.map (·.2)).reverse

theorem hearStack_run {P : Pub} {v : Env} {H : Heard} {lamS NCLp : ℕ} {F G : Fork} {t u : Tape}
    {K : HeardStack} (h : hearStack engFl P v H lamS NCLp F t = some (K, G, u)) :
    ∃ (om : Array E) (C : Aff) (t1 : Tape), joinStart engFl v H om F t1 = some (C, F, t1) ∧
      StackRun lamS C F K := by
  obtain ⟨x, mu0, eps, beta, T, rs, sentY, vals, w1, wY, wV, C, G1, ms, y, p, -, -, -, hJ, hT,
    -, rfl, rfl, a1, -, a3, a4, -, -, -, -, -, -, a5, -⟩ :=
    OnBytes.Desc.First.K4.hearStack_tape h
  have hd : ∀ m ∈ ms, m.2.1.length + 1 = m.1.d := fun m hm => a3 m (List.mem_append_left _ hm)
  have hy : sentY.length + 1 = 3 := a3 _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hw : ∀ m ∈ ms, m.1.fixedInv = OnBytes.oneE := by
    intro m hm
    have hm' : m.1 ∈ plainWs lamS := a1 ▸ List.mem_map_of_mem hm
    rw [List.eq_of_mem_replicate hm']
    rfl
  have hsc := sc_endP (mu := mu0) (eps := eps) (beta := beta) (sentY := sentY) (dY := 2) hT hd hw
    (by omega)
  rw [a1] at hsc
  refine ⟨_, C, _, hJ, rsOf ms, _, hsc, a5, ?_⟩
  rw [a4, rsOf_snd]

/-- The start form of the routed experts' gated layer, as `hearGated` writes it. -/
def gatedC (P : Pub) (K : HeardStack) (rhoM : Array E) : Aff :=
  (List.range P.y.LamM).foldl
    (fun (C : Aff) lm => C.addMul (Aff.slot (K.sH1 + 1 + lm)) ((eqTab rhoM).getD lm OnBytes.zeroE))
    aff0

/-- **The two gated layers** (`hearGated`): two layers of a product tree, the second at a drawn
point `rhoM` and the second token sumcheck's challenges. -/
theorem hearGated_run {P : Pub} {H : Heard} {K : HeardStack} {F G : Fork} {t u : Tape}
    {hd hd2 : Level} (h : hearGated engFl P H K F t = some ((hd, hd2), G, u)) :
    LevelRun P.rd.muH (downFrom K.rs K.fin.wD ++ H.ztF) (Aff.slot K.sH1) (orderRange P.rd.muH)
        hd ∧
      ∃ (tT : Tsc) (rhoM : Array E), H.tT = some tT ∧
        LevelRun P.rd.muH2 (rhoM ++ downFrom K.rs P.y.lfe ++ tT.r) (gatedC P K rhoM)
          (orderRange P.rd.muH2) hd2 := by
  unfold hearGated at h
  obtain ⟨x1, A1, a1, c1, k1⟩ := bind_some.mp h
  obtain ⟨tT, A2, a2, c2, k2⟩ := bind_some.mp k1
  obtain ⟨hT, rfl, rfl⟩ := need_some.mp c2
  obtain ⟨rhoM, A3, a3, c3, k3⟩ := bind_some.mp k2
  obtain ⟨x4, A4, a4, c4, k4⟩ := bind_some.mp k3
  obtain ⟨e, rfl, rfl⟩ := pure_some.mp k4
  have e1 : x1 = hd := congrArg Prod.fst e
  have e2 : x4 = hd2 := congrArg Prod.snd e
  subst e1
  subst e2
  exact ⟨levelIn_run c1, tT, rhoM, hT, levelIn_run c4⟩

/-- The merge's plain rounds (`Fl.wsForkRounds`), as upstream's rounds. -/
theorem roundIn_sum2 {p p' : Psc} {F G : Fork} {t u : Tape} {r : E}
    (h : Fl.roundIn .sum2 p OnBytes.zeroE 0 F t = some ((r, p'), G, u)) :
    ∃ sent : List E, sent.length + 1 = (OnBytes.Psc.Weight.plain 3).d ∧
      p' = stepP p (OnBytes.Psc.Weight.plain 3, sent, r) := by
  unfold Fl.roundIn at h
  obtain ⟨_, G1, u1, h1, k1⟩ := bind_some.mp h
  obtain ⟨_, rfl, rfl⟩ := must_some.mp h1
  obtain ⟨w, G2, u2, h2, k2⟩ := bind_some.mp k1
  obtain ⟨hw, rfl, rfl⟩ := need_some.mp h2
  have hw' : OnBytes.Psc.Weight.plain 3 = w := Option.some.inj hw
  subst hw'
  obtain ⟨-, sent, hl, hp, -⟩ := pscRound_spec k2
  exact ⟨sent, hl, hp⟩

theorem wsForkRounds_spec : ∀ {n : ℕ} {rm rm' : Array E} {p p' : Psc} {F G : Fork} {t u : Tape},
    Fl.wsForkRounds n rm p F t = some ((rm', p'), G, u) →
    ∃ ms : List Rnd, ms.map (·.1) = plainWs n ∧ (∀ m ∈ ms, m.2.1.length + 1 = m.1.d) ∧
      p' = runP p ms ∧ rm'.toList = rm.toList ++ ms.map (·.2.2)
  | 0, rm, rm', p, p', F, G, t, u, h => by
    unfold Fl.wsForkRounds at h
    obtain ⟨he, rfl, rfl⟩ := pure_some.mp h
    injection he with e1 e2
    subst e1
    subst e2
    exact ⟨[], rfl, by simp, rfl, by simp⟩
  | n + 1, rm, rm', p, p', F, G, t, u, h => by
    unfold Fl.wsForkRounds at h
    obtain ⟨x, G1, u1, h1, k1⟩ := bind_some.mp h
    obtain ⟨c, q⟩ := x
    obtain ⟨sent, hl, rfl⟩ := roundIn_sum2 h1
    obtain ⟨ms, a1, a2, a3, a4⟩ := wsForkRounds_spec k1
    refine ⟨(OnBytes.Psc.Weight.plain 3, sent, c) :: ms, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, a1]
      rfl
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hl
      · exact a2 m hm
    · rw [runP_cons]
      exact a3
    · rw [a4]
      simp

/-- **The merge of the weight claims** (`flatForkEnd`): an `Sc` from `wsForkStart sv rho` (rho the
batching round's powers) over `plainWs lk`, end degree 1; its challenges are `rm`, and `fvp` is
what the ledger behind its end shows at `sFv`. Its row is made in CLAIMS (`formsBack`). -/
def MergeRun (lk : ℕ) (sv : Array ℕ) (wo : WsForkOut) : Prop :=
  ∃ (F : Fork) (rho : Array E) (rs : List (List E × E)) (G : Fork),
    Sc F (wsForkStart sv rho) (plainWs lk) rs 1 wo.p ∧ wo.rm.toList = rs.map (·.2) ∧
    G.shown wo.sFv = some wo.fvp

theorem flatForkEnd_run {lay : WsLay} {cl : Array WsClaim} {sv : Array ℕ} {F G : Fork}
    {t u : Tape} {wo : WsForkOut} (h : flatForkEnd lay cl sv F t = some (wo, G, u)) :
    MergeRun lay.lk sv wo := by
  unfold flatForkEnd at h
  obtain ⟨_, A1, a1, c1, k1⟩ := bind_some.mp h
  obtain ⟨_, rfl, rfl⟩ := must_some.mp c1
  obtain ⟨_, A2, a2, c2, k2⟩ := bind_some.mp k1
  obtain ⟨_, rfl, rfl⟩ := must_some.mp c2
  obtain ⟨_, A3, a3, c3, k3⟩ := bind_some.mp k2
  obtain ⟨_, rfl, rfl⟩ := must_some.mp c3
  obtain ⟨x, A4, a4, c4, k4⟩ := bind_some.mp k3
  obtain ⟨om, rho⟩ := x
  obtain ⟨rfl, rfl, rfl⟩ := pure_some.mp k4
  unfold Fl.wsForkMerge at c4
  obtain ⟨rho', B1, b1, d1, l1⟩ := bind_some.mp c4
  obtain ⟨-, rfl, -⟩ := batch_spec d1
  obtain ⟨p0, B2, b2, d2, l2⟩ := bind_some.mp l1
  obtain ⟨T, mu0, eps, hT, rfl, rfl⟩ := pscBegin_spec d2
  obtain ⟨x, B3, b3, d3, l3⟩ := bind_some.mp l2
  obtain ⟨rm, p1⟩ := x
  obtain ⟨ms, e1, e2, rfl, e4⟩ := wsForkRounds_spec d3
  obtain ⟨x, B4, b4, d4, l4⟩ := bind_some.mp l3
  obtain ⟨sFv, p2⟩ := x
  obtain ⟨-, sentY, beta, v, f1, -, rfl, rfl, -⟩ := pscEnds_spec d4
  obtain ⟨fvp, B5, b5, d5, l5⟩ := bind_some.mp l4
  obtain ⟨hf, rfl, rfl⟩ := ask_some.mp d5
  obtain ⟨he, rfl, rfl⟩ := pure_some.mp l5
  injection he with he1 he2
  subst he1
  subst he2
  have hw : ∀ m ∈ ms, m.1.fixedInv = OnBytes.oneE := by
    intro m hm
    have hm' : m.1 ∈ plainWs lay.lk := e1 ▸ List.mem_map_of_mem hm
    rw [List.eq_of_mem_replicate hm']
    rfl
  have hsc := sc_endP (mu := mu0) (eps := eps) (beta := beta) hT e2 hw f1
  rw [e1] at hsc
  refine ⟨_, _, rsOf ms, _, hsc, ?_, hf⟩
  show rm.toList = _
  rw [e4, rsOf_snd]
  all_goals simp

/-! ## 4. The whole HEAR -/

/-- **What HEAR's seven sumchecks are**, in what it returned (`o`). Each is an `Sc` with its
weights, generic in its number of rounds. -/
structure HearRuns (P : Pub) (hp : HPlan2) (g : ℕ) (o : Own) : Prop where
  /-- 2: the squares' product layer, at the norms' start form and point (`rhoI` drawn) -/
  norms : ∃ rhoI : Array E, LevelRun P.rd.muV (normsStart P.y o.H.sW o.H.gp rhoI o.H.PV).2
    (normsStart P.y o.H.sW o.H.gp rhoI o.H.PV).1 (orderDefault P.rd.muV) o.H.wpl
  /-- 3: the row products' token sumcheck (its row is made in CLAIMS) -/
  rows : TscRun o.H.PV P.y.h.lt 2 o.H.tV
  /-- 4: the second token sumcheck, its row without summand, `KT`, and the "coin-zero" test -/
  terms : ∃ (tT : Tsc) (row : Aff), TscRun o.H.ztF P.y.h.lt 1 tT ∧
    OnBytes.isZeroE tT.p.eps = false ∧ row = tT.p.rowForm OnBytes.zeroE {} ∧
    o.H.tT = some { tT with p := { tT.p with rowMade := true } } ∧
    o.H.KT = row.scale (OnBytes.negE (OnBytes.invE tT.p.eps))
  /-- 5: the batched sumcheck, begun at `joinStart`'s form -/
  stack : ∃ (F : Fork) (t : Tape) (om : Array E) (C : Aff),
    joinStart engFl o.v o.H om F t = some (C, F, t) ∧ StackRun hp.lamS C F o.K
  /-- 6: the gated products' layer -/
  gated : LevelRun P.rd.muH (downFrom o.K.rs o.K.fin.wD ++ o.H.ztF) (Aff.slot o.K.sH1)
    (orderRange P.rd.muH) o.hd
  /-- 6: the routed experts' layer -/
  routed : ∃ (hd2 : Level) (tT : Tsc) (rhoM : Array E), o.hd2 = some hd2 ∧ o.H.tT = some tT ∧
    LevelRun P.rd.muH2 (rhoM ++ downFrom o.K.rs P.y.lfe ++ tT.r) (gatedC P o.K rhoM)
      (orderRange P.rd.muH2) hd2
  /-- 7: the merge of the weight claims, at the claims' value slots -/
  merge : MergeRun P.wsLay.lk
    ((Array.range (hp.NCL - (if (g == 0) = true then 1 else 0))).map (o.K.sV + ·) ++
      (if (g == 0) = true then #[o.sVE] else #[])) o.wo

/-- **K4's HEAR, where it returns, is its seven sumchecks** (begin, a `pscSeq` run, end, row), for
any round counts. -/
theorem hearFl_runs {P : Pub} {hp : HPlan2} {g : ℕ} {fo : Forest.Heard} {F G : Fork}
    {t u : Tape} {o : Own} (h : hearFl P hp g fo F t = some (o, G, u)) :
    covers P = true ∧ HearRuns P hp g o := by
  obtain ⟨hcov, H1, G1, u1, G2, u2, hN, hT, G3, u3, hK, hd2, G4, u4, hG, hd2e⟩ :=
    OnBytes.Desc.First.K4.hear_calls h
  obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8, F9, t1, t2, t3, t4, t5, t6, t7, t8, t9, -, -, -, -, -,
    -, rhoI, -, nL, -, -, nT, -⟩ := OnBytes.Desc.First.K4.hearNorms_calls hN
  obtain ⟨tT, G1', u1', row, p', cT, hz, cR, hH⟩ := OnBytes.Desc.First.K4.hearTerms_calls hT
  obtain ⟨-, eP, -, -, eZ, eW, eG, eL, -, -, eV⟩ := OnBytes.Desc.First.K4.hearTerms_keeps hT
  obtain ⟨hrow, hp', -, -, -⟩ := pscRow_out cR
  obtain ⟨om, C, t0, hJ, hS⟩ := hearStack_run hK
  obtain ⟨hgd, tT2, rhoM, hT2, hrt⟩ := hearGated_run hG
  have hmerge : MergeRun P.wsLay.lk
      ((Array.range (hp.NCL - (if (g == 0) = true then 1 else 0))).map (o.K.sV + ·) ++
        (if (g == 0) = true then #[o.sVE] else #[])) o.wo := by
    by_cases hg : (g == 0) = true
    · obtain ⟨-, -, -, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -,
        -, hW⟩ := OnBytes.Desc.First.K4.hear_parts_first h hg
      rw [if_pos hg, if_pos hg]
      exact flatForkEnd_run hW
    · have hg' : (g == 0) = false := by simpa using hg
      obtain ⟨-, -, -, -, -, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hW⟩ :=
        OnBytes.Desc.First.K4.hear_parts_later h hg'
      rw [if_neg hg, if_neg hg]
      exact flatForkEnd_run hW
  refine ⟨hcov, ⟨⟨rhoI, ?_⟩, ?_, ⟨tT, row, ?_, hz, hrow, ?_, ?_⟩, ⟨G2, t0, om, C, hJ, hS⟩, hgd,
    ⟨hd2, tT2, rhoM, hd2e, hT2, hrt⟩, hmerge⟩⟩
  · rw [eW, eG, eP, eL]
    exact levelIn_run nL
  · rw [eP, eV]
    exact (tscIn_run nT).1
  · rw [eZ]
    exact (tscIn_run cT).1
  · rw [hH, hp']
  · rw [hH]

/-- **HEAR returns, and what it returns is its seven sumchecks.** Upstream's sufficient
conditions (`Rt.hear_returns`, Johnson/Desc/First/K4/Returns/Whole.lean: `covers`, `shapeFits`,
room for the slots it takes, a tape of K4's table, the plan's numbers, what the lookup hands over,
the readings of pure functions `HearPub`, and the two tests on sampled values: the merged point
and "coin-zero") give `hearFl … = some (o, G, [])`; then `hearFl_runs`. The conditions are
sufficient, not necessary (see the note), so this is no iff.
**Not for soundness proofs**: `hP : HearPub` and `vM` are dead ends (no earlier chunk, circuit or
public fact gives them; layers-hypotheses.md). Use `K4HearIff.hear_iff` / `hear_returns_checked`,
whose premises are Bools of class (a)/(b)/(c). -/
theorem hearFl_some_runs (P : Pub) (hp : HPlan2) (g : ℕ) (fo : Forest.Heard) {F : Fork}
    {k : ℕ} {t : Tape} {Z ztF : Array E} {ends : Array (Array E)} {iU3 : ℕ} {tab : List TableAt}
    {laid : List (TableAsk × List (ℕ × ℕ))}
    (hc : covers P = true) (hs : OnBytes.Desc.First.K4.shapeFits P fo = true)
    (hR : D6.Ret.Room F (OnBytes.Desc.First.K4.Rt.k4Takes P hp g + k))
    (hT : OnBytes.Desc.First.K4.Rt.TapeOf (OnBytes.Desc.First.K4.rounds P hp g) t)
    (hN : OnBytes.Desc.First.K4.Rt.PlanNums P hp g)
    (hK : OnBytes.Desc.First.K4.Rt.K3Hands P fo F Z ztF ends)
    (hP : OnBytes.Desc.First.K4.Rt.HearPub P hp g fo ztF iU3 tab laid)
    (vM : ends.all (· == Z) = true)
    (vE : ∀ t₁ s0 eps t₂, OnBytes.Desc.First.K4.Rt.TapeOf (OnBytes.Desc.First.K4.Rt.rowsNorms P g) t₁ →
      t = t₁ ++ ⟨some RoundName.pscEpsilon.name, 0, 0, s0, [eps]⟩ :: t₂ →
      OnBytes.isZeroE eps = false) :
    ∃ o G, hearFl P hp g fo F t = some (o, G, []) ∧ HearRuns P hp g o ∧ D6.Ret.Room G k ∧
      OnBytes.Desc.First.K4.Rt.HearLeft P hp g fo iU3 tab F G o := by
  obtain ⟨o, G, h, hRm, -, -, hL⟩ :=
    OnBytes.Desc.First.K4.Rt.hear_returns P hp g fo hc hs hR hT hN hK hP vM vE
  exact ⟨o, G, h, (hearFl_runs h).2, hRm, hL⟩

/-- **K4's decision at the live seat says yes only where HEAR's seven sumchecks hold** (the
forward half of `decide_iff`, with `hearFl_runs`). -/
theorem decide_runs {p : OnBytes.Desc.First.K4.Par} {s s' : VerifiableInference.Desc.First.S}
    {rs : List Fmt.RoundView} {cols : List (List (ℕ × List UInt64))}
    (h : (OnBytes.Desc.First.K4.blockAtS p).decide s rs cols = .ok s') :
    ∃ (a : VerifiableInference.Desc.First.LayOwn) (fo : Forest.Heard) (o : Own) (G : Fork),
      s.here = .lay a ∧ a.fo = some fo ∧ s' = laidS s a o G ∧
      HearRuns { p.P with tokv := s.tokv } p.hp p.g o := by
  obtain ⟨-, -, -, a, fo, o, G, ha, hf, hh, rfl⟩ := (decide_iff p s s' rs cols).1 h
  exact ⟨a, fo, o, G, ha, hf, rfl, (hearFl_runs hh).2⟩

end FlashVerify.Lane.Layers.K4
