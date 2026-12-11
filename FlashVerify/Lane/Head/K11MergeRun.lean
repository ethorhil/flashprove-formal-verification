import FlashVerify.Lane.Head.K11
import FlashVerify.Pilot.K3Tie

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11-D, value level: the driver `hear1` runs on the merge's tape

K11-1 (`Lane/Head/K11.lean`) read a run of `hear1` backwards (`hear1_out`). The cell form needs the
forward direction: the merge's tape, laid out from its values, and the record's facts make `hear1`
run, with an explicit result. This file gives it.

* `Tr`: the merge's transcript values (batching draw rho, mu and eps, the `lk` plain rounds, the
  closing round's coefficient and beta, the end value); `tape tr`: the merge's tape (the `FlatRound`s
  `mergeTapeE` makes of K11's 22 rounds).
* `wsForkRounds_run`: `lk` merge rounds on the tape run, the slot counter moves by `2 lk`.
* `pscEnds_run`: the closing round and the end value: one slot write, **appended at `next`**
  (HA-1's G1 form: the slot written is the counter's value at the write).
* **`hear1_run`**: the size test, the shown value at `sv`, the free slot at the append and the tape
  make `hear1` run; the result is `woOf … ` and the ledger `Gof …`, explicit.
* `publicPart_start`: the start `1 · slot(sv)`'s public part (HA-1 G3 at one slot); `tw` of it is
  `tw` of the shown value (G6 at `n = 1` is K11's `batch_one`).
-/

namespace FlashVerify.Lane.Head.K11Merge

open FlashVerify.Round (tw tw_add tw_mul tw_zero tw_one)
open FlashVerify.Lane.Layers.K4 (pscAfter)
open FlashVerify.Lane.Head.K11
open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.K.Kc
open OnBytes.Model (Fork Psc Aff WsLay WsClaim WsForkOut wsForkStart wsRowPart wsEpsT RoundName)
open Johnson.Desc.First.ForkMerge (claimFits)
open FlashVerify.Pilot.K3Tie (setW)

/-! ## 1. The transcript and the tape -/

/-- **The merge's transcript values**: the batching round's draw, the beginning's sum and eps, the
plain rounds (sent coefficients, challenge), the closing round's sent coefficient and beta, the end
value. -/
structure Tr where
  rho : E
  mu : E
  eps : E
  rs : List (List E × E)
  sY : List E
  beta : E
  vEnd : E

/-- A plain merge round on the tape. -/
def rnd (x : List E × E) : FlatRound := ⟨some RoundName.pscRound.name, 0, 0, x.1, [x.2]⟩

/-- The closing round and the values round. -/
def tail (tr : Tr) : Tape :=
  [⟨some RoundName.pscY.name, 1, 0, tr.sY, [tr.beta]⟩,
   ⟨some RoundName.pscValues.name, 0, 0, [tr.vEnd], []⟩]

/-- **The merge's tape** (what `mergeTapeE` makes of the 22 rounds' views). -/
def tape (tr : Tr) : Tape :=
  ⟨some RoundName.batSigma.name, 0, 1, [], [tr.rho]⟩ ::
  ⟨some RoundName.pscEpsilon.name, 0, 0, [tr.mu], [tr.eps]⟩ :: (tr.rs.map rnd ++ tail tr)

/-! ## 2. One round, the merge rounds -/

theorem fitsT_w2 : (fitsT w2 && heldT w2) = true := by decide
theorem fitsT_wY : (fitsT wY && heldT wY) = true := by decide

/-- One plain round on the tape. -/
theorem roundIn_run (p : Psc) (hp : p.ended = false) (s : List E) (hs : s.length = 2) (r : E)
    (F : Fork) (t : Tape) :
    Fl.roundIn .sum2 p zeroE 0 F (rnd (s, r) :: t) =
      some ((r, { p with claim := OnBytes.Psc.polyAt (w2.complete s p.claim) r,
                         vars := p.vars.push w2, r := p.r.push r }),
            { F with next := F.next + 2 }, t) := by
  match s, hs with
  | [a, b], _ =>
    cases p
    simp only at hp
    subst hp
    rfl

/-- **The merge rounds on the tape**: `n` plain rounds run; the claim is the fold `pscAfter`, the
challenges are appended to `rm` and `p.r`, the slot counter moves by `2 n`. -/
theorem wsForkRounds_run : ∀ (n : ℕ) (rm : Array E) (p : Psc) (F : Fork) (rs : List (List E × E))
    (t : Tape), rs.length = n → (∀ x ∈ rs, x.1.length = 2) → p.ended = false →
    Fl.wsForkRounds n rm p F (rs.map rnd ++ t) =
      some ((rm ++ (rs.map (·.2)).toArray,
             { p with claim := pscAfter (List.replicate n w2) rs p.claim,
                      vars := p.vars ++ (List.replicate n w2).toArray,
                      r := p.r ++ (rs.map (·.2)).toArray }),
            { F with next := F.next + 2 * n }, t)
  | 0, rm, p, F, [], t, _, _, _ => by
    cases p; cases F
    simp [Fl.wsForkRounds, pscAfter, fl_pure]
  | n + 1, rm, p, F, x :: rs, t, hl, hs, hp => by
    have h2 : x.1.length = 2 := hs x (by simp)
    have hl' : rs.length = n := by simpa using hl
    obtain ⟨s, r⟩ := x
    show (Fl.roundIn .sum2 p zeroE 0 >>= fun y => Fl.wsForkRounds n (rm.push y.1) y.2) F
      (rnd (s, r) :: (rs.map rnd ++ t)) = _
    rw [fl_bind, roundIn_run p hp s h2 r F _]
    simp only
    rw [wsForkRounds_run n _ _ _ rs t hl' (fun y hy => hs y (by simp [hy])) (by simpa using hp)]
    cases p; cases F
    simp only [pscAfter, List.replicate_succ, List.map_cons, Option.some.injEq, Prod.mk.injEq,
      Psc.mk.injEq, Fork.mk.injEq, true_and, and_true]
    and_intros
    all_goals first | rfl | (apply Array.toList_inj.mp; simp) | omega

/-! ## 3. The closing round and the end value (one append at `next`) -/

/-- The ledger after the closing round and the end value: the counter moved by 2, the end value
appended at the counter's value `F.next + 1` with factor beta. -/
def endF (F : Fork) (v beta : E) : Fork :=
  setW { F with next := F.next + 2 } (F.next + 1, v, beta)

/-- A slot free for the append at `j`. -/
def Room (F : Fork) (j : ℕ) : Prop :=
  j < F.ns ∧ F.gotF.size = F.ns ∧ F.gotF.getD j true = false ∧ F.vp.size = F.ns

theorem hideRun_one (F : Fork) (j : ℕ) (v f : E) (h : Room F j) :
    F.hideRun j #[v] f = some (setW F (j, v, f)) := by
  have := FlashVerify.Pilot.K3Tie.hideRun_eq F j [v] f
    ⟨by have := h.1; simp only [List.length_cons, List.length_nil]; omega, h.2.1, fun i h1 h2 => by
      rw [show i = j by simp at h2; omega]; exact h.2.2.1⟩
  simpa [FlashVerify.Pilot.K3Tie.applyW, FlashVerify.Pilot.K3Tie.runW] using this

/-- **`pscEnds p 1 1` on the tape**: the closing round (weight `wY`, challenge beta), the end value
read and appended at the counter's value with factor beta. -/
theorem pscEnds_run (p : Psc) (hp : p.ended = false) (F : Fork) (tr : Tr) (hY : tr.sY.length = 1)
    (hR : Room F (F.next + 1)) :
    Fl.pscEnds p 1 1 F (tail tr) =
      some ((F.next + 1, { p with claim := OnBytes.Psc.polyAt (wY.complete tr.sY p.claim) tr.beta,
                                  vars := p.vars.push wY, r := p.r.push tr.beta, ended := true }),
            endF F tr.vEnd tr.beta, []) := by
  obtain ⟨rho, mu, eps, rs, sY, beta, vEnd⟩ := tr
  match sY, hY with
  | [y], _ =>
    cases p
    simp only at hp
    subst hp
    simp only [Fl.pscEnds, Fl.pscRound, fl_bind, fl_must, fl_pure, tail]
    simp only [fitsT_wY, if_true, Bool.not_false, decide_true, Bool.and_self]
    show (Fl.change (·.hideRun (F.next + 1) #[vEnd] beta) >>= _) { F with next := F.next + 1 + 1 } [] = _
    rw [fl_bind]
    simp only [Fl.change]
    rw [hideRun_one { F with next := F.next + 1 + 1 } (F.next + 1) vEnd beta hR]
    rfl

/-! ## 4. The driver, forward -/

/-- The public part of the start `1 · slot(sv)`. -/
def tOf (v : E) : E := addE (addE zeroE (mulE zeroE oneE)) (mulE (mulE oneE oneE) v)

theorem publicPart_start (F : Fork) (sv : ℕ) (v : E) (h : F.shown sv = some v) :
    F.publicPart (wsForkStart #[sv] #[oneE]) = some (tOf v) := by
  simp [Fork.publicPart, wsForkStart, Aff.addMul, Aff.slot, h, tOf]

theorem tw_tOf (v : E) : tw (tOf v) = tw v := by
  simp [tOf, tw_add, tw_mul, tw_zero, tw_one]

/-- The merge's sumcheck as the beginning leaves it. -/
def pB (fst : ℕ) (tr : Tr) (v : E) : Psc :=
  { target := tOf v, first := fst, eps := tr.eps, claim := addE tr.mu (mulE tr.eps (tOf v)) }

/-- The merge's sumcheck after the beginning. -/
def p0 (sv first : ℕ) (tr : Tr) (v : E) : Psc :=
  { target := tOf v, first := first, eps := tr.eps,
    claim := addE tr.mu (mulE tr.eps (tOf v)), start := wsForkStart #[sv] #[oneE], started := true }

/-- **What the driver leaves**, explicit. -/
def woOf (lay : WsLay) (c : WsClaim) (sv : ℕ) (F : Fork) (tr : Tr) (v : E) : WsForkOut :=
  let rm : Array E := (Array.emptyWithCapacity lay.lk) ++ (tr.rs.map (·.2)).toArray
  let q := p0 sv F.next tr v
  { fvp := tr.vEnd, beta := tr.beta, rm := rm, sFv := F.next + 2 * lay.lk + 2
    p := { q with claim := OnBytes.Psc.polyAt (wY.complete tr.sY
                    (pscAfter (List.replicate lay.lk w2) tr.rs q.claim)) tr.beta,
                  vars := (q.vars ++ (List.replicate lay.lk w2).toArray).push wY,
                  r := (q.r ++ (tr.rs.map (·.2)).toArray).push tr.beta, ended := true }
    recs := [wsRowPart lay c (mulE oneE (wsEpsT lay c rm))] }

/-- **The ledger the driver leaves**: counter `+ 2 lk + 3`, the end value appended at
`next + 2 lk + 2` with factor beta. -/
def Gof (lk : ℕ) (F : Fork) (tr : Tr) : Fork :=
  endF { F with next := F.next + 1 + 2 * lk } tr.vEnd tr.beta

/-- **`hear1` runs on the merge's tape**: the size test, the value shown at `sv`, the transcript's
round sizes and a free slot at the end value's append make the driver run, with result `woOf` and
ledger `Gof`, the tape used up. -/
theorem hear1_run (lay : WsLay) (c : WsClaim) (sv : ℕ) (F : Fork) (tr : Tr) (v : E)
    (hsz : c.ui < lay.U.size) (hfit : claimFits lay c = true) (hv : F.shown sv = some v)
    (hl : tr.rs.length = lay.lk) (hs : ∀ x ∈ tr.rs, x.1.length = 2) (hY : tr.sY.length = 1)
    (hR : Room F (F.next + 2 * lay.lk + 2)) :
    hear1 lay c sv F (tape tr) = some (woOf lay c sv F tr v, Gof lay.lk F tr, []) := by
  have hpp := publicPart_start F sv v hv
  unfold hear1
  simp only [fl_bind, fl_must, fl_pure, hsz, hfit, decide_true, Bool.and_self, if_true]
  -- the batching round
  have hb : Fl.batch 1 F (tape tr) = some (#[oneE], F, ⟨some RoundName.pscEpsilon.name, 0, 0,
      [tr.mu], [tr.eps]⟩ :: (tr.rs.map rnd ++ tail tr)) := rfl
  rw [hb]
  simp only
  have hpub : Fl.publicPart (wsForkStart #[sv] #[oneE]) F (⟨some RoundName.pscEpsilon.name, 0, 0,
      [tr.mu], [tr.eps]⟩ :: (tr.rs.map rnd ++ tail tr)) = some (tOf v, F, ⟨some
      RoundName.pscEpsilon.name, 0, 0, [tr.mu], [tr.eps]⟩ :: (tr.rs.map rnd ++ tail tr)) := by
    simp [Fl.publicPart, Fl.ask, hpp]
  rw [hpub]
  simp only
  have hbeg : Fl.pscBeginAt (tOf v) F (⟨some RoundName.pscEpsilon.name, 0, 0, [tr.mu], [tr.eps]⟩ ::
      (tr.rs.map rnd ++ tail tr)) = some (pB F.next tr v, ({ F with next := F.next + 1 } : Fork),
        tr.rs.map rnd ++ tail tr) := rfl
  rw [hbeg]
  simp only
  rw [wsForkRounds_run lay.lk _ _ _ tr.rs (tail tr) hl hs rfl]
  simp only
  have hR' : Room ({ F with next := F.next + 1 + 2 * lay.lk } : Fork)
      (({ F with next := F.next + 1 + 2 * lay.lk } : Fork).next + 1) := by
    have e : F.next + 1 + 2 * lay.lk + 1 = F.next + 2 * lay.lk + 2 := by omega
    unfold Room at hR ⊢
    simpa [e] using hR
  rw [pscEnds_run _ rfl { F with next := F.next + 1 + 2 * lay.lk } tr hY hR']
  simp only
  have hsh : Fl.shown (F.next + 1 + 2 * lay.lk + 1) (Gof lay.lk F tr) [] =
      some (tr.vEnd, Gof lay.lk F tr, []) := by
    simp only [Fl.shown, Fl.ask, Gof, endF, Fork.shown, setW, Option.map_eq_some_iff]
    refine ⟨tr.vEnd, ?_, rfl⟩
    obtain ⟨h1, h2, -, h4⟩ := hR
    rw [show F.next + 1 + 2 * lay.lk + 1 = F.next + 2 * lay.lk + 2 by omega]
    simp [h1, h2, h4, Array.getD_eq_getD_getElem?]
  simp only [Gof] at hsh
  rw [hsh]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  unfold woOf p0
  have e : F.next + 1 + 2 * lay.lk + 1 = F.next + 2 * lay.lk + 2 := by omega
  simp [pB, e]
  all_goals rfl

end FlashVerify.Lane.Head.K11Merge
