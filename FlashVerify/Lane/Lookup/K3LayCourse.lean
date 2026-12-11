import FlashVerify.Lane.Lookup.K3LayRefine
import FlashVerify.Lane.Lookup.K3Parts
import FlashVerify.Lane.Lookup.K3Keys
import FlashVerify.Lane.Lookup.K3Table
import FlashVerify.Lane.Lookup.K3Open
import FlashVerify.Lane.Lookup.K3Bits
import FlashVerify.Lane.Lookup.K3Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3-lay piece 3: the `Course` stages as chunk-level lemmas

Notes: `docs/lane-notes/K3-lay-course.md`. For each of the ten stages of `K3Place.Course`
(`K3LayRefine.StageEats`), a value-level spec of what the stage's rows must establish on the
stage's window `w` of views, and the lemma "spec ⇒ `StageEats` of that stage on `w`", proved from
this lane's spec lemmas (`K3Parts`, `K3Keys`, `K3Prod`, `K3Open`, `K3Bits`). Then
`course_of_rows`: the ten specs and `Tail` give `Course` on the concatenated windows.

The specs are what the (not yet built) HA-1 small-step hear runs must provide; the draw stages
(1, 2, 5, 9) need no arithmetic, only K3-C's row cells for the view.

* Atomic: `draw_eats` (`DrawOk`), `draws_eats` (`DrawsOk`), `sum_eats` (`SumOk`: one masked
  sumcheck, HA-1's Sum composite), `level_eats` (`LevelOk`: one `ProdV.level`), `open_eats`
  (`OpenOk`), `bits_eats` (`BitsOk`).
* Chains: `REats` (levels of a `ProdV.run`, `run_eats`), `KEats` (runs of `keysV`, `keys_eats`);
  `partsOk_app`, `tieOk_app` (the step conditions survive appending later views).
* Stages: `stage1` … `stage10`; `crun_of_stages`; `course_of_rows`.
-/

namespace FlashVerify.Lane.Lookup.K3LayCourse

open OnBytes (E zeroE isZeroE)
open OnBytes.Model (Aff Fork orderDefault)
open VerifiableInference.Desc.Part.MaskedSum
open VerifiableInference.Desc.First.ProdV (Carried LevelOut elementsAlone)
open VerifiableInference.Desc.K3 (Hr Face sumV drawsV drawV partsV tieV keysV openV leafVars
  bitsCall roundsOf)
open FlashVerify.Pilot.K3Tie
open FlashVerify.Lane.Lookup.K3LayRefine (Eats CW StageEats CRun Tail gOf course_of_run)
open FlashVerify.Lane.Lookup.K3Place (Course F3 cTOf)

/-! ## 0. Windows followed by anything -/

theorem take_app {α : Type} {w t : List α} {n : ℕ} (h : n ≤ w.length) :
    (w ++ t).take n = w.take n := List.take_append_of_le_length h

theorem drop_app {α : Type} {w t : List α} {n : ℕ} (h : n ≤ w.length) :
    (w ++ t).drop n = w.drop n ++ t := List.drop_append_of_le_length h

theorem take_app_eq {α : Type} {w t : List α} {n : ℕ} (h : w.length = n) :
    (w ++ t).take n = w := by
  subst h; simp

theorem drop_app_eq {α : Type} {w t : List α} {n : ℕ} (h : w.length = n) :
    (w ++ t).drop n = t := by
  subst h; simp

/-! ## 1. Atomic eats -/

/-- **One draw view** (`drawV`): the window is one view, alone, whose round draws exactly `x`. No
arithmetic: K3-C's row cells for the view (`drawn`). -/
def DrawOk (F : Fork) (w : List Fmt.RoundView) (x : E) (G : Fork) : Prop :=
  ∃ r ys, w = [r] ∧ elementsAlone [r] = true ∧ roundOf 0 1 r = some (ys, [x]) ∧ G = F

theorem draw_eats {F G : Fork} {w : List Fmt.RoundView} {x : E} (h : DrawOk F w x G) :
    Eats drawV F w x G := by
  obtain ⟨r, ys, rfl, hal, ho, rfl⟩ := h
  intro tail
  exact K3Parts.drawV_eq _ ([r] ++ tail) r ys x rfl hal ho

/-- **One view of `n` draws** (`drawsV n`). No arithmetic. -/
def DrawsOk (n : ℕ) (F : Fork) (w : List Fmt.RoundView) (x : Array E) (G : Fork) : Prop :=
  ∃ r ys zs, w = [r] ∧ elementsAlone [r] = true ∧ roundOf 0 n r = some (ys, zs) ∧
    x = zs.toArray ∧ G = F

theorem draws_eats {n : ℕ} {F G : Fork} {w : List Fmt.RoundView} {x : Array E}
    (h : DrawsOk n F w x G) : Eats (drawsV n) F w x G := by
  obtain ⟨r, ys, zs, rfl, hal, ho, hx, hG⟩ := h
  intro tail
  exact (K3Parts.drawsV_eq n F G ([r] ++ tail) tail x).2 ⟨r, ys, zs, rfl, hal, ho, hx, hG⟩

/-- **What one masked sumcheck's rows must give** (HA-1's Sum composite: G4 begin, the rounds, G5,
G1 writes, G9 end term, G8 row): the window is exactly the call's rounds, read as `R`; `C`'s public
part is `T`; Y's β is not 0; the slots used are free. Hypotheses of `K3Parts.sumV_eq`. -/
structure SumOk (C : Aff) (k : Call) (e : Ends) (F : Fork) (w : List Fmt.RoundView) (T : E)
    (R : Read) : Prop where
  len : w.length = roundsOf k
  he : k.ends = some e
  hs : shapeOk k = true
  hT : F.publicPart C = some T
  hal : elementsAlone w = true
  hR : readAll k w = some R
  hn : R.values.length = e.n
  hU : (hidingAt (k.all.zip (R.rounds.map (·.2)))).1.length = ownSlots k.all
  hβ : isZeroE (betaR R) = false
  hv : F.vp.size = F.ns
  hm : F.mf.size = F.ns
  hfree : FreeIn F F.next (F.next + ownSlots k.all + R.values.length)

theorem sum_eats {C : Aff} {k : Call} {e : Ends} {F : Fork} {w : List Fmt.RoundView} {T : E}
    {R : Read} (endTerm : List E → List E → E) (h : SumOk C k e F w T R) :
    Eats (sumV C k endTerm) F w
      (heardOf C k F T R, rowForm (heardOf C k F T R) (endTerm (R.rounds.map (·.2)) R.values) {})
      (applyW (fork1 k F R) (wholeW k F R)) := by
  intro tail
  have ht : (w ++ tail).take (roundsOf k) = w := take_app_eq h.len
  rw [K3Parts.sumV_eq C k e endTerm F (w ++ tail) T R h.he h.hs h.hT (by rw [ht]; exact h.hal)
    (by rw [ht]; exact h.hR) h.hn h.hU h.hβ h.hv h.hm h.hfree, drop_app_eq h.len]

/-- **What one `ProdV.level`'s rows must give** (HA-1's Level composite: a Sum with end term
`vL·vR`, then G11 step down): the window is the `m + 3` sumcheck rounds `w` and the LINE view
`line` drawing `xi`. Hypotheses of `K3Prod.level_eq`. -/
structure LevelOk (m : ℕ) (z : Array E) (order : List ℕ) (C : Aff) (F : Fork)
    (w : List Fmt.RoundView) (line : Fmt.RoundView) (T : E) (R : Read) (s : List E) (xi : E) :
    Prop where
  len : w.length = m + 3
  hal : elementsAlone (w ++ [line]) = true
  hT : F.publicPart C = some T
  hR : readAll (K3Prod.levelCall m z order) w = some R
  hxi : roundOf 0 1 line = some (s, [xi])
  hβ : isZeroE (betaR R) = false
  hv : F.vp.size = F.ns
  hm : F.mf.size = F.ns
  hfree : FreeIn F F.next (F.next + ownSlots (K3Prod.levelCall m z order).all + 2)

theorem level_eats {m : ℕ} {z : Array E} {order : List ℕ} {C : Aff} {F : Fork}
    {w : List Fmt.RoundView} {line : Fmt.RoundView} {T : E} {R : Read} {s : List E} {xi : E}
    (h : LevelOk m z order C F w line T R s xi) :
    Eats (Hr.of (VerifiableInference.Desc.First.ProdV.level m z order C)) F (w ++ [line])
      (K3Prod.levelOut m z order F R xi
        (rowForm (heardOf C (K3Prod.levelCall m z order) F T R)
          (K3Prod.levelEnd (R.rounds.map (·.2)) R.values) {}))
      (applyW (fork1 (K3Prod.levelCall m z order) F R) (wholeW (K3Prod.levelCall m z order) F R)) := by
  intro tail
  have h4 : ((w ++ [line]) ++ tail).take (m + 4) = w ++ [line] :=
    take_app_eq (by simp [h.len])
  have h3 : ((w ++ [line]) ++ tail).take (m + 3) = w := by
    rw [List.append_assoc]; exact take_app_eq h.len
  have hl : ((w ++ [line]) ++ tail).drop (m + 3) = line :: tail := by
    rw [List.append_assoc]; exact drop_app_eq h.len
  exact K3Prod.level_eq m z order C F ((w ++ [line]) ++ tail) T R line tail s xi
    (by rw [h4]; exact h.hal) h.hT (by rw [h3]; exact h.hR) hl h.hxi h.hβ h.hv h.hm h.hfree

/-- **What `openV`'s rows must give** (G3 for `T`, a counter move, G13 for the heard record).
Hypotheses of `K3Open.openV_eq`. -/
structure OpenOk (C : Aff) (vs : List Var) (F : Fork) (w : List Fmt.RoundView) (T : E) (R : Read) :
    Prop where
  len : w.length = vs.length + 1
  hs : shapeOk (K3Open.openCall vs) = true
  hT : F.publicPart C = some T
  hal : elementsAlone w = true
  hR : readAll (K3Open.openCall vs) w = some R

theorem open_eats {C : Aff} {vs : List Var} {F : Fork} {w : List Fmt.RoundView} {T : E}
    {R : Read} (h : OpenOk C vs F w T R) :
    Eats (openV C vs) F w (heardOf C (K3Open.openCall vs) F T R)
      { F with next := F.next + ownSlots vs } := by
  intro tail
  have ht : (w ++ tail).take (vs.length + 1) = w := take_app_eq h.len
  rw [K3Open.openV_eq C vs F (w ++ tail) T R h.hs h.hT (by rw [ht]; exact h.hal)
    (by rw [ht]; exact h.hR), drop_app_eq h.len]

/-- **What the bits' sumcheck rows must give** (Sum composite with G9 `EndBits`). Hypotheses of
`K3Bits.bits_eq`. -/
structure BitsOk (z : List E) (F : Fork) (w : List Fmt.RoundView) (R : Read) : Prop where
  len : w.length = roundsOf (bitsCall z)
  hal : elementsAlone w = true
  hR : readAll (bitsCall z) w = some R
  hn : R.values.length = 1
  hr : R.rounds.length = z.length + 1
  hβ : isZeroE (betaR R) = false
  hv : F.vp.size = F.ns
  hm : F.mf.size = F.ns
  hfree : FreeIn F F.next (F.next + (2 * z.length + 3) + 1)

theorem bits_eats {z : List E} {F : Fork} {w : List Fmt.RoundView} {R : Read}
    (h : BitsOk z F w R) :
    Eats (sumV (Aff.ofConst zeroE) (bitsCall z) K3Bits.bitsEnd) F w
      (heardOf (Aff.ofConst zeroE) (bitsCall z) F zeroE R,
        rowForm (heardOf (Aff.ofConst zeroE) (bitsCall z) F zeroE R)
          (K3Bits.bitsEnd (R.rounds.map (·.2)) R.values) {})
      (applyW (fork1 (bitsCall z) F R) (wholeW (bitsCall z) F R)) := by
  intro tail
  have ht : (w ++ tail).take (roundsOf (bitsCall z)) = w := take_app_eq h.len
  rw [K3Bits.bits_eq z F (w ++ tail) R (by rw [ht]; exact h.hal) (by rw [ht]; exact h.hR) h.hn
    h.hr h.hβ h.hv h.hm h.hfree, drop_app_eq h.len]

/-! ## 2. Chains: steps, levels, runs -/

theorem stepOk_app {dY n : ℕ} {s : K3Parts.Step} {C : Aff} {F : Fork} {w t : List Fmt.RoundView}
    (hl : 3 ≤ w.length) (h : K3Parts.StepOk dY n s C F w) : K3Parts.StepOk dY n s C F (w ++ t) := by
  unfold K3Parts.StepOk at h ⊢
  rw [take_app hl]
  exact h

/-- The parts' step conditions read only the window. -/
theorem partsOk_app : ∀ (ss : List K3Parts.Step) (C : Aff) (F : Fork) (w t : List Fmt.RoundView),
    3 * ss.length ≤ w.length → K3Parts.PartsOk ss C F w → K3Parts.PartsOk ss C F (w ++ t)
  | [], _, _, _, _, _, _ => trivial
  | _ :: ss, _, _, w, t, hl, ⟨h1, h2⟩ => by
    simp only [List.length_cons] at hl
    refine And.intro (stepOk_app (by omega) h1) ?_
    rw [drop_app (w := w) (t := t) (n := 3) (by omega)]
    exact partsOk_app ss _ _ (w.drop 3) t (by simp only [List.length_drop]; omega) h2

/-- The tie's fold-step conditions read only the window. -/
theorem tieOk_app : ∀ (ss : List K3Parts.Step) (t0 : K3Parts.TieS) (F : Fork)
    (w t : List Fmt.RoundView),
    3 * ss.length ≤ w.length → K3Parts.TieOk ss t0 F w → K3Parts.TieOk ss t0 F (w ++ t)
  | [], _, _, _, _, _, _ => trivial
  | _ :: ss, _, _, w, t, hl, ⟨h1, h2⟩ => by
    simp only [List.length_cons] at hl
    refine And.intro (stepOk_app (by omega) h1) ?_
    rw [drop_app (w := w) (t := t) (n := 3) (by omega)]
    exact tieOk_app ss _ _ (w.drop 3) t (by simp only [List.length_drop]; omega) h2

/-- **A `ProdV.run` eats its levels' windows**, one after the other: each level eats its window
(`level_eats`) at the carried point and form, then `next`. -/
inductive REats (m0 : ℕ) (orders : ℕ → List ℕ) :
    ℕ → Carried → Fork → List Fmt.RoundView → Carried → Fork → Prop
  | zero (s : Carried) (F : Fork) : REats m0 orders 0 s F [] s F
  | succ (n : ℕ) (s : Carried) (F : Fork) (w : List Fmt.RoundView) (s' : Carried) (F' : Fork)
      (wl : List Fmt.RoundView) (o : LevelOut) (G : Fork) :
      REats m0 orders n s F w s' F' →
      Eats (Hr.of (VerifiableInference.Desc.First.ProdV.level (m0 + n) s'.point (orders (m0 + n))
        s'.form)) F' wl o G →
      REats m0 orders (n + 1) s F (w ++ wl) (K3Prod.next s' o) G

theorem run_eats {m0 : ℕ} {orders : ℕ → List ℕ} {n : ℕ} {s : Carried} {F : Fork}
    {w : List Fmt.RoundView} {s' : Carried} {F' : Fork} (h : REats m0 orders n s F w s' F') :
    Eats (Hr.of (VerifiableInference.Desc.First.ProdV.run m0 n orders s)) F w s' F' := by
  induction h with
  | zero s F => intro tail; exact K3Prod.run_zero m0 orders s F tail
  | succ n s F w s' F' wl o G _ hl ih =>
    intro tail
    show VerifiableInference.Desc.First.ProdV.run m0 (n + 1) orders s F ((w ++ wl) ++ tail) = _
    have e1 : VerifiableInference.Desc.First.ProdV.run m0 n orders s F (w ++ (wl ++ tail)) =
        some (s', F', wl ++ tail) := ih (wl ++ tail)
    have e2 : VerifiableInference.Desc.First.ProdV.level (m0 + n) s'.point (orders (m0 + n))
        s'.form F' (wl ++ tail) = some (o, G, tail) := hl tail
    rw [K3Prod.run_succ, List.append_assoc, e1]
    show VerifiableInference.Desc.First.ProdV.turn (orders (m0 + n)) s' (m0 + n) F' (wl ++ tail) = _
    rw [K3Prod.turn_eq, e2]
    all_goals rfl

/-- **`keysV` eats its runs' windows**, one run per (part, root) pair (the shape of
`K3Keys.Keys`). -/
inductive KEats (f : Face) :
    List (ℕ × ℕ) → List Aff → Array Aff → Fork → List Fmt.RoundView → K3Keys.Out → Fork → Prop
  | nilL (Cs : List Aff) (rows : Array Aff) (F : Fork) : KEats f [] Cs rows F [] (rows, []) F
  | nilR (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) (rows : Array Aff) (F : Fork) :
      KEats f (x :: xs) [] rows F [] (rows, []) F
  | cons (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) (C : Aff) (Cs : List Aff) (rows : Array Aff) (F : Fork)
      (w1 w2 : List Fmt.RoundView) (k : Carried) (G : Fork) (y : K3Keys.Out) (H : Fork) :
      Eats (Hr.of (VerifiableInference.Desc.First.ProdV.run 0 x.1 (f.orders x.2)
        { rows := rows, point := #[], form := C })) F w1 k G →
      KEats f xs Cs k.rows G w2 y H →
      KEats f (x :: xs) (C :: Cs) rows F (w1 ++ w2) (y.1, (k.point, k.form) :: y.2) H

theorem keys_eats {f : Face} {xs : List (ℕ × ℕ)} {Cs : List Aff} {rows : Array Aff} {F : Fork}
    {w : List Fmt.RoundView} {y : K3Keys.Out} {H : Fork} (h : KEats f xs Cs rows F w y H) :
    Eats (keysV f xs Cs rows) F w y H := by
  induction h with
  | nilL Cs rows F =>
    intro tail
    exact (K3Keys.keysV_iff f [] Cs rows F tail _ F tail).2 (.nilL _ _ _ _)
  | nilR x xs rows F =>
    intro tail
    exact (K3Keys.keysV_iff f (x :: xs) [] rows F tail _ F tail).2 (.nilR _ _ _ _ _)
  | cons x xs C Cs rows F w1 w2 k G y H h1 _ ih =>
    intro tail
    rw [List.append_assoc]
    exact (K3Keys.keysV_iff f (x :: xs) (C :: Cs) rows F (w1 ++ (w2 ++ tail)) _ H tail).2
      (.cons x xs C Cs rows F (w1 ++ (w2 ++ tail)) k G (w2 ++ tail) y H tail (h1 (w2 ++ tail))
        ((K3Keys.keysV_iff f xs Cs k.rows G (w2 ++ tail) y H tail).1 (ih tail)))

/-! ## 3. The ten stages -/

/-- Stage 1 (theta): shifted, one draw view from `F3 F0`; unshifted, no view and `theta = 0`. -/
def Spec1 (f : Face) (c : CW) (w : List Fmt.RoundView) : Prop :=
  (f.shifted = true → DrawOk (F3 c.F0) w c.theta c.F4) ∧
  (f.shifted = false → w = [] ∧ c.theta = zeroE ∧ c.F4 = F3 c.F0)

theorem stage1 (f : Face) (c : CW) (w : List Fmt.RoundView) (h : Spec1 f c w) :
    StageEats f 1 c w := by
  simp only [StageEats]
  cases hs : f.shifted
  · obtain ⟨rfl, h1, h2⟩ := h.2 hs
    intro tail
    rw [h1, h2]
    all_goals rfl
  · intro tail
    exact draw_eats (h.1 hs) tail

/-- Stage 2 (alpha): one draw view. -/
abbrev Spec2 (_ : Face) (c : CW) (w : List Fmt.RoundView) : Prop := DrawOk c.F4 w c.alpha c.F5

theorem stage2 (f : Face) (c : CW) (w : List Fmt.RoundView) (h : Spec2 f c w) :
    StageEats f 2 c w := by
  simp only [StageEats]
  exact draw_eats h

/-- What `tieV` returns from its first step `s0` and fold steps `ss` (`K3Parts.tieV_eq`). -/
def tieOut (a : E) (F : Fork) (s0 : K3Parts.Step) (ss : List K3Parts.Step) :
    (Array Aff × ℕ × Array ℕ) × Fork :=
  ((((K3Parts.tieRun ss (K3Parts.tieInit a F s0) (K3Parts.tieG0 F s0)).1.1,
    (K3Parts.tie0 F s0).sEnd,
    (K3Parts.tieRun ss (K3Parts.tieInit a F s0) (K3Parts.tieG0 F s0)).1.2.2.push
      (K3Parts.tieRun ss (K3Parts.tieInit a F s0) (K3Parts.tieG0 F s0)).1.2.1)),
    (K3Parts.tieRun ss (K3Parts.tieInit a F s0) (K3Parts.tieG0 F s0)).2)

/-- Stage 3 (`tieV`): the first step (3 rounds, `noVar 3 3`) and `planes − 2` fold steps
(3 rounds each, `noVar 3 2`), each a Sum composite (`StepOk`), and the stage's values. -/
def Spec3 (f : Face) (c : CW) (w : List Fmt.RoundView) : Prop :=
  ∃ (s0 : K3Parts.Step) (ss : List K3Parts.Step), f.planes - 2 = ss.length ∧
    w.length = 3 + 3 * ss.length ∧
    K3Parts.StepOk 3 3 s0 (Aff.ofConst zeroE) c.F5 w ∧
    K3Parts.TieOk ss (K3Parts.tieInit (f.factor c.theta c.alpha) c.F5 s0)
      (K3Parts.tieG0 c.F5 s0) (w.drop 3) ∧
    c.tie = (tieOut (f.factor c.theta c.alpha) c.F5 s0 ss).1 ∧
    c.F6 = (tieOut (f.factor c.theta c.alpha) c.F5 s0 ss).2

theorem stage3 (f : Face) (c : CW) (w : List Fmt.RoundView) (h : Spec3 f c w) :
    StageEats f 3 c w := by
  obtain ⟨s0, ss, hw, hl, h0, hss, ht, hF⟩ := h
  simp only [StageEats]
  intro tail
  have hd : ((w ++ tail).drop 3).drop (3 * ss.length) = tail := by
    rw [List.drop_drop]; exact drop_app_eq (by omega)
  have htie : K3Parts.TieOk ss (K3Parts.tieInit (f.factor c.theta c.alpha) c.F5 s0)
      (K3Parts.tieG0 c.F5 s0) ((w ++ tail).drop 3) := by
    rw [drop_app (w := w) (t := tail) (n := 3) (by omega)]
    exact tieOk_app ss _ _ (w.drop 3) tail (by simp only [List.length_drop]; omega) hss
  rw [K3Parts.tieV_eq f.planes _ c.F5 (w ++ tail) s0 ss hw (stepOk_app (by omega) h0) htie, hd,
    ht, hF]
  all_goals rfl

/-- Stage 4 (`partsV`): `#parts − 1` steps (3 rounds each, `noVar 2 2`), each a Sum composite
(`StepOk`), and the stage's values. -/
def Spec4 (f : Face) (c : CW) (w : List Fmt.RoundView) : Prop :=
  ∃ ss : List K3Parts.Step, ss.length = f.parts.length - 1 ∧ w.length = 3 * ss.length ∧
    K3Parts.PartsOk ss (Aff.slot c.tie.2.1) c.F6 w ∧
    c.pr = (K3Parts.partsRun ss c.tie.1 (Aff.slot c.tie.2.1) c.F6).1 ∧
    c.F7 = (K3Parts.partsRun ss c.tie.1 (Aff.slot c.tie.2.1) c.F6).2

theorem stage4 (f : Face) (c : CW) (w : List Fmt.RoundView) (h : Spec4 f c w) :
    StageEats f 4 c w := by
  obtain ⟨ss, hn, hl, hp, h1, h2⟩ := h
  simp only [StageEats]
  intro tail
  rw [← hn, K3Parts.partsV_eq ss c.tie.1 _ c.F6 (w ++ tail)
    (partsOk_app ss _ _ w tail (by omega) hp), drop_app_eq hl, h1, h2]

/-- Stage 5 (rho): one view of `mu` draws. -/
abbrev Spec5 (f : Face) (c : CW) (w : List Fmt.RoundView) : Prop := DrawsOk f.mu c.F7 w c.rho c.F8

theorem stage5 (f : Face) (c : CW) (w : List Fmt.RoundView) (h : Spec5 f c w) :
    StageEats f 5 c w := by
  simp only [StageEats]
  exact draws_eats h

/-- Stage 6 (`keysV`): one `ProdV.run` per part, each a chain of levels (`REats` of `LevelOk`s). -/
abbrev Spec6 (f : Face) (c : CW) (w : List Fmt.RoundView) : Prop :=
  KEats f f.parts.zipIdx c.pr.2 c.pr.1 c.F8 w c.ks c.F9

theorem stage6 (f : Face) (c : CW) (w : List Fmt.RoundView) (h : Spec6 f c w) :
    StageEats f 6 c w := by
  simp only [StageEats]
  exact keys_eats h

/-- Stage 7 (the table's `ProdV.run mu d`): a chain of `d` levels. -/
abbrev Spec7 (f : Face) (c : CW) (w : List Fmt.RoundView) : Prop :=
  REats f.mu orderDefault f.d
    { rows := c.ks.1, point := c.rho.reverse, form := cTOf f c.tie.2.2 c.rho.reverse }
    c.F9 w c.table c.F10

theorem stage7 (f : Face) (c : CW) (w : List Fmt.RoundView) (h : Spec7 f c w) :
    StageEats f 7 c w := by
  simp only [StageEats]
  exact run_eats h

/-- Stage 8 (leaves, `openV`): the open call's rounds and the stage's values. -/
def Spec8 (f : Face) (c : CW) (w : List Fmt.RoundView) : Prop :=
  ∃ (T : E) (R : Read), OpenOk c.table.form (leafVars f c.table.point) c.F10 w T R ∧
    c.leaves = heardOf c.table.form (K3Open.openCall (leafVars f c.table.point)) c.F10 T R ∧
    c.F11 = { c.F10 with next := c.F10.next + ownSlots (leafVars f c.table.point) }

theorem stage8 (f : Face) (c : CW) (w : List Fmt.RoundView) (h : Spec8 f c w) :
    StageEats f 8 c w := by
  obtain ⟨T, R, ho, h1, h2⟩ := h
  simp only [StageEats]
  rw [h1, h2]
  exact open_eats ho

/-- Stage 9 (r5): one view of `mu + d` draws. -/
abbrev Spec9 (f : Face) (c : CW) (w : List Fmt.RoundView) : Prop :=
  DrawsOk (f.mu + f.d) c.F11 w c.r5 c.F12

theorem stage9 (f : Face) (c : CW) (w : List Fmt.RoundView) (h : Spec9 f c w) :
    StageEats f 9 c w := by
  simp only [StageEats]
  exact draws_eats h

/-- Stage 10 (bits, `sumV`): the bits' sumcheck and the stage's values. -/
def Spec10 (_ : Face) (c : CW) (w : List Fmt.RoundView) : Prop :=
  ∃ R : Read, BitsOk c.r5.reverse.toList c.F12 w R ∧
    c.bits = (heardOf (Aff.ofConst zeroE) (bitsCall c.r5.reverse.toList) c.F12 zeroE R,
      rowForm (heardOf (Aff.ofConst zeroE) (bitsCall c.r5.reverse.toList) c.F12 zeroE R)
        (K3Bits.bitsEnd (R.rounds.map (·.2)) R.values) {}) ∧
    c.F13 = applyW (fork1 (bitsCall c.r5.reverse.toList) c.F12 R)
      (wholeW (bitsCall c.r5.reverse.toList) c.F12 R)

theorem stage10 (f : Face) (c : CW) (w : List Fmt.RoundView) (h : Spec10 f c w) :
    StageEats f 10 c w := by
  obtain ⟨R, hb, h1, h2⟩ := h
  simp only [StageEats]
  rw [h1, h2]
  exact bits_eats hb

/-! ## 4. The course from the stages -/

theorem crun_snoc {f : Face} {c : CW} {i : ℕ} {a b : List Fmt.RoundView} (h : CRun f c i a)
    (e : StageEats f (i + 1) c b) : CRun f c (i + 1) (a ++ b) :=
  (K3LayRefine.run_succ f c i (a ++ b)).2 ⟨a, b, rfl, h, e⟩

/-- **The ten stages run in order** on the concatenated windows. -/
theorem crun_of_stages (f : Face) (c : CW)
    (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : List Fmt.RoundView)
    (e1 : StageEats f 1 c w1) (e2 : StageEats f 2 c w2) (e3 : StageEats f 3 c w3)
    (e4 : StageEats f 4 c w4) (e5 : StageEats f 5 c w5) (e6 : StageEats f 6 c w6)
    (e7 : StageEats f 7 c w7) (e8 : StageEats f 8 c w8) (e9 : StageEats f 9 c w9)
    (e10 : StageEats f 10 c w10) :
    CRun f c 10 (w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8 ++ w9 ++ w10) := by
  have h0 : CRun f c 0 [] := rfl
  have h := crun_snoc (i := 9) (crun_snoc (i := 8) (crun_snoc (i := 7) (crun_snoc (i := 6)
    (crun_snoc (i := 5) (crun_snoc (i := 4) (crun_snoc (i := 3) (crun_snoc (i := 2)
    (crun_snoc (i := 1) (crun_snoc (i := 0) h0 e1) e2) e3) e4) e5) e6) e7) e8) e9) e10
  simpa only [List.nil_append, List.append_assoc] using h

/-- **What the place's rows must establish**, stage by stage, on the stages' windows. -/
structure RowSpecs (f : Face) (c : CW) (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : List Fmt.RoundView) :
    Prop where
  s1 : Spec1 f c w1
  s2 : Spec2 f c w2
  s3 : Spec3 f c w3
  s4 : Spec4 f c w4
  s5 : Spec5 f c w5
  s6 : Spec6 f c w6
  s7 : Spec7 f c w7
  s8 : Spec8 f c w8
  s9 : Spec9 f c w9
  s10 : Spec10 f c w10

/-- **The course from the rows' specs**: in `CRun` form (as `layQ'`'s invariant uses it). -/
theorem crun_of_rows (f : Face) (c : CW) (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : List Fmt.RoundView)
    (hs : RowSpecs f c w1 w2 w3 w4 w5 w6 w7 w8 w9 w10) :
    CRun f c 10 (w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8 ++ w9 ++ w10) :=
  crun_of_stages f c w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 (stage1 f c w1 hs.s1) (stage2 f c w2 hs.s2)
    (stage3 f c w3 hs.s3) (stage4 f c w4 hs.s4) (stage5 f c w5 hs.s5) (stage6 f c w6 hs.s6)
    (stage7 f c w7 hs.s7) (stage8 f c w8 hs.s8) (stage9 f c w9 hs.s9) (stage10 f c w10 hs.s10)

/-- **`Course` from the rows' specs and the tail** (`Tail`: piece 2's finish checks). -/
theorem course_of_rows (f : Face) (c : CW) (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : List Fmt.RoundView)
    (hs : RowSpecs f c w1 w2 w3 w4 w5 w6 w7 w8 w9 w10) (ht : Tail f c) :
    Course f c.F0 (w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8 ++ w9 ++ w10) (gOf f c) c.F13 [] :=
  course_of_run f c _ (crun_of_rows f c w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 hs) ht

end FlashVerify.Lane.Lookup.K3LayCourse
