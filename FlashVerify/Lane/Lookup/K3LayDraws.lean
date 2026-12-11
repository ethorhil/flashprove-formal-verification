import FlashVerify.Lane.Lookup.K3LayTie

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, row A step 3 (draw part): `at1`/`at2`/`at5`/`at9` are lemmas, not circuit outputs

`K3Lloc.LayChunkObl` asks, at the four draw stages, that the stage's window is the one view at that
stage's round, that the course value `c.theta`/`c.alpha`/`c.rho`/`c.r5` is what that view drew, and
that the ledger fork does not move (ruling 109). Under ruling 211 (1) the obligation is concluded at
the tie, so these come out of the **choice of `c`** from the views the run certifies:

* `drawOf rs k`, `drawsOf rs k`: the value(s) the view at round `k` drew;
* `DrawPart c rs …`: `c`'s draw values ARE those, and its forks are unchanged on draw rounds — a
  definitional choice the tie makes when it builds `c`, never a fact about prover data;
* `LayRest`: everything `LayChunkObl` asks **except** the four `atᵢ` and `unshifted`, plus the
  windows' lengths and positions (each a plan fact once the stage widths are the face's) and
  `DrawPart`;
* **`obl_of_rest`**: an `lloc` run over the rounds, the draw rounds of the plan (`DrawAt`), and a
  `LayRest` on the views it produced give `LayChunkObl`. The view at a draw round draws exactly
  `drawE` elements (`view_elems_len`, from the chain step alone), which is what makes `at1`/`at2`'s
  one-element list equation hold;
* **`decide_ok_of_rest`**: `obl_of_rest` fed to `K3Lloc.decide_ok_of_rows`, and
  **`decide_ok_of_q3l`**: the same from a `Q3L` run (the K3-lay chunk's sequence, via `lloc_of_q3l`).

**What this moves, scoped.** The bound premise of the decide is now `LayRest` instead of
`LayChunkObl`: the four `atᵢ` (value + fork + window position) are PROVED from the run. Still
BOUND in `LayRest`: the non-draw stage specs `s3 s4 s6 s7 s8 s10`, `Tail`, `heard` (the Sum/Level
stages after HA-1, and the record chunk of ruling 211 (2)), the windows' split and lengths, and
`DrawPart`'s fork equations' partner values (`c.F4`, `c.F7`, `c.F11` are the course's, chosen with
the rest of `c`). `SeatEntry` (row B) and `DrawAt` (row C) are unchanged.

**First caller (ruling 216): none yet — PROVED, NOT WIRED.** The first caller will be `k3DutyLloc`
(the Duty over `lloc` that replaces `K3DutyB.k3DutyB`; `docs/lane-notes/K3-rowA-sizing.md` §4 step 5),
citing `decide_ok_of_q3l`; not written. `decide_ok_of_rest` is itself the first caller of
`K3Lloc.decide_ok_of_rows`.
-/

namespace FlashVerify.Lane.Lookup.K3LayC

open OnBytes (E zeroE)
open OnBytes.Model (Aff Fork)
open FlashVerify.Contract
open FlashVerify.Lane.Lookup.K3Chunk (Shape TS)
open FlashVerify.Lane.Lookup.K3Lloc (roundStepV roundStepV_eq LState lloc DrawAt SeatEntry
  LayChunkObl lloc_run_views decide_ok_of_rows)
open FlashVerify.Lane.Lookup.K3LayRefine (CW Tail gOf)
open FlashVerify.Pilot.ChunkVmM (PlanE)
open VerifiableInference.Desc.K3 (faceOf toHeard toHeardG)

/-- The elements the view at round `k` drew, as field values (`[]` past the end). -/
def drawnAt (rs : List Fmt.RoundView) (k : ℕ) : List E :=
  (rs[k]?.map fun v => v.drawn.elems.map E.ofTriple).getD []

/-- The one value a one-element draw round drew. -/
def drawOf (rs : List Fmt.RoundView) (k : ℕ) : E := (drawnAt rs k).headD zeroE

/-- The values a draw round drew, as the course's array. -/
def drawsOf (rs : List Fmt.RoundView) (k : ℕ) : Array E := (drawnAt rs k).toArray

/-- **The tie's choice of `c` at the draw stages**: the drawn values are the views', the forks do
not move on a draw round. Unshifted, stage 1 draws nothing: `theta = 0`. -/
structure DrawPart (c : CW) (rs : List Fmt.RoundView) (k1 k2 k5 k9 : ℕ) (shifted : Bool) : Prop where
  theta : c.theta = if shifted then drawOf rs k1 else zeroE
  alpha : c.alpha = drawOf rs k2
  rho : c.rho = drawsOf rs k5
  r5 : c.r5 = drawsOf rs k9
  F4 : c.F4 = FlashVerify.Lane.Lookup.K3Place.F3 c.F0
  F5 : c.F5 = c.F4
  F8 : c.F8 = c.F7
  F12 : c.F12 = c.F11

/-- **`LayChunkObl` less its draw-stage fields**, with the windows placed: the four draw windows
have one view each (stage 1 none when unshifted) at the draw rounds' positions, and `c`'s draw part
is the tie's choice. -/
structure LayRest (h : OnBytes.Model.Forest.Shape) (rs : List Fmt.RoundView) (k1 k2 k5 k9 : ℕ) where
  c : CW
  H : OnBytes.Model.Forest.Heard
  w1 : List Fmt.RoundView
  w2 : List Fmt.RoundView
  w3 : List Fmt.RoundView
  w4 : List Fmt.RoundView
  w5 : List Fmt.RoundView
  w6 : List Fmt.RoundView
  w7 : List Fmt.RoundView
  w8 : List Fmt.RoundView
  w9 : List Fmt.RoundView
  w10 : List Fmt.RoundView
  split : rs = w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8 ++ w9 ++ w10
  s3 : K3LayCourse.Spec3 (faceOf h) c w3
  s4 : K3LayCourse.Spec4 (faceOf h) c w4
  s6 : K3LayCourse.Spec6 (faceOf h) c w6
  s7 : K3LayCourse.Spec7 (faceOf h) c w7
  s8 : K3LayCourse.Spec8 (faceOf h) c w8
  s10 : K3LayCourse.Spec10 (faceOf h) c w10
  tail : Tail (faceOf h) c
  heard : toHeard h (toHeardG (gOf (faceOf h) c)) = some H
  len1 : w1.length = if (faceOf h).shifted then 1 else 0
  len2 : w2.length = 1
  len5 : w5.length = 1
  len9 : w9.length = 1
  pos1 : (faceOf h).shifted = true → k1 = 0
  pos2 : w1.length = k2
  pos5 : w1.length + w2.length + w3.length + w4.length = k5
  pos9 : w1.length + w2.length + w3.length + w4.length + w5.length + w6.length + w7.length +
    w8.length = k9
  draws : DrawPart c rs k1 k2 k5 k9 (faceOf h).shifted

/-- **The view at a round draws `drawE` elements** — from the chain step alone. -/
theorem view_elems_len {lab : ℕ} {sh : Shape} {s s' : TS} {w : List UInt64 × ℕ}
    {v : Fmt.RoundView} (h : roundStepV lab sh s w = some (s', v)) (hE : sh.e.drawNZ ≤ sh.e.drawE) :
    v.drawn.elems.length = sh.e.drawE := by
  obtain ⟨-, row, rfl⟩ := roundStepV_eq h
  exact FlashVerify.Lane.Head.RoundChannel.drawElems_len _ _ _ _ _ hE

theorem getElem?_mid {α : Type} (a b : List α) (v : α) : (a ++ v :: b)[a.length]? = some v := by
  simp

/-- A one-element window `[v]` after a prefix `a` sits at `rs[a.length]`. -/
theorem at_of_split {α : Type} {rs a b w : List α} (hrs : rs = a ++ w ++ b) (hw : w.length = 1) :
    ∃ v, w = [v] ∧ rs[a.length]? = some v := by
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hw
  refine ⟨v, rfl, ?_⟩
  rw [hrs, List.append_assoc, List.singleton_append]
  exact getElem?_mid a b v

theorem drawnAt_eq {rs : List Fmt.RoundView} {k : ℕ} {v : Fmt.RoundView} (hv : rs[k]? = some v) :
    drawnAt rs k = v.drawn.elems.map E.ofTriple := by
  simp [drawnAt, hv]

/-- **A view of the run at a one-element draw round draws one element** (from the chain step
alone, at the plan's `DrawAt`). -/
theorem run_one (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ)
    (t tn : LState) (ws : ∀ j, (lloc lab shapes plan claim p3 n).ω j)
    (hrun : (lloc lab shapes plan claim p3 n).runFrom ws 0 n t = some tn) (h0 : t.lay.rs = [])
    (k : ℕ) (v : Fmt.RoundView) (hd : DrawAt shapes plan k 1) (hv : tn.lay.rs[k]? = some v) :
    ∃ b, v.drawn.elems.map E.ofTriple = [b] := by
  obtain ⟨-, vs, hvs, -, hall⟩ := lloc_run_views lab shapes plan claim p3 n n 0 t tn ws
    (by omega) hrun
  rw [h0, List.nil_append] at hvs
  rw [hvs] at hv
  obtain ⟨e, s, s', hpe, hst⟩ := hall k v hv
  rw [Nat.zero_add] at hpe hst
  obtain ⟨-, -, -, hE, hNZ⟩ := hd e hpe
  have hl := view_elems_len hst (by omega)
  rw [hE] at hl
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hl
  exact ⟨E.ofTriple b, by simp [hb]⟩

/-- `at1` (shifted): the window is the view at `k1`, its draw is `c.theta`, the fork is `F3 F0`. -/
theorem rest_at1 {h : OnBytes.Model.Forest.Shape} {rs : List Fmt.RoundView} {k1 k2 k5 k9 : ℕ}
    (R : LayRest h rs k1 k2 k5 k9)
    (hone : ∀ v, rs[k1]? = some v → ∃ b, v.drawn.elems.map E.ofTriple = [b])
    (hsh : (faceOf h).shifted = true) :
    ∃ v, rs[k1]? = some v ∧ R.w1 = [v] ∧ v.drawn.elems.map E.ofTriple = [R.c.theta] ∧
      R.c.F4 = FlashVerify.Lane.Lookup.K3Place.F3 R.c.F0 := by
  have hl := R.len1
  rw [hsh, if_pos rfl] at hl
  obtain ⟨v, hw, hv⟩ := at_of_split (a := []) (by simpa [List.append_assoc] using R.split) hl
  rw [List.length_nil, ← R.pos1 hsh] at hv
  obtain ⟨b, hb⟩ := hone v hv
  refine ⟨v, hv, hw, ?_, R.draws.F4⟩
  rw [hb, R.draws.theta, hsh, if_pos rfl, drawOf, drawnAt_eq hv, hb]; rfl

theorem rest_unshifted {h : OnBytes.Model.Forest.Shape} {rs : List Fmt.RoundView} {k1 k2 k5 k9 : ℕ}
    (R : LayRest h rs k1 k2 k5 k9) (hsh : (faceOf h).shifted = false) :
    R.w1 = [] ∧ R.c.theta = zeroE ∧ R.c.F4 = FlashVerify.Lane.Lookup.K3Place.F3 R.c.F0 := by
  have hl := R.len1
  rw [hsh, if_neg (by simp)] at hl
  refine ⟨List.eq_nil_of_length_eq_zero hl, ?_, R.draws.F4⟩
  rw [R.draws.theta, hsh]; rfl

theorem rest_at2 {h : OnBytes.Model.Forest.Shape} {rs : List Fmt.RoundView} {k1 k2 k5 k9 : ℕ}
    (R : LayRest h rs k1 k2 k5 k9)
    (hone : ∀ v, rs[k2]? = some v → ∃ b, v.drawn.elems.map E.ofTriple = [b]) :
    ∃ v, rs[k2]? = some v ∧ R.w2 = [v] ∧ v.drawn.elems.map E.ofTriple = [R.c.alpha] ∧
      R.c.F5 = R.c.F4 := by
  obtain ⟨v, hw, hv⟩ := at_of_split (a := R.w1) (by simpa [List.append_assoc] using R.split) R.len2
  rw [R.pos2] at hv
  obtain ⟨b, hb⟩ := hone v hv
  refine ⟨v, hv, hw, ?_, R.draws.F5⟩
  rw [hb, R.draws.alpha, drawOf, drawnAt_eq hv, hb]; rfl

theorem rest_at5 {h : OnBytes.Model.Forest.Shape} {rs : List Fmt.RoundView} {k1 k2 k5 k9 : ℕ}
    (R : LayRest h rs k1 k2 k5 k9) :
    ∃ v, rs[k5]? = some v ∧ R.w5 = [v] ∧ R.c.rho = (v.drawn.elems.map E.ofTriple).toArray ∧
      R.c.F8 = R.c.F7 := by
  obtain ⟨v, hw, hv⟩ := at_of_split (a := R.w1 ++ R.w2 ++ R.w3 ++ R.w4)
    (by simpa [List.append_assoc] using R.split) R.len5
  simp only [List.length_append] at hv
  rw [R.pos5] at hv
  exact ⟨v, hv, hw, by rw [R.draws.rho, drawsOf, drawnAt_eq hv], R.draws.F8⟩

theorem rest_at9 {h : OnBytes.Model.Forest.Shape} {rs : List Fmt.RoundView} {k1 k2 k5 k9 : ℕ}
    (R : LayRest h rs k1 k2 k5 k9) :
    ∃ v, rs[k9]? = some v ∧ R.w9 = [v] ∧ R.c.r5 = (v.drawn.elems.map E.ofTriple).toArray ∧
      R.c.F12 = R.c.F11 := by
  obtain ⟨v, hw, hv⟩ := at_of_split (a := R.w1 ++ R.w2 ++ R.w3 ++ R.w4 ++ R.w5 ++ R.w6 ++ R.w7 ++ R.w8)
    (by simpa [List.append_assoc] using R.split) R.len9
  simp only [List.length_append] at hv
  rw [R.pos9] at hv
  exact ⟨v, hv, hw, by rw [R.draws.r5, drawsOf, drawnAt_eq hv], R.draws.F12⟩

/-- **The draw part of the tie.** An `lloc` run over the rounds from no views, the draw rounds of
the public plan, and `LayRest` on the views the run produced give `LayChunkObl` (data: `c`, `H`
and the windows are `R`'s; the four `atᵢ` and `unshifted` are the lemmas above). -/
def obl_of_rest (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ)
    (t tn : LState) (ws : ∀ j, (lloc lab shapes plan claim p3 n).ω j)
    (hrun : (lloc lab shapes plan claim p3 n).runFrom ws 0 n t = some tn) (h0 : t.lay.rs = [])
    {h : OnBytes.Model.Forest.Shape} (k1 k2 k5 k9 : ℕ)
    (hd1 : (faceOf h).shifted = true → DrawAt shapes plan k1 1) (hd2 : DrawAt shapes plan k2 1)
    (R : LayRest h tn.lay.rs k1 k2 k5 k9) :
    LayChunkObl h tn.lay.rs k1 k2 k5 k9 where
  c := R.c
  H := R.H
  w1 := R.w1
  w2 := R.w2
  w3 := R.w3
  w4 := R.w4
  w5 := R.w5
  w6 := R.w6
  w7 := R.w7
  w8 := R.w8
  w9 := R.w9
  w10 := R.w10
  split := R.split
  s3 := R.s3
  s4 := R.s4
  s6 := R.s6
  s7 := R.s7
  s8 := R.s8
  s10 := R.s10
  tail := R.tail
  heard := R.heard
  unshifted := rest_unshifted R
  at1 := fun hsh => rest_at1 R
    (fun v hv => run_one lab shapes plan claim p3 n t tn ws hrun h0 k1 v (hd1 hsh) hv) hsh
  at2 := rest_at2 R (fun v hv => run_one lab shapes plan claim p3 n t tn ws hrun h0 k2 v hd2 hv)
  at5 := rest_at5 R
  at9 := rest_at9 R

/-- **The decide from `LayRest`**: `decide_ok_of_rows` with its `A` supplied by `obl_of_rest`. -/
theorem decide_ok_of_rest (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ)
    (t tn : LState) (ws : ∀ j, (lloc lab shapes plan claim p3 n).ω j)
    (hrun : (lloc lab shapes plan claim p3 n).runFrom ws 0 n t = some tn) (h0 : t.lay.rs = [])
    {h : OnBytes.Model.Forest.Shape} (hs : p3.shape = some h) (hNC : 1 < h.NC)
    (hok : (faceOf h).ok = true) (k1 k2 k5 k9 : ℕ)
    (hd1 : (faceOf h).shifted = true → DrawAt shapes plan k1 1) (hd2 : DrawAt shapes plan k2 1)
    (hd5 : DrawAt shapes plan k5 (faceOf h).mu)
    (hd9 : DrawAt shapes plan k9 ((faceOf h).mu + (faceOf h).d))
    (R : LayRest h tn.lay.rs k1 k2 k5 k9) (B : SeatEntry claim t.lay.rcd R.c.F0 p3) :
    ∃ t', (lloc lab shapes plan claim p3 n).Segment 0 (n + 1) t t' :=
  decide_ok_of_rows lab shapes plan claim p3 n t tn ws hrun h0 hs hNC hok k1 k2 k5 k9 hd1 hd2 hd5
    hd9 (obl_of_rest lab shapes plan claim p3 n t tn ws hrun h0 k1 k2 k5 k9 hd1 hd2 R) B

/-- **The decide from a `Q3L` run** (the K3-lay chunk's sequence): the run's views `vs` are fixed by
its witnesses, and a `LayRest` on them plus the seat facts give the whole `lloc` segment. -/
theorem decide_ok_of_q3l (lab : ℕ) {m : ℕ} (codes : Fin m → Code) (plan : List (PlanE m 2))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ)
    (σ σ' : GS3) (ws : ∀ j, (Q3L lab codes plan).ω j)
    (lay : FlashVerify.Lane.Lookup.K3LaySpec.LayS) (hlay : lay.rs = [])
    (hrun : (Q3L lab codes plan).runFrom ws 0 n σ = some σ')
    {h : OnBytes.Model.Forest.Shape} (hs : p3.shape = some h) (hNC : 1 < h.NC)
    (hok : (faceOf h).ok = true) (k1 k2 k5 k9 : ℕ)
    (hd1 : (faceOf h).shifted = true → DrawAt (shapesOf codes) (plan0 plan) k1 1)
    (hd2 : DrawAt (shapesOf codes) (plan0 plan) k2 1)
    (hd5 : DrawAt (shapesOf codes) (plan0 plan) k5 (faceOf h).mu)
    (hd9 : DrawAt (shapesOf codes) (plan0 plan) k9 ((faceOf h).mu + (faceOf h).d)) :
    ∃ vs : List Fmt.RoundView, ∀ R : LayRest h (lay.rs ++ vs) k1 k2 k5 k9,
      SeatEntry claim lay.rcd R.c.F0 p3 →
        ∃ t', (lloc lab (shapesOf codes) (plan0 plan) claim p3 n).Segment 0 (n + 1) ⟨σ.ts, lay⟩ t' := by
  obtain ⟨vs, hvs⟩ := lloc_of_q3l lab codes plan claim p3 n n 0 σ σ' ws lay (by omega) hrun
  exact ⟨vs, fun R B => decide_ok_of_rest lab (shapesOf codes) (plan0 plan) claim p3 n ⟨σ.ts, lay⟩
    ⟨σ'.ts, ⟨lay.rcd, lay.rs ++ vs⟩⟩ (fun j => ws j) hvs hlay hs hNC hok k1 k2 k5 k9 hd1 hd2 hd5 hd9
    R B⟩

end FlashVerify.Lane.Lookup.K3LayC
