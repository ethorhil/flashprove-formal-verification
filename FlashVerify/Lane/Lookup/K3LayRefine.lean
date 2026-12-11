import FlashVerify.Lane.Lookup.K3LaySpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3-lay refined: the decide spread over the place's rounds

Notes: `docs/lane-notes/K3-lay-refine.md`. Refines `K3LaySpec.layQ` (whose position `n` runs the
whole `decideVia` in one step) into `layQ'`, whose round positions carry the course of the hearing
(`K3Place.Course`, upstream `messagesV`) stage by stage, each stage on the views it eats, and whose
position `n` is a short finishing step (the four `need` tests, the course's two counts, `toHeard`,
`put`).

* `Eats x G w a G'`: the hearing text `x` from ledger `G` eats exactly the views `w`, whatever
  follows, returning `a` and ledger `G'`. Composes by `eats_bind` (for splitting a stage further).
* `CW`: the course's values and ledgers, stage by stage (the existential witnesses of `Course`).
* `StageEats f i c w`: stage `i ∈ 1…10` of the course eats `w` (its inputs and outputs read from `c`).
* `layQ' seat p3 h n`: state `LayS' = {rcd, rs, used, stage, cw}`. A round position appends one
  view after checking any number of stages (`checks`), each on the views appended since the last
  check (`rs.drop used`); position `n` checks the last stages and runs `finish`.
* `sim_run`, `segment_decide'`: a `layQ'` segment from a state with `Inv` (e.g. `stage = 0`,
  `used = 0`) to `n + 1` gives `∃ rs, decideVia seat p3 t.rcd rs = .ok t'.rcd`: the conclusion of
  `K3LaySpec.segment_decide`, so the owed fact follows as before (`owes_lay'`).
-/

namespace FlashVerify.Lane.Lookup.K3LayRefine

open FlashVerify.Contract
open OnBytes (E zeroE)
open OnBytes.Model (Aff Fork orderDefault)
open OnBytes.Model.Forest (Shape)
open VerifiableInference.Desc.K3
open VerifiableInference.Desc.K3.Law (decideVia hearVia)
open FlashVerify.Lane.Lookup.K3Place (Course F3 cTOf)

/-! ## 1. Eating views -/

/-- **`x` eats exactly `w`**: run from ledger `G` on `w` followed by anything, it returns `a`, the
ledger `G'` and exactly what followed. -/
def Eats {α : Type} (x : Hr α) (G : Fork) (w : List Fmt.RoundView) (a : α) (G' : Fork) : Prop :=
  ∀ tail, x G (w ++ tail) = some (a, G', tail)

theorem eats_ret {α : Type} (a : α) (G : Fork) : Eats (Hr.ret a) G [] a G := fun _ => rfl

/-- Eating composes along `bind` (to cut a stage into smaller ones). -/
theorem eats_bind {α β : Type} {x : Hr α} {k : α → Hr β} {G G' G'' : Fork}
    {w w' : List Fmt.RoundView} {a : α} {b : β}
    (h1 : Eats x G w a G') (h2 : Eats (k a) G' w' b G'') : Eats (x >>= k) G (w ++ w') b G'' := by
  intro tail
  rw [K3Place.bind_eq]
  unfold Hr.andThen
  rw [List.append_assoc, h1 (w' ++ tail)]
  exact h2 tail

/-! ## 2. The course, stage by stage -/

/-- **The course's values**, stage by stage: the existential witnesses of `K3Place.Course`
(the entry ledger `F0`, then each stage's value and the ledger behind it). -/
structure CW where
  F0 : Fork
  theta : E
  F4 : Fork
  alpha : E
  F5 : Fork
  tie : Array Aff × ℕ × Array ℕ
  F6 : Fork
  pr : Array Aff × List Aff
  F7 : Fork
  rho : Array E
  F8 : Fork
  ks : Array Aff × List (Array E × Aff)
  F9 : Fork
  table : VerifiableInference.Desc.First.ProdV.Carried
  F10 : Fork
  leaves : VerifiableInference.Desc.Part.MaskedSum.Heard
  F11 : Fork
  r5 : Array E
  F12 : Fork
  bits : VerifiableInference.Desc.Part.MaskedSum.Heard × Aff
  F13 : Fork

/-- **Stage `i` of the course eats `w`** (`messagesV`, Rounds.lean:230-270; `Course`'s ten
equations). Stage `i` reads the values of stages `< i` and writes those of stage `i`. -/
def StageEats (f : Face) : ℕ → CW → List Fmt.RoundView → Prop
  | 1, c, w => Eats (fun G rs => if f.shifted then drawV G rs else some (zeroE, G, rs))
      (F3 c.F0) w c.theta c.F4
  | 2, c, w => Eats drawV c.F4 w c.alpha c.F5
  | 3, c, w => Eats (tieV f.planes (f.factor c.theta c.alpha)) c.F5 w c.tie c.F6
  | 4, c, w => Eats (partsV (f.parts.length - 1) c.tie.1 (Aff.slot c.tie.2.1)) c.F6 w c.pr c.F7
  | 5, c, w => Eats (drawsV f.mu) c.F7 w c.rho c.F8
  | 6, c, w => Eats (keysV f f.parts.zipIdx c.pr.2 c.pr.1) c.F8 w c.ks c.F9
  | 7, c, w => Eats (Hr.of (VerifiableInference.Desc.First.ProdV.run f.mu f.d orderDefault
      { rows := c.ks.1, point := c.rho.reverse, form := cTOf f c.tie.2.2 c.rho.reverse }))
      c.F9 w c.table c.F10
  | 8, c, w => Eats (openV c.table.form (leafVars f c.table.point)) c.F10 w c.leaves c.F11
  | 9, c, w => Eats (drawsV (f.mu + f.d)) c.F11 w c.r5 c.F12
  | 10, c, w => Eats (sumV (Aff.ofConst zeroE) (bitsCall c.r5.reverse.toList) K3Bits.bitsEnd)
      c.F12 w c.bits c.F13
  | _, _, _ => False

/-- **Stage `j` writes its own values**: `upd j o n` is `o` with stage `j`'s fields from `n`. -/
def upd (j : ℕ) (o n : CW) : CW where
  F0 := if j = 1 then n.F0 else o.F0
  theta := if j = 1 then n.theta else o.theta
  F4 := if j = 1 then n.F4 else o.F4
  alpha := if j = 2 then n.alpha else o.alpha
  F5 := if j = 2 then n.F5 else o.F5
  tie := if j = 3 then n.tie else o.tie
  F6 := if j = 3 then n.F6 else o.F6
  pr := if j = 4 then n.pr else o.pr
  F7 := if j = 4 then n.F7 else o.F7
  rho := if j = 5 then n.rho else o.rho
  F8 := if j = 5 then n.F8 else o.F8
  ks := if j = 6 then n.ks else o.ks
  F9 := if j = 6 then n.F9 else o.F9
  table := if j = 7 then n.table else o.table
  F10 := if j = 7 then n.F10 else o.F10
  leaves := if j = 8 then n.leaves else o.leaves
  F11 := if j = 8 then n.F11 else o.F11
  r5 := if j = 9 then n.r5 else o.r5
  F12 := if j = 9 then n.F12 else o.F12
  bits := if j = 10 then n.bits else o.bits
  F13 := if j = 10 then n.F13 else o.F13

/-- **The first `i` stages eat exactly `u`**, one after the other. -/
def CRun (f : Face) (c : CW) : ℕ → List Fmt.RoundView → Prop
  | 0, u => u = []
  | i + 1, u => ∃ a b, u = a ++ b ∧ CRun f c i a ∧ StageEats f (i + 1) c b

theorem run_succ (f : Face) (c : CW) (i : ℕ) (u : List Fmt.RoundView) :
    CRun f c (i + 1) u ↔ ∃ a b, u = a ++ b ∧ CRun f c i a ∧ StageEats f (i + 1) c b := Iff.rfl

/-- A later stage's write leaves an earlier stage's equation as it was. -/
theorem stage_upd (f : Face) (k j : ℕ) (o n : CW) (hk1 : 1 ≤ k) (hk : k ≤ 10) (hkj : k < j)
    (w : List Fmt.RoundView) : StageEats f k (upd j o n) w ↔ StageEats f k o w := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
    k = 10) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (disch := omega) only [StageEats, upd, if_neg]

theorem run_upd (f : Face) (j : ℕ) (o n : CW) :
    ∀ i, i < j → i ≤ 10 → ∀ u, (CRun f (upd j o n) i u ↔ CRun f o i u) := by
  intro i
  induction i with
  | zero => intro _ _ u; exact Iff.rfl
  | succ i ih =>
    intro hij hi u
    simp only [run_succ, ih (by omega) (by omega), stage_upd f (i + 1) j o n (by omega) hi hij]

/-- The course's last two counts and two sizes (`Course`'s tail). -/
def Tail (f : Face) (c : CW) : Prop :=
  c.ks.2.length = f.parts.length ∧ c.table.point.size = f.mu + f.d ∧
    c.F13.next = c.F0.next + f.slots ∧ (c.table.rows.push c.bits.2).size = f.lins

/-- The heard record the course returns (`messagesV`'s `pure`). -/
def gOf (f : Face) (c : CW) : HeardV where
  theta := c.theta
  alpha := c.alpha
  a := f.factor c.theta c.alpha
  rows := c.table.rows.push c.bits.2
  leaves := c.leaves
  sBit := c.bits.1.sEnd
  keys := c.ks.2
  zb0 := c.leaves.r.toArray
  zb1 := (List.take (f.mu + f.d) c.bits.1.r).toArray
  owedObjects := (c.F0.owe "look-up-mask-claims").1
  owedPlanes := ((c.F0.owe "look-up-mask-claims").2.owe "look-up-plane-claims").1
  owedJoin := (((c.F0.owe "look-up-mask-claims").2.owe "look-up-plane-claims").2.owe "look-up-join").1

/-- **The ten stages and the tail are the course**: `CRun f c 10 u` and `Tail f c` give
`Course f c.F0 u (gOf f c) c.F13 []`. -/
theorem course_of_run (f : Face) (c : CW) (u : List Fmt.RoundView) (hr : CRun f c 10 u)
    (ht : Tail f c) : Course f c.F0 u (gOf f c) c.F13 [] := by
  obtain ⟨u9, b10, rfl, h9, e10⟩ := (run_succ f c 9 u).1 hr
  obtain ⟨u8, b9, rfl, h8, e9⟩ := (run_succ f c 8 u9).1 h9
  obtain ⟨u7, b8, rfl, h7, e8⟩ := (run_succ f c 7 u8).1 h8
  obtain ⟨u6, b7, rfl, h6, e7⟩ := (run_succ f c 6 u7).1 h7
  obtain ⟨u5, b6, rfl, h5, e6⟩ := (run_succ f c 5 u6).1 h6
  obtain ⟨u4, b5, rfl, h4, e5⟩ := (run_succ f c 4 u5).1 h5
  obtain ⟨u3, b4, rfl, h3, e4⟩ := (run_succ f c 3 u4).1 h4
  obtain ⟨u2, b3, rfl, h2, e3⟩ := (run_succ f c 2 u3).1 h3
  obtain ⟨u1, b2, rfl, h1, e2⟩ := (run_succ f c 1 u2).1 h2
  obtain ⟨u0, b1, rfl, h0, e1⟩ := (run_succ f c 0 u1).1 h1
  have hu0 : u0 = [] := h0
  subst hu0
  have e10' : sumV (Aff.ofConst zeroE) (bitsCall c.r5.reverse.toList) K3Bits.bitsEnd c.F12 b10 =
      some (c.bits, c.F13, []) := by
    have := e10 []
    rwa [List.append_nil] at this
  unfold Course
  simp only [List.nil_append, List.append_assoc]
  exact ⟨c.theta, c.F4, _, e1 _, c.alpha, c.F5, _, e2 _, c.tie, c.F6, _, e3 _, c.pr, c.F7, _,
    e4 _, c.rho, c.F8, _, e5 _, c.ks, c.F9, _, e6 _, ht.1, c.table, c.F10, _, e7 _, ht.2.1,
    c.leaves, c.F11, _, e8 _, c.r5, c.F12, _, e9 _, c.bits, c.F13, _, e10', ht.2.2.1, ht.2.2.2,
    rfl, rfl, rfl⟩

/-- **The hearing from the course**: shape, more than one call, the face's tests, the course to
the end of the views, and `toHeard`. -/
theorem hearVia_of (p3 : VerifiableInference.Desc.First.Look.P) (h : Shape) (F0 : Fork)
    (u : List Fmt.RoundView) (c : CW) (H : OnBytes.Model.Forest.Heard)
    (hs : p3.shape = some h) (hn : 1 < h.NC) (hok : (faceOf h).ok = true)
    (hc : Course (faceOf h) F0 u (gOf (faceOf h) c) c.F13 [])
    (hH : toHeard h (toHeardG (gOf (faceOf h) c)) = some H) :
    hearVia p3 F0 u = some (H, c.F13) := by
  have hv : hearV (faceOf h) F0 u = some (gOf (faceOf h) c, c.F13) :=
    (K3Place.hearV_iff _ _ _ _ _).2 ⟨hok, (K3Place.messagesV_iff _ _ _ _ _ _).2 hc⟩
  unfold hearVia
  rw [hs]
  simp [hn, hv, hH]

/-- **The decide from its parts**: the four tests and the hearing give the put. -/
theorem decideVia_of {R Cl : Type} (seat : Seat R Cl) (p : VerifiableInference.Desc.First.Look.P)
    (s : R) (rs : List Fmt.RoundView) (F : Fork) (x : OnBytes.Model.Forest.Heard × Fork)
    (hF : seat.fork s = some F) (h1 : (seat.heard s).isNone = true)
    (h2 : (seat.owed s).noneWaits = true) (h3 : F.next = p.first)
    (hx : hearVia p F rs = some x) :
    decideVia seat p s rs = .ok (seat.put s x.1 x.2) := by
  unfold decideVia
  simp only [hF, hx, K3LaySeat.named_some, K3LaySeat.ok_bind, K3LaySeat.need_bind_ok h1,
    K3LaySeat.need_bind_ok h2, K3LaySeat.need_bind_ok (beq_iff_eq.2 h3)]
  try rfl

/-! ## 3. The refined spec -/

/-- **K3-lay's refined state**: the record, the views heard so far, how many of them the checked
stages ate (`used`), how many stages are checked (`stage`), and the course's values. -/
structure LayS' (R : Type) where
  rcd : R
  rs : List Fmt.RoundView
  used : ℕ
  stage : ℕ
  cw : CW

open Classical in
/-- **Check stages in order**, each on the views appended since the last check. -/
noncomputable def checks (f : Face) {R : Type} : LayS' R → List CW → Option (LayS' R)
  | t, [] => some t
  | t, c :: cs =>
    if t.stage < 10 ∧ StageEats f (t.stage + 1) (upd (t.stage + 1) t.cw c) (t.rs.drop t.used) then
      checks f ⟨t.rcd, t.rs, t.rs.length, t.stage + 1, upd (t.stage + 1) t.cw c⟩ cs
    else none

open Classical in
/-- **The finishing step**: the place's shape tests, all ten stages checked on all the views, the
four `need` tests of `decideVia`, the course's tail, `toHeard`, then `put`. -/
noncomputable def finish {R Cl : Type} (seat : Seat R Cl) (p3 : VerifiableInference.Desc.First.Look.P)
    (h : Shape) (t : LayS' R) : Option (LayS' R) :=
  if p3.shape = some h ∧ 1 < h.NC ∧ (faceOf h).ok = true ∧ t.stage = 10 ∧ t.used = t.rs.length ∧
      seat.fork t.rcd = some t.cw.F0 ∧ (seat.heard t.rcd).isNone = true ∧
      (seat.owed t.rcd).noneWaits = true ∧ t.cw.F0.next = p3.first ∧ Tail (faceOf h) t.cw then
    match toHeard h (toHeardG (gOf (faceOf h) t.cw)) with
    | some H => some ⟨seat.put t.rcd H t.cw.F13, [], 0, 0, t.cw⟩
    | none => none
  else none

/-- **One step of the refined K3-lay.** A round position `k < n` checks the stages its witness
lists, then appends exactly one view; position `n` checks the last stages and finishes. -/
noncomputable def layStep' {R Cl : Type} (seat : Seat R Cl)
    (p3 : VerifiableInference.Desc.First.Look.P) (h : Shape) (n k : ℕ) (t : LayS' R)
    (w : List Fmt.RoundView × List CW) : Option (LayS' R) :=
  if k < n then
    (checks (faceOf h) t w.2).bind fun t1 =>
      if w.1.length = 1 then some ⟨t1.rcd, t1.rs ++ w.1, t1.used, t1.stage, t1.cw⟩ else none
  else if k = n then (checks (faceOf h) t w.2).bind (finish seat p3 h)
  else none

/-- **K3-lay's refined spec**: `n` round positions carrying the course, then the finishing step. -/
noncomputable def layQ' {R Cl : Type} (seat : Seat R Cl) (p3 : VerifiableInference.Desc.First.Look.P)
    (h : Shape) (n : ℕ) : SeqSpec where
  σ := LayS' R
  ω _ := List Fmt.RoundView × List CW
  step k t w := layStep' seat p3 h n k t w
  len := n + 1
  inh _ := ⟨([], [])⟩

/-! ## 4. The simulation -/

/-- **The invariant**: the checked stages eat exactly the views they used. -/
def Inv (f : Face) {R : Type} (t : LayS' R) : Prop :=
  CRun f t.cw t.stage (t.rs.take t.used) ∧ t.used ≤ t.rs.length

theorem inv_start (f : Face) {R : Type} (t : LayS' R) (hs : t.stage = 0) (hu : t.used = 0) :
    Inv f t := by
  refine ⟨?_, by omega⟩
  rw [hs, hu]
  exact List.take_zero

theorem checks_inv (f : Face) {R : Type} :
    ∀ (cs : List CW) (t t' : LayS' R), Inv f t → checks f t cs = some t' →
      Inv f t' ∧ t'.rcd = t.rcd ∧ t'.rs = t.rs := by
  intro cs
  induction cs with
  | nil =>
    intro t t' hI h
    cases h
    exact ⟨hI, rfl, rfl⟩
  | cons c cs ih =>
    intro t t' hI h
    unfold checks at h
    split at h
    rotate_left
    · cases h
    rename_i hc
    have hI1 : Inv f (⟨t.rcd, t.rs, t.rs.length, t.stage + 1, upd (t.stage + 1) t.cw c⟩ : LayS' R) := by
      refine ⟨?_, le_rfl⟩
      show CRun f (upd (t.stage + 1) t.cw c) (t.stage + 1) (t.rs.take t.rs.length)
      rw [run_succ]
      refine ⟨t.rs.take t.used, t.rs.drop t.used, ?_, ?_, hc.2⟩
      · simp
      · exact (run_upd f (t.stage + 1) t.cw c t.stage (by omega) (by omega) _).2 hI.1
    obtain ⟨h1, h2, h3⟩ := ih _ t' hI1 h
    exact ⟨h1, h2, h3⟩

theorem inv_append (f : Face) {R : Type} (t : LayS' R) (v : List Fmt.RoundView) (hI : Inv f t) :
    Inv f (⟨t.rcd, t.rs ++ v, t.used, t.stage, t.cw⟩ : LayS' R) := by
  refine ⟨?_, ?_⟩
  · show CRun f t.cw t.stage ((t.rs ++ v).take t.used)
    rw [List.take_append_of_le_length hI.2]
    exact hI.1
  · show t.used ≤ (t.rs ++ v).length
    rw [List.length_append]
    have := hI.2
    omega

/-- The finishing step from an invariant state is an accepted decide on the record. -/
theorem finish_decide {R Cl : Type} (seat : Seat R Cl) (p3 : VerifiableInference.Desc.First.Look.P)
    (h : Shape) (t t' : LayS' R) (hI : Inv (faceOf h) t) (hf : finish seat p3 h t = some t') :
    decideVia seat p3 t.rcd t.rs = .ok t'.rcd := by
  unfold finish at hf
  split at hf
  rotate_left
  · cases hf
  rename_i hc
  obtain ⟨hs, hn, hok, hst, hu, hF, h1, h2, h3, ht⟩ := hc
  split at hf
  · rename_i H hH
    cases hf
    have hr : CRun (faceOf h) t.cw 10 t.rs := by
      have := hI.1
      rw [hst, hu] at this
      simpa using this
    have hx := hearVia_of p3 h t.cw.F0 t.rs t.cw H hs hn hok
      (course_of_run (faceOf h) t.cw t.rs hr ht) hH
    exact decideVia_of seat p3 t.rcd t.rs t.cw.F0 (H, t.cw.F13) hF h1 h2 h3 hx
  · cases hf

section Sim

variable {R Cl : Type} (seat : Seat R Cl) (p3 : VerifiableInference.Desc.First.Look.P) (h : Shape)
  (n : ℕ)

/-- **The simulation, by the invariant over positions**: from round position `k` with
`k + m = n` and an invariant state, `m + 1` steps of `layQ'` end in an accepted decide on the
record, with the views the round positions appended. -/
theorem sim_run (ws : ∀ j, (layQ' seat p3 h n).ω j) :
    ∀ (m k : ℕ) (t t' : LayS' R), k + m = n → Inv (faceOf h) t →
      (layQ' seat p3 h n).runFrom ws k (m + 1) t = some t' →
      ∃ rs, decideVia seat p3 t.rcd rs = .ok t'.rcd := by
  intro m
  induction m with
  | zero =>
    intro k t t' hk hI hr
    have hk' : k = n := by omega
    have h1 : (layStep' seat p3 h n k t (ws k)).bind (fun x => some x) = some t' := hr
    unfold layStep' at h1
    rw [if_neg (by omega : ¬ k < n), if_pos hk'] at h1
    obtain ⟨t2, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    have h3' : t2 = t' := Option.some.inj h3
    subst h3'
    obtain ⟨t1, hc, hf⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨hI1, hrcd, -⟩ := checks_inv (faceOf h) _ t t1 hI hc
    refine ⟨t1.rs, ?_⟩
    rw [← hrcd]
    exact finish_decide seat p3 h t1 t2 hI1 hf
  | succ m ih =>
    intro k t t' hk hI hr
    have hlt : k < n := by omega
    have h1 : (layStep' seat p3 h n k t (ws k)).bind
        ((layQ' seat p3 h n).runFrom ws (k + 1) (m + 1)) = some t' := hr
    unfold layStep' at h1
    rw [if_pos hlt] at h1
    obtain ⟨t2, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨t1, hc, ha⟩ := Option.bind_eq_some_iff.1 h2
    split at ha
    rotate_left
    · cases ha
    cases ha
    obtain ⟨hI1, hrcd, -⟩ := checks_inv (faceOf h) _ t t1 hI hc
    obtain ⟨rs, hd⟩ := ih (k + 1) _ t' (by omega) (inv_append (faceOf h) t1 (ws k).1 hI1) h3
    exact ⟨rs, by rw [← hrcd]; exact hd⟩

/-- **`segment ⇒ decide` for the refined spec**: a `layQ'` segment from a round position `a ≤ n`
and an invariant state (at the place's start: `stage = 0`, `used = 0`, `inv_start`) to `n + 1` is
an accepted `decideVia seat p3` on the record: `K3LaySpec.segment_decide`'s conclusion. -/
theorem segment_decide' {a : ℕ} (ha : a ≤ n) {t t' : LayS' R} (hI : Inv (faceOf h) t)
    (hseg : (layQ' seat p3 h n).Segment a (n + 1) t t') :
    ∃ rs, decideVia seat p3 t.rcd rs = .ok t'.rcd := by
  obtain ⟨ws, hr⟩ := hseg
  rw [show n + 1 - a = (n - a) + 1 by omega] at hr
  exact sim_run seat p3 h n ws (n - a) a t t' (by omega) hI hr

end Sim

/-! ## 5. The owed fact, unchanged -/

open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K3 (seatCalls)
open FlashVerify.Lane.Lookup.K3LaySeat (seatSh)
open FlashVerify.Lane.Lookup.K3LayOwes (FromK3Lay6 Entry3 Owes fromK3Lay6_of_decide)

/-- **K3-lay owes `FromK3Lay6` on the refined spec**: as `K3LaySpec.owes_lay`, from a start state
with no stage checked. Premises as there. -/
theorem owes_lay' {Cl : Type} (claim : Aff → Cl) (X : OnBytes.Model.Verify.Public)
    (p : VerifiableInference.Desc.Kinds.Head.Par) (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ)
    (p3 : VerifiableInference.Desc.First.Look.P) (lt lPd nsP n : ℕ) {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    (hcensus : seatSh p h3 = true ∧ 0 < h3.v)
    (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf
      (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd)
    (hns : X.H.ns = nsP) {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    (hZ : VerifierAndGoals.InScope Z = true)
    (hXZ : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X) :
    ∀ t t', t.stage = 0 → t.used = 0 → Entry3 p3 t.rcd →
      (layQ' (seatCalls claim) p3 h3 n).Segment 0 (n + 1) t t' →
      Owes p h6 iU3 lt lPd nsP LayS'.rcd t' := by
  intro t t' hst hu he hseg
  obtain ⟨rs, hd⟩ := segment_decide' (seatCalls claim) p3 h3 n (Nat.zero_le n)
    (inv_start (faceOf h3) t hst hu) hseg
  have := fromK3Lay6_of_decide claim X p h6 iU3 hp hs hX hcensus ht hZ hXZ he hd
  subst hns
  exact this

/-- **The owed fact through a block-local lens** (as `K3LaySpec.owes_step`): `ℓ` is K3-lay's lens
into the block's shared local run at `j₀`, `hdown` its `Placed.down`. The block's entry fact at
`j₀` is now `Entry3` and the start state (`stage = 0`, `used = 0`), both (b) from the block
owner's entry cut. -/
theorem owes_step' {Cl : Type} (claim : Aff → Cl) (X : OnBytes.Model.Verify.Public)
    (p : VerifiableInference.Desc.Kinds.Head.Par) (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ)
    (p3 : VerifiableInference.Desc.First.Look.P) (lt lPd nsP n : ℕ) {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    (hcensus : seatSh p h3 = true ∧ 0 < h3.v)
    (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf
      (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd)
    (hns : X.H.ns = nsP) {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    (hZ : VerifierAndGoals.InScope Z = true)
    (hXZ : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    {Lloc : SeqSpec} (ℓ : Join.Lens Lloc (layQ' (seatCalls claim) p3 h3 n)) (j₀ : ℕ)
    (hdown : ∀ t t', Lloc.Segment j₀ (j₀ + (n + 1)) t t' →
      (layQ' (seatCalls claim) p3 h3 n).Segment 0 (n + 1) (ℓ.get t) (ℓ.get t')) :
    ∀ t t', Lloc.Segment j₀ (j₀ + (n + 1)) t t' →
      (Entry3 p3 (ℓ.get t).rcd ∧ (ℓ.get t).stage = 0 ∧ (ℓ.get t).used = 0) →
      FromK3Lay6 p (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3) lt lPd nsP (ℓ.get t').rcd :=
  fun t t' hseg he =>
    owes_lay' claim X p h6 iU3 p3 lt lPd nsP n hp hs hX hcensus ht hns hZ hXZ (ℓ.get t) (ℓ.get t') he.2.1 he.2.2
      he.1 (hdown t t' hseg)

end FlashVerify.Lane.Lookup.K3LayRefine
