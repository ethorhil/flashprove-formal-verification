import FlashVerify.Pilot.K3Rounds
import Johnson.Desc.Part.MaskedSumReturns

/-!
# Step 4.5 pilot: the K3 tie's ledger bookkeeping (`MaskedSum.whole` on the `Fork`)

The first step of the K3 place's tie (`K3.tieV`, Johnson/Desc/First/Look/Via/Rounds.lean) is
`sumV (Aff.ofConst 0) (noVar 3 3) …`: one masked sumcheck with ends, its row made at once
(`MaskedSum.whole`). What it does to the ledger (`Fork`) is only **slot writes**: the end values
under the slots behind the sumcheck's own (`hear`'s `hideRun`, factor β), then the hiding
polynomial's coefficients under its own slots (`row`'s `hideRun`: 0 shown, factor −1), and the slot
counter moved on. Every other field of the `Fork` is untouched.

* `setW`/`applyW`/`runW`: a slot write `(j, shown, factor)` and a run of them.
* `hideRun_eq`: on free slots, `Fork.hideRun` **is** the run of writes.
* `whole_eq`: for **any** call with ends (every `Op.sum` of the K3 hearing, and K4/K5's), where the
  start form has a public part, the rounds read, and the slots from `next` on are free:
  `MaskedSum.whole` returns the heard record, `rowForm`, and the ledger with the slot counter moved
  and exactly the two runs written.
* `tie_eq`: the tie's first step, with its seven writes.

So the ledger part of an in-link chunk is a slot counter and a **write-once log of slot writes**
(item 3 of the pilot puts that log behind `LogStateFor`); this file is its first step.
-/

namespace FlashVerify.Pilot.K3Tie

open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff Fork)
open VerifiableInference.Desc.Part.MaskedSum

/-! ## Slot writes -/

/-- A slot write: the slot, what was shown under it, its factor. -/
abbrev W := ℕ × E × E

def setW (F : Fork) (w : W) : Fork :=
  { F with gotF := F.gotF.set! w.1 true, vp := F.vp.set! w.1 w.2.1, mf := F.mf.set! w.1 w.2.2 }

def applyW (F : Fork) (ws : List W) : Fork := ws.foldl setW F

/-- The writes of one `hideRun`: `v` under the slots from `j` on, all with the factor `f`. -/
def runW : ℕ → List E → E → List W
  | _, [], _ => []
  | j, y :: v, f => (j, y, f) :: runW (j + 1) v f

theorem applyW_append (F : Fork) (a b : List W) : applyW F (a ++ b) = applyW (applyW F a) b :=
  List.foldl_append ..

theorem setW_size (F : Fork) (w : W) : (setW F w).gotF.size = F.gotF.size := by
  simp [setW]

theorem freeIn_setW {F : Fork} {j b : ℕ} (y f : E) (h : FreeIn F j b) :
    FreeIn (setW F (j, y, f)) (j + 1) b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by simp [setW, h2], fun i a1 a2 => ?_⟩
  show (F.gotF.set! j true).getD i true = false
  rw [getD_set _ _ _ _ _ (by omega), if_neg (by omega)]
  exact h3 i (by omega) a2

theorem steps_eq (f : E) : ∀ (v : List E) (j : ℕ) (F : Fork), FreeIn F j (j + v.length) →
    v.foldlM (Fork.hideStep f) (j, F) = some (j + v.length, applyW F (runW j v f))
  | [], j, F, _ => by simp [applyW, runW]
  | y :: v, j, F, h => by
    have hj : F.hide j y f = some (setW F (j, y, f)) := by
      obtain ⟨h1, h2, h3⟩ := h
      unfold Fork.hide
      rw [if_pos]
      · rfl
      · simp only [List.length_cons] at h1 h3
        simp [show j < F.ns by omega, h2, h3 j (le_refl _) (by omega)]
    have ih := steps_eq f v (j + 1) (setW F (j, y, f))
      (by have := freeIn_setW y f h; rwa [show j + 1 + v.length = j + (y :: v).length by
        simp only [List.length_cons]; omega])
    simp only [List.foldlM_cons, Fork.hideStep, hj, Option.map_some]
    show v.foldlM (Fork.hideStep f) (j + 1, setW F (j, y, f)) = _
    rw [ih]
    simp only [List.length_cons, runW, applyW, List.foldl_cons]
    congr 2
    omega

/-- **On free slots, `hideRun` is the run of writes.** -/
theorem hideRun_eq (F : Fork) (j : ℕ) (v : List E) (f : E) (h : FreeIn F j (j + v.length)) :
    F.hideRun j v.toArray f = some (applyW F (runW j v f)) := by
  unfold Fork.hideRun
  rw [List.foldlM_toArray, steps_eq f v j F h]

/-! ## What a run of writes leaves -/

/-- The fields a write leaves alone: everything but the three slot lists. -/
def rest (F : Fork) : Fork := { F with gotF := #[], vp := #[], mf := #[] }

theorem rest_applyW : ∀ (ws : List W) (F : Fork), rest (applyW F ws) = rest F
  | [], _ => rfl
  | w :: ws, F => by
    show rest (applyW (setW F w) ws) = _
    rw [rest_applyW ws]
    rfl

theorem setW_sizes (F : Fork) (w : W) :
    (setW F w).gotF.size = F.gotF.size ∧ (setW F w).vp.size = F.vp.size ∧
      (setW F w).mf.size = F.mf.size := by
  simp [setW]

theorem getD_set' {α : Type} (a : Array α) (j i : ℕ) (x z : α) (hj : j < a.size) :
    (a.set! j x).getD i z = if i = j then x else a.getD i z := getD_set a j i x z hj

/-- **A run of writes, slot by slot**: inside the run each slot is marked, shows its value and has
the run's factor; outside, nothing changes. -/
theorem runW_frame (f : E) : ∀ (v : List E) (s : ℕ) (F : Fork),
    s + v.length ≤ F.gotF.size → s + v.length ≤ F.vp.size → s + v.length ≤ F.mf.size →
    ∀ i, ((applyW F (runW s v f)).gotF.getD i false =
        if s ≤ i ∧ i < s + v.length then true else F.gotF.getD i false) ∧
      ((applyW F (runW s v f)).vp.getD i zeroE =
        if s ≤ i ∧ i < s + v.length then v.getD (i - s) zeroE else F.vp.getD i zeroE) ∧
      ((applyW F (runW s v f)).mf.getD i zeroE =
        if s ≤ i ∧ i < s + v.length then f else F.mf.getD i zeroE)
  | [], s, F, _, _, _, i => by
    simp only [runW, applyW, List.foldl_nil, List.length_nil, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩ <;> rw [if_neg (by omega)]
  | y :: v, s, F, h1, h2, h3, i => by
    simp only [List.length_cons] at h1 h2 h3
    obtain ⟨z1, z2, z3⟩ := setW_sizes F (s, y, f)
    have ih := runW_frame f v (s + 1) (setW F (s, y, f)) (by rw [z1]; omega) (by rw [z2]; omega)
      (by rw [z3]; omega) i
    show ((applyW (setW F (s, y, f)) (runW (s + 1) v f)).gotF.getD i false = _) ∧
      ((applyW (setW F (s, y, f)) (runW (s + 1) v f)).vp.getD i zeroE = _) ∧
      ((applyW (setW F (s, y, f)) (runW (s + 1) v f)).mf.getD i zeroE = _)
    obtain ⟨a1, a2, a3⟩ := ih
    rw [a1, a2, a3]
    simp only [setW]
    rw [getD_set' _ _ _ _ _ (by omega), getD_set' _ _ _ _ _ (by omega),
      getD_set' _ _ _ _ _ (by omega)]
    simp only [List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · by_cases e : i = s
      · subst e; simp
      · by_cases e2 : s + 1 ≤ i ∧ i < s + 1 + v.length
        · rw [if_pos e2, if_pos (by omega)]
        · rw [if_neg e2, if_neg e, if_neg (by omega)]
    · by_cases e : i = s
      · subst e; simp
      · by_cases e2 : s + 1 ≤ i ∧ i < s + 1 + v.length
        · rw [if_pos e2, if_pos (by omega), show i - s = (i - (s + 1)) + 1 by omega]
          simp
        · rw [if_neg e2, if_neg e, if_neg (by omega)]
    · by_cases e : i = s
      · subst e; simp
      · by_cases e2 : s + 1 ≤ i ∧ i < s + 1 + v.length
        · rw [if_pos e2, if_pos (by omega)]
        · rw [if_neg e2, if_neg e, if_neg (by omega)]

theorem applyW_ns (ws : List W) (F : Fork) : (applyW F ws).ns = F.ns :=
  by have e := congrArg Fork.ns (rest_applyW ws F); exact e

theorem applyW_next (ws : List W) (F : Fork) : (applyW F ws).next = F.next :=
  by have e := congrArg Fork.next (rest_applyW ws F); exact e

theorem applyW_sizes : ∀ (ws : List W) (F : Fork),
    (applyW F ws).gotF.size = F.gotF.size ∧ (applyW F ws).vp.size = F.vp.size ∧
      (applyW F ws).mf.size = F.mf.size
  | [], _ => ⟨rfl, rfl, rfl⟩
  | w :: ws, F => by
    obtain ⟨a, b, c⟩ := applyW_sizes ws (setW F w)
    obtain ⟨a', b', c'⟩ := setW_sizes F w
    exact ⟨a.trans a', b.trans b', c.trans c'⟩

/-! ## `whole` as writes -/

/-- `hear`'s record (as upstream's `hear_returns` gives it). -/
def heardOf (C : Aff) (k : Call) (F : Fork) (T : E) (R : Read) : Heard :=
  { start := C, target := T, eps := R.eps, claim := after k.all R.rounds (addE R.mu (mulE R.eps T)),
    first := F.next, vars := k.all, r := R.rounds.map (·.2), sEnd := F.next + ownSlots k.all }

/-- **The writes of `whole`**: the end values behind the sumcheck's own slots with the factor β (the
last challenge), then 0 under each own slot with the factor −1. -/
def wholeW (k : Call) (F : Fork) (R : Read) : List W :=
  runW (F.next + ownSlots k.all) R.values ((R.rounds.map (·.2)).getLastD zeroE) ++
    runW F.next (List.replicate (ownSlots k.all) zeroE) (subE zeroE oneE)

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ (l : List α), (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp), mapM_some f g l (fun y hy => h y (by simp [hy]))]
    rfl

theorem range_getD {α : Type} (l : List α) (z : α) : (List.range l.length).map (l.getD · z) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

theorem getD_tf (a : Array Bool) (j : ℕ) (h : j < a.size) : a.getD j true = a.getD j false := by
  simp [Array.getD, h]

/-- The ledger `hear` lays the end values on: the slot counter moved past the sumcheck's slots. -/
def fork1 (k : Call) (F : Fork) (R : Read) : Fork :=
  { F with next := F.next + ownSlots k.all + R.values.length }

/-- β: the last challenge. -/
def betaR (R : Read) : E := (R.rounds.map (·.2)).getLastD zeroE

/-- The ledger behind `hear`. -/
def g1 (k : Call) (F : Fork) (R : Read) : Fork :=
  applyW (fork1 k F R) (runW (F.next + ownSlots k.all) R.values (betaR R))

/-- **`whole` is its writes.** For any call with ends: where the start form has a public part, the
rounds read, the ledger's lists have the plan's length and the slots from `next` on are free,
`whole` returns the heard record, `rowForm` on the shown end values, and the ledger with the slot
counter moved past the sumcheck's slots and exactly `wholeW` written. -/
theorem whole_eq (C : Aff) (k : Call) (e : Ends) (endTerm : List E → List E → E) (F : Fork)
    (rs : List Fmt.RoundView) (T : E) (R : Read)
    (he : k.ends = some e) (hs : shapeOk k = true) (hT : F.publicPart C = some T)
    (hR : readAll k rs = some R) (hn : R.values.length = e.n)
    (hU : (hidingAt (k.all.zip (R.rounds.map (·.2)))).1.length = ownSlots k.all)
    (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns)
    (hfree : FreeIn F F.next (F.next + ownSlots k.all + R.values.length)) :
    whole C k endTerm F rs = some (heardOf C k F T R,
      rowForm (heardOf C k F T R) (endTerm (R.rounds.map (·.2)) R.values) {},
      applyW (fork1 k F R) (wholeW k F R)) := by
  obtain ⟨f1, f2, f3⟩ := hfree
  have hG1 : (fork1 k F R).hideRun (F.next + ownSlots k.all) R.values.toArray (betaR R) =
      some (g1 k F R) :=
    hideRun_eq (fork1 k F R) _ _ _ ⟨f1, f2, fun j a b => f3 j (by omega) b⟩
  have hh : hear C k F rs = some (heardOf C k F T R, g1 k F R) := by
    unfold fork1 betaR at hG1
    simp only [List.getLastD_eq_getLast?, List.getLast?_map] at hG1
    unfold hear
    simp [hs, hT, hR, hG1, heardOf]
  obtain ⟨s1, -, -⟩ := applyW_sizes (runW (F.next + ownSlots k.all) R.values (betaR R)) (fork1 k F R)
  have fr := runW_frame (betaR R) R.values (F.next + ownSlots k.all) (fork1 k F R)
    (by show _ ≤ F.gotF.size; omega) (by show _ ≤ F.vp.size; omega) (by show _ ≤ F.mf.size; omega)
  have hns : (g1 k F R).ns = F.ns := applyW_ns _ _
  have hsh : shownEnds (heardOf C k F T R) e.n (g1 k F R) = some R.values := by
    unfold shownEnds
    rw [← hn, mapM_some _ (R.values.getD · zeroE) _ (fun j hj => ?_), range_getD]
    have hj : j < R.values.length := List.mem_range.mp hj
    obtain ⟨a1, a2, -⟩ := fr (F.next + ownSlots k.all + j)
    show (g1 k F R).shown (F.next + ownSlots k.all + j) = _
    unfold Fork.shown
    rw [hns]
    unfold g1
    have c : F.next + ownSlots k.all ≤ F.next + ownSlots k.all + j ∧
        F.next + ownSlots k.all + j < F.next + ownSlots k.all + R.values.length := ⟨by omega, by omega⟩
    have c2 : F.next + ownSlots k.all + j < F.ns := by omega
    rw [a1, a2, if_pos c, if_pos c]
    simp [c2]
  have hfree2 : FreeIn (g1 k F R) F.next (F.next + (List.replicate (ownSlots k.all) zeroE).length) := by
    rw [List.length_replicate]
    refine ⟨by rw [hns]; omega, by rw [hns]; unfold g1; rw [s1]; exact f2, fun j a b => ?_⟩
    have hj : j < (g1 k F R).gotF.size := by unfold g1; rw [s1]; show j < F.gotF.size; omega
    rw [getD_tf _ _ hj]
    unfold g1
    rw [(fr j).1, if_neg (by omega)]
    show F.gotF.getD j false = false
    rw [← getD_tf _ _ (by omega)]
    exact f3 j a (by omega)
  have hG2 := hideRun_eq (g1 k F R) F.next (List.replicate (ownSlots k.all) zeroE) (subE zeroE oneE) hfree2
  rw [List.toArray_replicate] at hG2
  have hG2' : (g1 k F R).hideRun (heardOf C k F T R).first
      (Array.replicate (hidingAt ((heardOf C k F T R).vars.zip (heardOf C k F T R).r)).1.length zeroE)
      (subE zeroE oneE) = some (applyW (fork1 k F R) (wholeW k F R)) := by
    rw [show (heardOf C k F T R).first = F.next from rfl,
      show (heardOf C k F T R).vars.zip (heardOf C k F T R).r = k.all.zip (R.rounds.map (·.2)) from rfl,
      hU, hG2]
    unfold g1 wholeW
    rw [applyW_append]
    rfl
  unfold whole
  simp only [he, hh, hsh, bind, Option.bind]
  unfold row
  simp only [hG2']
  rfl

/-! ## The tie's first step -/

open VerifiableInference.Desc.K3 (noVar sumV)
open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_zero tw_one)

/-- The tie's end term at the public factor `a`: `v₀ − a · v₁² v₂` (`tieV`'s first `sumV`). -/
def tieEnd (a : E) : List E → List E → E := fun _ v =>
  subE (v.getD 0 zeroE) (mulE a (mulE (mulE (v.getD 1 zeroE) (v.getD 1 zeroE)) (v.getD 2 zeroE)))

/-- What the tie's three rounds read: μ and ε, Y's three sent coefficients and β, three end values. -/
def tieRead (mu eps : E) (sent : List E) (β v0 v1 v2 : E) : Read := ⟨mu, eps, [(sent, β)], [v0, v1, v2]⟩

/-- **The tie's seven writes**: the end values under the slots `n+4 … n+6` with the factor β, then 0
under the own slots `n … n+3` with the factor −1. -/
theorem tieW_eq (F : Fork) (mu eps : E) (sent : List E) (β v0 v1 v2 : E) :
    wholeW (noVar 3 3) F (tieRead mu eps sent β v0 v1 v2) =
      [(F.next + 4, v0, β), (F.next + 5, v1, β), (F.next + 6, v2, β),
        (F.next, zeroE, subE zeroE oneE), (F.next + 1, zeroE, subE zeroE oneE),
        (F.next + 2, zeroE, subE zeroE oneE), (F.next + 3, zeroE, subE zeroE oneE)] := by
  simp [wholeW, runW, tieRead, noVar, Call.all, ownSlots, Var.d]

/-- **The tie's first step is its writes.** Where the three rounds read, Y's challenge β is not 0,
and the ledger has seven free slots from `next` on (`LedgerReady`'s room): `sumV` returns the heard
record and row, and the ledger with the counter moved by 7 and the seven writes. -/
theorem tie_eq (a : E) (F : Fork) (rs : List Fmt.RoundView) (mu eps : E) (sent : List E)
    (β v0 v1 v2 : E)
    (hal : VerifiableInference.Desc.First.ProdV.elementsAlone (rs.take 3) = true)
    (hR : readAll (noVar 3 3) (rs.take 3) = some (tieRead mu eps sent β v0 v1 v2))
    (hβ : OnBytes.isZeroE β = false)
    (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns) (hfree : FreeIn F F.next (F.next + 7)) :
    sumV (Aff.ofConst zeroE) (noVar 3 3) (tieEnd a) F rs =
      some ((heardOf (Aff.ofConst zeroE) (noVar 3 3) F zeroE (tieRead mu eps sent β v0 v1 v2),
          rowForm (heardOf (Aff.ofConst zeroE) (noVar 3 3) F zeroE (tieRead mu eps sent β v0 v1 v2))
            (tieEnd a [β] [v0, v1, v2]) {}),
        applyW { F with next := F.next + 7 } (wholeW (noVar 3 3) F (tieRead mu eps sent β v0 v1 v2)),
        rs.drop 3) := by
  have hw := whole_eq (Aff.ofConst zeroE) (noVar 3 3) ⟨3, 3⟩ (tieEnd a) F (rs.take 3)
    zeroE (tieRead mu eps sent β v0 v1 v2) rfl rfl rfl hR rfl rfl hv hm hfree
  unfold sumV
  rw [show VerifiableInference.Desc.K3.roundsOf (noVar 3 3) = 3 from rfl, hal]
  simp only [Bool.not_true, Bool.false_eq_true, if_false, hw]
  rw [show (heardOf (Aff.ofConst zeroE) (noVar 3 3) F zeroE (tieRead mu eps sent β v0 v1 v2)).r.getLastD
    zeroE = β from rfl, hβ]
  rfl

/-! ## The tie's row in the field -/

theorem foldl_push {α β : Type} (g : α → β) (l : List α) : ∀ (init : Array β),
    l.foldl (fun acc x => acc.push (g x)) init = init ++ (l.map g).toArray := by
  induction l with
  | nil => intro init; simp
  | cons x l ih => intro init; rw [List.foldl_cons, ih]; simp

theorem afoldl_push {α β : Type} (g : α → β) (a : Array α) (init : Array β) :
    a.foldl (fun acc x => acc.push (g x)) init = init ++ (a.toList.map g).toArray := by
  rw [← Array.foldl_toList, foldl_push]

theorem addMul_ents (a b : Aff) (k : E) :
    (Aff.addMul a b k).ents.toList = a.ents.toList ++ b.ents.toList.map fun x => { x with coef := mulE x.coef k } := by
  show (b.ents.foldl (fun l x => l.push { x with coef := mulE x.coef k }) a.ents).toList = _
  rw [afoldl_push]; simp

theorem addMul_slots (a b : Aff) (k : E) :
    (Aff.addMul a b k).slots.toList = a.slots.toList ++ b.slots.toList.map fun x => (x.1, mulE x.2 k) := by
  show (b.slots.foldl (fun l x => l.push (x.1, mulE x.2 k)) a.slots).toList = _
  rw [afoldl_push]; simp

theorem addMul_const (a b : Aff) (k : E) : tw (Aff.addMul a b k).const = tw a.const + tw b.const * tw k :=
  by show tw (addE a.const (mulE b.const k)) = _; rw [tw_add, tw_mul]

/-- The slots `onSlots` adds: `u` from slot `j` on, each coefficient `1 · u_i`. -/
def slotsOf : ℕ → List E → List (ℕ × E)
  | _, [] => []
  | j, x :: u => (j, mulE oneE x) :: slotsOf (j + 1) u

theorem onSlots_eq : ∀ (u : List E) (f : Aff) (j : ℕ),
    (onSlots f j u).ents.toList = f.ents.toList ∧
      (onSlots f j u).slots.toList = f.slots.toList ++ slotsOf j u ∧
      tw (onSlots f j u).const = tw f.const
  | [], f, j => ⟨rfl, by simp [onSlots, slotsOf], rfl⟩
  | x :: u, f, j => by
    have ih := onSlots_eq u (Aff.addMul f (Aff.slot j) x) (j + 1)
    have e : onSlots f j (x :: u) = onSlots (Aff.addMul f (Aff.slot j) x) (j + 1) u := rfl
    rw [e]
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨by rw [i1, addMul_ents]; simp [Aff.slot], ?_, by rw [i3, addMul_const]; simp [Aff.slot, tw_zero]⟩
    rw [i2, addMul_slots]
    simp [Aff.slot, slotsOf]

/-- The tie's running claim behind Y's round: `MaskedSum.after` at `μ + ε·0`. -/
def tieClaim (mu eps : E) (sent : List E) (β : E) : E :=
  after [.point zeroE 4] [(sent, β)] (addE mu (mulE eps zeroE))

theorem tie_hiding (β : E) :
    hidingAt ([Var.point zeroE (3 + 1)].zip [β]) =
      ([oneE, mulE oneE β, mulE (mulE oneE β) β, mulE (mulE (mulE oneE β) β) β], oneE) := rfl

/-- **The tie's row form, read in the field**: no entries of virtual rows; the four own slots with
the coefficients `1, β, β², β³` (the hiding polynomial at β); the constant `−(c − ε S₀)` with
`S₀ = v₀ − a v₁² v₂` and `c` the claim behind Y's round. -/
theorem tie_row (a : E) (F : Fork) (mu eps : E) (sent : List E) (β v0 v1 v2 : E) :
    let f := rowForm (heardOf (Aff.ofConst zeroE) (noVar 3 3) F zeroE (tieRead mu eps sent β v0 v1 v2))
      (tieEnd a [β] [v0, v1, v2]) {}
    f.ents.toList = [] ∧
      f.slots.toList.map (fun x => (x.1, tw x.2)) =
        [(F.next, 1), (F.next + 1, tw β), (F.next + 2, tw β * tw β),
          (F.next + 3, tw β * tw β * tw β)] ∧
      tw f.const = -(tw (tieClaim mu eps sent β) -
        tw eps * (tw v0 - tw a * (tw v1 * tw v1 * tw v2))) := by
  intro f
  have hf : f = Aff.addMul (Aff.addMul (onSlots (Aff.ofConst (subE zeroE (subE (tieClaim mu eps sent β)
      (mulE eps (tieEnd a [β] [v0, v1, v2]))))) F.next
        [oneE, mulE oneE β, mulE (mulE oneE β) β, mulE (mulE (mulE oneE β) β) β])
      (Aff.addMul (Aff.ofConst zeroE) (Aff.ofConst zeroE) (subE zeroE oneE)) (mulE eps oneE)) {} eps := by
    show rowForm _ _ _ = _
    unfold rowForm
    rw [show (heardOf (Aff.ofConst zeroE) (noVar 3 3) F zeroE (tieRead mu eps sent β v0 v1 v2)).vars.zip
      (heardOf (Aff.ofConst zeroE) (noVar 3 3) F zeroE (tieRead mu eps sent β v0 v1 v2)).r =
        [Var.point zeroE (3 + 1)].zip [β] from rfl, tie_hiding]
    rfl
  obtain ⟨o1, o2, o3⟩ := onSlots_eq [oneE, mulE oneE β, mulE (mulE oneE β) β, mulE (mulE (mulE oneE β) β) β]
    (Aff.ofConst (subE zeroE (subE (tieClaim mu eps sent β) (mulE eps (tieEnd a [β] [v0, v1, v2]))))) F.next
  rw [hf]
  refine ⟨?_, ?_, ?_⟩
  · rw [addMul_ents, addMul_ents, o1]; rfl
  · rw [addMul_slots, addMul_slots, o2]
    simp [slotsOf, Aff.ofConst, tw_mul, tw_one, Aff.addMul]
  · rw [addMul_const, addMul_const, o3, addMul_const]
    simp only [Aff.ofConst, tieEnd, tw_sub, tw_mul, tw_zero, tw_one, List.getD_cons_zero,
      List.getD_cons_succ]
    ring

/-- **The tie's claim is the round gadget's**: Y's round is one `Round.PscRound` row (`K3.masked_round`)
at the claim `μ` (the start form is 0). -/
theorem tieClaim_round (mu eps : E) (sent : List E) (β : E) (hne : sent ≠ []) :
    tw (tieClaim mu eps sent β) =
      Round.roundM (K3.fixedOf (.point zeroE 4)) (K3.momOf (.point zeroE 4) (sent.length + 1))
        (sent.map tw) (tw mu) (tw β) := by
  show tw (valueAt (complete (.point zeroE 4) sent (addE mu (mulE eps zeroE))) β) = _
  rw [K3.masked_round _ _ _ _ hne, tw_add, tw_mul, tw_zero, mul_zero, add_zero]

end FlashVerify.Pilot.K3Tie
