import FlashVerify.Pilot.K3Tie

/-!
# Lane Lookup, card K3-2: the parts' step, the tie's fold, draws, `owe`, counts

Pieces of `K3.messagesV` (Johnson/Desc/First/Look/Via/Rounds.lean:230), each stated as what it
does to the ledger (`Fork`) and the rounds, every `sumV` by `K3Tie.whole_eq`:

* `sumV_eq`: any `sumV` with ends is its writes (generic form of `K3Tie.tie_eq`).
* `drawsV_eq`, `drawV_eq`: a round of draws (no ledger change).
* `owe_eq`, `slot_eq`, `must_eq`: `Hr.owe`, `Hr.slot`, `Hr.must`.
* `partsV_eq`: `partsV n` over n steps, each `sumV C (noVar 2 2) (v₀·v₁)`; 3 rounds and 5 slots
  per step (`partsRun_next`).
* `tieFold_eq`: the tie's w−2 later steps `sumV (slot s) (noVar 3 2) (v₀²·v₁)`, 3 rounds each,
  over `tieStep` (a copy of `tieV`'s fold body, equal to it by definition); `tieRun_next`: 6 slots
  per step; `tieV_eq`: the whole tie, its first step (`step_eq` at `noVar 3 3`) then the fold.
-/

namespace FlashVerify.Lane.Lookup.K3Parts

open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff Fork)
open VerifiableInference.Desc.Part.MaskedSum
open VerifiableInference.Desc.K3 (Hr noVar sumV drawsV drawV partsV tieV roundsOf)
open FlashVerify.Pilot.K3Tie

/-! ## Any `sumV` with ends -/

/-- **A `sumV` is its writes.** Generic form of `K3Tie.tie_eq`: every `sumV` of the K3 hearing. -/
theorem sumV_eq (C : Aff) (k : Call) (e : Ends) (endTerm : List E → List E → E) (F : Fork)
    (rs : List Fmt.RoundView) (T : E) (R : Read)
    (he : k.ends = some e) (hs : shapeOk k = true) (hT : F.publicPart C = some T)
    (hal : VerifiableInference.Desc.First.ProdV.elementsAlone (rs.take (roundsOf k)) = true)
    (hR : readAll k (rs.take (roundsOf k)) = some R) (hn : R.values.length = e.n)
    (hU : (hidingAt (k.all.zip (R.rounds.map (·.2)))).1.length = ownSlots k.all)
    (hβ : OnBytes.isZeroE (betaR R) = false)
    (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns)
    (hfree : FreeIn F F.next (F.next + ownSlots k.all + R.values.length)) :
    sumV C k endTerm F rs =
      some ((heardOf C k F T R,
          rowForm (heardOf C k F T R) (endTerm (R.rounds.map (·.2)) R.values) {}),
        applyW (fork1 k F R) (wholeW k F R), rs.drop (roundsOf k)) := by
  have hw := whole_eq C k e endTerm F (rs.take (roundsOf k)) T R he hs hT hR hn hU hv hm hfree
  unfold sumV
  rw [hal]
  simp only [Bool.not_true, Bool.false_eq_true, if_false, hw]
  rw [show (heardOf C k F T R).r.getLastD zeroE = betaR R from rfl, hβ]
  rfl

/-! ## Draws, `owe`, `slot`, `must` -/

theorem drawsV_eq (n : ℕ) (F G : Fork) (rs rest : List Fmt.RoundView) (x : Array E) :
    drawsV n F rs = some (x, G, rest) ↔
      ∃ r ys zs, rs = r :: rest ∧ VerifiableInference.Desc.First.ProdV.elementsAlone [r] = true ∧
        roundOf 0 n r = some (ys, zs) ∧ x = zs.toArray ∧ G = F := by
  constructor
  · intro h
    unfold drawsV at h
    split at h
    · simp at h
    · simp at h
      obtain ⟨hal, a, b, ho, rfl, rfl, rfl⟩ := h
      exact ⟨_, a, b, rfl, hal, ho, rfl, rfl⟩
  · rintro ⟨r, ys, zs, rfl, hal, ho, rfl, rfl⟩
    simp [drawsV, hal, ho]

theorem drawV_eq (F : Fork) (rs : List Fmt.RoundView) (r : Fmt.RoundView) (ys : List E) (x : E)
    (hrs : rs = r :: rs.tail)
    (hal : VerifiableInference.Desc.First.ProdV.elementsAlone [r] = true)
    (ho : roundOf 0 1 r = some (ys, [x])) :
    drawV F rs = some (x, F, rs.tail) := by
  rw [hrs]
  simp [drawV, drawsV, hal, ho]

theorem owe_eq (what : String) (F : Fork) (rs : List Fmt.RoundView) :
    Hr.owe what F rs = some ((F.owe what).1, (F.owe what).2, rs) := rfl

theorem slot_eq (F : Fork) (rs : List Fmt.RoundView) : Hr.slot F rs = some (F.next, F, rs) := rfl

theorem must_eq (b : Bool) (F : Fork) (rs : List Fmt.RoundView) (o : Unit × Fork × List Fmt.RoundView) :
    Hr.must b F rs = some o ↔ b = true ∧ o = ((), F, rs) := by
  unfold Hr.must; cases b <;> simp [eq_comm]

/-! ## A step without a variable: its data and conditions -/

/-- What a 3-round step without a variable reads: the public part T of its start form, μ, ε, Y's
sent coefficients and β, and its end values. -/
structure Step where
  T : E
  mu : E
  eps : E
  sent : List E
  β : E
  vals : List E

def Step.read (s : Step) : Read := ⟨s.mu, s.eps, [(s.sent, s.β)], s.vals⟩

/-- The conditions for one `sumV C (noVar dY n)` step at `F` on `rs`. -/
def StepOk (dY n : ℕ) (s : Step) (C : Aff) (F : Fork) (rs : List Fmt.RoundView) : Prop :=
  VerifiableInference.Desc.First.ProdV.elementsAlone (rs.take 3) = true ∧
  readAll (noVar dY n) (rs.take 3) = some s.read ∧ s.vals.length = n ∧
  OnBytes.isZeroE s.β = false ∧ F.publicPart C = some s.T ∧
  F.vp.size = F.ns ∧ F.mf.size = F.ns ∧ FreeIn F F.next (F.next + (dY + 1) + n)

theorem powersFrom_len (x : E) : ∀ (n : ℕ) (a : E), (powersFrom x n a).length = n
  | 0, _ => rfl
  | n + 1, a => by simp [powersFrom, powersFrom_len x n]

theorem step_eq (dY n : ℕ) (hdY : 1 ≤ dY) (hn1 : 1 ≤ n) (endTerm : List E → List E → E)
    (s : Step) (C : Aff) (F : Fork) (rs : List Fmt.RoundView) (h : StepOk dY n s C F rs) :
    sumV C (noVar dY n) endTerm F rs =
      some ((heardOf C (noVar dY n) F s.T s.read,
          rowForm (heardOf C (noVar dY n) F s.T s.read) (endTerm [s.β] s.vals) {}),
        applyW (fork1 (noVar dY n) F s.read) (wholeW (noVar dY n) F s.read), rs.drop 3) := by
  obtain ⟨hal, hR, hn, hβ, hT, hv, hm, hfree⟩ := h
  have hown : ownSlots (noVar dY n).all = dY + 1 := by
    show 1 + (dY + 1 - 1) = dY + 1; omega
  have := sumV_eq C (noVar dY n) ⟨dY, n⟩ endTerm F rs s.T s.read rfl
    (by simp [shapeOk, noVar]; omega) hT hal hR hn
    (by rw [hown]; exact powersFrom_len _ (dY + 1) _)
    hβ hv hm (by rw [hown, show s.read.values.length = n from hn]; exact hfree)
  exact this

/-! ## The parts' step (`partsV`) -/

/-- The parts' end term `v₀ · v₁`. -/
def partsEnd : List E → List E → E := fun _ v => mulE (v.getD 0 zeroE) (v.getD 1 zeroE)

/-- **What `partsV` returns**, step by step: the rows pushed, the roots, the ledger. -/
def partsRun : List Step → Array Aff → Aff → Fork → (Array Aff × List Aff) × Fork
  | [], rows, C, F => ((rows, [C]), F)
  | s :: ss, rows, C, F =>
    let h := heardOf C (noVar 2 2) F s.T s.read
    let x := partsRun ss (rows.push (rowForm h (partsEnd [s.β] s.vals) {})) (Aff.slot (h.sEnd + 1))
      (applyW (fork1 (noVar 2 2) F s.read) (wholeW (noVar 2 2) F s.read))
    ((x.1.1, Aff.slot h.sEnd :: x.1.2), x.2)

/-- The conditions of every step of `partsV`. -/
def PartsOk : List Step → Aff → Fork → List Fmt.RoundView → Prop
  | [], _, _, _ => True
  | s :: ss, C, F, rs => StepOk 2 2 s C F rs ∧
    PartsOk ss (Aff.slot ((heardOf C (noVar 2 2) F s.T s.read).sEnd + 1))
      (applyW (fork1 (noVar 2 2) F s.read) (wholeW (noVar 2 2) F s.read)) (rs.drop 3)

theorem drop_drop3 (rs : List Fmt.RoundView) (n : ℕ) :
    (rs.drop 3).drop (3 * n) = rs.drop (3 * (n + 1)) := by
  rw [List.drop_drop]; congr 1; omega

/-- **`partsV` is its steps.** Each step is one `sumV` (by `whole_eq`); 3 rounds per step. -/
theorem partsV_eq : ∀ (ss : List Step) (rows : Array Aff) (C : Aff) (F : Fork)
    (rs : List Fmt.RoundView), PartsOk ss C F rs →
    partsV ss.length rows C F rs =
      some ((partsRun ss rows C F).1, (partsRun ss rows C F).2, rs.drop (3 * ss.length))
  | [], rows, C, F, rs, _ => rfl
  | s :: ss, rows, C, F, rs, ⟨h1, h2⟩ => by
    have e1 := step_eq 2 2 (by omega) (by omega) partsEnd s C F rs h1
    have ih := partsV_eq ss (rows.push (rowForm (heardOf C (noVar 2 2) F s.T s.read)
      (partsEnd [s.β] s.vals) {})) _ _ _ h2
    show VerifiableInference.Desc.K3.Hr.andThen (sumV C (noVar 2 2) partsEnd) _ F rs = _
    unfold VerifiableInference.Desc.K3.Hr.andThen
    rw [e1]
    dsimp only
    show VerifiableInference.Desc.K3.Hr.andThen (partsV ss.length _ _) _ _ _ = _
    unfold VerifiableInference.Desc.K3.Hr.andThen
    rw [ih, drop_drop3]
    rfl

/-- **Slots of `partsV`**: 5 per step (3 own, 2 end values). -/
theorem partsRun_next : ∀ (ss : List Step) (rows : Array Aff) (C : Aff) (F : Fork)
    (rs : List Fmt.RoundView), PartsOk ss C F rs →
    (partsRun ss rows C F).2.next = F.next + 5 * ss.length
  | [], _, _, _, _, _ => rfl
  | s :: ss, rows, C, F, rs, ⟨h1, h2⟩ => by
    have ih := partsRun_next ss (rows.push (rowForm (heardOf C (noVar 2 2) F s.T s.read)
      (partsEnd [s.β] s.vals) {})) _ _ _ h2
    show (partsRun ss _ _ _).2.next = _
    rw [ih, applyW_next]
    simp only [fork1, Step.read, h1.2.2.1, List.length_cons]
    simp [ownSlots, noVar, Call.all, Var.d]; omega

/-! ## The tie's fold (`tieV`'s w − 2 steps) -/

/-- The fold's end term `v₀² · v₁`. -/
def tieEnd2 : List E → List E → E := fun _ v =>
  mulE (mulE (v.getD 0 zeroE) (v.getD 0 zeroE)) (v.getD 1 zeroE)

abbrev TieS := Array Aff × ℕ × Array ℕ

/-- **What the fold returns**, step by step. -/
def tieRun : List Step → TieS → Fork → TieS × Fork
  | [], t, F => (t, F)
  | s :: ss, t, F =>
    let h := heardOf (Aff.slot t.2.1) (noVar 3 2) F s.T s.read
    tieRun ss (t.1.push (rowForm h (tieEnd2 [s.β] s.vals) {}), h.sEnd, t.2.2.push (h.sEnd + 1))
      (applyW (fork1 (noVar 3 2) F s.read) (wholeW (noVar 3 2) F s.read))

def TieOk : List Step → TieS → Fork → List Fmt.RoundView → Prop
  | [], _, _, _ => True
  | s :: ss, t, F, rs => StepOk 3 2 s (Aff.slot t.2.1) F rs ∧
    TieOk ss (t.1.push (rowForm (heardOf (Aff.slot t.2.1) (noVar 3 2) F s.T s.read)
        (tieEnd2 [s.β] s.vals) {}), (heardOf (Aff.slot t.2.1) (noVar 3 2) F s.T s.read).sEnd,
        t.2.2.push ((heardOf (Aff.slot t.2.1) (noVar 3 2) F s.T s.read).sEnd + 1))
      (applyW (fork1 (noVar 3 2) F s.read) (wholeW (noVar 3 2) F s.read)) (rs.drop 3)

/-- The fold's step, as `tieV` has it. -/
def tieStep (t : TieS) (_ : ℕ) : Hr TieS := do
  let y ← sumV (Aff.slot t.2.1) (noVar 3 2) fun _ v =>
    (fun (x y : E) => mulE (mulE x x) y) (v.getD 0 zeroE) (v.getD 1 zeroE)
  pure (t.1.push y.2, y.1.sEnd, t.2.2.push (y.1.sEnd + 1))

/-- **The fold is its steps**: 3 rounds each. -/
theorem tieFold_eq : ∀ (l : List ℕ) (ss : List Step) (t : TieS) (F : Fork) (rs : List Fmt.RoundView),
    l.length = ss.length → TieOk ss t F rs →
    l.foldlM tieStep t F rs = some ((tieRun ss t F).1, (tieRun ss t F).2, rs.drop (3 * ss.length))
  | [], [], t, F, rs, _, _ => rfl
  | _ :: l, s :: ss, t, F, rs, hl, ⟨h1, h2⟩ => by
    have e1 := step_eq 3 2 (by omega) (by omega) tieEnd2 s (Aff.slot t.2.1) F rs h1
    have ih := tieFold_eq l ss _ _ _ (by simpa using hl) h2
    rw [List.foldlM_cons]
    show VerifiableInference.Desc.K3.Hr.andThen (VerifiableInference.Desc.K3.Hr.andThen
      (sumV (Aff.slot t.2.1) (noVar 3 2) tieEnd2) _) _ F rs = _
    unfold VerifiableInference.Desc.K3.Hr.andThen
    rw [e1]
    dsimp only [pure, VerifiableInference.Desc.K3.Hr.ret]
    rw [ih, drop_drop3]
    rfl
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl

/-- **Slots of the fold**: 6 per step (4 own, 2 end values). -/
theorem tieRun_next : ∀ (ss : List Step) (t : TieS) (F : Fork) (rs : List Fmt.RoundView),
    TieOk ss t F rs → (tieRun ss t F).2.next = F.next + 6 * ss.length
  | [], _, _, _, _ => rfl
  | s :: ss, t, F, rs, ⟨h1, h2⟩ => by
    have ih := tieRun_next ss _ _ _ h2
    show (tieRun ss _ _).2.next = _
    rw [ih, applyW_next]
    simp only [fork1, Step.read, h1.2.2.1, List.length_cons]
    simp [ownSlots, noVar, Call.all, Var.d]; omega

/-- The record of the tie's first step. -/
def tie0 (F : Fork) (s0 : Step) : Heard := heardOf (Aff.ofConst zeroE) (noVar 3 3) F s0.T s0.read

/-- The fold's start, from the first step. -/
def tieInit (a : E) (F : Fork) (s0 : Step) : TieS :=
  (#[rowForm (tie0 F s0) (tieEnd a [s0.β] s0.vals) {}], (tie0 F s0).sEnd + 1, #[(tie0 F s0).sEnd + 2])

/-- The ledger after the first step. -/
def tieG0 (F : Fork) (s0 : Step) : Fork :=
  applyW (fork1 (noVar 3 3) F s0.read) (wholeW (noVar 3 3) F s0.read)

/-- **The whole tie is its steps**: the first (3 rounds, 7 slots), then w − 2 fold steps. -/
theorem tieV_eq (w : ℕ) (a : E) (F : Fork) (rs : List Fmt.RoundView) (s0 : Step) (ss : List Step)
    (hw : w - 2 = ss.length) (h0 : StepOk 3 3 s0 (Aff.ofConst zeroE) F rs)
    (h : TieOk ss (tieInit a F s0) (tieG0 F s0) (rs.drop 3)) :
    tieV w a F rs =
      some (((tieRun ss (tieInit a F s0) (tieG0 F s0)).1.1, (tie0 F s0).sEnd,
          (tieRun ss (tieInit a F s0) (tieG0 F s0)).1.2.2.push
            (tieRun ss (tieInit a F s0) (tieG0 F s0)).1.2.1),
        (tieRun ss (tieInit a F s0) (tieG0 F s0)).2, (rs.drop 3).drop (3 * ss.length)) := by
  have e1 := step_eq 3 3 (by omega) (by omega) (tieEnd a) s0 (Aff.ofConst zeroE) F rs h0
  have e2 := tieFold_eq (List.range (w - 2)) ss (tieInit a F s0) (tieG0 F s0) (rs.drop 3)
    (by simp [hw]) h
  show VerifiableInference.Desc.K3.Hr.andThen (sumV (Aff.ofConst zeroE) (noVar 3 3) (tieEnd a)) _ F rs = _
  unfold VerifiableInference.Desc.K3.Hr.andThen
  rw [e1]
  dsimp only
  show VerifiableInference.Desc.K3.Hr.andThen
    ((List.range (w - 2)).foldlM tieStep (tieInit a F s0)) _ (tieG0 F s0) (rs.drop 3) = _
  unfold VerifiableInference.Desc.K3.Hr.andThen
  rw [e2]
  rfl

/-- **Slots of the whole tie**: 7 + 6 (w − 2). -/
theorem tieV_next (a : E) (F : Fork) (rs : List Fmt.RoundView) (s0 : Step) (ss : List Step)
    (h0 : StepOk 3 3 s0 (Aff.ofConst zeroE) F rs)
    (h : TieOk ss (tieInit a F s0) (tieG0 F s0) (rs.drop 3)) :
    (tieRun ss (tieInit a F s0) (tieG0 F s0)).2.next = F.next + 7 + 6 * ss.length := by
  rw [tieRun_next ss _ _ _ h, tieG0, applyW_next]
  simp only [fork1, Step.read, h0.2.2.1]
  simp [ownSlots, noVar, Call.all, Var.d]

end FlashVerify.Lane.Lookup.K3Parts
