import FlashVerify.Serial.ValueLawRel
import FlashVerify.Lane.Batch.K9One

/-!
# `formTie_door`: the tie across K9's door (value law r2 §9; Batch/K9)

K9's door (`K9.oneEquation`, upstream `Johnson/Desc/First/Batch/Kind.lean:187`) lays one row, the
total's equation (`K9.asRow`), on the link's group (`Ground.addRowP` = `withRow`, a `push`), takes
mask entries (`Ground.takeMaskP`: oracle ledgers only), and writes the link record back unchanged
(`K9.door` hands on `L` as it was). So the door's new forms are exactly that row's forms, at
`.open g r₀ m` with `r₀` the group's old row count; every other form stays at its position with its
slot. The hist moves by `Hist.setDoor D` (`ValueLawRel.lean`), `D` the door row's Δs.

- `valueOf_setDoor_keep`: `setDoor` keeps every closing slot (`recipeV` local) and every open/sample
  slot whose value function ignores the door.
- `formTie_door_of`: the abstract move (via `formTie_mono_new`).
- `doorStep_*`: the door's state facts (frames, statement, the pushed row).
- **`formTie_door`**: the tie from `(h, s)` to `(h.setDoor D, atS.set s {a with owed := none, F, d})`.
- `formTie_door_ofForm`: the same with `D` the door row's forms as raw Δs (`DeltaRaw.ofForm`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.FormTieDoor

open OnBytes
open FlashVerify.Serial
open FlashVerify.Serial.ValueLaw
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K9 (atS)
open FlashVerify.Lane.Batch.K10Delta (DeltaRaw)

/-! ## 1. Values under `setDoor` -/

section Values

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  (formVals : Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl)

theorem closedAt_setDoor (h : Hist NL StageH) (D : List DeltaRaw) (m : Nat) :
    (h.setDoor D).closedAt m = h.closedAt m := rfl

/-- The door move keeps every carried row (`recipeV` reads only the closed blobs). -/
theorem carriedOf_setDoor (hP : Pt.RecipeLocal) (h : Hist NL StageH) (D : List DeltaRaw) (n : Nat) :
    carriedOf Pt pl (h.setDoor D) n = carriedOf Pt pl h n :=
  carriedOf_congr Pt hP pl n (fun _ _ => rfl)

/-- **`valueOf_setDoor_keep`**: a slot keeps its value under the door move if it is a closing slot,
or an open/sample slot whose value function ignores the door. -/
theorem valueOf_setDoor_keep (hP : Pt.RecipeLocal) (h : Hist NL StageH) (D : List DeltaRaw)
    (σ : FSlot)
    (hopen : ∀ g r m, σ = .openRow g r m →
      Pt.openRowV pl (h.setDoor D) g r m = Pt.openRowV pl h g r m)
    (hsample : ∀ o r m, σ = .sampleRow o r m →
      Pt.sampleRowV pl (h.setDoor D) o r m = Pt.sampleRowV pl h o r m) :
    valueOf Pt pl σ (h.setDoor D) = valueOf Pt pl σ h := by
  cases σ with
  | closingC n => simp only [valueOf]; rw [carriedOf_setDoor Pt pl hP]
  | closingKept n k => simp only [valueOf]; rw [carriedOf_setDoor Pt pl hP]
  | openRow g r m => exact hopen g r m rfl
  | sampleRow o r m => exact hsample o r m rfl
  | blank => rfl

/-- **The abstract door move.** Forms of `s'` off the new row are forms of `s` with the same slot;
forms on the new row (`.open g r₀ m`) are the row's forms; old slots keep their values (`hkeep`);
the new forms are tied by `D` (`hD`) and the door slot's value (`hdoorV`). -/
theorem formTie_door_of {h : Hist NL StageH} {s s' : S} {g r₀ : Nat} {row : Row}
    (D : List DeltaRaw)
    (hold : ∀ p c, formAt s' p = some c → (∀ m, p ≠ .open g r₀ m) →
      formAt s p = some c ∧ slotOf (eraseForms s') p = slotOf (eraseForms s) p)
    (hnewF : ∀ m c, formAt s' (.open g r₀ m) = some c → (row.forms[m]?).map (fun f : MainForm => f.c) = some c)
    (hkeep : ∀ p c, formAt s p = some c →
      valueOf Pt pl (slotOf (eraseForms s) p) (h.setDoor D) = valueOf Pt pl (slotOf (eraseForms s) p) h)
    (hD : ∀ (m : Nat) c, (row.forms[m]?).map (fun f : MainForm => f.c) = some c →
      ∃ δ, D[m]? = some δ ∧ formVals c = ops.deltaV δ)
    (hdoorV : ∀ m δ, D[m]? = some δ → Pt.openRowV pl (h.setDoor D) g r₀ m = ops.deltaV δ)
    (ht : FormTie formVals Pt pl h s) : FormTie formVals Pt pl (h.setDoor D) s' := by
  refine formTie_mono_new formVals Pt pl (fun p c hc => ?_) ht
  by_cases hp : ∃ m, p = .open g r₀ m
  · obtain ⟨m, rfl⟩ := hp
    right
    obtain ⟨δ, hδ, hv⟩ := hD m c (hnewF m c hc)
    rw [hv, ← hdoorV m δ hδ]
    rfl
  · left
    have hp' : ∀ m, p ≠ .open g r₀ m := fun m e => hp ⟨m, e⟩
    obtain ⟨hs, hsl⟩ := hold p c hc hp'
    exact ⟨p, hs, by rw [hsl, hkeep p c hs]⟩

end Values

/-! ## 2. Slots -/

theorem slotOf_eq_openRow {e : S} {p : FPos} {g r m : Nat} (h : slotOf e p = .openRow g r m) :
    p = .open g r m := by
  cases p with
  | sample o r' m' => simp [slotOf] at h
  | «open» g' r' m' => simp only [slotOf, FSlot.openRow.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | rowsC cp => simp only [slotOf] at h; split at h <;> simp at h
  | rowsKept cp k => simp only [slotOf] at h; split at h <;> simp at h
  | finRowC => simp [slotOf] at h
  | finRowKept k => simp [slotOf] at h

theorem slotOf_eq_sampleRow {e : S} {p : FPos} {o r m : Nat} (h : slotOf e p = .sampleRow o r m) :
    p = .sample o r m := by
  cases p with
  | sample o' r' m' => simp only [slotOf, FSlot.sampleRow.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | «open» g' r' m' => simp [slotOf] at h
  | rowsC cp => simp only [slotOf] at h; split at h <;> simp at h
  | rowsKept cp k => simp only [slotOf] at h; split at h <;> simp at h
  | finRowC => simp [slotOf] at h
  | finRowKept k => simp [slotOf] at h

/-- Same frame copies give the same slots. -/
theorem slotOf_eq_of_frameAt {s s' : S} (hf : ∀ cp, frameAt s' cp = frameAt s cp) (p : FPos) :
    slotOf (eraseForms s') p = slotOf (eraseForms s) p := by
  cases p <;> simp [slotOf, frameAt_eraseForms, hf]

/-! ## 3. The door's statement: same groups but the pushed row, same sample rows -/

/-- The mask taking's footprint: same groups, same sample rows. -/
def StKeep (st st' : Statement) : Prop :=
  st'.groups = st.groups ∧
    ∀ o : Nat, (st'.oracles[o]?).map (fun r : Oracle => r.sampleRows)
      = (st.oracles[o]?).map (fun r : Oracle => r.sampleRows)

theorem StKeep.refl (st : Statement) : StKeep st st := ⟨rfl, fun _ => rfl⟩

theorem StKeep.trans {a b c : Statement} (h₁ : StKeep a b) (h₂ : StKeep b c) : StKeep a c :=
  ⟨h₂.1.trans h₁.1, fun o => (h₂.2 o).trans (h₁.2 o)⟩

theorem takeMaskP_keep {X : Type} {d : VerifiableInference.Desc.K9.St X} {o : Nat}
    {x : Nat × VerifiableInference.Desc.K9.St X}
    (h : VerifiableInference.Desc.Ground.takeMaskP d o = some x) : StKeep d.st x.2.st := by
  unfold VerifiableInference.Desc.Ground.takeMaskP at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, -, rfl⟩ := h
    refine ⟨rfl, fun o' => ?_⟩
    simp only [Array.getElem?_modify]
    -- the modify only rewrites `ledger`, so `sampleRows` survives; unfold the composition the
    -- `Option.map` leaves behind so the structure projection can fire.
    split <;> simp_all [Function.comp_def]
  · simp at h

theorem takeN_keep {X : Type} (o : Nat) :
    ∀ (n : Nat) (d : VerifiableInference.Desc.K9.St X) (acc : List Nat)
      (x : List Nat × VerifiableInference.Desc.K9.St X),
      VerifiableInference.Desc.K9.takeN o n d acc = .ok x → StKeep d.st x.2.st
  | 0, d, acc, x, h => by
    simp only [VerifiableInference.Desc.K9.takeN] at h
    cases h; exact StKeep.refl _
  | n + 1, d, acc, x, h => by
    simp only [VerifiableInference.Desc.K9.takeN] at h
    cases hm : VerifiableInference.Desc.Ground.takeMaskP d o with
    | none => simp [hm, VerifiableInference.Desc.K9.there, bind, Except.bind] at h
    | some y =>
      simp only [hm, VerifiableInference.Desc.K9.there, bind, Except.bind] at h
      exact (takeMaskP_keep hm).trans (takeN_keep o n y.2 (y.1 :: acc) x h)

theorem asRow_keep {X : Type} {R : ReqRows} {f : ReqFrame} {q : VerifiableInference.Desc.K9.Equation}
    {d : VerifiableInference.Desc.K9.St X} {y : Row × VerifiableInference.Desc.K9.St X}
    (h : VerifiableInference.Desc.K9.asRow R f q d = .ok y) : StKeep d.st y.2.st := by
  unfold VerifiableInference.Desc.K9.asRow at h
  cases ht : VerifiableInference.Desc.K9.termsRow R.layout f d.st q.terms.toList {} with
  | error e => simp [ht, bind, Except.bind] at h
  | ok row =>
    simp only [ht, bind, Except.bind] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; exact StKeep.refl _
    · revert h
      generalize hmsg : (VerifiableInference.Desc.K9.there _ _ : VerifiableInference.Desc.K9.Ans Nat) = em
      cases em with
      | error e => simp
      | ok m =>
        simp only
        generalize ho : VerifiableInference.Desc.K9.need _ _ = en
        cases en with
        | error e => simp
        | ok u =>
          simp only
          generalize ho2 : (VerifiableInference.Desc.K9.there _ _ : VerifiableInference.Desc.K9.Ans Nat) = eo
          cases eo with
          | error e => simp
          | ok o =>
            simp only
            cases hx : VerifiableInference.Desc.K9.takeN o q.onMasks.size d [] with
            | error e => simp
            | ok x =>
              simp only
              generalize VerifiableInference.Desc.K9.need _ _ = en2
              cases en2 with
              | error e => simp
              | ok u2 =>
                simp only [pure, Except.pure, Except.ok.injEq]
                intro e; subst e
                exact takeN_keep o _ d [] x hx

theorem addRowP_st {L : Type} {d d' : VerifiableInference.Desc.K9.St L} {g : Nat} {row : Row}
    (h : VerifiableInference.Desc.Ground.addRowP d g row = some d') :
    d'.st = OnBytes.Slice.withRow d.st g row := by
  unfold VerifiableInference.Desc.Ground.addRowP at h
  split at h
  · cases h; rfl
  · simp at h

/-- The door row's index: the group's old row count. -/
def doorRow (st : Statement) (g : Nat) : Nat := ((st.groups[g]?).map (·.rows.size)).getD 0

/-- A form of the statement after the push: on the pushed row, or a form before it. -/
theorem stFormAt_withRow_open {st₀ st : Statement} (hk : StKeep st st₀) {g : Nat} {row : Row}
    {g' r m : Nat} {c : Form}
    (hc : stFormAt (OnBytes.Slice.withRow st₀ g row) (.open g' r m) = some c) :
    (g' = g ∧ r = doorRow st g ∧ (row.forms[m]?).map (fun f : MainForm => f.c) = some c) ∨
      stFormAt st (.open g' r m) = some c := by
  simp only [stFormAt, OnBytes.Slice.withRow, Array.getElem?_modify, hk.1] at hc
  by_cases hg : g = g'
  · subst hg
    simp only [if_true] at hc
    cases hG : st.groups[g]? with
    | none => simp [hG] at hc
    | some G =>
      simp only [hG, Option.map_some, Option.bind_some, rowFormAt, Array.getElem?_push] at hc
      by_cases hr : r = G.rows.size
      · subst hr
        left
        simpa [doorRow, hG] using hc
      · right
        simpa [stFormAt, hG, rowFormAt, hr] using hc
  · right
    simpa [hg, stFormAt] using hc

theorem stFormAt_withRow_sample {st₀ st : Statement} (hk : StKeep st st₀) (g : Nat) (row : Row)
    (o r m : Nat) :
    stFormAt (OnBytes.Slice.withRow st₀ g row) (.sample o r m) = stFormAt st (.sample o r m) := by
  have e := hk.2 o
  simp only [stFormAt, OnBytes.Slice.withRow]
  cases h₀ : st₀.oracles[o]? <;> cases h : st.oracles[o]? <;> simp_all

/-! ## 4. The door's state -/

/-- The door's result state (`door_step`, `K9CarrySteps.lean`). -/
abbrev doorState (s : S) (a : VerifiableInference.Desc.K9.Part) (F' : Model.Fork)
    (d : VerifiableInference.Desc.K9.St Unit) : S :=
  atS.set s { a with owed := none, F := F', d := d }

/-- **The door's frame**: the part read is the state's; the frame copies and the finish's row are
untouched (the link record goes back as it was, the fork is not a form position). -/
theorem door_frame {s : S} {a : VerifiableInference.Desc.K9.Part} (ha : atS.get? s = some a)
    (F' : Model.Fork) (d : VerifiableInference.Desc.K9.St Unit) :
    a.d.st = s.st ∧ (∀ cp, frameAt (doorState s a F' d) cp = frameAt s cp) ∧
      formAt (doorState s a F' d) .finRowC = formAt s .finRowC ∧
      (∀ k, formAt (doorState s a F' d) (.finRowKept k) = formAt s (.finRowKept k)) := by
  obtain ⟨st, book, roots, rowsOwed, failed, check, out, here, req⟩ := s
  cases here with
  | lay x =>
    simp [atS, S.link?, S.fork?, S.tl?, VerifiableInference.Desc.K9.usedOf] at ha
    subst ha
    refine ⟨rfl, fun cp => ?_, rfl, fun _ => rfl⟩
    cases cp <;> rfl
  | att x =>
    simp [atS, S.link?, S.fork?, S.tl?, VerifiableInference.Desc.K9.usedOf] at ha
    subst ha
    refine ⟨rfl, fun cp => ?_, rfl, fun _ => rfl⟩
    cases cp <;> rfl
  | head x =>
    by_cases ho : x.opened = true
    · cases hs : x.slot with
      | none => simp [atS, S.link?, S.fork?, S.tl?, VerifiableInference.Desc.K9.usedOf, ho, hs] at ha
      | some n =>
        simp [atS, S.link?, S.fork?, S.tl?, VerifiableInference.Desc.K9.usedOf, ho, hs] at ha
        subst ha
        refine ⟨rfl, fun cp => ?_, ?_, fun _ => ?_⟩ <;>
          (try cases cp) <;>
            simp [doorState, atS, S.putLink, S.putFork, frameAt, formAt, ho]
    · simp [atS, S.link?, ho] at ha
  | between => simp [atS, S.link?] at ha
  | fin x => simp [atS, S.link?] at ha
  -- `mem` was added to `Here` after this file was written; like `between`/`fin` it holds no K9 link,
  -- so `ha : atS.get? s = some a` is contradictory.
  | mem x => simp [atS, S.link?] at ha

/-- **The door's forms**: a form after the door is on the pushed row, or it is a form before the
door at the same position with the same slot. -/
theorem door_forms {s : S} {a : VerifiableInference.Desc.K9.Part} (ha : atS.get? s = some a)
    (F' : Model.Fork) {d : VerifiableInference.Desc.K9.St Unit} {g : Nat}
    {y : Row × VerifiableInference.Desc.K9.St Unit}
    (hy : StKeep a.d.st y.2.st)
    (hadd : VerifiableInference.Desc.Ground.addRowP y.2 g y.1 = some d) :
    (∀ p c, formAt (doorState s a F' d) p = some c → (∀ m, p ≠ .open g (doorRow s.st g) m) →
      formAt s p = some c ∧ slotOf (eraseForms (doorState s a F' d)) p = slotOf (eraseForms s) p) ∧
    (∀ m c, formAt (doorState s a F' d) (.open g (doorRow s.st g) m) = some c →
      (y.1.forms[m]?).map (fun f : MainForm => f.c) = some c) := by
  obtain ⟨hst, hf, hfin, hfinK⟩ := door_frame ha F' d
  have hk : StKeep s.st y.2.st := hst ▸ hy
  have hdst : (doorState s a F' d).st = OnBytes.Slice.withRow y.2.st g y.1 := addRowP_st hadd
  have hsl := slotOf_eq_of_frameAt hf
  refine ⟨fun p c hc hp => ⟨?_, hsl p⟩, fun m c hc => ?_⟩
  · cases p with
    | sample o r m =>
      have e : formAt (doorState s a F' d) (.sample o r m) = stFormAt (doorState s a F' d).st (.sample o r m) := rfl
      rw [e, hdst, stFormAt_withRow_sample hk] at hc
      exact hc
    | «open» g' r m =>
      have e : formAt (doorState s a F' d) (.open g' r m) = stFormAt (doorState s a F' d).st (.open g' r m) := rfl
      rw [e, hdst] at hc
      rcases stFormAt_withRow_open hk hc with ⟨rfl, rfl, -⟩ | h
      · exact absurd rfl (hp m)
      · exact h
    | rowsC cp => simpa [formAt, hf] using hc
    | rowsKept cp k => simpa [formAt, hf] using hc
    | finRowC => rw [← hfin]; exact hc
    | finRowKept k => rw [← hfinK k]; exact hc
  · have e : formAt (doorState s a F' d) (.open g (doorRow s.st g) m) =
        stFormAt (doorState s a F' d).st (.open g (doorRow s.st g) m) := rfl
    rw [e, hdst] at hc
    rcases stFormAt_withRow_open hk hc with ⟨-, -, h⟩ | h
    · exact h
    · -- no form of `s` sits at the door row
      exfalso
      simp only [stFormAt, doorRow] at h
      cases hG : s.st.groups[g]? with
      | none => simp [hG] at h
      | some G => simp [hG, rowFormAt] at h

/-! ## 5. `formTie_door` -/

section Tie

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  (formVals : Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl)

/-- **`formTie_door`** (Batch/K9): the tie moves across K9's door. From `FormTie … h s`, the door's
part `a` read at `s`, its row `y.1` (`K9.asRow`, `hy`) laid on the link's group (`addRowP`, `hadd`),
and `D` the door row's Δs, the tie holds at `h.setDoor D` and the door's state.

Open hypotheses: `hP` (Batch: `recipeV` local, a fact of Batch's `recipeV`); `hD` (the door chunk's
check that `D` holds the door row's forms by value; (a)); `hdoorV`, `hopen`, `hsample` (Enc-SW:
`openRowV` of the door row reads `h.cur.door`; `openRowV`/`sampleRowV` of the other stored rows
ignore the door). -/
theorem formTie_door (hP : Pt.RecipeLocal) {h : Hist NL StageH} {s : S}
    {a : VerifiableInference.Desc.K9.Part} (ha : atS.get? s = some a)
    {q : VerifiableInference.Desc.K9.Equation} (F' : Model.Fork)
    {d : VerifiableInference.Desc.K9.St Unit} {y : Row × VerifiableInference.Desc.K9.St Unit}
    (hy : VerifiableInference.Desc.K9.asRow a.L.check.rows a.L.check.frame q a.d = .ok y)
    (hadd : VerifiableInference.Desc.Ground.addRowP y.2 a.L.check.group y.1 = some d)
    (D : List DeltaRaw)
    (hD : ∀ (m : Nat) c, (y.1.forms[m]?).map (fun f : MainForm => f.c) = some c →
      ∃ δ, D[m]? = some δ ∧ formVals c = ops.deltaV δ)
    (hdoorV : ∀ m δ, D[m]? = some δ →
      Pt.openRowV pl (h.setDoor D) a.L.check.group (doorRow s.st a.L.check.group) m = ops.deltaV δ)
    (hopen : ∀ g r m c, formAt s (.open g r m) = some c →
      Pt.openRowV pl (h.setDoor D) g r m = Pt.openRowV pl h g r m)
    (hsample : ∀ o r m c, formAt s (.sample o r m) = some c →
      Pt.sampleRowV pl (h.setDoor D) o r m = Pt.sampleRowV pl h o r m)
    (ht : FormTie formVals Pt pl h s) :
    FormTie formVals Pt pl (h.setDoor D) (doorState s a F' d) := by
  obtain ⟨hold, hnewF⟩ := door_forms ha F' (asRow_keep hy) hadd
  refine formTie_door_of formVals Pt pl D hold hnewF (fun p c hc => ?_) hD hdoorV ht
  refine valueOf_setDoor_keep Pt pl hP h D _ (fun g r m e => ?_) (fun o r m e => ?_)
  · rw [slotOf_eq_openRow e] at hc; exact hopen g r m c hc
  · rw [slotOf_eq_sampleRow e] at hc; exact hsample o r m c hc

/-- The door row's forms as raw Δs. -/
def doorDeltas (row : Row) : List DeltaRaw := row.forms.toList.map fun f => DeltaRaw.ofForm f.c

/-- `hD` for `D = doorDeltas row`, from `deltaV` reading a raw form as `formVals` reads the form
(Batch's value operations; `K10Delta.entry_ofForm`). -/
theorem doorDeltas_tie (row : Row) (hval : ∀ f, ops.deltaV (DeltaRaw.ofForm f) = formVals f) :
    ∀ (m : Nat) c, (row.forms[m]?).map (fun f : MainForm => f.c) = some c →
      ∃ δ, (doorDeltas row)[m]? = some δ ∧ formVals c = ops.deltaV δ := by
  intro m c hc
  refine ⟨DeltaRaw.ofForm c, ?_, (hval c).symm⟩
  simp only [doorDeltas, List.getElem?_map, Array.getElem?_toList]
  cases hm : row.forms[m]? with
  | none => simp [hm] at hc
  | some f => simp only [hm, Option.map_some, Option.some.injEq] at hc ⊢; rw [hc]

/-- **`formTie_door_ofForm`**: `formTie_door` with `D` the door row's forms as raw Δs. -/
theorem formTie_door_ofForm (hP : Pt.RecipeLocal) {h : Hist NL StageH} {s : S}
    {a : VerifiableInference.Desc.K9.Part} (ha : atS.get? s = some a)
    {q : VerifiableInference.Desc.K9.Equation} (F' : Model.Fork)
    {d : VerifiableInference.Desc.K9.St Unit} {y : Row × VerifiableInference.Desc.K9.St Unit}
    (hy : VerifiableInference.Desc.K9.asRow a.L.check.rows a.L.check.frame q a.d = .ok y)
    (hadd : VerifiableInference.Desc.Ground.addRowP y.2 a.L.check.group y.1 = some d)
    (hval : ∀ f, ops.deltaV (DeltaRaw.ofForm f) = formVals f)
    (hdoorV : ∀ m δ, (doorDeltas y.1)[m]? = some δ →
      Pt.openRowV pl (h.setDoor (doorDeltas y.1)) a.L.check.group (doorRow s.st a.L.check.group) m =
        ops.deltaV δ)
    (hopen : ∀ g r m c, formAt s (.open g r m) = some c →
      Pt.openRowV pl (h.setDoor (doorDeltas y.1)) g r m = Pt.openRowV pl h g r m)
    (hsample : ∀ o r m c, formAt s (.sample o r m) = some c →
      Pt.sampleRowV pl (h.setDoor (doorDeltas y.1)) o r m = Pt.sampleRowV pl h o r m)
    (ht : FormTie formVals Pt pl h s) :
    FormTie formVals Pt pl (h.setDoor (doorDeltas y.1)) (doorState s a F' d) :=
  formTie_door formVals Pt pl hP ha F' hy hadd (doorDeltas y.1) (doorDeltas_tie formVals y.1 hval)
    hdoorV hopen hsample ht

end Tie

end FlashVerify.Lane.Batch.FormTieDoor
#print axioms FlashVerify.Lane.Batch.FormTieDoor.formTie_door
#print axioms FlashVerify.Lane.Batch.FormTieDoor.formTie_door_ofForm
#print axioms FlashVerify.Lane.Batch.FormTieDoor.valueOf_setDoor_keep
