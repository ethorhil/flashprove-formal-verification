import FlashVerify.Lane.Enc.ValueSwitch
import OnBytes.Slice.BlkCalls

/-!
# Enc-SW: the two (b) premises of `formTie_switch` (`hsamV`, `hOpenKeep`)

Notes: `docs/lane-notes/SW-VL-inv.md`.
- **§1 What an old sample row's new form reads.** `Own.swFormOn o row` reads the row's terms, units,
  runs and forms, never `target` (`swFormOn_target`); the prover's answers enter sample rows only as
  `target` (`rowsFor`). Row `t` of `swOldSamples` has the single form `swFormOn o r` for sample row
  `i` of kept member `o`, `(o, i) = oldIdx`'s entry `t` (`swOldSamples_src`).
- **§2 `SampleTie`** (state invariant, values `sampV o i`) gives `hsamV` (`hsamV_of_sampleTie`,
  `hsamV_of`) under a plan bridge; kept by steps that keep `sampleRows` (`sampleTie_of_rows`) and by
  admits whose rows tie (`sampleTie_admitted`).
- **§3 `OpenNone` / `OpenOnlyCur`** gives `hOpenKeep` (`hOpenKeep_of_openNone`); producers: the start
  state (`openNone_of_groups_empty`), K10's clearing (`openNone_of_clear`), the switch
  (`openOnlyCur_switch`), row adds on the open group only (`openOnlyCur_keep`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Enc.ValueSwitchInv
open OnBytes
open VerifiableInference.Desc
open FlashVerify.Lane.Enc.ValueSwitch (addKept_forms)

/-! ## 1. What the new form reads from the old sample row -/

/-- **The target is not read.** `swFormOn` reads the row's terms, units, runs and forms; the
prover's answer, which `rowsFor` puts in `target`, does not enter the form. -/
theorem swFormOn_target (o : Nat) (r : Row) (y : E) :
    Own.swFormOn o { r with target := y } = Own.swFormOn o r := rfl

/-- Pairwise relation of two lists by index (equal lengths). -/
def PW {α β : Type} (R : α → β → Prop) (l : List α) (l' : List β) : Prop :=
  l.length = l'.length ∧ ∀ (t : Nat) (a : α) (b : β), l[t]? = some a → l'[t]? = some b → R a b

theorem PW.nil {α β : Type} (R : α → β → Prop) : PW R [] [] := ⟨rfl, fun t a b ha _ => by simp at ha⟩

theorem PW.append {α β : Type} {R : α → β → Prop} {A B : List α} {A' B' : List β}
    (h1 : PW R A A') (h2 : PW R B B') : PW R (A ++ B) (A' ++ B') := by
  refine ⟨by simp [h1.1, h2.1], fun t a b ha hb => ?_⟩
  by_cases ht : t < A.length
  · rw [List.getElem?_append_left ht] at ha
    rw [List.getElem?_append_left (h1.1 ▸ ht)] at hb
    exact h1.2 t a b ha hb
  · rw [List.getElem?_append_right (by omega)] at ha
    rw [List.getElem?_append_right (by rw [← h1.1]; omega), ← h1.1] at hb
    exact h2.2 _ a b ha hb

theorem PW.exists {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : PW R l l')
    {t : Nat} {a : α} (ha : l[t]? = some a) : ∃ b, l'[t]? = some b ∧ R a b := by
  have ht : t < l'.length := h.1 ▸ (List.getElem?_eq_some_iff.mp ha).1
  exact ⟨l'[t], List.getElem?_eq_getElem ht, h.2 t a _ ha (List.getElem?_eq_getElem ht)⟩

/-- The (message, answer number) of each old sample row, in `swOldSamples`' order. -/
def oldIdx (S : Statement) (W : SwitchFrame) : List (Nat × Nat) :=
  W.kept.flatMap fun k =>
    (List.range (S.oracles.getD k.old default).sampleRows.size).map fun i => (k.old, i)

/-- The relation of a new old-sample row to its source: sample row `i` of message `o` gives the form
`c`, and the new row's only form is `c`. -/
def SrcRel (S : Statement) (row : Row) (oi : Nat × Nat) : Prop :=
  ∃ r c, (S.oracles.getD oi.1 default).sampleRows[oi.2]? = some r ∧ Own.swFormOn oi.1 r = some c ∧
    ∀ m c', (row.forms[m]?).map (·.c) = some c' → m = 0 ∧ c' = c

theorem forms_addKept_empty (W : SwitchFrame) (k : KeptPlace) (c : Form) (y : E) (m : Nat)
    (c' : Form) (h : (({ W.addKept {} k c with target := y } : Row).forms[m]?).map (·.c) = some c') :
    m = 0 ∧ c' = c := by
  have hf : ({ W.addKept {} k c with target := y } : Row).forms = #[⟨k.anew, c⟩] :=
    addKept_forms W {} k c
  rw [hf] at h
  cases m with
  | zero => simp at h; exact ⟨rfl, h.symm⟩
  | succ m => simp at h

/-- One member's carried sample rows. -/
theorem member_rows (S : Statement) (W : SwitchFrame) (k : KeptPlace) :
    ∀ (l : List Row) (L : List Row) (n : Nat),
      l.mapM (fun (sample : Row) => do
          let c ← Own.swFormOn k.old sample
          pure ({ W.addKept {} k c with target := sample.target } : Row)) = some L →
      (∀ i, l[i]? = (S.oracles.getD k.old default).sampleRows[n + i]?) →
      L.length = l.length ∧
      ∀ i row, L[i]? = some row → SrcRel S row (k.old, n + i)
  | [], L, n, h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨rfl, by simp⟩
  | a :: l, L, n, h, hl => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨_, ⟨c, hc, rfl⟩, L', hL', rfl⟩ := h
    have hl' : ∀ i, l[i]? = (S.oracles.getD k.old default).sampleRows[(n + 1) + i]? := by
      intro i; rw [show n + 1 + i = n + (i + 1) by omega]; simpa using hl (i + 1)
    obtain ⟨hlen, hrel⟩ := member_rows S W k l L' (n + 1) hL' hl'
    refine ⟨?_, ?_⟩
    · simp [hlen]
    intro i row hrow
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hrow
      subst hrow
      refine ⟨a, c, ?_, hc, forms_addKept_empty W k c a.target⟩
      have := hl 0; simp at this; simpa using this.symm
    | succ i =>
      simp only [List.getElem?_cons_succ] at hrow
      have := hrel i row hrow
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

theorem kept_rows (S : Statement) (W : SwitchFrame) :
    ∀ (ks : List KeptPlace) (LL : List (List Row)),
      ks.mapM (fun (k : KeptPlace) =>
        (S.oracles.getD k.old default).sampleRows.toList.mapM fun (sample : Row) => do
          let c ← Own.swFormOn k.old sample
          pure ({ W.addKept {} k c with target := sample.target } : Row)) = some LL →
      PW (SrcRel S) LL.flatten (ks.flatMap fun k =>
        (List.range (S.oracles.getD k.old default).sampleRows.size).map fun i => (k.old, i))
  | [], LL, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact PW.nil _
  | k :: ks, LL, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨L, hL, LL', hLL', rfl⟩ := h
    rw [List.flatten_cons, List.flatMap_cons]
    refine PW.append ?_ (kept_rows S W ks LL' hLL')
    obtain ⟨hlen, hrel⟩ := member_rows S W k _ L 0 hL (fun i => by simp)
    refine ⟨?_, ?_⟩
    · simp [hlen]
    intro t a b ha hb
    have ht : t < (S.oracles.getD k.old default).sampleRows.size := by
      have := (List.getElem?_eq_some_iff.mp hb).1; simpa using this
    simp only [List.getElem?_map, List.getElem?_range ht, Option.map_some,
      Option.some.injEq] at hb
    subst hb
    simpa using hrel t a ha

/-- **The old sample rows, by source.** Row `t` of `swOldSamples` comes from sample row `i` of kept
member `o`, where `(o, i)` is `oldIdx`'s entry `t`; its only form is `swFormOn o` of that row. -/
theorem swOldSamples_src {S : Statement} {W : SwitchFrame} {samples : List Row}
    (h : Own.swOldSamples S W = some samples) {t : Nat} {row : Row} (ht : samples[t]? = some row) :
    ∃ oi, (oldIdx S W)[t]? = some oi ∧ SrcRel S row oi := by
  unfold Own.swOldSamples at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨LL, hLL, rfl⟩ := h
  exact (kept_rows S W W.kept LL hLL).exists ht

/-! ## 2. `SampleTie` and `hsamV` -/

/-- **`SampleTie`**: every sample row that reads only its message's main table has, as a form
(`swFormOn`), the values `sampV o i` (`o` the message, `i` the answer number). `sampV` is meant as
`fun o i => sampleV pl o i h`: plan and hist (the seeds of the send that admitted `o`). -/
def SampleTie {V : Type} (formVals : Form → V) (sampV : Nat → Nat → V) (S : Statement) : Prop :=
  ∀ o i r c, (S.oracles.getD o default).sampleRows[i]? = some r → Own.swFormOn o r = some c →
    formVals c = sampV o i

/-- **`hsamV` from `SampleTie`** at the statement the switch reads (`swOldSamples S W`), and the plan
bridge `hplan` (b/c: the kept members and their answer counts are the plan's, so `oldIdx` is
plan-derived and `oldV t` is `sampV` at `oldIdx`'s entry `t`). With `oldV := (SV.oldSampleV pl g ·
h.closedAt)` the conclusion is `formTie_switch`'s `hsamV`. -/
theorem hsamV_of_sampleTie {V : Type} (formVals : Form → V) (sampV : Nat → Nat → V)
    (oldV : Nat → V) {S : Statement} {W : SwitchFrame} {samples : List Row}
    (hsw : Own.swOldSamples S W = some samples) (hT : SampleTie formVals sampV S)
    (hplan : ∀ t o i, (oldIdx S W)[t]? = some (o, i) → sampV o i = oldV t) :
    ∀ t row m c, samples[t]? = some row → (row.forms[m]?).map (·.c) = some c →
      m = 0 ∧ formVals c = oldV t := by
  intro t row m c ht hc
  obtain ⟨⟨o, i⟩, hidx, r, c₀, hr, hc₀, hrow⟩ := swOldSamples_src hsw ht
  obtain ⟨rfl, rfl⟩ := hrow m c hc
  exact ⟨rfl, (hT o i r c hr hc₀).trans (hplan t o i hidx)⟩

/-- **Steps that keep every message's sample rows keep `SampleTie`** (frame copies, closes, the door,
`beginRunP`, joins, `addRowsG`: none writes `sampleRows`), under a hist move that `sampV` does not
see (`hV`). -/
theorem sampleTie_of_rows {V : Type} {formVals : Form → V} {sampV sampV' : Nat → Nat → V}
    {S S' : Statement}
    (hrows : ∀ o, (S'.oracles.getD o default).sampleRows = (S.oracles.getD o default).sampleRows)
    (hV : ∀ o i, sampV' o i = sampV o i) (hT : SampleTie formVals sampV S) :
    SampleTie formVals sampV' S' := by
  intro o i r c hr hc
  rw [hrows o] at hr
  rw [hV]; exact hT o i r c hr hc

/-- **An admit keeps `SampleTie`** when its rows tie (`hnew`: the producer, the send's `formMade`
rows at the hist's seeds; `swFormOn_target` drops the answers). -/
theorem sampleTie_admitted {V : Type} {formVals : Form → V} {sampV : Nat → Nat → V}
    {S : Statement} {o : Nat} {s : OracleShape} {places : List PadPlace} {rows : Array Row}
    (hT : SampleTie formVals sampV S)
    (hnew : ∀ i r c, rows[i]? = some r → Own.swFormOn o r = some c → formVals c = sampV o i) :
    SampleTie formVals sampV (Slice.admitted S o s places rows) := by
  intro o' i r c hr hc
  by_cases ho : o = o'
  · subst ho
    by_cases hlt : o < S.oracles.size
    · have : ((Slice.admitted S o s places rows).oracles.getD o default).sampleRows = rows := by
        simp [Slice.admitted, Array.getD_eq_getD_getElem?, Array.getElem_modify, hlt]
      rw [this] at hr
      exact hnew i r c hr hc
    · have : ((Slice.admitted S o s places rows).oracles.getD o default).sampleRows =
          (S.oracles.getD o default).sampleRows := by
        simp [Slice.admitted, Array.getD_eq_getD_getElem?, hlt]
      rw [this] at hr
      exact hT o i r c hr hc
  · have : ((Slice.admitted S o s places rows).oracles.getD o' default).sampleRows =
        (S.oracles.getD o' default).sampleRows := by
      simp [Slice.admitted, Array.getD_eq_getD_getElem?, Array.getElem?_modify, ho]
    rw [this] at hr
    exact hT o' i r c hr hc

/-! ## 3. `OpenNone` / `OpenOnlyCur` and `hOpenKeep` -/

section Open

open VerifiableInference.Desc.First (S)
open FlashVerify.Serial
open FlashVerify.Serial.ValueLaw
open FlashVerify.Lane.Enc.ValueSwitch

/-- **No open-row form anywhere** (wanted at a K2 start). -/
def OpenNone (s : S) : Prop := ∀ g r m, formAt s (.open g r m) = none

/-- **Open-row forms only on group `g`** (the open link's group). -/
def OpenOnlyCur (s : S) (g : Nat) : Prop :=
  ∀ g' r m c, formAt s (.open g' r m) = some c → g' = g

theorem formAt_open_congr {s s' : S} {g : Nat} (h : s'.st.groups[g]? = s.st.groups[g]?)
    (r m : Nat) : formAt s' (.open g r m) = formAt s (.open g r m) := by
  show (s'.st.groups[g]?).bind (fun x => rowFormAt x.rows r m) =
    (s.st.groups[g]?).bind (fun x => rowFormAt x.rows r m)
  rw [h]

/-- Every group's rows empty (the start state: no groups). -/
theorem openNone_of_groups_empty {s : S} (h : ∀ (g : Nat) (G : OnBytes.Group), s.st.groups[g]? = some G → G.rows = #[]) :
    OpenNone s := by
  intro g r m
  show (s.st.groups[g]?).bind (fun x => rowFormAt x.rows r m) = none
  cases hG : s.st.groups[g]? with
  | none => rfl
  | some G => simp [h g G hG, rowFormAt]

theorem openNone_of_noGroups {s : S} (h : s.st.groups = #[]) : OpenNone s :=
  openNone_of_groups_empty fun g G hG => by simp [h] at hG

theorem openOnlyCur_of_openNone {s : S} (hN : OpenNone s) (g : Nat) : OpenOnlyCur s g := by
  intro g' r m c hc; rw [hN] at hc; cases hc

/-- **Steps that change only group `g`'s entry** (rows added to the open group: K9's door, the
layer blocks; joins; steps that keep `groups`) keep `OpenOnlyCur s g`. -/
theorem openOnlyCur_keep {s s' : S} {g : Nat} (hO : OpenOnlyCur s g)
    (hg : ∀ g', g' ≠ g → s'.st.groups[g']? = s.st.groups[g']?) : OpenOnlyCur s' g := by
  intro g' r m c hc
  by_contra hne
  rw [formAt_open_congr (hg g' hne)] at hc
  exact hne (hO g' r m c hc)

/-- **K10's clearing** (`beginRunP` empties the closed group `g`'s rows, other groups kept) turns
`OpenOnlyCur s g` into `OpenNone`. -/
theorem openNone_of_clear {s s' : S} {g : Nat} (hO : OpenOnlyCur s g)
    (hg : ∀ g', g' ≠ g → s'.st.groups[g']? = s.st.groups[g']?)
    (hcl : ∀ G, s'.st.groups[g]? = some G → G.rows = #[]) : OpenNone s' := by
  intro g' r m
  by_cases he : g' = g
  · subst he
    show (s'.st.groups[g']?).bind (fun x => rowFormAt x.rows r m) = none
    cases hG : s'.st.groups[g']? with
    | none => rfl
    | some G => simp [hcl G hG, rowFormAt]
  · cases hq : formAt s' (.open g' r m) with
    | none => rfl
    | some c =>
      rw [formAt_open_congr (hg g' he)] at hq
      exact absurd (hO g' r m c hq) he

/-- **The switch** (from `OpenNone`, with `formTie_switch`'s step fact `hother`) leaves open-row
forms on the new group `g` only. -/
theorem openOnlyCur_switch {s s' : S} {g : Nat} (hN : OpenNone s)
    (hother : ∀ p c, formAt s' p = some c → (∀ r m, p ≠ .open g r m) →
      ∃ q, formAt s q = some c ∧ slotOf (eraseForms s) q = slotOf (eraseForms s') p) :
    OpenOnlyCur s' g := by
  intro g' r m c hc
  by_contra hne
  obtain ⟨q, hq, hsl⟩ := hother (.open g' r m) c hc (fun r' m' h => by cases h; exact hne rfl)
  have hsl' : slotOf (eraseForms s) q = .openRow g' r m := hsl
  have hq' : q = .open g' r m := slotOf_eq_openRow hsl'
  subst hq'
  rw [hN] at hq; cases hq

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}

/-- **`hOpenKeep` of `formTie_switch`** from `OpenNone` at the switch's start (vacuous). -/
theorem hOpenKeep_of_openNone (recipeV : RecipeV Pl NL StageH ops) (SP : SwPlan Pl)
    (SV : SwVals Pl NL StageH ops) (pl : Pl) (h : Hist NL StageH) (pos : Positions)
    (seeds : List E) {s : S} (hN : OpenNone s) :
    ∀ g' r m c, formAt s (.open g' r m) = some c →
      openRowV recipeV SP SV pl (h.setCur (some pos) seeds) g' r m =
        openRowV recipeV SP SV pl h g' r m := by
  intro g' r m c hc; rw [hN] at hc; cases hc

/-- **`hsamV` of `formTie_switch`** in its exact form, from `SampleTie` at the statement the switch
reads and the plan bridge. -/
theorem hsamV_of (formVals : OnBytes.Form → ops.V) (SV : SwVals Pl NL StageH ops)
    (pl : Pl) (g : Nat) (h : Hist NL StageH) (sampV : Nat → Nat → ops.V) {St : OnBytes.Statement} {W : SwitchFrame}
    {samples : List Row} (hsw : Own.swOldSamples St W = some samples)
    (hT : SampleTie formVals sampV St)
    (hplan : ∀ t o i, (oldIdx St W)[t]? = some (o, i) → sampV o i = SV.oldSampleV pl g t h.closedAt) :
    ∀ t row m c, samples[t]? = some row → (row.forms[m]?).map (·.c) = some c →
      m = 0 ∧ formVals c = SV.oldSampleV pl g t h.closedAt :=
  hsamV_of_sampleTie formVals sampV (fun t => SV.oldSampleV pl g t h.closedAt) hsw hT hplan

end Open

end FlashVerify.Lane.Enc.ValueSwitchInv
