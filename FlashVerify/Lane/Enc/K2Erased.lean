import FlashVerify.Lane.Enc.K2ValueLaw
import OnBytes.Slice.SimBase
import OnBytes.Field.ExtEq

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2's writer under erasure: the P4 statements (rulings 245, 250, 269, 271)

~~**STATEMENTS ONLY, as named `Prop`s; nothing here is proved.**~~ **AMENDED 15 Nov ~22:40 (Enc (4)):** the
congruence (`CongrF`, `CongrA`) and `KeepsInvF` are still statements only. **Proved here:** (a1) of ruling 285,
`padEntryDet_stock` (entries a function of the stock `formVals`; via `okE_fold_add` → `entry_okE`), and the
small lemmas `entry_eq_of_tie`, `congrF_of_congr`, `congrA_of_congrF`, `formFits_eq_fits` (via `distinctNats_eq`,
`tensor_ok_eq`). **First callers (ruling 216):** in this file, `okE_fold_add` → `entry_okE` → `padEntryDet_stock`
and `distinctNats_eq`/`tensor_ok_eq` → `formFits_eq_fits`. **Outside this file: NONE YET.** All are owed by Enc to
the `CongrA` proof (statements note §2b): `padEntryDet_stock` → `ValEq.entry_eq` (layer 1, in progress, not
landed); `entry_eq_of_tie` → the stored-form step of that proof; `formFits_eq_fits` → discharging (a2)(iii) from
`InvF` at `Serial/FirstShapeOk.ShapeOk`. `congrF_of_congr`/`congrA_of_congrF` are weakenings with no planned
caller (`Congr` is false; `CongrF` is in doubt). Design and the open point:
`docs/lane-notes/enc-k2-firstrelh-statements.md` §2. `firstRelH` (`Serial/WholeRelH.lean`) holds the first
chain's core up to `ErasedEq` (`Serial/Erase.lean:199`), so every writer of chain 1 owes the
**erasure-congruence obligation** (`Serial/FirstRelHBlock.lean` header): its step's effect on
`firstCore ∘ eraseForms` is fixed by the erased core, the rest and the witness, and it keeps `Inv`. These are
K2's instances, at the `decideWith` layer (upstream `Tw/K2C/Kind.lean:139`), so they lift to `blockStep`.

* `CongrF`: congruence for two states equal up to erasure that the same hist ties (`ValueLaw.FormTie`,
  `Serial/ValueLaw.lean:217`), as ruling 250 routes the forms K2 reads (`swOldSamples` → `swFormOn`).
* `Congr`: the same without the `FormTie` hypotheses. ~~**Open:** whether it holds.~~ **FALSE (READ, 15 Nov
  ~21:45, a subagent's trace with the key line re-checked):** `switchAddKept` (upstream `OnBytes/Iop/Cs.lean:339-341`)
  writes `c.entry` at each pad place into the new row's `units`, which `eraseForms` does NOT empty, with `c` an
  erased form (`old.kept[].c`, or `swFormOn` of kept members' sample-row forms); and `rowL`
  (`Johnson/Desc/First/Base/Ground.lean:204-211`) refuses a new row whose form fails `formFits` or has a
  coefficient on a pad. So two states equal up to erasure can decide `.ok` vs `.error`, or give different
  `units`. `congrF_of_congr` stays true and useless. `Congr → CongrF` is `congrF_of_congr`.
* **`CongrF` is itself in doubt:** `FormTie` gives equal `formVals` only; it restores congruence only if
  `formVals` fixes `Form.entry` at the pad indices AND both sides pass `formFits` (the latter must come from
  `InvF`'s `OrderAll`/`ShapeOk`, unchecked). The simple sufficient hypothesis is equality of the forms K2 reads.
* `KeepsInvF`: `InvF` (the invariant `firstRelH` carries at the instance) is kept.
-/

namespace FlashVerify.Lane.Enc.K2Erased

open FlashVerify.Serial
open FlashVerify.Serial.ValueLaw (FormTie InvF ValOps Parts Hist)
open VerifiableInference.Desc.First (S)
open _root_.Tw.K2 (sendByL8)
open VerifiableInference.Desc.First.K2 (P2 decideWith)

/-- **K2's decision is congruent under erasure, given the forms through the hist.** -/
def CongrF {Pl : Type} {NL : ℕ} {StageH : Type} {ops : ValOps} (formVals : OnBytes.Form → ops.V)
    (Pt : Parts Pl NL StageH ops) (pl : Pl) (p : P2) : Prop :=
  ∀ (h : Hist NL StageH) (s s' t : S) (rs : List Fmt.RoundView) (gs : List (List (ℕ × List UInt64))),
    ErasedEq s s' → FormTie formVals Pt pl h s → FormTie formVals Pt pl h s' →
    decideWith sendByL8 p s rs gs = .ok t →
    ∃ t', decideWith sendByL8 p s' rs gs = .ok t' ∧ ErasedEq t t'

/-- **K2's decision is congruent under erasure** (no hist): the stronger form, if it holds. -/
def Congr (p : P2) : Prop :=
  ∀ (s s' t : S) (rs : List Fmt.RoundView) (gs : List (List (ℕ × List UInt64))),
    ErasedEq s s' → decideWith sendByL8 p s rs gs = .ok t →
    ∃ t', decideWith sendByL8 p s' rs gs = .ok t' ∧ ErasedEq t t'

/-- The hist-free form gives the hist form. -/
theorem congrF_of_congr {Pl : Type} {NL : ℕ} {StageH : Type} {ops : ValOps}
    (formVals : OnBytes.Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl) {p : P2}
    (h : Congr p) : CongrF formVals Pt pl p :=
  fun _ s s' t rs gs he _ _ hd => h s s' t rs gs he hd

/-- **K2 keeps the invariant `firstRelH` carries** (at the instance's `ShapeOk`, `RowsValid`). -/
def KeepsInvF (ShapeOk : S → FPos → OnBytes.Form → Prop) (RowsValid : S → Prop) (p : P2) : Prop :=
  ∀ (s t : S) (rs : List Fmt.RoundView) (gs : List (List (ℕ × List UInt64))),
    InvF ShapeOk RowsValid s → decideWith sendByL8 p s rs gs = .ok t → InvF ShapeOk RowsValid t

/-! ## Ruling 285, route (a): the two named hypotheses

(a1) `PadEntryDet formVals`: a form's entries (at every index, so in particular at the pads `switchAddKept`
copies into `units`) are a function of its values. **Instantiation obligation on `formVals`**, discharged at
the stock instance `Serial.formVals` (`Serial/FirstChainV.lean:99`) by `padEntryDet_stock` below.
(a2) `formFits` on both sides for every form K2 reads: stated with the congruence (to come). -/

/-- **(a1)** Equal values give equal entries. -/
def PadEntryDet {V : Type} (formVals : OnBytes.Form → V) : Prop :=
  ∀ c c' : OnBytes.Form, formVals c = formVals c' → ∀ j, c.entry j = c'.entry j

/-- A sum of `addE` terms from a reduced start is reduced (`addE` reduces both inputs first). -/
theorem okE_fold_add {α : Type} (xs : List α) (enabled : α → Bool) (value : α → OnBytes.E)
    (a : OnBytes.E) (ha : OnBytes.okE a = true) :
    OnBytes.okE (xs.foldl (fun r x => if enabled x then OnBytes.addE r (value x) else r) a) = true := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · apply ih
      rw [OnBytes.okE_triple, OnBytes.addE_triple]
      exact OnBytes.Slice.okE_addE _ _
    · exact ih _ ha

/-- **Every form entry is reduced** (below the prime in each coordinate), whatever words the form
holds: `Form.entry` is an `addE` fold from `zeroE`. -/
theorem entry_okE (c : OnBytes.Form) (j : ℕ) : OnBytes.okE (c.entry j) = true := by
  unfold OnBytes.Form.entry
  have h := okE_fold_add c.tensors (fun _ => true) (fun v => v.entry j) OnBytes.zeroE (by decide)
  simp only [↓reduceIte] at h
  exact okE_fold_add c.entries (fun e => e.1 == j) (fun e => e.2) _ h

/-- **(a1) at the stock instance.** Rules out: two forms whose entries read the same in `Cb.Gl.E` but
differ as words — which a raw (unreduced) entry word `w` and `w + p` would be. It holds because
`Form.entry` always reduces (`entry_okE`) and the reading is injective on reduced triples
(`OnBytes.Slice.toE_inj`). -/
theorem padEntryDet_stock : PadEntryDet FlashVerify.Serial.formVals := by
  intro c c' h j
  apply OnBytes.triple_inj
  apply OnBytes.Slice.toE_inj _ _
  · rw [← OnBytes.okE_triple]; exact entry_okE c j
  · rw [← OnBytes.okE_triple]; exact entry_okE c' j
  · exact congrFun h j

/-- **The tie and erasure fix every stored form's entries**: two erased-equal states tied by the same
hist hold, at each position, forms with equal entries (given (a1)). -/
theorem entry_eq_of_tie {Pl : Type} {NL : ℕ} {StageH : Type} {ops : ValOps}
    (formVals : OnBytes.Form → ops.V) (hdet : PadEntryDet formVals)
    (Pt : Parts Pl NL StageH ops) (pl : Pl) (h : Hist NL StageH) {s s' : S}
    (he : ErasedEq s s') (hf : FormTie formVals Pt pl h s) (hf' : FormTie formVals Pt pl h s')
    {p : FPos} {c c' : OnBytes.Form} (hc : formAt s p = some c) (hc' : formAt s' p = some c') (j : ℕ) :
    c.entry j = c'.entry j := by
  apply hdet c c' _ j
  rw [hf p c hc, hf' p c' hc', show eraseForms s = eraseForms s' from he]

/-! ### (a2): the forms K2 reads fit, at the widths `rowL` checks

Read inventory (statements note §2): `rowL`'s `Own.formFits` (upstream `Desc/First/Base/Ground.lean:205-207`) sees
(i) the arm frame's `rows.c` after `switchLift` at the old code's `logEll` (`swCarried`, `Own/SwitchRows.lean:99`),
(ii) each `rows.kept[i].c` (`W.addKept`, on the new oracle `anew_i`), (iii) each kept member's sample-row forms
folded by `swFormOn` (`swOldSamples`). `FitsRead` states them at widths computed from the state.
**Two sub-points owed by the proof, named so they are not lost:** the width `rowL` checks for (ii)/(iii) is
`tableBits anew_i`, stated here at the OLD member's `tableBits` (equality to be shown from `swFrame`/`sendP`);
and (i) at `logEll` must give `formFits` of the LIFTED form at `W.tableBits` (subagent's reading, not proved).
(iii) is what `Serial/FirstShapeOk.ShapeOk` already gives under `InvF` (as `Form.fits`, which differs from
`Own.formFits` only by `distinctNats` vs `Nodup`); (i)/(ii) are frame paths, where that `ShapeOk` is `True`
by deliberate scope, so per ruling 285 they are to be added to it. -/

/-- The frame copy K2's switch reads: the walk's at a link (`.between`), the head's/finish's `fr`. -/
def armFrame (s : S) : Option OnBytes.ReqFrame :=
  match s.here with
  | .between => some s.check.frame
  | .head a => some a.fr
  | .fin a => some a.fr
  | _ => none

/-- **(a2) for one state**: every form K2 reads fits its table (see the section note for the widths). -/
def FitsRead (s : S) : Prop :=
  (∀ f, armFrame s = some f →
    (∀ code, s.st.codes.base[f.rows.code]? = some code →
      VerifiableInference.Desc.Own.formFits f.rows.c code.logEll = true) ∧
    (∀ k ∈ f.rows.kept.toList,
      VerifiableInference.Desc.Own.formFits k.c (s.st.tableBits k.oracle .main) = true)) ∧
  (∀ (o : ℕ) (x : OnBytes.Oracle), s.st.oracles[o]? = some x → ∀ r ∈ x.sampleRows.toList,
    ∀ m ∈ r.forms.toList,
      VerifiableInference.Desc.Own.formFits m.c (s.st.tableBits m.oracle .main) = true)

/-- **Route (a) of ruling 285: K2's decision is congruent under erasure** given one hist's `FormTie` on both
states, (a1) `PadEntryDet formVals`, and (a2) `FitsRead` on both states. Statement only; the proof is the
switch congruence (plan: statements note §2, reusing Prox's K12-CI `K12SwitchView` metadata lemmas). -/
def CongrA {Pl : Type} {NL : ℕ} {StageH : Type} {ops : ValOps} (formVals : OnBytes.Form → ops.V)
    (Pt : Parts Pl NL StageH ops) (pl : Pl) (p : P2) : Prop :=
  PadEntryDet formVals →
  ∀ (h : Hist NL StageH) (s s' t : S) (rs : List Fmt.RoundView) (gs : List (List (ℕ × List UInt64))),
    ErasedEq s s' → FormTie formVals Pt pl h s → FormTie formVals Pt pl h s' →
    FitsRead s → FitsRead s' →
    decideWith sendByL8 p s rs gs = .ok t →
    ∃ t', decideWith sendByL8 p s' rs gs = .ok t' ∧ ErasedEq t t'

/-- `CongrF` (no fit hypotheses) gives `CongrA`. -/
theorem congrA_of_congrF {Pl : Type} {NL : ℕ} {StageH : Type} {ops : ValOps}
    (formVals : OnBytes.Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl) {p : P2}
    (h : CongrF formVals Pt pl p) : CongrA formVals Pt pl p :=
  fun _ hh s s' t rs gs he hf hf' _ _ hd => h hh s s' t rs gs he hf hf' hd

/-! ### `Form.fits` (what `FirstShapeOk.ShapeOk` stores) is `Own.formFits` (what `rowL` checks) -/

theorem distinctNats_eq (l : List ℕ) : OnBytes.distinctNats l = decide l.Nodup := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [OnBytes.distinctNats, ih, List.nodup_cons]

theorem tensor_ok_eq (v : OnBytes.Tensor) : v.ok = VerifiableInference.Desc.Own.tensorInOrder v := by
  simp only [OnBytes.Tensor.ok, VerifiableInference.Desc.Own.tensorInOrder, OnBytes.Tensor.vars,
    distinctNats_eq]
  rfl

/-- The two fit checks are one Bool. -/
theorem formFits_eq_fits (c : OnBytes.Form) (n : ℕ) :
    VerifiableInference.Desc.Own.formFits c n = c.fits n := by
  have ht : ∀ v : OnBytes.Tensor,
      (v.pairs.length == n && VerifiableInference.Desc.Own.tensorInOrder v) = (v.vars == n && v.ok) :=
    fun v => by rw [tensor_ok_eq]; rfl
  simp only [VerifiableInference.Desc.Own.formFits, OnBytes.Form.fits, ht]

end FlashVerify.Lane.Enc.K2Erased
