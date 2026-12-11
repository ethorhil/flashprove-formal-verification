import FlashVerify.Lane.Batch.FormByValue
import Johnson.Desc.Own.SwitchRows
import Johnson.Desc.K12.JoinGuarded

/-!
# K12-6c: inputs to the carried form, and the limit of a reads-only relation

`closing_c_eq_recipe` is an exact (unmerged) executable recipe at any successful upstream
batch/fold. `closing_reads_inputs` gives its FV-1 counterpart, with the row recipes explicit.
`generator_head_forms` and `swCarried_forms` locate the position-dependent and inherited forms
in upstream's actual switch makers. These do not assert that the existing 1125-cell Hist contains
the missing row recipes or position history.

The proposed unconditional reads-only lemma is false: `reads_not_formFits` and
`reads_not_sameForm` give counterexamples. Arithmetic consumers are extensional under the shape
premises of upstream's value laws. See docs/lane-notes/K12-6c.md for the consumer audit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K12FormInputs

open OnBytes
open OnBytes.Model (Reading)
open VerifiableInference.Desc
open FlashVerify.Lane.Batch.FormRecipe

/-! ## L1: the exact recipe and the explicit FV-1 input obligation -/

/-- An exact baseline recipe. The coefficient-bearing rows in `input` are inputs, not silently
recovered from chi/eps/gamma. This deliberately keeps upstream's structural representation. -/
def exactRecipe (S : Statement) (g : Nat) (input : RunInput) (chi eps : E)
    (gamma : List E) : Option Form :=
  (Own.batch S g input chi).map fun row => row.c.fixLow gamma eps

/-- At every successful closing, the carried form is exactly this recipe. No assumption about
prover targets, the fresh mask id or the final running claim is needed for the form equation. -/
theorem closing_c_eq_recipe {S : Statement} {g : Nat} {input : RunInput} {chi : E}
    {row : GroupRow} (h : Own.batch S g input chi = some row) (F : FoldShape)
    (fresh : Nat) (eps : E) (gamma : List E) (claim : E) :
    some (foldOutput S F row fresh eps gamma claim).c = exactRecipe S g input chi eps gamma := by
  rw [exactRecipe, h]
  rfl

section Values

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- FV-1's closing needs *all row form recipes* Qfs in addition to chi/eps/gamma. `RowsR`
specifies their exact association with upstream's rows, members, layouts and form inputs. -/
theorem closing_reads_inputs {S : Statement} {g : Nat} {input : RunInput} {chi : E}
    {row : GroupRow} {n : Nat} (Qfs : List (List (RF K)))
    (h : Own.batch S g input chi = some row)
    (hq : ∀ r ∈ input.rows.toList, RowQuiet input.layout r)
    (hf : RowsR ρ S input.layout n input.rows.toList Qfs)
    (hv : ∀ Q ∈ Qfs.map sumR, Q.Vars n) (F : FoldShape) (fresh : Nat)
    (eps : E) (gamma : List E) (claim : E) (hg : gamma.length ≤ n) :
    Reads ρ (closeRecipe (Closing.read ρ chi eps gamma) (Qfs.map sumR))
      (foldOutput S F row fresh eps gamma claim).c := by
  obtain ⟨hr, hp⟩ := reads_batch ρ Qfs h hq hf
  exact reads_close ρ chi hr hp hv S F fresh eps gamma claim hg

end Values

/-- Rest coefficients affect runs, never the form list. -/
theorem restE_forms (r : Row) (g : Nat) (part : Part) (ps : List SwitchPiece) (d : Array E) :
    (switchAddRestE r g part ps d).forms = r.forms := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simpa only [switchAddRestE, List.foldl_cons, Row.addRun] using
      ih (r.addRun g part p.first p.step (.own (d.extract p.start p.stop)))

theorem restF_forms (r : Row) (g : Nat) (part : Part) (ps : List SwitchPiece) (d : Array F) :
    (switchAddRestF r g part ps d).forms = r.forms := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simpa only [switchAddRestF, List.foldl_cons, Row.addRun] using
      ih (r.addRun g part p.first p.step (.stretch d p.start (p.stop - p.start)))

/-- The position-dependent main generator form: the *position x* and the code determine its
pairs and scalar. The opening symbols do not occur here. -/
def generatorForm (W : SwitchFrame) (x : Nat) : Form :=
  let a := generatorAt W.code x
  switchLift (Form.ofTensor (Tensor.product (a.f.take W.code.logEll) (ofF a.messageScale)))
    W.code.logEll W.mainCut W.rowBits W.tableBits

theorem generator_head_forms (W : SwitchFrame) (old : SingleRows) (x : Nat) (symbols : Nat → E) :
    ((switchGenerators W old x symbols).headD {}).forms = #[⟨W.g, generatorForm W x⟩] := by
  change (switchAddRestF (({} : Row).addForm W.g (generatorForm W x))
    W.g W.restPart W.mainTail (generatorTail W.code x)).forms = _
  rw [restF_forms]
  rfl

/-- At the last switch there are no kept forms. Its carried row's form list is exactly the old
claim, lifted by the public frame. All d[j] coefficients and the target are absent from it. -/
theorem swCarried_forms (W : SwitchFrame) (old : SingleRows) (hk : old.kept = #[])
    {r : Row} (h : Own.swCarried W old = some r) :
    r.forms = #[⟨W.g, switchLift old.c W.code.logEll W.mainCut W.rowBits W.tableBits⟩] := by
  unfold Own.swCarried at h
  rw [hk] at h
  simp only [Array.foldlM_empty, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
    Option.some.injEq] at h
  have aux : ∀ (js : List Nat) (a : Row),
      (js.foldl (fun b j => switchAddRestE b W.g W.restPart
        (switchPieces W.places (W.parts.maskAt.getD j 0) (old.d.getD j #[]).size)
        (old.d.getD j #[])) a).forms = a.forms := by
    intro js
    induction js with
    | nil => intro a; rfl
    | cons j js ih => intro a; rw [List.foldl_cons, ih, restE_forms]
  subst r
  exact aux _ _

/-! ## L2: extensional arithmetic laws, with the necessary shape premises -/

section Consumers

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- Two upstream forms represented by the same FV-1 recipe have equal entry reads. -/
theorem entry_eq_of_reads {R : RF K} {f g : Form} (hf : Reads ρ R f) (hg : Reads ρ R g)
    (j : Nat) : ρ.val (f.entry j) = ρ.val (g.entry j) := (hf j).symm.trans (hg j)

theorem dot_eq_of_reads {R : RF K} {f g : Form} {n : Nat}
    (hf : Reads ρ R f) (hg : Reads ρ R g) (pf : Plain f n) (pg : Plain g n) (a : Array E) :
    ρ.val (f.dot n a) = ρ.val (g.dot n a) :=
  (dot_of_reads ρ hf pf a).trans (dot_of_reads ρ hg pg a).symm

/-- The BASE dense vector has equal entry reads (and the same length), under writeOut's
shape premises. Raw word/triple equality is not implied by an arbitrary Reading. -/
theorem writeOut_eq_of_reads {R : RF K} {f g : Form} {n : Nat}
    (hf : Reads ρ R f) (hg : Reads ρ R g)
    (pf : ∀ v ∈ f.tensors, v.vars = n) (pg : ∀ v ∈ g.tensors, v.vars = n) :
    (f.writeOut n).size = (g.writeOut n).size ∧
      ∀ j < 2 ^ n, ρ.val ((f.writeOut n).getD j zeroE) =
        ρ.val ((g.writeOut n).getD j zeroE) := by
  obtain ⟨sf, vf⟩ := FlashVerify.Lane.Batch.FormByValue.writeOut_reads ρ hf pf
  obtain ⟨sg, vg⟩ := FlashVerify.Lane.Batch.FormByValue.writeOut_reads ρ hg pg
  exact ⟨sf.trans sg.symm, fun j hj => (vf j hj).trans (vg j hj).symm⟩

theorem fixLow_eq_of_reads {R : RF K} {f g : Form} {n : Nat}
    (hf : Reads ρ R f) (hg : Reads ρ R g) (pf : Plain f n) (pg : Plain g n)
    (pr : R.Vars n) (gamma : List E) (eps : E) (hl : gamma.length ≤ n) (j : Nat) :
    ρ.val ((f.fixLow gamma eps).entry j) = ρ.val ((g.fixLow gamma eps).entry j) := by
  exact entry_eq_of_reads ρ
    (reads_fixLow ρ hf gamma eps (pf.le hl) (fun r hr => by rw [pr r hr]; exact hl))
    (reads_fixLow ρ hg gamma eps (pg.le hl) (fun r hr => by rw [pr r hr]; exact hl)) j

theorem switchLift_eq_of_reads {R : RF K} {f g : Form} {n : Nat}
    (hf : Reads ρ R f) (hg : Reads ρ R g) (pf : Plain f n) (pg : Plain g n) (pr : R.Vars n)
    (vars : Nat) (cut : RowCut) (trb tb : Nat) (hb : cut.bits ≤ n) (hv : vars ≤ n) (j : Nat) :
    ρ.val ((switchLift f vars cut trb tb).entry j) =
      ρ.val ((switchLift g vars cut trb tb).entry j) :=
  entry_eq_of_reads ρ (reads_switchLift ρ hf pf pr vars cut trb tb hb hv)
    (reads_switchLift ρ hg pg pr vars cut trb tb hb hv) j

/-- Bat.formInto / addFormTo add forms linearly; equal Reads is enough for this arithmetic
operation, but it does not assert structural equality of the resulting GroupRow. -/
theorem addForm_eq_of_reads {R : RF K} {f g : Form} (hf : Reads ρ R f) (hg : Reads ρ R g)
    (acc : Form) (x : E) (j : Nat) :
    ρ.val ((acc.addForm f x).entry j) = ρ.val ((acc.addForm g x).entry j) := by
  rw [Form.entry_addForm, Form.entry_addForm, entry_eq_of_reads ρ hf hg j]

theorem mle_eq_of_reads {R : RF K} {f g : Form} {n : Nat}
    (hf : Reads ρ R f) (hg : Reads ρ R g) (pf : Plain f n) (pg : Plain g n)
    (pr : R.Vars n) (point : List E) (hl : point.length ≤ n) :
    ρ.val (f.mle point) = ρ.val (g.mle point) :=
  fixLow_eq_of_reads ρ hf hg pf pg pr point oneE hl 0

theorem foldOutput_eq_of_reads {R : RF K} {f g : GroupRow} {n : Nat}
    (hf : Reads ρ R f.c) (hg : Reads ρ R g.c) (pf : Plain f.c n) (pg : Plain g.c n)
    (pr : R.Vars n) (S : Statement) (F : FoldShape) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) (hl : gamma.length ≤ n) (j : Nat) :
    ρ.val ((foldOutput S F f fresh eps gamma claim).c.entry j) =
      ρ.val ((foldOutput S F g fresh eps gamma claim).c.entry j) :=
  fixLow_eq_of_reads ρ hf hg pf pg pr gamma eps hl j

end Consumers

/-! ## Counterexamples to the proposed whole-consumer L2 -/

/-- A redundant zero coefficient outside a zero-variable form's range. -/
def badZero : Form := { entries := [(1, zeroE)] }

theorem badZero_reads {K : Type} [CommRing K] (ρ : Reading K) :
    Reads ρ ({} : RF K) badZero := by
  intro j
  simp [RF.val, badZero, Form.entry_val, ρ.zero]

/-- Even two tensor-plain forms with identical FV-1 Reads can disagree on G28 / foldRowFits /
baseJ5's formFits guard. Thus equal Reads alone cannot imply equal consumer results. -/
theorem reads_not_formFits {K : Type} [CommRing K] (ρ : Reading K) :
    Reads ρ ({} : RF K) ({} : Form) ∧ Reads ρ ({} : RF K) badZero ∧
    Plain ({} : Form) 0 ∧ Plain badZero 0 ∧
    Own.formFits ({} : Form) 0 = true ∧ Own.formFits badZero 0 = false := by
  refine ⟨reads_empty ρ, badZero_reads ρ, plain_empty 0, ?_, rfl, rfl⟩
  intro v hv
  cases hv

/-- A redundant zero coefficient *inside* the range; both forms pass formFits. -/
def insideZero : Form := { entries := [(0, zeroE)] }

theorem insideZero_reads {K : Type} [CommRing K] (ρ : Reading K) :
    Reads ρ ({} : RF K) insideZero := by
  intro j
  simp [RF.val, insideZero, Form.entry_val, ρ.zero]

/-- Parts.sameForm compares the entries list itself even for two fitting, equal-read forms. -/
theorem reads_not_sameForm {K : Type} [CommRing K] (ρ : Reading K) :
    Reads ρ ({} : RF K) ({} : Form) ∧ Reads ρ ({} : RF K) insideZero ∧
    Own.formFits ({} : Form) 0 = true ∧ Own.formFits insideZero 0 = true ∧
    H2K.sameForm ({} : Form) ({} : Form) = true ∧
    H2K.sameForm ({} : Form) insideZero = false :=
  ⟨reads_empty ρ, insideZero_reads ρ, rfl, rfl, rfl, rfl⟩

end FlashVerify.Lane.Prox.K12FormInputs
