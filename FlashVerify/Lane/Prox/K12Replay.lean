import FlashVerify.Lane.Prox.K12FormInputs
import FlashVerify.Lane.Prox.K12Instances

/-!
# K12-6d: exact replay at a closing and its following switch

This is the one-step interface, not an extraction theorem for the whole guarded path.
Producer references resolve to the exact upstream rows (including terms, units and runs).
`ExactRows` is an explicit producer obligation; FV-1 `Reads` does not imply it.
No normalization, tensor merge, or replacement of upstream Form operations is performed.

`ReplayHist` is the input to ONE closing. Older closings/switches must be resolved recursively
by the producer environment. This file does not claim a bounded encoding of that environment.
The switch theorem reuses the live shell (mask data, targets, layout and codes); it proves the
replacement of c AND kept without assuming either replacement equation as a premise.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Replay

open OnBytes VerifiableInference.Desc

/-- A stable producer reference, not a new coefficient-bearing witness row. -/
abbrev RowRef := Nat

/-- The public/frame part of one closing and its challenge history. `sources` retains batch
order and duplicates. The producer environment is a separate, explicit dependency. -/
structure ReplayHist where
  statement : Statement
  group : Nat
  layout : GroupLayout
  sources : List RowRef
  chi : E
  eps : E
  gamma : List E

/-- Resolve the row-recipe references; do not substitute a value-only FV-1 recipe. -/
def input (producer : RowRef → Option Row) (h : ReplayHist) : Option RunInput := do
  let rows ← h.sources.mapM producer
  pure { layout := h.layout, rows := rows.toArray }

/-- Batch with upstream's exact `formInto`, `termInto`, `entryInto` and `runInto` order. -/
def replayBatch (producer : RowRef → Option Row) (h : ReplayHist) : Option GroupRow := do
  let i ← input producer h
  Own.batch h.statement h.group i h.chi

/-- Retain the refusal separately. A default empty form is never used in `replay_eq`. -/
def replay? (producer : RowRef → Option Row) (h : ReplayHist) : Option Form :=
  (replayBatch producer h).map fun row => row.c.fixLow h.gamma h.eps

def replay (producer : RowRef → Option Row) (h : ReplayHist) : Form :=
  (replay? producer h).getD {}

def replayKept? (producer : RowRef → Option Row) (h : ReplayHist) : Option (Array KeptForm) :=
  (replayBatch producer h).map fun row =>
    row.kept.map fun f => { f with c := f.c.scale (foldKeptFactor h.eps h.gamma) }

def replayKept (producer : RowRef → Option Row) (h : ReplayHist) : Array KeptForm :=
  (replayKept? producer h).getD #[]

/-- Prox-owned exact row-recipe obligation, including nonquiet main terms, pad units,
and entry/run contributions. This is deliberately stronger than FV-1's arithmetic `Reads`.
The guarded-path producer tie must establish this equation, not assume replay of the output. -/
def ExactRows (producer : RowRef → Option Row) (h : ReplayHist) (i : RunInput) : Prop :=
  input producer h = some i

theorem replayBatch_eq {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row) :
    replayBatch producer h = some row := by
  unfold replayBatch
  rw [hi]
  exact hb

/-- Exact structural closing step, with no RowQuiet or tensor shape premise. -/
theorem replay_eq {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    (F : FoldShape) (fresh : Nat) (claim : E) :
    replay producer h = (foldOutput h.statement F row fresh h.eps h.gamma claim).c := by
  unfold replay replay?
  rw [replayBatch_eq hi hb]
  rfl

/-- Kept forms retain their order, oracle identifiers and exact scaled Form representation. -/
theorem replay_kept_eq {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    (F : FoldShape) (fresh : Nat) (claim : E) :
    replayKept producer h = (foldOutput h.statement F row fresh h.eps h.gamma claim).kept := by
  unfold replayKept replayKept?
  rw [replayBatch_eq hi hb]
  rfl

/-- A successful guarded fold returns the actual upstream foldOutput, and passed foldRowFits.
This extracts both mask-arrival branches; it does not postulate the returned row's recipe. -/
theorem foldD_result {L : Type} (firstTree : Nat) (d : _root_.Desc.Plain.DState L)
    (F : FoldShape) (row : GroupRow) (mask : Option Nat)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView) (out : SingleRows)
    (d' : _root_.Desc.Plain.DState L)
    (ho : First.Close.foldD firstTree d F row mask es rs = .ok (out, d')) :
    ∃ (fresh : Nat) (eps : E) (gamma : List E) (claim : E),
      out = foldOutput d'.st F row fresh eps gamma claim ∧
      Own.foldRowFits d'.st F row = true := by
  unfold First.Close.foldD at ho
  split at ho
  · repeat' first
      | ((try dsimp only [bind, Except.bind, pure, Except.pure, First.Close.need] at ho);
          split at ho)
      | contradiction
    all_goals
      cases ho
      refine ⟨_, _, _, _, rfl, ?_⟩
      by_contra hf
      simp_all only [if_false, reduceCtorEq]
  · cases ho

/-- Read epsilon/gamma off the successful fold, including the exact kept forms. -/
theorem foldD_forms {L : Type} (firstTree : Nat) (d : _root_.Desc.Plain.DState L)
    (F : FoldShape) (row : GroupRow) (mask : Option Nat)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView) (out : SingleRows)
    (d' : _root_.Desc.Plain.DState L)
    (ho : First.Close.foldD firstTree d F row mask es rs = .ok (out, d')) :
    ∃ (eps : E) (gamma : List E),
      out.c = row.c.fixLow gamma eps ∧
      out.kept = row.kept.map (fun f => { f with c := f.c.scale (foldKeptFactor eps gamma) }) := by
  obtain ⟨fresh, eps, gamma, claim, he, _⟩ := foldD_result firstTree d F row mask es rs out d' ho
  rw [he]
  exact ⟨eps, gamma, rfl, rfl⟩

/-- The one-closing run theorem: extract epsilon/gamma from the successful fold, then replay
the exact c and kept forms from the resolved batch inputs. The statement used during the fold
may differ from the batching statement (for example after receiving a fresh mask). -/
theorem replay_of_foldD {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    {L : Type} (firstTree : Nat) (d : _root_.Desc.Plain.DState L)
    (F : FoldShape) (mask : Option Nat) (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    (out : SingleRows) (d' : _root_.Desc.Plain.DState L)
    (ho : First.Close.foldD firstTree d F row mask es rs = .ok (out, d')) :
    ∃ (eps : E) (gamma : List E),
      replay producer { h with eps := eps, gamma := gamma } = out.c ∧
      replayKept producer { h with eps := eps, gamma := gamma } = out.kept := by
  obtain ⟨eps, gamma, hc, hk⟩ := foldD_forms firstTree d F row mask es rs out d' ho
  have hr : replayBatch producer { h with eps := eps, gamma := gamma } = some row :=
    replayBatch_eq hi hb
  refine ⟨eps, gamma, ?_, ?_⟩
  · unfold replay replay?
    rw [hr]
    exact hc.symm
  · unfold replayKept replayKept?
    rw [hr]
    exact hk.symm

/-- The full-path induction target (histories and outputs in reverse chronological order).
Constructing these histories and discharging their producer ties on the concrete guarded path
is still required. This definition is not an axiom or an assertion that the path was extracted. -/
def FullReplay (producer : RowRef → Option Row) (histories : List ReplayHist)
    (outputs : List SingleRows) : Prop :=
  List.Forall₂ (fun h out => replay producer h = out.c ∧ replayKept producer h = out.kept)
    histories outputs

/-- Add the actual successful closing to the already replayed prefix. The next switch uses
`replay_switch_of_foldD`; its produced rows must then discharge the next ExactRows. -/
theorem replay_induction_step {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    {L : Type} (firstTree : Nat) (d : _root_.Desc.Plain.DState L)
    (F : FoldShape) (mask : Option Nat) (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    (out : SingleRows) (d' : _root_.Desc.Plain.DState L)
    (ho : First.Close.foldD firstTree d F row mask es rs = .ok (out, d'))
    {histories : List ReplayHist} {outputs : List SingleRows}
    (ih : FullReplay producer histories outputs) :
    ∃ (eps : E) (gamma : List E),
      FullReplay producer ({ h with eps := eps, gamma := gamma } :: histories) (out :: outputs) := by
  obtain ⟨eps, gamma, hc, hk⟩ := replay_of_foldD hi hb firstTree d F mask es rs out d' ho
  exact ⟨eps, gamma, List.Forall₂.cons ⟨hc, hk⟩ ih⟩

/-- Install just the replayed forms into the live shell. Mask blobs and prover targets are
not claimed to be public-coin recipes by this definition. -/
def install (producer : RowRef → Option Row) (h : ReplayHist) (shell : SingleRows) : SingleRows :=
  { shell with c := replay producer h, kept := replayKept producer h }

theorem install_eq {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    (F : FoldShape) (fresh : Nat) (claim : E) :
    install producer h (foldOutput h.statement F row fresh h.eps h.gamma claim) =
      foldOutput h.statement F row fresh h.eps h.gamma claim := by
  unfold install
  rw [replay_eq hi hb F fresh claim, replay_kept_eq hi hb F fresh claim]

/-- Exact carried-row replay for arbitrary kept members, using upstream's `swCarried` and
therefore `switchLift` and `SwitchFrame.addKept`, without a last-switch/no-kept restriction. -/
theorem replay_carried_eq {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    (F : FoldShape) (fresh : Nat) (claim : E) (W : SwitchFrame) :
    Own.swCarried W (install producer h (foldOutput h.statement F row fresh h.eps h.gamma claim)) =
      Own.swCarried W (foldOutput h.statement F row fresh h.eps h.gamma claim) := by
  rw [install_eq hi hb]

/-- One closing followed by one complete switch. `pos.draws` is passed verbatim, so upstream
retains draw order and duplicate generator rows. Kept sample rows are also replayed by swRows.
This is an induction step, not a proof that the live statement's samples came from SEND seeds. -/
theorem replay_switch_eq {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    (F : FoldShape) (fresh : Nat) (claim : E) (S : Statement) (T : SwitchTarget)
    (g : Nat) (anew : Array Nat) (pos : Positions) (y : Array E) :
    Own.swRows S (install producer h (foldOutput h.statement F row fresh h.eps h.gamma claim))
        T g anew pos y =
      Own.swRows S (foldOutput h.statement F row fresh h.eps h.gamma claim) T g anew pos y := by
  rw [install_eq hi hb]

/-- Successful upstream closing + successful switch, with challenges read off the closing.
This is the concrete induction step. It includes all carried/kept/sample/generator rows. -/
theorem replay_switch_of_foldD {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    {L : Type} (firstTree : Nat) (d : _root_.Desc.Plain.DState L)
    (F : FoldShape) (mask : Option Nat) (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    (out : SingleRows) (d' : _root_.Desc.Plain.DState L)
    (ho : First.Close.foldD firstTree d F row mask es rs = .ok (out, d'))
    (S : Statement) (T : SwitchTarget) (g : Nat) (anew : Array Nat)
    (pos : Positions) (y : Array E) (rows : List Row)
    (hs : Own.swRows S out T g anew pos y = some rows) :
    ∃ (eps : E) (gamma : List E),
      Own.swRows S (install producer { h with eps := eps, gamma := gamma } out)
        T g anew pos y = some rows := by
  obtain ⟨eps, gamma, hc, hk⟩ := replay_of_foldD hi hb firstTree d F mask es rs out d' ho
  refine ⟨eps, gamma, ?_⟩
  have he : install producer { h with eps := eps, gamma := gamma } out = out := by
    unfold install
    rw [hc, hk]
  rw [he]
  exact hs

/-! Exact reconstruction of SEND coefficients is available directly, with no RowQuiet premise.
Targets are kept outside the seed recipe; the row-producer tie remains explicit. -/

structure SendHist where
  codes : Codes
  shape : OracleShape
  oracle : Nat
  seed : SampleSeed
  answer : Nat

def replaySend (h : SendHist) : Option Row :=
  Send.form h.codes h.shape h.oracle h.seed h.answer

theorem replay_send_eq (h : SendHist) {r : Row}
    (hr : Send.form h.codes h.shape h.oracle h.seed h.answer = some r) :
    replaySend h = some r := hr

/-- This producer recipe is the upstream position-dependent form, with no opening symbols. -/
abbrev generatorForm := K12FormInputs.generatorForm

theorem replay_generator_forms (W : SwitchFrame) (old : SingleRows) (x : Nat)
    (symbols : Nat → E) :
    ((switchGenerators W old x symbols).headD {}).forms = #[⟨W.g, generatorForm W x⟩] :=
  K12FormInputs.generator_head_forms W old x symbols

/-! ## Shape checks transfer from the successful live checks by literal equality -/

/-- The G28 predicate, including its place check. -/
def g28 (S : Statement) (G : Group) (r : Row) : Bool :=
  r.forms.all fun f => Own.placeFits S G f.oracle .main (S.tableBits f.oracle .main) 0 &&
    Own.formFits f.c (S.tableBits f.oracle .main)

theorem g28_of_eq {S : Statement} {G : Group} {r live : Row} (he : r = live)
    (hg : g28 S G live = true) : g28 S G r = true := by rw [he]; exact hg

/-- G28 is a consequence of success of upstream's actual row insertion. -/
theorem g28_of_addRowS (S : Statement) (g : Nat) (r : Row) (S' : Statement)
    (ho : Tw.L9.addRowS S g r = .ok S') :
    ∃ G, S.groups[g]? = some G ∧ g28 S G r = true := by
  cases he : S.groups[g]? with
  | none => simp only [Tw.L9.addRowS, he] at ho; cases ho
  | some G =>
    refine ⟨G, rfl, ?_⟩
    by_contra hf
    have hn : (r.forms.all fun f =>
        Own.placeFits S G f.oracle .main (S.tableBits f.oracle .main) 0 &&
          Own.formFits f.c (S.tableBits f.oracle .main)) = false := Bool.eq_false_iff.mpr hf
    unfold Tw.L9.addRowS at ho
    simp only [he, hn, Bool.not_false, if_true] at ho
    repeat' first | split at ho | contradiction

/-- The actual switch rows' G28 checks transfer together, in their original order. -/
theorem replay_switch_g28 {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    (F : FoldShape) (fresh : Nat) (claim : E) (S : Statement) (G : Group) (T : SwitchTarget)
    (g : Nat) (anew : Array Nat) (pos : Positions) (y : Array E) (rows : List Row)
    (hs : Own.swRows S (foldOutput h.statement F row fresh h.eps h.gamma claim)
      T g anew pos y = some rows)
    (hg : rows.all (g28 S G) = true) :
    (Own.swRows S (install producer h (foldOutput h.statement F row fresh h.eps h.gamma claim))
      T g anew pos y).any (fun rs => rs.all (g28 S G)) = true := by
  rw [replay_switch_eq hi hb F fresh claim S T g anew pos y, hs]
  exact hg

/-- Before the closing, use the exact replayed batch, preserving d.size and kept metadata too. -/
theorem replay_foldRowFits {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row) (F : FoldShape)
    (hf : Own.foldRowFits h.statement F row = true) :
    (replayBatch producer h).any (Own.foldRowFits h.statement F) = true := by
  rw [replayBatch_eq hi hb]
  exact hf

/-- No external fold shape invariant: the successful fold itself supplies its form check,
at the statement after the optional fresh-mask reception and spending. -/
theorem replay_fold_check_of_foldD {producer : RowRef → Option Row} {h : ReplayHist}
    {i : RunInput} (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    {L : Type} (firstTree : Nat) (d : _root_.Desc.Plain.DState L)
    (F : FoldShape) (mask : Option Nat) (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    (out : SingleRows) (d' : _root_.Desc.Plain.DState L)
    (ho : First.Close.foldD firstTree d F row mask es rs = .ok (out, d')) :
    (replayBatch producer h).any (Own.foldRowFits d'.st F) = true := by
  obtain ⟨_, _, _, _, _, hf⟩ := foldD_result firstTree d F row mask es rs out d' ho
  rw [replayBatch_eq hi hb]
  exact hf

/-- Guarded BASE's formFits, including its fixLow [zeroE] before writeOut. -/
theorem replay_base_formFits {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row) (vars : Nat)
    (hf : Own.formFits (row.c.fixLow [zeroE]) vars = true) :
    (replayBatch producer h).any (fun r => Own.formFits (r.c.fixLow [zeroE]) vars) = true := by
  rw [replayBatch_eq hi hb]
  exact hf

theorem replay_formFits {producer : RowRef → Option Row} {h : ReplayHist} {i : RunInput}
    (hi : ExactRows producer h i) {row : GroupRow}
    (hb : Own.batch h.statement h.group i h.chi = some row)
    (F : FoldShape) (fresh : Nat) (claim : E) (vars : Nat)
    (hf : Own.formFits (foldOutput h.statement F row fresh h.eps h.gamma claim).c vars = true) :
    Own.formFits (replay producer h) vars = true := by
  rw [replay_eq hi hb F fresh claim]
  exact hf

/-! ## Per-instance numeric input budgets

These count raw field cells of numeric history, not serialization headers or producer recipes.
At F_j: closings 0..j and switches 0..j-1. BASE has a final theta batch and no epsilon/fold.
SEND seeds may be shared across oracles: count each distinct seed draw once.
-/

def closingCells (stages : List Fmt.M1.Stage) : Nat :=
  (stages.map fun s => 3 * (2 + s.k)).sum

def positionCells (stages : List Fmt.M1.Stage) : Nat := (stages.map (·.t)).sum

def atFoldCells (stages : List Fmt.M1.Stage) (j : Nat) : Nat :=
  closingCells (stages.take (j + 1)) + positionCells (stages.take j)

def atBaseCells (stages : List Fmt.M1.Stage) : Nat :=
  closingCells stages.dropLast + positionCells stages.dropLast + 3

def sendCells (seeds : List SampleSeed) : Nat :=
  (seeds.map fun seed => 3 * (seed.z.length + 1)).sum

/-- ProducerCells includes the unresolved encoding of entry/door/other recipe dependencies.
Prehistory includes earlier link closings and ordered switch draws, not just this K12 instance. -/
def historyCells (prehistory : Nat) (stages : List Fmt.M1.Stage)
    (seeds : List SampleSeed) (producerCells : Nat) : Nat :=
  prehistory + atBaseCells stages + sendCells seeds + producerCells

theorem first_instance_fold_cells :
    (List.range 5).map (atFoldCells K12Instances.proof_1_2) = [9, 246, 316, 386, 459] := by
  decide +kernel

theorem instance_base_cells :
    [K12Instances.proof_1_2, K12Instances.proof_2_9, K12Instances.proof_2_10,
     K12Instances.proof_3_2, K12Instances.key_1_5, K12Instances.key_2_9,
     K12Instances.key_2_10, K12Instances.key_3_2, K12Instances.link_7].map atBaseCells =
      [508, 350, 210, 283, 175, 340, 204, 260, 335] := by
  decide +kernel

/-- K12-6c's padded pre-switch-25 subtotal: ONLY closings and historical positions. -/
theorem first_chain_padded_subtotal : 25 * 45 + 24 * 219 = (6381 : Nat) := by decide +kernel

end FlashVerify.Lane.Prox.K12Replay
