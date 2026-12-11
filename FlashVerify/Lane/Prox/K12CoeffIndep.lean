import OnBytes.Slice.SimBase
import FlashVerify.Lane.Prox.K12Shape
import Johnson.Desc.K12.JoinGuarded
import Johnson.Desc.Own.ShapesAgree
import FlashVerify.Lane.Batch.MaskCarryG29
import FlashVerify.Lane.Batch.K10Delta
import FlashVerify.Lane.Prox.K12Stages

/-!
K12-CI: local coefficient-independence results and explicit whole-kind composition boundary.
`SameView` uses the full raw BASE dense array, so equality at its draws follows.
Even this observation does not determine BASE's form-fit guard for arbitrary forms.
Batch closes carried switch G29. StoreOrder removes the pair-value fit checks. The whole-kind
composition theorem below still assumes per-part transport; it does not prove that interface
from StoreOrder/FrontPadsZero. Neither counterexample asserts reachable differing acceptance.

Follow-up (b): slice sharing is an exact cache optimization, not tensor merging. The full output
shape of `Form.fixLow` is coefficient-independent for every form; no order invariant is needed.
The cache invariant below is established internally, not required of input forms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12CoeffIndep

open OnBytes VerifiableInference.Desc

/-- K12-6S owns attachment of this invariant to every stored/handed-on form. -/
abbrev StoreOrder (c : Form) : Prop := OnBytes.Slice.ProxRun.OrderForm c

/-- Batch's pending FRONT obligation, at the actual stored pads. Unlike switch G29, this
definition does not assume that the open row was just produced by `swCarried`. -/
def FrontPadsZero (S : Statement) (grp : Nat) (row : Row) : Prop :=
  ∀ G : Group, S.groups[grp]? = some G →
    (G.members.all fun o =>
      ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun p =>
        Own.allZero (row.coefficient o p.1 p.2)) = true

/-- The FRONT pad-value clause agrees under Batch's two named obligations, including when
the group is absent. This does not equate the other seven clauses of rowL. -/
theorem front_pad_guard_congr (S : Statement) (grp : Nat) (row row' : Row)
    (h : FrontPadsZero S grp row) (h' : FrontPadsZero S grp row') :
    Ground.has S.groups[grp]? (fun G => G.members.all fun o =>
      ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun p =>
        Own.allZero (row.coefficient o p.1 p.2)) =
    Ground.has S.groups[grp]? (fun G => G.members.all fun o =>
      ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun p =>
        Own.allZero (row'.coefficient o p.1 p.2)) := by
  unfold Ground.has
  cases hG : S.groups[grp]? with
  | none => rfl
  | some G => exact (h G hG).trans (h' G hG).symm

/-- The upstream eighth clause is literally FRONT's pad clause. -/
theorem front_padClause_is (S : Statement) (grp : Nat) (row : Row) :
    ((Ground.rowL S grp row).drop 7).map (·.2) =
      [K2.Honest.padClause S grp row] := rfl

/-- The frame that a later front needs from the switch: group membership and stored pads.
Rows, coefficients, run flags, ledgers and sample rows may all change. -/
structure PadFrame (S S' : Statement) (grp : Nat) : Prop where
  members : (S.groups[grp]?).map (·.members) = (S'.groups[grp]?).map (·.members)
  pads : ∀ o : Nat, (S.oracles[o]?).map (·.pad) = (S'.oracles[o]?).map (·.pad)

theorem PadFrame.padClause {S S' : Statement} {grp : Nat} (h : PadFrame S S' grp)
    (row : Row) : K2.Honest.padClause S grp row = K2.Honest.padClause S' grp row := by
  have hmembers := h.members
  unfold K2.Honest.padClause Ground.has
  cases hG : S.groups[grp]? with
  | none =>
    cases hG' : S'.groups[grp]? with
    | none => rfl
    | some G' => simp [hG, hG'] at hmembers
  | some G =>
    cases hG' : S'.groups[grp]? with
    | none => simp [hG, hG'] at hmembers
    | some G' =>
      have hm : G.members = G'.members := by simpa [hG, hG'] using h.members
      simp only [Option.map_some, Option.getD_some, hm, h.pads]

/-- A true padClause is exactly the named FRONT obligation when the group is present. -/
theorem frontPadsZero_of_padClause {S : Statement} {grp : Nat} {row : Row}
    (h : K2.Honest.padClause S grp row = true) : FrontPadsZero S grp row := by
  intro G hG
  simpa only [K2.Honest.padClause, Ground.has, hG, Option.map_some,
    Option.getD_some] using h

/-- Batch's carried-row theorem supplies the front pad obligation at every later statement
with the same members and pads. The actual switch-to-front frame is a separate caller tie. -/
theorem Switch.carried_frontPadsZero {S S' : Statement} {old : SingleRows}
    {T : SwitchTarget} {g grp : Nat} {anew : Array Nat} {W : SwitchFrame} {row : Row}
    (H : FlashVerify.Lane.Batch.MaskCarryG29.ShapeFacts S old T g anew)
    (hW : Own.swFrame S old T g anew = some W)
    (hrow : Own.swCarried W old = some row)
    (stored : K2.Honest.PadsStored S T g anew) (G : Group)
    (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId)
    (frame : PadFrame S S' grp) : FrontPadsZero S' grp row := by
  apply frontPadsZero_of_padClause
  rw [← frame.padClause row]
  exact FlashVerify.Lane.Batch.MaskCarryG29.carried_padClause H hW hrow stored grp G hG members

/-- The observation at a terminal K12 stage with `vars` remaining message variables.
The code, mask claim, target and other state fields are held fixed separately. -/
def SameView (vars : Nat) (c c' : Form) : Prop :=
  K12Shape.shape c = K12Shape.shape c' ∧
    K12.dense (c.fixLow [zeroE]) vars = K12.dense (c'.fixLow [zeroE]) vars

/-- The actual BAT check, including upstream `Form.fits`, is shape-only under StoreOrder. -/
theorem fits_congr {c c' : Form} (hc : StoreOrder c) (hc' : StoreOrder c')
    (hs : K12Shape.shape c = K12Shape.shape c') (vars : Nat) :
    c.fits vars = c'.fits vars := by
  rw [Own.formFits_agrees, Own.formFits_agrees,
    K12Shape.formFits_eq hc, K12Shape.formFits_eq hc', hs]

/-- G28 and the FRONT form-fit check have the same order boundary. -/
theorem formFits_congr {c c' : Form} (hc : StoreOrder c) (hc' : StoreOrder c')
    (hs : K12Shape.shape c = K12Shape.shape c') (vars : Nat) :
    Own.formFits c vars = Own.formFits c' vars := by
  rw [K12Shape.formFits_eq hc, K12Shape.formFits_eq hc', hs]

/-- All fold-row fit tests, including kept forms, agree on ordered equal row shapes. -/
theorem foldRowFits_congr (S : Statement) (F : FoldShape) {row row' : GroupRow}
    (hc : K12Shape.Sh.OrderG row) (hc' : K12Shape.Sh.OrderG row')
    (hs : K12Shape.Sh.groupMk row = K12Shape.Sh.groupMk row') :
    Own.foldRowFits S F row = Own.foldRowFits S F row' := by
  rw [K12Shape.foldRowFits_eq hc, K12Shape.foldRowFits_eq hc', hs]

namespace Switch

open FlashVerify.Lane.Batch.MaskCarryG29
open VerifiableInference.Desc.K2.Honest

/-- Full shape equality supplies Batch's weaker tensor-dimension replacement premise. -/
theorem shapeFacts_with_sameShape {S : Statement} {old : SingleRows} {T : SwitchTarget}
    {g : Nat} {anew : Array Nat} (H : ShapeFacts S old T g anew) {c' : Form}
    (hs : K12Shape.shape old.c = K12Shape.shape c') :
    ShapeFacts S { old with c := c' } T g anew := by
  apply H.with_c c'
  intro v hv
  have hts := congrArg First.Shape.FormSh.tensors hs
  change old.c.tensors.map First.Shape.tensorSh = c'.tensors.map First.Shape.tensorSh at hts
  have hm : First.Shape.tensorSh v ∈ old.c.tensors.map First.Shape.tensorSh := by
    rw [hts]
    exact List.mem_map.2 ⟨v, hv, rfl⟩
  obtain ⟨u, hu, he⟩ := List.mem_map.1 hm
  exact (congrArg First.Shape.TensorSh.pairs he).symm.trans (H.fits.mainVars u hu)

/-- The carried G29 guard agrees for any same-shaped replacement c. The two row equations
identify actual makers; no pad-value or coefficient-independence premise is assumed. -/
theorem carried_g29_congr {S : Statement} {old : SingleRows} {T : SwitchTarget}
    {g : Nat} {anew : Array Nat} {W : SwitchFrame} {row row' : Row}
    (H : ShapeFacts S old T g anew) (hW : Own.swFrame S old T g anew = some W)
    {c' : Form} (hs : K12Shape.shape old.c = K12Shape.shape c')
    (hrow : Own.swCarried W old = some row)
    (hrow' : Own.swCarried W { old with c := c' } = some row')
    (stored : PadsStored S T g anew) (grp : Nat) (G : Group)
    (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId) :
    (G.members.all fun o =>
      ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun p =>
        Own.allZero (row.coefficient o p.1 p.2)) =
    (G.members.all fun o =>
      ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun p =>
        Own.allZero (row'.coefficient o p.1 p.2)) := by
  have H' := shapeFacts_with_sameShape H hs
  rw [carried_g29 H hW hrow stored grp G hG members,
    carried_g29_any_c H hW c' H'.fits.mainVars hrow' stored grp G hG members]

end Switch

/-- Value relation suitable for nonterminal folds. Common Delta decompositions imply this;
equality of the terminal BASE observation alone does not. -/
def SameDeltaValue (c c' : Form) : Prop :=
  ∀ j, Model.Reading.gl.val (c.entry j) = Model.Reading.gl.val (c'.entry j)

/-- The structural boundary of the view. The pending plan-derived `ShapeOk` relaxation belongs
here; clients should use this name instead of expanding exact tensor/entry shape equality. -/
abbrev FormShapeKey := K12Shape.shape

abbrev FormShapeView (c c' : Form) : Prop := FormShapeKey c = FormShapeKey c'

/-- Nonterminal observation: structure and the value function fixed by a common Delta recipe. -/
def SameDeltaView (c c' : Form) : Prop :=
  FormShapeView c c' ∧ SameDeltaValue c c'

theorem scale_view_congr {c c' : Form} (h : SameDeltaView c c') (times : E) :
    SameDeltaView (c.scale times) (c'.scale times) := by
  refine ⟨by simpa only [FormShapeView, FormShapeKey, K12Shape.shape_scale] using h.1, ?_⟩
  intro j
  rw [Form.entry_scale Model.Reading.gl, Form.entry_scale Model.Reading.gl, h.2 j]

theorem plus_view_congr {a a' b b' : Form}
    (ha : SameDeltaView a a') (hb : SameDeltaView b b') :
    SameDeltaView (a.plus b) (a'.plus b') := by
  refine ⟨by
    have hsa : K12Shape.shape a = K12Shape.shape a' := ha.1
    have hsb : K12Shape.shape b = K12Shape.shape b' := hb.1
    change K12Shape.shape (a.plus b) = K12Shape.shape (a'.plus b')
    rw [K12Shape.shape_plus, K12Shape.shape_plus, hsa, hsb], ?_⟩
  intro j
  rw [Form.entry_plus Model.Reading.gl, Form.entry_plus Model.Reading.gl, ha.2 j, hb.2 j]

/-- The scale-and-add kernel used in behind-batching is linear on the nonterminal view. -/
theorem addForm_view_congr {a a' b b' : Form}
    (ha : SameDeltaView a a') (hb : SameDeltaView b b') (times : E) :
    SameDeltaView (a.addForm b times) (a'.addForm b' times) :=
  plus_view_congr ha (scale_view_congr hb times)

theorem insertChoice_view_congr {c c' : Form} (h : SameDeltaView c c')
    (pos count value : Nat)
    (hc : ∀ v ∈ c.tensors, pos ≤ v.vars)
    (hc' : ∀ v ∈ c'.tensors, pos ≤ v.vars) :
    SameDeltaView (c.insertChoice pos count value) (c'.insertChoice pos count value) := by
  refine ⟨by
    have hs : K12Shape.shape c = K12Shape.shape c' := h.1
    change K12Shape.shape (c.insertChoice pos count value) =
      K12Shape.shape (c'.insertChoice pos count value)
    rw [K12Shape.shape_insertChoice, K12Shape.shape_insertChoice, hs], ?_⟩
  intro j
  rw [Form.entry_insertChoice Model.Reading.gl c pos count value j hc,
    Form.entry_insertChoice Model.Reading.gl c' pos count value j hc', h.2]

/-- Two realizations of the same recipe/door decomposition agree by value. -/
theorem sameDeltaValue_of_split {c c' recipe door : Form}
    (h : FlashVerify.Lane.Batch.K10Delta.CSplit Model.Reading.gl c recipe door)
    (h' : FlashVerify.Lane.Batch.K10Delta.CSplit Model.Reading.gl c' recipe door) :
    SameDeltaValue c c' := by
  intro j
  exact (h j).trans (h' j).symm

/-- The fold's value calculation factors through entry readings, under the upstream numeric
dimension/order premises. This includes both gamma and the scaling epsilon. -/
theorem fixLow_value_congr {c c' : Form} (h : SameDeltaValue c c')
    (g : List E) (times : E)
    (hc : FlashVerify.Lane.Batch.K10Delta.FixOk g c)
    (hc' : FlashVerify.Lane.Batch.K10Delta.FixOk g c') :
    SameDeltaValue (c.fixLow g times) (c'.fixLow g times) := by
  intro j
  rw [Form.fixLow_val Model.Reading.gl c g times hc j,
    Form.fixLow_val Model.Reading.gl c' g times hc' j, funext h]

theorem fixLow_view_congr {c c' : Form} (h : SameDeltaView c c')
    (g : List E) (times : E)
    (hc : FlashVerify.Lane.Batch.K10Delta.FixOk g c)
    (hc' : FlashVerify.Lane.Batch.K10Delta.FixOk g c') :
    SameDeltaView (c.fixLow g times) (c'.fixLow g times) :=
  ⟨by
    have hs : K12Shape.shape c = K12Shape.shape c' := h.1
    change K12Shape.shape (c.fixLow g times) = K12Shape.shape (c'.fixLow g times)
    rw [K12Shape.shape_fixLow, K12Shape.shape_fixLow, hs],
    fixLow_value_congr h.2 g times hc hc'⟩

/-- Terminal claimAt equality needs exactly the dense part of SameView, with all other row
fields fixed. This proves the entire BaseClaim equality, not just equality at opened positions. -/
theorem claimAt_congr (K : Codes) (cur : Params.IoppStage) (row : GroupRow)
    (code : Code) (hcode : K.base[cur.code]? = some code) {c' : Form}
    (hv : SameView (ceilLog2 code.ell) row.c c') :
    K12.claimAt K cur row = K12.claimAt K cur { row with c := c' } := by
  unfold K12.claimAt
  simp only [hcode, bind, Option.bind, pure, hv.2]

/-- Actual guarded BASE decide equality, including its failure paths and the returned state.
This is a terminal theorem: it does not assert preservation of SameView by earlier parts. -/
theorem base_decide_congr (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : K12.T12) (row : GroupRow) (L : GroupLayout)
    (hp : t.pass = .claim row L) {c' : Form}
    (hc : StoreOrder row.c) (hc' : StoreOrder c')
    (hv : ∀ code : Code, ∀ stage : Params.IoppStage,
      K12.stageAt p j cur = some stage → t.st.codes.base[stage.code]? = some code →
        SameView (ceilLog2 code.ell) row.c c')
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) :
    (K12.guardedProximityTestParts.base p j cur cut).decide t rs gs =
      (K12.guardedProximityTestParts.base p j cur cut).decide
        { t with pass := .claim { row with c := c' } L } rs gs := by
  have hb : (K12.baseJ5 p j cur cut).decide t rs gs =
      (K12.baseJ5 p j cur cut).decide
        { t with pass := .claim { row with c := c' } L } rs gs := by
    unfold K12.baseJ5
    dsimp only
    rw [hp]
    cases hstage : K12.stageAt p j cur with
    | none => rfl
    | some stage =>
      cases cut with
      | nil => rfl
      | cons a cut =>
        cases cut with
        | nil => rfl
        | cons b cut =>
          cases cut with
          | cons _ _ => rfl
          | nil =>
            dsimp only
            cases hcode : t.st.codes.base[stage.code]? with
            | none => simp [K12.claimAt, hcode, named]
            | some code =>
              have hview := hv code stage hstage hcode
              have hclaim := claimAt_congr t.st.codes stage row code hcode hview
              have hfit : Own.formFits (row.c.fixLow [zeroE]) (ceilLog2 code.ell) =
                  Own.formFits (c'.fixLow [zeroE]) (ceilLog2 code.ell) := by
                rw [K12Shape.base_formFits_eq hc, K12Shape.base_formFits_eq hc', hview.1]
              rw [hclaim]
              simp only [Option.any_some]
              rw [hfit]
  change (need "(z): a drawn position is out of its round's range" (K12.inRange cut rs) >>=
      fun _ => (K12.baseJ5 p j cur cut).decide t rs gs) = _
  rw [hb]
  rfl

namespace Composition

open FlashVerify.Contract FlashVerify.Compose K12Stages K12

/-- Explicit outstanding interface, not an alias for StoreOrder or FrontPadsZero.
It must be proved from the concrete state relation and each part's implementation. -/
def PartTransport (ft : Nat) (R : T12 → T12 → Prop) (b : Block T12 Unit) : Prop :=
  ∀ (w : BWit) (t t' out : T12), R t t' → blockStep ft b t w = some out →
    ∃ out', blockStep ft b t' w = some out' ∧ R out out'

theorem steps_transport (ft : Nat) (R : T12 → T12 → Prop)
    (bs : List (Block T12 Unit)) (hs : ∀ b ∈ bs, PartTransport ft R b) :
    ∀ (ws : List BWit) (t t' out : T12), R t t' → steps ft bs ws t = some out →
      ∃ out', steps ft bs ws t' = some out' ∧ R out out' := by
  induction bs with
  | nil =>
    intro ws t t' out hrel h
    cases ws with
    | nil => cases h; exact ⟨t', rfl, hrel⟩
    | cons _ _ => simp [steps] at h
  | cons b bs ih =>
    intro ws t t' out hrel h
    cases ws with
    | nil => simp [steps] at h
    | cons w ws =>
      obtain ⟨mid, hm, he⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨mid', hm', hr⟩ := hs b List.mem_cons_self w t t' mid hrel hm
      obtain ⟨out', he', hr'⟩ :=
        ih (fun a ha => hs a (List.mem_cons_of_mem b ha)) ws mid mid' out hr he
      exact ⟨out', by simp only [steps, hm', Option.bind_some]; exact he', hr'⟩

/-- Whole guarded-kind transport from concrete per-part transport. This is a composition
lemma only: the extra PartTransport premise is displayed, and is not discharged here. -/
theorem guarded_kind_transport (ft : Nat) (R : T12 → T12 → Prop)
    (p : P12) (first : Fmt.M1.Stage) (rest : List Fmt.M1.Stage)
    (ds : List Fmt.DeclaredRound) (hs : p.nums.stages = first :: rest)
    (hr : H2U.roundsOfNums p.nums = some ds)
    (ho : (H2U.testOracles p.nums).isSome = true)
    (parts : ∀ b ∈ (k12Parts guardedProximityTestParts p first rest (ds.zip p.oracles) :
      List (Block T12 Unit)), PartTransport ft R b)
    (w : BWit) (t t' out : T12) (hrel : R t t')
    (h : blockStep ft (proximityTestKind guardedProximityTestParts p : Block T12 Unit)
      t w = some out) :
    ∃ out', blockStep ft (proximityTestKind guardedProximityTestParts p : Block T12 Unit)
      t' w = some out' ∧ R out out' := by
  obtain ⟨ws, hw, hsteps⟩ := k12_steps_inv guardedProximityTestParts p first rest ds hs hr ho
    w t out h
  obtain ⟨out', he, hr'⟩ := steps_transport ft R _ parts ws t t' out hrel hsteps
  refine ⟨out', ?_, hr'⟩
  rw [← hw]
  exact k12_steps guardedProximityTestParts p first rest ds hs hr ho ws t' out' he

/-- Accept/refuse agreement and related outputs. Symmetry reuses transport in the reverse
direction; no success assumption is made on either run. Concrete per-part transport is open. -/
theorem guarded_kind_outcomes (ft : Nat) (R : T12 → T12 → Prop) (symm : Symmetric R)
    (p : P12) (first : Fmt.M1.Stage) (rest : List Fmt.M1.Stage)
    (ds : List Fmt.DeclaredRound) (hs : p.nums.stages = first :: rest)
    (hr : H2U.roundsOfNums p.nums = some ds)
    (ho : (H2U.testOracles p.nums).isSome = true)
    (parts : ∀ b ∈ (k12Parts guardedProximityTestParts p first rest (ds.zip p.oracles) :
      List (Block T12 Unit)), PartTransport ft R b)
    (w : BWit) (t t' : T12) (hrel : R t t') :
    match blockStep ft (proximityTestKind guardedProximityTestParts p : Block T12 Unit) t w,
      blockStep ft (proximityTestKind guardedProximityTestParts p : Block T12 Unit) t' w with
    | none, none => True
    | some out, some out' => R out out'
    | _, _ => False := by
  cases h : blockStep ft (proximityTestKind guardedProximityTestParts p : Block T12 Unit) t w with
  | none =>
    cases h' : blockStep ft (proximityTestKind guardedProximityTestParts p : Block T12 Unit) t' w with
    | none => trivial
    | some out' =>
      obtain ⟨out, he, _⟩ := guarded_kind_transport ft R p first rest ds hs hr ho parts
        w t' t out' (symm hrel) h'
      rw [h] at he
      cases he
  | some out =>
    obtain ⟨out', he, hro⟩ := guarded_kind_transport ft R p first rest ds hs hr ho parts
      w t t' out hrel h
    rw [he]
    exact hro

end Composition

/-- With the actual loop's cache invariant, every sharing step prepends exactly one tensor shape.
Equal slices reuse their arrays; they do not merge, reorder or discard tensors. -/
theorem fixLowShared_shapes (g : List E) (s : List Tensor × Form.FoldedSlices) (v : Tensor)
    (hM : SlicesOk g s.2) :
    (Form.fixLowShared g s v).1.map First.Shape.tensorSh =
      (First.Shape.tensorSh v).fixLow g.length :: s.1.map First.Shape.tensorSh := by
  rw [(OnBytes.fixLowShared_exact g s v hM).2, List.map_cons,
    First.Shape.tensorSh_fixLow]

/-- The whole stored tensor list, in order, agrees with fixing each tensor separately.
This holds even for malformed forms and zero or cancelling coefficients. -/
theorem fixLow_tensors (f : Form) (g : List E) (times : E) :
    (f.fixLow g times).tensors = f.tensors.map (fun v => (v.scale times).fixLow g) := by
  rw [Form.fixLow_eq_plain]
  rfl

/-- All fields of K12's shape, including slice lengths/offsets and entry indices, depend only on
the input shape and the number of fixed coordinates. No producer or order hypothesis is needed. -/
theorem fixLow_shape (f : Form) (g : List E) (times : E) :
    K12Shape.shape (f.fixLow g times) = (K12Shape.shape f).fixLow g.length :=
  K12Shape.shape_fixLow f g times

/-- Replacing coefficients, fixing coordinates or the scale leaves folded shapes equal whenever
the input shapes and coordinate counts agree. This does not assert equality of folded values. -/
theorem fixLow_shape_independent {f f' : Form} (h : K12Shape.shape f = K12Shape.shape f')
    {g g' : List E} (hlen : g.length = g'.length) (times times' : E) :
    K12Shape.shape (f.fixLow g times) = K12Shape.shape (f'.fixLow g' times') := by
  rw [fixLow_shape, fixLow_shape, h, hlen]

/-- BASE's fixed row coordinate precedes the dense variable whose pair is inspected.
The zero scalar makes the raw dense claim zero for either pair. -/
def pairForm (pair : E × E) : Form :=
  { tensors := [{
      scalar := zeroE
      pairs := [(oneE, oneE), pair]
      denseVars := [1]
      values := #[zeroE, zeroE] }] }

/-- Both forms have identical shape and identical raw BASE dense claims. -/
theorem pairForm_sameView :
    SameView 1 (pairForm (zeroE, zeroE)) (pairForm (oneE, oneE)) := by
  constructor
  · rfl
  · simp only [Form.fixLow_eq_plain]
    decide +kernel

/-- The actual guard in `K12.baseJ5` distinguishes these observations. -/
theorem pairForm_base_guard :
    Own.formFits ((pairForm (zeroE, zeroE)).fixLow [zeroE]) 1 = false ∧
    Own.formFits ((pairForm (oneE, oneE)).fixLow [zeroE]) 1 = true := by
  simp only [Form.fixLow_eq_plain]
  decide +kernel

/-- Shape plus even the full raw BASE value does not determine the deployed form-fit check.
An order/reachability invariant is required in addition to `SameView`. -/
theorem sameView_not_base_formFits :
    ∃ c c' : Form, SameView 1 c c' ∧
      Own.formFits (c.fixLow [zeroE]) 1 ≠ Own.formFits (c'.fixLow [zeroE]) 1 := by
  refine ⟨pairForm (zeroE, zeroE), pairForm (oneE, oneE), pairForm_sameView, ?_⟩
  rw [pairForm_base_guard.1, pairForm_base_guard.2]
  decide

/-- An ordered two-variable product that vanishes at the first coordinate zero. -/
def foldWitness (s : E) : Form :=
  { tensors := [{ scalar := s, pairs := [(zeroE, oneE), (oneE, oneE)] }] }

theorem foldWitness_order (s : E) : StoreOrder (foldWitness s) := by
  simp [StoreOrder, OnBytes.Slice.ProxRun.OrderForm, foldWitness, Tensor.InOrder]

/-- Even StoreOrder cannot promote terminal SameView to an invariant of earlier folds.
The two forms agree at low coordinate zero; a preceding fold at one separates them.
This is not a counterexample to equality of a common Delta decomposition. -/
theorem ordered_sameView_not_fold_closed :
    SameView 1 (foldWitness zeroE) (foldWitness oneE) ∧
      ¬ SameView 0 ((foldWitness zeroE).fixLow [oneE])
        ((foldWitness oneE).fixLow [oneE]) := by
  constructor
  · constructor
    · rfl
    · simp only [Form.fixLow_eq_plain]
      decide +kernel
  · intro h
    have hne : K12.dense (((foldWitness zeroE).fixLow [oneE]).fixLow [zeroE]) 0 ≠
        K12.dense (((foldWitness oneE).fixLow [oneE]).fixLow [zeroE]) 0 := by
      simp only [Form.fixLow_eq_plain]
      decide +kernel
    exact hne h.2

end FlashVerify.Lane.Prox.K12CoeffIndep


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12CoeffIndep
open OnBytes VerifiableInference.Desc

theorem PadFrame.withRow (S : Statement) (dest grp : Nat) (row : Row) :
    PadFrame S (OnBytes.Slice.withRow S dest row) grp := by
  constructor
  · simp only [OnBytes.Slice.withRow, Array.getElem?_modify]
    split
    · cases S.groups[grp]? <;> rfl
    · rfl
  · intro o; rfl

theorem PadFrame.trans {S S' S'' : Statement} {grp : Nat}
    (h : PadFrame S S' grp) (h' : PadFrame S' S'' grp) : PadFrame S S'' grp :=
  ⟨h.members.trans h'.members, fun o => (h.pads o).trans (h'.pads o)⟩

/-- All the row insertions behind the switch preserve FRONT's membership/pad frame. -/
theorem PadFrame.withRows (S : Statement) (dest grp : Nat) (rows : List Row) :
    PadFrame S (OnBytes.Slice.withRows S dest rows) grp := by
  unfold OnBytes.Slice.withRows
  induction rows generalizing S with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons row rows ih =>
    exact (PadFrame.withRow S dest grp row).trans (ih (OnBytes.Slice.withRow S dest row))

def CanonArray (a : Array E) : Prop := ∀ i (hi : i < a.size), okE a[i] = true

theorem canon_add (a b : E) : okE (addE a b) = true := by
  rw [okE_triple, addE_triple]
  exact OnBytes.Slice.okE_addE _ _

theorem canon_modify (a : Array E) (h : CanonArray a) (i : Nat) (x : E) :
    CanonArray (a.modify i fun y => addE y x) := by
  intro j hj
  rw [Array.getElem_modify]
  split
  · exact canon_add _ _
  · exact h j (by simpa using hj)

theorem canon_spread (v : Tensor) (ps : List (E × E)) :
    ∀ (w off : Nat) (s : E) (a : Array E), CanonArray a →
      CanonArray (v.spreadTo ps w off s a) := by
  induction ps with
  | nil => intros; exact canon_modify _ ‹_› _ _
  | cons p ps ih =>
    intro w off s a ha
    unfold Tensor.spreadTo
    split <;> split
    · exact ha
    · exact ih _ _ _ _ ha
    · exact ih _ _ _ _ ha
    · exact ih _ _ _ _ (ih _ _ _ _ ha)

theorem canon_tensor_addTo (v : Tensor) (a : Array E) (h : CanonArray a) :
    CanonArray (v.addTo a) := by
  unfold Tensor.addTo
  split
  · exact h
  · exact canon_spread _ _ _ _ _ _ h

theorem canon_fold {α : Type} (f : Array E → α → Array E)
    (hf : ∀ a x, CanonArray a → CanonArray (f a x)) (l : List α) :
    ∀ a, CanonArray a → CanonArray (l.foldl f a) := by
  induction l with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun a h => ih _ (hf a x h)

theorem canon_writeOut (f : Form) (n : Nat) : CanonArray (f.writeOut n) := by
  unfold Form.writeOut Form.addTo
  apply canon_fold
  · exact fun _ _ h => canon_modify _ h _ _
  · apply canon_fold
    · exact fun _ _ h => canon_tensor_addTo _ _ h
    · intro i hi
      simp only [Array.getElem_replicate]
      decide

theorem dense_congr_of_delta {c c' : Form} (h : SameDeltaValue c c') (n : Nat)
    (hc : ∀ v ∈ c.tensors, v.vars = n)
    (hc' : ∀ v ∈ c'.tensors, v.vars = n) : K12.dense c n = K12.dense c' n := by
  have hlen := (Form.writeOut_val Model.Reading.gl c n hc 0 (Nat.two_pow_pos n)).1
  have hlen' := (Form.writeOut_val Model.Reading.gl c' n hc' 0 (Nat.two_pow_pos n)).1
  apply Array.ext
  · simpa only [K12.dense, Array.size_map] using hlen.trans hlen'.symm
  · intro i hi hi'
    simp only [K12.dense, Array.getElem_map]
    apply OnBytes.Slice.toE_inj
    · rw [← okE_triple]; exact canon_writeOut c n i
        (by simpa only [K12.dense, Array.size_map] using hi)
    · rw [← okE_triple]; exact canon_writeOut c' n i
        (by simpa only [K12.dense, Array.size_map] using hi')
    · have hw := (Form.writeOut_val Model.Reading.gl c n hc i
          (by simpa only [K12.dense, Array.size_map, hlen] using hi)).2
      have hw' := (Form.writeOut_val Model.Reading.gl c' n hc' i
          (by simpa only [K12.dense, Array.size_map, hlen'] using hi')).2
      have he := hw.trans ((h i).trans hw'.symm)
      have hiw : i < (c.writeOut n).size := by
        simpa only [K12.dense, Array.size_map] using hi
      have hiw' : i < (c'.writeOut n).size := by
        simpa only [K12.dense, Array.size_map] using hi'
      simpa [Model.Reading.gl, Array.getD, hiw, hiw'] using he

/-- A concrete relation on GroupRow: the carried form may change, all other fields are fixed.
This is the local row relation, not yet a relation on the stored statement. -/
def ClaimRel (a b : GroupRow) : Prop :=
  { a with c := {} } = { b with c := {} } ∧ SameDeltaView a.c b.c

theorem ClaimRel.replace (a : GroupRow) {c' : Form} (h : SameDeltaView a.c c') :
    ClaimRel a { a with c := c' } := ⟨rfl, h⟩

theorem sameView_of_delta {c c' : Form} (h : SameDeltaView c c') (n : Nat)
    (hc : FlashVerify.Lane.Batch.K10Delta.FixOk [zeroE] c)
    (hc' : FlashVerify.Lane.Batch.K10Delta.FixOk [zeroE] c')
    (hd : ∀ v ∈ (c.fixLow [zeroE]).tensors, v.vars = n)
    (hd' : ∀ v ∈ (c'.fixLow [zeroE]).tensors, v.vars = n) : SameView n c c' :=
  ⟨h.1, dense_congr_of_delta (fixLow_value_congr h.2 [zeroE] oneE hc hc') n hd hd'⟩

theorem foldOutput_claimRel (S : Statement) (F : FoldShape) (a : GroupRow) {c' : Form}
    (h : SameDeltaView a.c c') (fresh : Nat) (eps : E) (gamma : List E) (claim : E)
    (hc : FlashVerify.Lane.Batch.K10Delta.FixOk gamma a.c)
    (hc' : FlashVerify.Lane.Batch.K10Delta.FixOk gamma c') :
    { (foldOutput S F a fresh eps gamma claim) with c := {} } =
      { (foldOutput S F { a with c := c' } fresh eps gamma claim) with c := {} } ∧
    SameDeltaView (foldOutput S F a fresh eps gamma claim).c
      (foldOutput S F { a with c := c' } fresh eps gamma claim).c :=
  ⟨rfl, fixLow_view_congr h gamma eps hc hc'⟩

/-- The fold's actual fit guard supplies its numeric/value-law precondition. -/
theorem fixOk_of_formFits {f : Form} {n : Nat} (g : List E) (hg : g.length ≤ n)
    (h : Own.formFits f n = true) : FlashVerify.Lane.Batch.K10Delta.FixOk g f := by
  rw [← Own.formFits_agrees] at h
  simp only [Form.fits, Bool.and_eq_true, List.all_eq_true] at h
  intro v hv
  obtain ⟨hdim, hok⟩ := h.1 v hv
  have hvn : v.vars = n := by simpa only [beq_iff_eq] using hdim
  exact ⟨by rw [hvn]; exact hg, Tensor.inOrder_of_ok v hok⟩

/-- Related main forms at the same oracle, with the producer order invariant on both sides. -/
def MainRel (a b : MainForm) : Prop :=
  a.oracle = b.oracle ∧ StoreOrder a.c ∧ StoreOrder b.c ∧ SameDeltaView a.c b.c

/-- Main-form replacement leaves all other row data (including target) fixed. -/
def RowRel (a b : Row) : Prop :=
  { a with forms := #[] } = { b with forms := #[] } ∧
    List.Forall₂ MainRel a.forms.toList b.forms.toList

theorem all_congr_rel {α β : Type} (R : α → β → Prop) (f : α → Bool) (g : β → Bool)
    {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (hf : ∀ x y, R x y → f x = g y) : a.all f = b.all g := by
  induction h with
  | nil => rfl
  | cons hxy htail ih => simp only [List.all_cons, hf _ _ hxy, ih]

/-- The complete BAT row check agrees, including the actual upstream Form.fits test. -/
theorem rowInB_congr (S : Statement) (G : Group) {a b : Row} (h : RowRel a b) :
    OnBytes.Means.rowInB S G a = OnBytes.Means.rowInB S G b := by
  have ht := congrArg Row.terms h.1
  have hu := congrArg Row.units h.1
  have hw := congrArg Row.runs h.1
  dsimp only at ht hu hw
  unfold OnBytes.Means.rowInB
  rw [ht, hu, hw]
  congr 1
  apply all_congr_rel MainRel _ _ h.2
  intro x y hr
  rcases hr with ⟨ho, hx, hy, hv⟩
  rw [ho, fits_congr hx hy hv.1]

/-- All eight FRONT row clauses agree. Batch supplies the two pad-zero obligations;
all seven other clauses are proved from the concrete row relation. -/
theorem rowL_congr (S : Statement) (grp : Nat) {a b : Row} (h : RowRel a b)
    (ha : FrontPadsZero S grp a) (hb : FrontPadsZero S grp b) :
    Ground.rowL S grp a = Ground.rowL S grp b := by
  have hk := congrArg Row.kind h.1
  have ht := congrArg Row.terms h.1
  have hu := congrArg Row.units h.1
  have hw := congrArg Row.runs h.1
  dsimp only at hk ht hu hw
  have hf : (a.forms.all fun f =>
      Own.placeFits S ((S.groups[grp]?).getD default) f.oracle .main
        (S.tableBits f.oracle .main) 0 && Own.formFits f.c (S.tableBits f.oracle .main)) =
    (b.forms.all fun f =>
      Own.placeFits S ((S.groups[grp]?).getD default) f.oracle .main
        (S.tableBits f.oracle .main) 0 && Own.formFits f.c (S.tableBits f.oracle .main)) := by
    rw [← Array.all_toList, ← Array.all_toList]
    apply all_congr_rel MainRel _ _ h.2
    intro x y hr
    rcases hr with ⟨ho, hx, hy, hv⟩
    rw [ho, formFits_congr hx hy hv.1]
  unfold Ground.rowL
  dsimp only
  rw [hk, ht, hu, hw, front_pad_guard_congr S grp a b ha hb]
  cases hG : S.groups[grp]? with
  | none => rfl
  | some G =>
    have hh := hf
    simp only [hG, Option.getD_some] at hh
    simpa only [Ground.has, Option.map_some, Option.getD_some] using
      congrArg (fun x =>
        [("addRow: the group is there", true),
         ("addRow: no test has begun", !G.inRun),
         ("addRow: no sample row", b.kind != .sample),
         ("addRow: the terms fit their places", b.terms.all fun t =>
           Own.tensorInOrder t.v && Own.placeFits S G t.oracle t.part t.v.vars 0),
         ("addRow: the single entries fit their places", b.units.all fun u =>
           Own.placeFits S G u.oracle u.part (S.tableBits u.oracle u.part) u.index),
         ("addRow: the runs fit their places", b.runs.all fun w =>
           Own.coeffsInside w.coeffs && decide (0 < w.coeffs.size) && decide (1 ≤ w.step) &&
             Own.placeFits S G w.oracle w.part (S.tableBits w.oracle w.part)
               (w.first + w.step * (w.coeffs.size - 1))),
         ("addRow: the forms fit their places", x),
         ("addRow: ON VALUES: no coefficient on a pad", G.members.all fun o =>
           ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun q =>
             Own.allZero (b.coefficient o q.1 q.2))]) hh

namespace Composition
open FlashVerify.Contract FlashVerify.Compose K12Stages K12

theorem blockStep_decide_congr (ft : Nat) (b : Block T12 Unit) (t t' : T12)
    (h : ∀ rs gs, b.decide t rs gs = b.decide t' rs gs) (w : BWit) :
    blockStep ft b t w = blockStep ft b t' w := by
  unfold blockStep Block.step
  simp only [h]

/-- The terminal restriction of the concrete carried-form relation. The statement and kept
forms are held fixed. Numeric premises are about tensor dimensions, never coefficient values. -/
def TerminalRel (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (t t' : T12) : Prop :=
  t = t' ∨ ∃ (row : GroupRow) (L : GroupLayout) (c' : Form),
    t.pass = .claim row L ∧ t' = { t with pass := .claim { row with c := c' } L } ∧
    StoreOrder row.c ∧ StoreOrder c' ∧ SameDeltaView row.c c' ∧
    FlashVerify.Lane.Batch.K10Delta.FixOk [zeroE] row.c ∧
    FlashVerify.Lane.Batch.K10Delta.FixOk [zeroE] c' ∧
    (∀ code : Code, ∀ stage : Params.IoppStage,
      stageAt p j cur = some stage → t.st.codes.base[stage.code]? = some code →
      (∀ v ∈ (row.c.fixLow [zeroE]).tensors, v.vars = ceilLog2 code.ell) ∧
      (∀ v ∈ (c'.fixLow [zeroE]).tensors, v.vars = ceilLog2 code.ell))

/-- Concrete whole BASE-part transport; no PartTransport premise. This terminal relation does
not yet relate differing forms in the Statement produced by a preceding switch. -/
theorem base_partTransport (ft : Nat) (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (laid : Laid) (name : String) (place : Place) :
    PartTransport ft (TerminalRel p j cur)
      ((guardedProximityTestParts.base p j cur cut).at name place laid : Block T12 Unit) := by
  intro w t t' out hr hstep
  have hd : ∀ rs gs,
      (guardedProximityTestParts.base p j cur cut).decide t rs gs =
        (guardedProximityTestParts.base p j cur cut).decide t' rs gs := by
    rcases hr with rfl | ⟨row, L, c', hp, rfl, ho, ho', hv, hf, hf', dims⟩
    · intros; rfl
    · apply base_decide_congr p j cur cut t row L hp ho ho'
      intro code stage hs hc
      exact sameView_of_delta hv _ hf hf' (dims code stage hs hc).1
        (dims code stage hs hc).2
  have he := blockStep_decide_congr ft
    ((guardedProximityTestParts.base p j cur cut).at name place laid) t t' hd w
  exact ⟨out, he ▸ hstep, Or.inl rfl⟩

end Composition

end FlashVerify.Lane.Prox.K12CoeffIndep
