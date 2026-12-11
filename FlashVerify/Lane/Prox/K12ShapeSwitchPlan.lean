import FlashVerify.Lane.Prox.K12ShapeOrder

/-! The full ordered input recipe behind a K12 switch. Only the NUMBER of draws
enters; their positions, symbols, theta, seeds and answers do not. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open VerifiableInference.Desc.First.Shape
open VerifiableInference.Desc.Ground.Sh (StSh stSh grpSh)
open ProofFile.Honest.Sh
open H2K.Sw

structure SwitchStores where
  st : StSh
  forms : FormsSh

/-- Stores before the switch's rows are appended. Send.form's point length is
the public cube dimension. Both the sample and the unsampled mask are retained. -/
def switchJoined (a : StSh) (fs : FormsSh) (T : SwitchTarget) (gp : Nat)
    (others : Array OracleNotice) : Option SwitchStores := do
  let places ← Send.pad a.codes T.shape
  let o := a.oracles.length
  let sent := OnBytes.Slice.sentOf T others
  let aA := admitU (sentU a sent) o T.shape places 1
  let aL := if 0 < T.shape.maskRows then shutU aA [o] else aA
  let G ← aL.groups[gp]?
  let fsA : FormsSh := { fs with oracles := (Ground.Sh.modAt
    (fs.oracles ++ List.replicate sent.size []) o fun _ =>
      [formS a.codes T.shape o (Send.cube a.codes T.shape).bits places]) }
  pure ⟨joinU aL gp o false G, fsA⟩

/-- The switch's numerical row shapes are appended in exactly maker order. -/
def switchStores (a : StSh) (fs : FormsSh) (old : First.Shape.SingleSh)
    (T : SwitchTarget) (gp : Nat) (others : Array OracleNotice) (draws : Nat) :
    Option SwitchStores := do
  let joined ← switchJoined a fs T gp others
  let rows ← swRowsS joined.st joined.forms old T a.oracles.length #[] draws
  pure ⟨{ joined.st with groups := Ground.Sh.modAt joined.st.groups gp fun G =>
      { G with kinds := G.kinds ++ rows.map (·.kind) } },
    { joined.forms with groups := Ground.Sh.modAt joined.forms.groups gp (· ++ rows) }⟩

/-- A complete next closing, resolved before beginRun clears the switch rows. -/
def switchClosing (a : StSh) (fs : FormsSh) (old : First.Shape.SingleSh)
    (T : SwitchTarget) (gp : Nat) (others : Array OracleNotice) (draws count : Nat) :
    Option ClosingPlan :=
  (switchStores a fs old T gp others draws).bind fun stores =>
    storeClosing stores.st stores.forms gp count

theorem switchJoined_did (ft : Nat) (cols : List Tw.L9.Col) (old : SingleRows)
    (T : SwitchTarget) (gp : Nat) (others : Array OracleNotice) (S S' : Statement)
    (B B' : TreeBook) (roots : Nat) (out : Switched) (row : GroupRow) (L : GroupLayout)
    (theta : E) (D : Taken)
    (h : Did ft cols old T gp others S B roots S' B' out row L theta D) :
    switchJoined (stSh S) (formsOf S) T gp others =
      some ⟨stSh (D.stJ T gp others S), formsOf (D.stJ T gp others S)⟩ := by
  have hz : (D.z T S).length = (Send.cube S.codes T.shape).bits := by
    have hs := congrArg List.length h.seed
    rw [List.length_drop] at hs
    unfold Taken.z
    rw [List.length_take]
    simp only [List.length_cons, List.length_nil] at hs
    omega
  have hsm : rowMk D.sample = formS S.codes T.shape S.oracles.size
      (Send.cube S.codes T.shape).bits D.places := by
    unfold Taken.sample
    rw [rowMk_target, form_mk h.pad h.form, hz]
  let aA := admitU (sentU (stSh S) (OnBytes.Slice.sentOf T others)) S.oracles.size
    T.shape D.places 1
  let aL := if 0 < T.shape.maskRows then shutU aA [S.oracles.size] else aA
  have ba : Bare (D.stA T others S) aA :=
    bare_admitted (bare_sent (bare_self S) _) _ _ _ _
  have bl : Bare (OnBytes.Slice.ledgerShut (D.stA T others S) T S.oracles.size) aL := by
    unfold OnBytes.Slice.ledgerShut aL
    split
    · exact bare_shut ba _
    · exact ba
  have bg : aL.groups[gp]? = some (grpSh D.G) := by
    rw [← bl.2.2, Ground.Sh.map_get, h.group]
    rfl
  have bj := bare_joined bl gp S.oracles.size false D.G
  have hf : formsOf (D.stJ T gp others S) =
      { formsOf S with oracles := (Ground.Sh.modAt
        ((formsOf S).oracles ++ List.replicate (OnBytes.Slice.sentOf T others).size [])
        S.oracles.size fun _ => [formS S.codes T.shape S.oracles.size
          (Send.cube S.codes T.shape).bits D.places]) } := by
    unfold Taken.stJ Taken.stA
    rw [forms_joined, forms_ledgerShut, forms_admitted, forms_stSent]
    dsimp only
    simp only [List.map_cons, List.map_nil]
    rw [hsm]
  unfold switchJoined
  change (Send.pad S.codes T.shape).bind _ = _
  rw [h.pad, Option.bind_some, Ground.Sh.orc_size]
  change (aL.groups[gp]?).bind _ = _
  rw [bg, Option.bind_some, ← stSh_of_bare bj]
  exact congrArg (fun f : FormsSh =>
    some (⟨stSh (D.stJ T gp others S), f⟩ : SwitchStores)) hf.symm

theorem switchStores_did (ft : Nat) (cols : List Tw.L9.Col) (old : SingleRows)
    (T : SwitchTarget) (gp : Nat) (others : Array OracleNotice) (S S' : Statement)
    (B B' : TreeBook) (roots : Nat) (out : Switched) (row : GroupRow) (L : GroupLayout)
    (theta : E) (D : Taken)
    (h : Did ft cols old T gp others S B roots S' B' out row L theta D) :
    switchStores (stSh S) (formsOf S) (First.Shape.singleSh old) T gp others
      out.positions.draws.size = some ⟨stSh (D.stR T gp others S), formsOf (D.stR T gp others S)⟩ := by
  have hm := swRows_mk (show Own.swRows (D.stJ T gp others S) old T S.oracles.size
    #[] out.positions D.y = some D.rows from h.rows)
  unfold switchStores
  rw [switchJoined_did ft cols old T gp others S S' B B' roots out row L theta D h]
  simp only [bind, Option.bind, pure]
  rw [Ground.Sh.orc_size, hm]
  dsimp only
  have bs := stSh_of_bare (bare_withRows gp D.rows (bare_self (D.stJ T gp others S)))
  change some _ = some (⟨stSh (OnBytes.Slice.withRows (D.stJ T gp others S) gp D.rows),
    formsOf (OnBytes.Slice.withRows (D.stJ T gp others S) gp D.rows)⟩ : SwitchStores)
  rw [bs, forms_withRows]
  simp only [List.map_map]
  rfl

/-- The batching recipe in a statement about to begin its test. -/
theorem storeClosing_combine (S : Statement) (gp : Nat) (G : Group)
    (hG : S.groups[gp]? = some G) (L : GroupLayout) (hL' : S.layout gp = some L)
    (theta : E) (row : GroupRow) (count : Nat)
    (hr : Own.batch (OnBytes.Slice.begun S gp G) gp
      ⟨L, OnBytes.Slice.runRows S G⟩ theta = some row) :
    ∃ p, storeClosing (stSh S) (formsOf S) gp count = some p ∧
      p.batch = some (groupMk row) := by
  have hL : L = Own.layoutOf S G :=
    (Option.some.inj ((Own.layout_of_group hG).symm.trans hL')).symm
  let p : ClosingPlan := ⟨rowBitsS (stSh S), gp,
    Ground.Sh.layoutS (stSh S) (grpSh G), runRowsS (formsOf S) gp G.members.toList, count⟩
  refine ⟨p, ?_, ?_⟩
  · unfold storeClosing
    rw [Ground.Sh.grp_get, hG]
    rfl
  · have hb := batch_mk (OnBytes.Slice.begun S gp G) gp ⟨L, OnBytes.Slice.runRows S G⟩ theta
    rw [hr, Option.map_some] at hb
    have hbits : (OnBytes.Slice.begun S gp G).rowBits = rowBitsS (stSh S) := by
      funext o part
      rw [OnBytes.Slice.begun_rowBits]
      exact rowBits_sh S o part
    rw [hbits, runRows_mk _ gp _ hG, hL] at hb
    change batchS (rowBitsS (stSh S)) gp (Ground.Sh.layoutS (stSh S) (grpSh G))
      (runRowsS (formsOf S) gp G.members.toList) = some (groupMk row)
    rw [Ground.Sh.layoutS_eq]
    exact hb.symm

/-- The public recipe includes the theta batch's result. In particular it also
covers the last theta batch immediately before BASE. -/
theorem switchClosing_did (ft : Nat) (cols : List Tw.L9.Col) (old : SingleRows)
    (T : SwitchTarget) (gp : Nat) (others : Array OracleNotice) (S S' : Statement)
    (B B' : TreeBook) (roots : Nat) (out : Switched) (row : GroupRow) (L : GroupLayout)
    (theta : E) (D : Taken) (count : Nat)
    (h : Did ft cols old T gp others S B roots S' B' out row L theta D) :
    ∃ p, switchClosing (stSh S) (formsOf S) (First.Shape.singleSh old) T gp others
      out.positions.draws.size count = some p ∧ p.batch = some (groupMk row) := by
  have hG := OnBytes.Slice.withRows_group gp D.rows (D.stJ T gp others S) _
    (OnBytes.Slice.joined_group _ gp S.oracles.size false D.G h.group)
  have hb : Own.batch (OnBytes.Slice.begun (D.stR T gp others S) gp (D.grown S)) gp
      ⟨L, OnBytes.Slice.runRows (D.stR T gp others S) (D.grown S)⟩ theta = some row := h.row
  obtain ⟨p, hp, hc⟩ := storeClosing_combine (D.stR T gp others S) gp (D.grown S)
    hG L h.layout theta row count hb
  refine ⟨p, ?_, hc⟩
  unfold switchClosing
  rw [switchStores_did ft cols old T gp others S S' B B' roots out row L theta D h]
  exact hp

end FlashVerify.Lane.Prox.K12Shape
