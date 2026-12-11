import FlashVerify.Lane.Prox.K12ShapeCalls
import FlashVerify.Lane.Prox.K12ShapeOk
import FlashVerify.Serial.FirstChainV
import Johnson.Desc.Own.ShapesAgree

/-! `SourceValid` across `stErase`.

`SourceValid S'` follows from `SourceValid S`, `stErase S = stErase S'` and `CutFormObligation S'`.
Everything `InOrder`/`OpenOrd`/`SamplesPlain` reads except the stored forms' `c` survives erasure
(codes, oracle shapes, group members/marks/codes, row terms/units/runs, each form's oracle). The
reads of `c` are exactly what `CutFormObligation` supplies: `fits` at every stored form position
(open rows and sample rows) and `PlainForm` at sample rows. `OpenOrd`'s `v.ok` follows from `fits`
(`tensors_ok_of_fits`).
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means OnBytes.Slice VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm)
open FlashVerify.Serial (stErase oracleErase groupErase rowErase)

/-- **THE CUT'S OBLIGATION, never background.** The facts about the stored forms' `c` that the
erased state forgets and that `SourceValid` reads: every form of every open row and of every sample
row fits its table (`fits` at the table's bits), and every form of every sample row is plain.
It is carried by the 353/354 cut's `InvF`/`ShapeOk` on the edge state. The payer is whoever
instantiates `FirstRelW` (by showing each chain block keeps it); on 14 Nov 2026 that is an unowned
open premise on the lead ledger. -/
def CutFormObligation (S : OnBytes.Statement) : Prop :=
  (∀ (g : Nat) (G : OnBytes.Group), S.groups[g]? = some G → ∀ r ∈ G.rows.toList,
      ∀ f ∈ r.forms.toList, f.c.fits (S.tableBits f.oracle .main) = true) ∧
  (∀ (o : Nat) (x : OnBytes.Oracle), S.oracles[o]? = some x → ∀ r ∈ x.sampleRows.toList,
      ∀ f ∈ r.forms.toList, f.c.fits (S.tableBits f.oracle .main) = true ∧ PlainForm f.c)

/-- `fits` includes `Tensor.ok` of every tensor. -/
theorem tensors_ok_of_fits {f : OnBytes.Form} {vars : Nat} (h : f.fits vars = true) :
    ∀ v ∈ f.tensors, v.ok = true := by
  intro v hv
  unfold OnBytes.Form.fits at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact (h.1 v hv).2

/-- The route by which the cut can pay the `fits` half: a shape inside the plan, and coefficient
order. -/
theorem fits_of_formOk_order {plan : ShapePlan} {i : Nat} {f : OnBytes.Form}
    (hs : ShapeOk plan i (shape f)) (ho : OrderForm f) :
    f.fits (plan i) = true := by
  rw [Own.formFits_agrees]
  exact formFits_of_shapeOk hs ho

/-! ## What erasure keeps -/

theorem erase_terms {r r' : OnBytes.Row} (h : rowErase r = rowErase r') : r.terms = r'.terms := by
  have e := congrArg OnBytes.Row.terms h; exact e
theorem erase_units {r r' : OnBytes.Row} (h : rowErase r = rowErase r') : r.units = r'.units := by
  have e := congrArg OnBytes.Row.units h; exact e
theorem erase_runs {r r' : OnBytes.Row} (h : rowErase r = rowErase r') : r.runs = r'.runs := by
  have e := congrArg OnBytes.Row.runs h; exact e
theorem erase_members {G G' : OnBytes.Group} (h : groupErase G = groupErase G') :
    G.members = G'.members := by
  have e := congrArg OnBytes.Group.members h; exact e
theorem erase_kept {G G' : OnBytes.Group} (h : groupErase G = groupErase G') :
    G.kept.size = G'.kept.size := by
  have e := congrArg (fun G => G.kept.size) h; exact e
theorem erase_code {G G' : OnBytes.Group} (h : groupErase G = groupErase G') :
    G.code = G'.code := by
  have e := congrArg OnBytes.Group.code h; exact e
theorem erase_maskCode {G G' : OnBytes.Group} (h : groupErase G = groupErase G') :
    G.maskCode = G'.maskCode := by
  have e := congrArg OnBytes.Group.maskCode h; exact e
theorem erase_rows {G G' : OnBytes.Group} (h : groupErase G = groupErase G') :
    G.rows.map rowErase = G'.rows.map rowErase := by
  have e := congrArg OnBytes.Group.rows h; exact e
theorem erase_sampleRows {x x' : OnBytes.Oracle} (h : oracleErase x = oracleErase x') :
    x.sampleRows.map rowErase = x'.sampleRows.map rowErase := by
  have e := congrArg OnBytes.Oracle.sampleRows h; exact e

/-! ## Statements with the same codes and oracle shapes -/

/-- Same codes, same number of oracle messages, same shape at each. -/
structure ShapeAgree (S T : OnBytes.Statement) : Prop where
  codes : S.codes = T.codes
  size : S.oracles.size = T.oracles.size
  shape : ∀ o : Nat, S.oracles[o]?.map OnBytes.Oracle.shape = T.oracles[o]?.map OnBytes.Oracle.shape

theorem ShapeAgree.lift {S T : OnBytes.Statement} (h : ShapeAgree S T) {o : Nat}
    {x : OnBytes.Oracle} (hx : T.oracles[o]? = some x) :
    ∃ y, S.oracles[o]? = some y ∧ y.shape = x.shape := by
  have e := h.shape o
  rw [hx, Option.map_some] at e
  exact Option.map_eq_some_iff.mp e

theorem ShapeAgree.has {S T : OnBytes.Statement} (h : ShapeAgree S T) (o : Nat) (p : Part) :
    S.has o p = T.has o p := by
  have e := h.shape o
  unfold Statement.has
  rcases hS : S.oracles[o]? with _ | x <;> rcases hT : T.oracles[o]? with _ | y <;>
    simp only [hS, hT, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at e ⊢
  rw [e]

theorem ShapeAgree.rowBits {S T : OnBytes.Statement} (h : ShapeAgree S T) (o : Nat) (p : Part) :
    S.rowBits o p = T.rowBits o p := by
  have e := h.shape o
  unfold Statement.rowBits
  rcases hS : S.oracles[o]? with _ | x <;> rcases hT : T.oracles[o]? with _ | y <;>
    simp only [hS, hT, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at e ⊢
  rw [e]

theorem ShapeAgree.placeBits {S T : OnBytes.Statement} (h : ShapeAgree S T) (o : Nat) (p : Part) :
    S.placeBits o p = T.placeBits o p := by
  have e := h.shape o
  unfold Statement.placeBits
  rcases hS : S.oracles[o]? with _ | x <;> rcases hT : T.oracles[o]? with _ | y <;>
    simp only [hS, hT, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at e ⊢
  rw [e, h.codes]

theorem ShapeAgree.tableBits {S T : OnBytes.Statement} (h : ShapeAgree S T) (o : Nat) (p : Part) :
    S.tableBits o p = T.tableBits o p := by
  unfold Statement.tableBits
  rw [h.rowBits, h.placeBits]

theorem ShapeAgree.placeOk {S T : OnBytes.Statement} (h : ShapeAgree S T) {G G' : OnBytes.Group}
    (hm : G.members = G'.members) (o : Nat) (p : Part) (v i : Nat) :
    Blk.placeOk S G o p v i = Blk.placeOk T G' o p v i := by
  unfold Blk.placeOk
  rw [h.has, h.tableBits, hm]

theorem ShapeAgree.groupOk {S T : OnBytes.Statement} (h : ShapeAgree S T) {G G' : OnBytes.Group}
    (hm : G.members = G'.members) (hk : G.kept.size = G'.kept.size) (hc : G.code = G'.code)
    (hmc : G.maskCode = G'.maskCode) (hg : GroupOk S G) : GroupOk T G' where
  nodup := by rw [← hm]; exact hg.nodup
  there := fun o ho => by
    rw [← h.size]; rw [← hm] at ho; exact hg.there o ho
  marks := by rw [← hk, ← hm]; exact hg.marks
  mainCode := fun o ho x hx => by
    obtain ⟨y, hy, hs⟩ := h.lift hx
    rw [← hm] at ho
    rw [← hs, ← hc]
    exact hg.mainCode o ho y hy
  maskCode := fun o ho x hx => by
    obtain ⟨y, hy, hs⟩ := h.lift hx
    rw [← hm] at ho
    rw [← hs, ← hmc]
    exact hg.maskCode o ho y hy

/-- `RowIn` moves to a row with the same erasure, given `fits` of the new row's forms. -/
theorem rowIn_transfer {S T : OnBytes.Statement} {G G' : OnBytes.Group} {r r' : OnBytes.Row}
    (h : ShapeAgree S T) (hm : G.members = G'.members) (hr : rowErase r = rowErase r')
    (hi : RowIn S G r)
    (hf : ∀ f ∈ r'.forms.toList, f.c.fits (T.tableBits f.oracle .main) = true) :
    RowIn T G' r' where
  terms := fun t ht => by
    have ht' : t ∈ r.terms.toList := by
      rw [erase_terms hr]; exact ht
    have e := hi.terms t ht'
    rw [h.placeOk hm] at e
    exact e
  units := fun u hu => by
    have hu' : u ∈ r.units.toList := by
      rw [erase_units hr]; exact hu
    have e := hi.units u hu'
    rw [h.placeOk hm, h.tableBits] at e
    exact e
  runs := fun w hw => by
    have hw' : w ∈ r.runs.toList := by
      rw [erase_runs hr]; exact hw
    obtain ⟨e1, e2, e3⟩ := hi.runs w hw'
    rw [h.placeOk hm, h.tableBits] at e3
    exact ⟨e1, e2, e3⟩
  forms := fun f' hf' => by
    have hfm : r.forms.map (fun m : MainForm => { m with c := default }) =
        r'.forms.map (fun m : MainForm => { m with c := default }) := by
      have e := congrArg OnBytes.Row.forms hr; exact e
    have hmem : ({ f' with c := default } : MainForm) ∈
        (r.forms.map (fun m : MainForm => { m with c := default })).toList := by
      rw [hfm, Array.toList_map]; exact List.mem_map_of_mem hf'
    rw [Array.toList_map, List.mem_map] at hmem
    obtain ⟨f, hf0, he⟩ := hmem
    have ho : f.oracle = f'.oracle := by have e := congrArg MainForm.oracle he; exact e
    have e := (hi.forms f hf0).1
    rw [h.placeOk hm, h.tableBits, ho] at e
    exact ⟨e, hf f' hf'⟩

theorem shapeAgree_of_erase {S S' : OnBytes.Statement} (hE : stErase S = stErase S') :
    ShapeAgree S S' := by
  have ho : S.oracles.map oracleErase = S'.oracles.map oracleErase := by
    have e := congrArg OnBytes.Statement.oracles hE; exact e
  refine ⟨by have e := congrArg OnBytes.Statement.codes hE; exact e, ?_, fun o => ?_⟩
  · simpa using congrArg Array.size ho
  · have e := congrArg (fun a => (a[o]?).map OnBytes.Oracle.shape) ho
    simp only [Array.getElem?_map, Option.map_map] at e
    exact e

theorem oracle_lift {S S' : OnBytes.Statement} (hE : stErase S = stErase S') {o : Nat}
    {x' : OnBytes.Oracle} (hx : S'.oracles[o]? = some x') :
    ∃ x, S.oracles[o]? = some x ∧ oracleErase x = oracleErase x' := by
  have ho : S.oracles.map oracleErase = S'.oracles.map oracleErase := by
    have e := congrArg OnBytes.Statement.oracles hE; exact e
  have e := congrArg (fun a => a[o]?) ho
  simp only [Array.getElem?_map, hx, Option.map_some] at e
  exact Option.map_eq_some_iff.mp e

theorem group_lift {S S' : OnBytes.Statement} (hE : stErase S = stErase S') {g : Nat}
    {G' : OnBytes.Group} (hG : S'.groups[g]? = some G') :
    ∃ G, S.groups[g]? = some G ∧ groupErase G = groupErase G' := by
  have ho : S.groups.map groupErase = S'.groups.map groupErase := by
    have e := congrArg OnBytes.Statement.groups hE; exact e
  have e := congrArg (fun a => a[g]?) ho
  simp only [Array.getElem?_map, hG, Option.map_some] at e
  exact Option.map_eq_some_iff.mp e

theorem row_lift {rows rows' : Array OnBytes.Row} (h : rows.map rowErase = rows'.map rowErase)
    {r' : OnBytes.Row} (hr : r' ∈ rows'.toList) :
    ∃ r ∈ rows.toList, rowErase r = rowErase r' := by
  have hmem : rowErase r' ∈ (rows.map rowErase).toList := by
    rw [h, Array.toList_map]; exact List.mem_map_of_mem hr
  rw [Array.toList_map, List.mem_map] at hmem
  exact hmem

/-! ## The transfer -/

/-- **`SourceValid` sees through `stErase`, given the cut's form obligation.** -/
theorem sourceValid_transfer {S S' : OnBytes.Statement} (hS : SourceValid S)
    (hE : stErase S = stErase S') (hob : CutFormObligation S') : SourceValid S' := by
  have hsa := shapeAgree_of_erase hE
  obtain ⟨hio, hord, hpl⟩ := hS
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro g G' hG'
    obtain ⟨G, hG, he⟩ := group_lift hE hG'
    exact hsa.groupOk (erase_members he) (erase_kept he) (erase_code he) (erase_maskCode he)
      (hio.groups g G hG)
  · intro g G' hG' r' hr'
    obtain ⟨G, hG, he⟩ := group_lift hE hG'
    obtain ⟨r, hr, hre⟩ := row_lift (erase_rows he) hr'
    exact rowIn_transfer hsa (erase_members he) hre (hio.rows g G hG r hr)
      (hob.1 g G' hG' r' hr')
  · intro o x' hx' r' hr'
    obtain ⟨x, hx, he⟩ := oracle_lift hE hx'
    obtain ⟨r, hr, hre⟩ := row_lift (erase_sampleRows he) hr'
    exact rowIn_transfer hsa rfl hre (hio.samples o x hx r hr)
      (fun f hf => (hob.2 o x' hx' r' hr' f hf).1)
  · intro g G' hG' r' hr'
    obtain ⟨G, hG, he⟩ := group_lift hE hG'
    obtain ⟨r, hr, hre⟩ := row_lift (erase_rows he) hr'
    refine ⟨fun t ht => ?_, fun f hf => tensors_ok_of_fits (hob.1 g G' hG' r' hr' f hf)⟩
    rw [← erase_terms hre] at ht
    exact (hord g G hG r hr).1 t ht
  · intro o x' hx' r' hr'
    obtain ⟨x, hx, he⟩ := oracle_lift hE hx'
    obtain ⟨r, hr, hre⟩ := row_lift (erase_sampleRows he) hr'
    refine ⟨fun t ht => ?_, fun f hf => (hob.2 o x' hx' r' hr' f hf).2⟩
    rw [← erase_terms hre] at ht
    exact (hpl o x hx r hr).1 t ht

end FlashVerify.Lane.Prox.K12Shape
