import FlashVerify.Lane.Prox.K12ShapeStores

/-! Order proofs for actual SEND and door producers.  Dense door tensors are
covered; no plain-row premise is imposed on the one-equation producer. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Model VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm OrderRow orderForm_empty orderForm_insertChoice)
open VerifiableInference.Desc.First.Shape

theorem order_of_formFits {f : Form} {n : Nat} (h : Own.formFits f n = true) :
    OrderForm f := by
  rw [← Own.formFits_agrees] at h
  exact fun v hv => (OnBytes.Slice.ProxRun.fits_tensors f n h v hv).2

theorem send_order (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed)
    (i : Nat) (row : Row) (h : Send.form codes s o seed i = some row) : OrderRow row :=
  OnBytes.Slice.ProxRun.orderRow_of_plain (OnBytes.Slice.plainRow_form codes s o seed i row h)

theorem orderRow_addForm {r : Row} (hr : OrderRow r) (o : Nat) {f : Form}
    (hf : OrderForm f) : OrderRow (r.addForm o f) := by
  refine ⟨hr.1, ?_⟩
  intro x hx
  change x ∈ (r.forms.push ⟨o, f⟩).toList at hx
  rw [Array.toList_push, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hr.2 x hx
  · rw [List.mem_singleton.mp hx]; exact hf

theorem orderRow_addUnit {r : Row} (hr : OrderRow r) (o : Nat) (p : Part)
    (i : Nat) (x : E) : OrderRow (r.addUnit o p i x) := hr

theorem orderRow_addRun {r : Row} (hr : OrderRow r) (o : Nat) (p : Part)
    (first step : Nat) (c : Coeffs) : OrderRow (r.addRun o p first step c) := hr

theorem orderRow_empty : OrderRow ({} : Row) :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem switchLift_order {f : Form} (hf : OrderForm f) (vars : Nat) (cut : RowCut)
    (rb tb : Nat) : OrderForm (switchLift f vars cut rb tb) :=
  orderForm_insertChoice (orderForm_insertChoice hf _ _ _) _ _ _

theorem switchAddRestE_order {r : Row} (hr : OrderRow r) (g : Nat) (p : Part)
    (pieces : List SwitchPiece) (coeff : Array E) :
    OrderRow (switchAddRestE r g p pieces coeff) := by
  induction pieces generalizing r with
  | nil => exact hr
  | cons piece pieces ih => exact ih hr

theorem switchAddRestF_order {r : Row} (hr : OrderRow r) (g : Nat) (p : Part)
    (pieces : List SwitchPiece) (coeff : Array F) :
    OrderRow (switchAddRestF r g p pieces coeff) := by
  induction pieces generalizing r with
  | nil => exact hr
  | cons piece pieces ih => exact ih hr

theorem addKept_order (W : SwitchFrame) (k : KeptPlace) {r : Row} (hr : OrderRow r)
    {f : Form} (hf : OrderForm f) : OrderRow (W.addKept r k f) := by
  unfold SwitchFrame.addKept switchAddKept
  generalize k.pad.zipIdx = ps
  have hh := orderRow_addForm hr k.anew hf
  generalize r.addForm k.anew f = initial at *
  induction ps generalizing initial with
  | nil => exact hh
  | cons p ps ih => exact ih _ hh

theorem swCarried_order (W : SwitchFrame) (old : SingleRows) (hc : OrderForm old.c)
    (hk : ∀ k ∈ old.kept.toList, OrderForm k.c) (r : Row)
    (h : Own.swCarried W old = some r) : OrderRow r := by
  unfold Own.swCarried at h
  simp only [← Array.foldlM_toList] at h
  obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp h
  have hinit := orderRow_addForm orderRow_empty W.g
    (switchLift_order hc W.code.logEll W.mainCut W.rowBits W.tableBits)
  have hbOrder : OrderRow b := First.Shape.foldlM_keeps OrderRow _ _ _ _
    (fun k hmem acc acc' hacc hstep => by
      obtain ⟨place, _, he⟩ := Option.bind_eq_some_iff.mp hstep
      cases he
      exact addKept_order W place hacc (hk k hmem)) hinit hb
  cases he
  change OrderRow ((List.range old.masks).foldl _ b)
  clear h hb
  generalize List.range old.masks = indices
  induction indices generalizing b with
  | nil => exact hbOrder
  | cons j indices ih =>
    exact ih _ (switchAddRestE_order hbOrder _ _ _ _)

theorem swFormOn_order (o : Nat) (row : Row) (hr : OrderRow row) (f : Form)
    (h : Own.swFormOn o row = some f) : OrderForm f := by
  unfold Own.swFormOn at h
  split at h
  · cases h
    have ha : OrderForm (row.terms.foldl (fun c t => c.add t.v) {}) := by
      rw [← Array.foldl_toList]
      have aux : ∀ (ts : List Term) (c : Form),
          (∀ t ∈ ts, t.v.InOrder) → OrderForm c →
          OrderForm (ts.foldl (fun c t => c.add t.v) c) := by
        intro ts
        induction ts with
        | nil => intro c _ hc; exact hc
        | cons t ts ih =>
          intro c ht hc
          exact ih _ (fun t ht' => ht t (List.mem_cons_of_mem _ ht'))
            (OnBytes.Slice.ProxRun.orderForm_add hc (ht t List.mem_cons_self))
      exact aux _ _ hr.1 orderForm_empty
    have hb : ∀ (us : List Single) (c : Form), OrderForm c →
        OrderForm (us.foldl (fun c u => c.addEntry u.index u.coeff) c) := by
      intro us
      induction us with
      | nil => intro c hc; exact hc
      | cons u us ih => intro c hc; exact ih _ hc
    have hd : ∀ (ws : List Run) (c : Form), OrderForm c →
        OrderForm (ws.foldl (fun c r => (List.range r.coeffs.size).foldl
          (fun c j => c.addEntry (r.first + r.step * j) (r.coeffs.get j)) c) c) := by
      intro ws
      induction ws with
      | nil => intro c hc; exact hc
      | cons w ws ih =>
        intro c hc
        apply ih
        dsimp only
        generalize List.range w.coeffs.size = indices
        induction indices generalizing c with
        | nil => exact hc
        | cons i indices ih => exact ih _ hc
    have hf : ∀ (fs : List MainForm) (c : Form),
        (∀ f ∈ fs, OrderForm f.c) → OrderForm c →
        OrderForm (fs.foldl (fun c f => c.plus f.c) c) := by
      intro fs
      induction fs with
      | nil => intro c _ hc; exact hc
      | cons f fs ih =>
        intro c hfs hc
        apply ih _ (fun f hf => hfs f (List.mem_cons_of_mem _ hf))
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact hfs f List.mem_cons_self v hv
        · exact hc v hv
    simp only [← Array.foldl_toList]
    rw [← Array.foldl_toList] at ha
    exact hf _ _ hr.2 (hd _ _ (hb _ _ ha))
  · cases h

theorem door_blocks_order (blocks : List OnBytes.Params.LaidBlock) (rb pb : Nat)
    (onI onC : IndexWeights) (sc : E) (f : Form)
    (h : K9.blocksForm blocks rb pb onI onC sc = .ok f) : OrderForm f :=
  order_of_formFits (K9.Shape.blocksForm_gives blocks rb pb onI onC sc f h)

theorem door_terms_order (layout : OnBytes.Params.ReqLayout) (frame : ReqFrame)
    (S : Statement) (terms : List ReqTerm) (row row' : Row) (ho : OrderRow row)
    (h : K9.termsRow layout frame S terms row = .ok row') : OrderRow row' := by
  induction terms generalizing row with
  | nil => cases h; exact ho
  | cons t terms ih =>
    unfold K9.termsRow at h
    simp only [K9.Shape.ans_bind, K9.Shape.there_ok] at h
    obtain ⟨a, _, o, _, c, hc, h⟩ := h
    exact ih _ (orderRow_addForm ho o (door_blocks_order _ _ _ _ _ _ _ hc)) h

theorem door_asRow_order {X : Type} (R : ReqRows) (frame : ReqFrame) (q : K9.Equation)
    (d : K9.St X) (out : Row × K9.St X) (h : K9.asRow R frame q d = .ok out) :
    OrderRow out.1 := by
  obtain ⟨row, hr, hc⟩ := (K9.Shape.asRow_iff _ _ _ _ _).mp h
  have ho := door_terms_order R.layout frame d.st q.terms.toList {} row orderRow_empty hr
  rcases hc with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact ho

theorem product_order (f : List F) (x : E) :
    OrderForm (Form.ofTensor (Tensor.product f x)) := by
  intro t ht
  rw [List.mem_singleton.mp ht]
  exact OnBytes.Slice.ProxRun.inOrder_of_plain rfl

/-- All generator rows are in order at arbitrary symbols and positions, including
kept members and either representation of a mask's generator row. -/
theorem switchGenerators_order (W : SwitchFrame) (old : SingleRows) (x : Nat)
    (symbols : Nat → E) : ∀ r ∈ switchGenerators W old x symbols, OrderRow r := by
  have hmsg := product_order ((generatorAt W.code x).f.take W.code.logEll)
    (ofF (generatorAt W.code x).messageScale)
  have hmain := switchAddRestF_order
    (orderRow_addForm orderRow_empty W.g
      (switchLift_order hmsg W.code.logEll W.mainCut W.rowBits W.tableBits))
    W.g W.restPart W.mainTail (generatorTail W.code x)
  have hk : ∀ (ks : List KeptPlace) (a : List Row × Nat),
      (∀ r ∈ a.1, OrderRow r) →
      ∀ r ∈ (ks.foldl (fun (s : List Row × Nat) k =>
        (List.range k.rows).foldl (fun (s : List Row × Nat) b =>
          (({ switchAddRestF (W.addKept {} k
            ((Form.ofTensor (Tensor.product ((generatorAt W.code x).f.take W.code.logEll)
              (ofF (generatorAt W.code x).messageScale))).insertChoice 0 k.rowBits b))
            W.g W.restPart (W.keptTail.getD s.2 []) (generatorTail W.code x)
            with kind := .generator, target := symbols (1 + s.2) } : Row) :: s.1,
              s.2 + 1)) s) a).1, OrderRow r := by
    intro ks
    induction ks with
    | nil => intro a ha; exact ha
    | cons k ks ih =>
      intro a ha
      apply ih
      dsimp only
      generalize List.range k.rows = indices
      induction indices generalizing a with
      | nil => exact ha
      | cons b indices ihb =>
        apply ihb
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact switchAddRestF_order
            (addKept_order W k orderRow_empty
              (orderForm_insertChoice hmsg 0 k.rowBits b)) _ _ _ _
        · exact ha r hr
  unfold switchGenerators
  dsimp only
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hmain
  · rcases List.mem_append.mp hr with hr | hr
    · exact hk W.kept ([], 0) (fun _ h => (nomatch h)) r (List.mem_reverse.mp hr)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
      apply switchAddRestF_order
      cases W.box.getD j none with
      | none => exact switchAddRestF_order orderRow_empty _ _ _ _
      | some box =>
        constructor
        · intro t ht
          rw [List.mem_singleton.mp ht]
          exact OnBytes.Slice.ProxRun.inOrder_insertChoice
            (OnBytes.Slice.ProxRun.inOrder_insertChoice
              (OnBytes.Slice.ProxRun.inOrder_of_plain rfl) _ _ _) _ _ _
        · intro f hf; cases hf

/-- No new order premise is needed for kept sample rows: use their producer's
stored invariant, pass it through swFormOn, and carry the resulting form. -/
theorem swOldSamples_order (S : Statement) (W : SwitchFrame)
    (hs : ∀ o ∈ S.oracles.toList, ∀ r ∈ o.sampleRows.toList, OrderRow r)
    (rows : List Row) (h : Own.swOldSamples S W = some rows) :
    ∀ r ∈ rows, OrderRow r := by
  unfold Own.swOldSamples at h
  obtain ⟨lists, hlists, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  have hall := (mapM_all _ _ _ hlists).2
  intro r hr
  obtain ⟨rs, hrs, hr⟩ := List.mem_flatten.mp hr
  obtain ⟨k, _, hk⟩ := hall rs hrs
  obtain ⟨sample, hsample, hm⟩ := (mapM_all _ _ _ hk).2 r hr
  obtain ⟨c, hc, he⟩ := Option.bind_eq_some_iff.mp hm
  cases he
  apply addKept_order W k orderRow_empty
  apply swFormOn_order k.old sample _ c hc
  cases ho : S.oracles[k.old]? with
  | none =>
    have hn : S.oracles.getD k.old default = default := by
      rw [Array.getD_eq_getD_getElem?, ho]; rfl
    rw [hn] at hsample
    cases hsample
  | some o =>
    have he : S.oracles.getD k.old default = o := by
      rw [Array.getD_eq_getD_getElem?, ho]; rfl
    rw [he] at hsample
    exact hs o (Array.mem_toList_iff.mpr (Array.mem_of_getElem? ho)) sample hsample

theorem swRows_order (S : Statement) (old : SingleRows) (T : SwitchTarget) (g : Nat)
    (anew : Array Nat) (pos : Positions) (y : Array E) (rows : List Row)
    (hc : OrderForm old.c) (hk : ∀ k ∈ old.kept.toList, OrderForm k.c)
    (hs : ∀ o ∈ S.oracles.toList, ∀ r ∈ o.sampleRows.toList, OrderRow r)
    (h : Own.swRows S old T g anew pos y = some rows) : ∀ r ∈ rows, OrderRow r := by
  unfold Own.swRows at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨W, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨carried, hcarried, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨samples, hsamples, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gens, hgens, he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact swCarried_order W old hc hk _ hcarried
  · rcases List.mem_append.mp hr with hr | hr
    · exact swOldSamples_order S W hs samples hsamples r hr
    · obtain ⟨rs, hrs, hr⟩ := List.mem_flatten.mp hr
      obtain ⟨x, _, hx⟩ := (mapM_all _ _ _ hgens).2 rs hrs
      obtain ⟨i, _, he⟩ := Option.bind_eq_some_iff.mp hx
      cases he
      exact switchGenerators_order W old x _ r hr

end FlashVerify.Lane.Prox.K12Shape
