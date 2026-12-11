import FlashVerify.Lane.Prox.K12NormalizedView

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 1000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes VerifiableInference.Desc

noncomputable section

theorem addTensor_view {f f' : Form} (h : SameDeltaValue f f') (v : Tensor) :
    SameDeltaValue (f.add v) (f'.add v) := by
  intro j
  rw [Form.entry_add Model.Reading.gl, Form.entry_add Model.Reading.gl, h j]

theorem addEntry_view {f f' : Form} (h : SameDeltaValue f f') (i : Nat) (c : E) :
    SameDeltaValue (f.addEntry i c) (f'.addEntry i c) := by
  intro j
  rw [Form.entry_addEntry Model.Reading.gl, Form.entry_addEntry Model.Reading.gl, h j]

theorem list_modify_obs_two {α β : Type} (obs : α → β) (f g : α → α)
    (hf : ∀ x y, obs x = obs y → obs (f x) = obs (g y))
    {xs ys : List α} (h : xs.map obs = ys.map obs) (i : Nat) :
    (xs.modify i f).map obs = (ys.modify i g).map obs := by
  induction xs generalizing ys i with
  | nil => cases ys with
    | nil => simp only [List.modify_nil, List.map_nil]
    | cons y ys => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases i with
      | zero =>
        simp only [List.modify_zero_cons, List.map_cons, List.cons.injEq]
        exact ⟨hf x y h.1, h.2⟩
      | succ i =>
        simp only [List.modify_succ_cons, List.map_cons, List.cons.injEq]
        exact ⟨h.1, ih h.2 i⟩

theorem list_filter_obs {α β : Type} (obs : α → β) (p : α → Bool)
    (hp : ∀ x y, obs x = obs y → p x = p y)
    {xs ys : List α} (h : xs.map obs = ys.map obs) :
    (xs.filter p).map obs = (ys.filter p).map obs := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.filter_cons, hp x y h.1]
      split
      · simp only [List.map_cons, h.1, ih h.2]
      · exact ih h.2

theorem onKept_view {ks ks' : Array KeptForm}
    (h : ks.toList.map keptObs = ks'.toList.map keptObs) (o : Nat)
    (f g : Form → Form)
    (hf : ∀ a b, SameDeltaValue a b → SameDeltaValue (f a) (g b)) :
    (onKept ks o f).toList.map keptObs = (onKept ks' o g).toList.map keptObs := by
  have ha : ks.map keptObs = ks'.map keptObs := Array.toList_inj.mp (by simpa using h)
  have hi := congrArg (fun a => a.findIdx? (fun z => z.1 == o)) ha
  simp only [Array.findIdx?_map, Function.comp_def, keptObs] at hi
  unfold onKept
  rw [hi]
  cases hj : ks'.findIdx? (·.oracle == o) with
  | none =>
    have hbef := list_filter_obs keptObs (fun k => k.oracle < o)
      (fun x y he => congrArg (fun a => decide (a < o)) (congrArg Prod.fst he)) h
    have haft := list_filter_obs keptObs (fun k => o < k.oracle)
      (fun x y he => congrArg (fun a => decide (o < a)) (congrArg Prod.fst he)) h
    have he : formObs (f {}) = formObs (g {}) :=
      (formObs_eq_iff _ _).mpr (hf {} {} (fun _ => rfl))
    simp only [Array.toList_append, Array.toList_filter, List.map_append]
    change (ks.toList.filter (fun k => k.oracle < o)).map keptObs ++ [(o, formObs (f {}))] ++
      (ks.toList.filter (fun k => o < k.oracle)).map keptObs =
      (ks'.toList.filter (fun k => k.oracle < o)).map keptObs ++ [(o, formObs (g {}))] ++
      (ks'.toList.filter (fun k => o < k.oracle)).map keptObs
    rw [he]
    rw [hbef, haft]
  | some i =>
    simp only [Array.toList_modify]
    apply list_modify_obs_two keptObs _ _ ?_ h i
    intro x y he
    have ho : x.oracle = y.oracle := congrArg Prod.fst he
    exact Prod.ext ho
      ((formObs_eq_iff _ _).mpr (hf x.c y.c
        ((formObs_eq_iff _ _).mp (congrArg Prod.snd he))))

theorem rowBits_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (o : Nat) (p : Part) : S.rowBits o p = S'.rowBits o p := by
  have hshape := congrArg (fun s => s.oracles[o]?.map (·.shape)) hS
  simp only [frontStatement, Array.getElem?_map, Option.map_map, Function.comp_def] at hshape
  cases hx : S.oracles[o]? <;> cases hy : S'.oracles[o]? <;>
    simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq] at hshape
  · simp only [Statement.rowBits, hx, hy]
  · cases hshape
  · cases hshape
  · simpa only [Statement.rowBits, hx, hy] using
      congrArg (fun sh => ceilLog2 (sh.rows p)) hshape

theorem entryInto_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (L : GroupLayout) (x : E) {acc acc' : GroupRow} (ha : claimObs acc = claimObs acc')
    (o : Nat) (part : Part) (index : Nat) (coeff : E) :
    (Own.entryInto S L x acc o part index coeff).map claimObs =
      (Own.entryInto S' L x acc' o part index coeff).map claimObs := by
  have har := claimObs_iff.mp ha
  have hd := har.2.1
  unfold Own.entryInto
  rw [rowBits_view hS]
  cases L.members.idxOf? o with
  | none => rfl
  | some i =>
    dsimp only
    cases part with
    | mask =>
      dsimp only
      cases L.maskFirst.getD i none with
      | none => rfl
      | some first =>
        dsimp only
        rw [hd]
        split
        · simp only [Option.map_some, Option.some.injEq]
          exact claimObs_iff.mpr ⟨har.1, rfl, har.2.2.1, har.2.2.2.1, har.2.2.2.2⟩
        · rfl
    | main =>
      dsimp only
      split
      · simp only [Option.map_some, Option.some.injEq]
        apply claimObs_iff.mpr
        refine ⟨har.1, hd, har.2.2.1, har.2.2.2.1, ?_⟩
        exact onKept_view har.2.2.2.2 o _ _ (fun _ _ h => addEntry_view h _ _)
      · cases L.mainFirst.getD i none with
        | none => rfl
        | some first =>
          simp only [Option.map_some, Option.some.injEq]
          exact claimObs_iff.mpr ⟨har.1, hd, har.2.2.1,
            addEntry_view har.2.2.2.1 _ _, har.2.2.2.2⟩

theorem termInto_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (L : GroupLayout) (x : E) {acc acc' : GroupRow} (ha : claimObs acc = claimObs acc')
    (t : Term) :
    (Own.termInto S L x acc t).map claimObs =
      (Own.termInto S' L x acc' t).map claimObs := by
  have har := claimObs_iff.mp ha
  have hd := har.2.1
  unfold Own.termInto
  rw [rowBits_view hS]
  cases L.members.idxOf? t.oracle with
  | none => rfl
  | some i =>
    dsimp only
    cases t.part with
    | mask =>
      dsimp only
      cases L.maskFirst.getD i none with
      | none => rfl
      | some first =>
        dsimp only
        split
        · rfl
        · change some (claimObs _) = some (claimObs _)
          apply congrArg some
          apply claimObs_iff.mpr
          refine ⟨har.1, ?_, har.2.2.1, har.2.2.2.1, har.2.2.2.2⟩
          dsimp only
          rw [hd]
    | main =>
      dsimp only
      split
      · simp only [Option.map_some, Option.some.injEq]
        apply claimObs_iff.mpr
        refine ⟨har.1, hd, har.2.2.1, har.2.2.2.1, ?_⟩
        exact onKept_view har.2.2.2.2 t.oracle _ _ (fun _ _ h => addTensor_view h _)
      · cases L.mainFirst.getD i none with
        | none => rfl
        | some first =>
          dsimp only
          split
          · rfl
          · simp only [Option.map_some, Option.some.injEq]
            exact claimObs_iff.mpr ⟨har.1, hd, har.2.2.1,
              addTensor_view har.2.2.2.1 _, har.2.2.2.2⟩

theorem addForm_view {a a' b b' : Form}
    (ha : SameDeltaValue a a') (hb : SameDeltaValue b b') (x : E) :
    SameDeltaValue (a.addForm b x) (a'.addForm b' x) := by
  intro j
  rw [Form.addForm, Form.addForm, Form.entry_plus Model.Reading.gl,
    Form.entry_plus Model.Reading.gl, Form.entry_scale Model.Reading.gl,
    Form.entry_scale Model.Reading.gl, ha j, hb j]

theorem formInto_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (L : GroupLayout) (x : E) {acc acc' : GroupRow} (ha : claimObs acc = claimObs acc')
    {f f' : MainForm} (hf : mainObs f = mainObs f')
    (hb : K12Shape.FormOk (S.tableBits f.oracle .main) (K12Shape.shape f.c))
    (hb' : K12Shape.FormOk (S'.tableBits f'.oracle .main) (K12Shape.shape f'.c)) :
    (Own.formInto S L x acc f).map claimObs =
      (Own.formInto S' L x acc' f').map claimObs := by
  have har := claimObs_iff.mp ha
  have hor : f.oracle = f'.oracle := congrArg Prod.fst hf
  have hv : SameDeltaValue f.c f'.c := congrFun (congrArg Prod.snd hf)
  have hdim : ∀ v ∈ f.c.tensors, S.rowBits f.oracle .main ≤ v.vars := by
    intro v h
    have hd := (hb.tensors (First.Shape.tensorSh v) (List.mem_map.mpr ⟨v, h, rfl⟩)).dimension
    change v.vars = S.tableBits f.oracle .main at hd
    rw [hd]
    exact Nat.le_add_right _ _
  have hdim' : ∀ v ∈ f'.c.tensors, S.rowBits f'.oracle .main ≤ v.vars := by
    intro v h
    have hd := (hb'.tensors (First.Shape.tensorSh v) (List.mem_map.mpr ⟨v, h, rfl⟩)).dimension
    change v.vars = S'.tableBits f'.oracle .main at hd
    rw [hd, rowBits_view hS]
    exact Nat.le_add_right _ _
  unfold Own.formInto
  rw [hor, ← rowBits_view hS]
  cases L.members.idxOf? f'.oracle with
  | none => rfl
  | some i =>
    dsimp only
    split
    · simp only [Option.map_some, Option.some.injEq]
      apply claimObs_iff.mpr
      refine ⟨har.1, har.2.1, har.2.2.1, har.2.2.2.1, ?_⟩
      exact onKept_view har.2.2.2.2 f'.oracle _ _ (fun _ _ h => addForm_view h hv x)
    · cases L.mainFirst.getD i none with
      | none => rfl
      | some first =>
        dsimp only
        split
        · rfl
        · simp only [Option.map_some, Option.some.injEq]
          apply claimObs_iff.mpr
          refine ⟨har.1, har.2.1, har.2.2.1, ?_, har.2.2.2.2⟩
          apply addForm_view har.2.2.2.1
          intro j
          rw [Form.entry_insertChoice Model.Reading.gl f.c _ _ _ j (by simpa only [hor] using hdim),
            Form.entry_insertChoice Model.Reading.gl f'.c _ _ _ j hdim', hv]

theorem foldlM_view {α β γ : Type} (obs : β → γ) {R : α → α → Prop}
    {xs ys : List α} (hxs : List.Forall₂ R xs ys) (f g : β → α → Option β)
    (hf : ∀ x ∈ xs, ∀ y ∈ ys, R x y → ∀ a b, obs a = obs b →
      (f a x).map obs = (g b y).map obs) {a b : β} (ha : obs a = obs b) :
    (xs.foldlM f a).map obs = (ys.foldlM g b).map obs := by
  induction hxs generalizing a b with
  | nil => exact congrArg some ha
  | @cons x y xs ys hxy hxs ih =>
    have hh := hf x (List.mem_cons_self ..) y (List.mem_cons_self ..) hxy a b ha
    have ht := fun u hu v hv hr a b hab =>
      hf u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem y hv) hr a b hab
    simp only [List.foldlM_cons]
    cases h1 : f a x with
    | none =>
      cases h2 : g b y with
      | none => rfl
      | some b1 => simp only [h1, h2, Option.map_none, Option.map_some] at hh; cases hh
    | some a1 =>
      cases h2 : g b y with
      | none => simp only [h1, h2, Option.map_none, Option.map_some] at hh; cases hh
      | some b1 =>
        simp only [h1, h2, Option.map_some, Option.some.injEq] at hh
        exact ih ht hh

theorem foldlM_view_same {α β γ : Type} (obs : β → γ) (xs : List α)
    (f g : β → α → Option β)
    (hf : ∀ x ∈ xs, ∀ a b, obs a = obs b → (f a x).map obs = (g b x).map obs)
    {a b : β} (ha : obs a = obs b) :
    (xs.foldlM f a).map obs = (xs.foldlM g b).map obs := by
  have hr : List.Forall₂ Eq xs xs := by
    clear hf
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons rfl ih
  exact foldlM_view obs hr f g (fun x hx y _ hxy => hxy ▸ hf x hx) ha

theorem runInto_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (L : GroupLayout) (x : E) {acc acc' : GroupRow} (ha : claimObs acc = claimObs acc')
    (w : Run) :
    (Own.runInto S L x acc w).map claimObs =
      (Own.runInto S' L x acc' w).map claimObs := by
  unfold Own.runInto
  exact foldlM_view_same claimObs (List.range w.coeffs.size) _ _
    (fun j _ _ _ h => entryInto_view hS L x h w.oracle w.part
      (w.first + w.step * j) (w.coeffs.get j)) ha

theorem ready_view {acc acc' : GroupRow} (h : claimObs acc = claimObs acc')
    (L : GroupLayout) : claimObs (acc.ready L) = claimObs (acc'.ready L) := by
  have hr := claimObs_iff.mp h
  unfold GroupRow.ready
  rw [hr.2.1]
  split
  · exact claimObs_iff.mpr ⟨hr.1, rfl, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
  · exact h

theorem option_bind_view {α β γ δ ε ζ : Type}
    (obs : α → γ) (obs' : β → γ) (out : δ → ζ) (out' : ε → ζ)
    {a : Option α} {b : Option β} (h : a.map obs = b.map obs')
    (f : α → Option δ) (g : β → Option ε)
    (hf : ∀ x y, obs x = obs' y → (f x).map out = (g y).map out') :
    (a.bind f).map out = (b.bind g).map out' := by
  cases a with
  | none => cases b with
    | none => rfl
    | some b => cases h
  | some a => cases b with
    | none => cases h
    | some b => exact hf a b (Option.some.inj h)

/-- The complete row maker: all four source arrays, including differing forms.
Only source envelopes are required; the accumulator observation is value-only. -/
theorem rowInto_view_of_forms {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (L : GroupLayout) (x : E) {acc acc' : GroupRow} (ha : claimObs acc = claimObs acc')
    {r r' : Row} (hr : rowObs r = rowObs r')
    (hforms : ∀ f ∈ r.forms.toList, ∀ f' ∈ r'.forms.toList,
      mainObs f = mainObs f' → ∀ a b, claimObs a = claimObs b →
        (Own.formInto S L x a f).map claimObs = (Own.formInto S' L x b f').map claimObs) :
    (Own.rowInto S L r x acc).map claimObs =
      (Own.rowInto S' L r' x acc').map claimObs := by
  have hm := congrArg Prod.fst hr
  have ht := congrArg Row.terms hm
  have hu := congrArg Row.units hm
  have hw := congrArg Row.runs hm
  have htarget := congrArg Row.target hm
  dsimp only [rowObs] at ht hu hw htarget
  unfold Own.rowInto
  simp only [← Array.foldlM_toList]
  have h1 : (r.terms.toList.foldlM (Own.termInto S L x) (acc.ready L)).map claimObs =
      (r'.terms.toList.foldlM (Own.termInto S' L x) (acc'.ready L)).map claimObs := by
    rw [ht]
    exact foldlM_view_same claimObs _ _ _
      (fun t _ _ _ h => termInto_view hS L x h t) (ready_view ha L)
  apply option_bind_view claimObs claimObs claimObs claimObs h1
  intro a b hab
  have h2 : (r.units.toList.foldlM (fun a u =>
      Own.entryInto S L x a u.oracle u.part u.index u.coeff) a).map claimObs =
      (r'.units.toList.foldlM (fun a u =>
      Own.entryInto S' L x a u.oracle u.part u.index u.coeff) b).map claimObs := by
    rw [hu]
    exact foldlM_view_same claimObs _ _ _
      (fun u _ _ _ h => entryInto_view hS L x h u.oracle u.part u.index u.coeff) hab
  apply option_bind_view claimObs claimObs claimObs claimObs h2
  intro a b hab
  have h3 : (r.runs.toList.foldlM (Own.runInto S L x) a).map claimObs =
      (r'.runs.toList.foldlM (Own.runInto S' L x) b).map claimObs := by
    rw [hw]
    exact foldlM_view_same claimObs _ _ _
      (fun w _ _ _ h => runInto_view hS L x h w) hab
  apply option_bind_view claimObs claimObs claimObs claimObs h3
  intro a b hab
  have h4 : (r.forms.toList.foldlM (Own.formInto S L x) a).map claimObs =
      (r'.forms.toList.foldlM (Own.formInto S' L x) b).map claimObs := by
    apply foldlM_view claimObs
      (list_rel_of_map_eq mainObs mainObs (fun f f' => mainObs f = mainObs f')
        (congrArg Prod.snd hr) (fun _ _ _ _ he => he)) _ _ ?_ hab
    intro f hf f' hf' he a b hab
    exact hforms f hf f' hf' he a b hab
  apply option_bind_view claimObs claimObs claimObs claimObs h4
  intro a b hab
  apply congrArg some
  have hh := claimObs_iff.mp hab
  exact claimObs_iff.mpr ⟨hh.1, hh.2.1, by rw [htarget, hh.2.2.1],
    hh.2.2.2.1, hh.2.2.2.2⟩

theorem rowInto_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (L : GroupLayout) (x : E) {acc acc' : GroupRow} (ha : claimObs acc = claimObs acc')
    {r r' : Row} (hr : rowObs r = rowObs r')
    (hs : RowShape S r) (hs' : RowShape S' r') :
    (Own.rowInto S L r x acc).map claimObs =
      (Own.rowInto S' L r' x acc').map claimObs :=
  rowInto_view_of_forms hS L x ha hr
    (fun f hf f' hf' he _ _ hab => formInto_view hS L x hab he (hs f hf) (hs' f' hf'))

/-- Identical written rows need no envelope: their forms are inserted identically. -/
theorem formInto_same_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (L : GroupLayout) (x : E) {acc acc' : GroupRow} (ha : claimObs acc = claimObs acc')
    (f : MainForm) :
    (Own.formInto S L x acc f).map claimObs =
      (Own.formInto S' L x acc' f).map claimObs := by
  have har := claimObs_iff.mp ha
  unfold Own.formInto
  rw [← rowBits_view hS]
  cases L.members.idxOf? f.oracle with
  | none => rfl
  | some i =>
    dsimp only
    split
    · simp only [Option.map_some, Option.some.injEq]
      exact claimObs_iff.mpr ⟨har.1, har.2.1, har.2.2.1, har.2.2.2.1,
        onKept_view har.2.2.2.2 f.oracle _ _
          (fun _ _ h => addForm_view h (fun _ => rfl) x)⟩
    · cases L.mainFirst.getD i none with
      | none => rfl
      | some first =>
        dsimp only
        split
        · rfl
        · exact congrArg some (claimObs_iff.mpr ⟨har.1, har.2.1, har.2.2.1,
            addForm_view har.2.2.2.1 (fun _ => rfl) x, har.2.2.2.2⟩)

theorem rowInto_same_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (L : GroupLayout) (x : E) {acc acc' : GroupRow} (ha : claimObs acc = claimObs acc')
    (r : Row) :
    (Own.rowInto S L r x acc).map claimObs =
      (Own.rowInto S' L r x acc').map claimObs := by
  unfold Own.rowInto
  simp only [← Array.foldlM_toList]
  have h1 : (r.terms.toList.foldlM (Own.termInto S L x) (acc.ready L)).map claimObs =
      (r.terms.toList.foldlM (Own.termInto S' L x) (acc'.ready L)).map claimObs := by
    exact foldlM_view_same claimObs _ _ _
      (fun t _ _ _ h => termInto_view hS L x h t) (ready_view ha L)
  apply option_bind_view claimObs claimObs claimObs claimObs h1
  intro a b hab
  have h2 : (r.units.toList.foldlM (fun a u =>
      Own.entryInto S L x a u.oracle u.part u.index u.coeff) a).map claimObs =
      (r.units.toList.foldlM (fun a u =>
      Own.entryInto S' L x a u.oracle u.part u.index u.coeff) b).map claimObs := by
    exact foldlM_view_same claimObs _ _ _
      (fun u _ _ _ h => entryInto_view hS L x h u.oracle u.part u.index u.coeff) hab
  apply option_bind_view claimObs claimObs claimObs claimObs h2
  intro a b hab
  have h3 : (r.runs.toList.foldlM (Own.runInto S L x) a).map claimObs =
      (r.runs.toList.foldlM (Own.runInto S' L x) b).map claimObs := by
    exact foldlM_view_same claimObs _ _ _
      (fun w _ _ _ h => runInto_view hS L x h w) hab
  apply option_bind_view claimObs claimObs claimObs claimObs h3
  intro a b hab
  have h4 : (r.forms.toList.foldlM (Own.formInto S L x) a).map claimObs =
      (r.forms.toList.foldlM (Own.formInto S' L x) b).map claimObs := by
    exact foldlM_view_same claimObs _ _ _
      (fun f _ _ _ hab => formInto_same_view hS L x hab f) hab
  apply option_bind_view claimObs claimObs claimObs claimObs h4
  intro a b hab
  apply congrArg some
  have hh := claimObs_iff.mp hab
  exact claimObs_iff.mpr ⟨hh.1, hh.2.1, by rw [hh.2.2.1],
    hh.2.2.2.1, hh.2.2.2.2⟩

def batchObs (s : GroupRow × Row × E) := (claimObs s.1, s.2.1, s.2.2)

/-- One actual batch fold step, named to keep higher-order unification local. -/
def batchStep (S : Statement) (L : GroupLayout) (x : E)
    (s : GroupRow × Row × E) (r : Row) : Option (GroupRow × Row × E) := do
  let structured : Row := { r with units := #[], runs := #[] }
  let acc ← Own.rowInto S L structured s.2.2 s.1
  let written : Row := { units := r.units, runs := r.runs }
  pure (acc, s.2.1.addScaled written s.2.2, mulE s.2.2 x)

theorem batchStep_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (L : GroupLayout) (x : E) {r r' : Row} (he : rowObs r = rowObs r')
    (hs : RowShape S r) (hs' : RowShape S' r')
    {a b : GroupRow × Row × E} (hab : batchObs a = batchObs b) :
    (batchStep S L x a r).map batchObs = (batchStep S' L x b r').map batchObs := by
  rcases a with ⟨a, written, power⟩
  rcases b with ⟨b, written', power'⟩
  have hwrite : written = written' := congrArg (fun s => s.2.1) hab
  have hpower : power = power' := congrArg (fun s => s.2.2) hab
  subst written'
  subst power'
  have hc : claimObs a = claimObs b := congrArg Prod.fst hab
  have hm : { r with forms := #[] } = { r' with forms := #[] } := congrArg Prod.fst he
  have hu := congrArg Row.units hm
  have hruns := congrArg Row.runs hm
  change r.units = r'.units at hu
  change r.runs = r'.runs at hruns
  have ht : rowObs { r with units := #[], runs := #[] } =
      rowObs { r' with units := #[], runs := #[] } := by
    exact Prod.ext (congrArg (fun r => { r with units := #[], runs := #[] }) hm)
      (show r.forms.toList.map mainObs = r'.forms.toList.map mainObs from
        congrArg Prod.snd he)
  have hh := rowInto_view hS L power hc ht hs hs'
  unfold batchStep
  apply option_bind_view claimObs claimObs batchObs batchObs hh
    (fun acc => some (acc, written.addScaled { units := r.units, runs := r.runs } power,
      mulE power x))
    (fun acc => some (acc, written.addScaled { units := r'.units, runs := r'.runs } power,
      mulE power x))
  intro u v huv
  apply congrArg some
  change (claimObs u, written.addScaled _ power, mulE power x) =
    (claimObs v, written.addScaled _ power, mulE power x)
  exact Prod.ext huv (Prod.ext (by rw [hu, hruns]) rfl)

/-- Complete Own.batch congruence, including its Horner accumulator and final
unit/run compression pass. Refusals match as well as successful observations. -/
theorem batch_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (g : Nat) (L : GroupLayout) (x : E) {rows rows' : Array Row}
    (hr : rows.toList.map rowObs = rows'.toList.map rowObs)
    (hs : ∀ r ∈ rows.toList, RowShape S r)
    (hs' : ∀ r ∈ rows'.toList, RowShape S' r) :
    (Own.batch S g ⟨L, rows⟩ x).map claimObs =
      (Own.batch S' g ⟨L, rows'⟩ x).map claimObs := by
  let start : GroupRow × Row × E := ({ group := g }, {}, oneE)
  have hrows : List.Forall₂ (fun r r' => rowObs r = rowObs r') rows.toList rows'.toList :=
    list_rel_of_map_eq rowObs rowObs _ hr (fun _ _ _ _ he => he)
  have hfold := foldlM_view batchObs hrows (batchStep S L x) (batchStep S' L x)
    (fun r hr r' hr' he a b hab => batchStep_view hS L x he (hs r hr) (hs' r' hr') hab)
    (a := start) (b := start) rfl
  unfold Own.batch
  simp only [← Array.foldlM_toList]
  change ((rows.toList.foldlM (batchStep S L x) start).bind
      (fun s => Own.rowInto S L s.2.1 oneE s.1)).map claimObs =
    ((rows'.toList.foldlM (batchStep S' L x) start).bind
      (fun s => Own.rowInto S' L s.2.1 oneE s.1)).map claimObs
  apply option_bind_view batchObs batchObs claimObs claimObs hfold
    (fun s => Own.rowInto S L s.2.1 oneE s.1)
    (fun s => Own.rowInto S' L s.2.1 oneE s.1)
  intro a b hab
  have hc : claimObs a.1 = claimObs b.1 := congrArg Prod.fst hab
  have hw : a.2.1 = b.2.1 := congrArg (fun s => s.2.1) hab
  rw [hw]
  exact rowInto_same_view hS L oneE hc _

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
