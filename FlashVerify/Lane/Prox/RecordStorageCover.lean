import FlashVerify.Lane.Prox.RecordStorage

/-! Encoding coverage for one row. A row whose buffers fit a carrier and whose
words are canonical has an exact cell representation; only the target, which
`rowAbs` frames out, is replaced. Storage and canonical words are producer and
encoding facts. Neither is a circuit soundness hypothesis. -/
namespace FlashVerify.Lane.Prox.PartState
open FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! ### Fixed vectors with a saturating prefix -/

def padVec {α : Type} (d : α) (n : Nat) (l : List α) : Vector α n :=
  Vector.ofFn fun i => l.getD i.val d

theorem padVec_take {α : Type} (d : α) (n : Nat) (l : List α) (h : l.length ≤ n) :
    (padVec d n l).toList.take l.length = l := by
  apply List.ext_getElem
  · simp only [List.length_take, Vector.length_toList]
    omega
  · intro i h1 h2
    simp [padVec, List.getD_eq_getElem?_getD, h2]

theorem list_choose {α β : Type} (f : α → β) :
    ∀ l : List β, (∀ b ∈ l, ∃ a, f a = b) → ∃ cs : List α, cs.map f = l := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons b l ih =>
    intro h
    obtain ⟨a, ha⟩ := h b List.mem_cons_self
    obtain ⟨cs, hcs⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨a :: cs, by rw [List.map_cons, ha, hcs]⟩

/-- Every list within capacity whose entries have cell preimages is the
saturating prefix of some fixed vector. -/
theorem vec_cover {α β : Type} (d : α) (f : α → β) (n : Nat) (l : List β)
    (hl : l.length ≤ n) (h : ∀ b ∈ l, ∃ a, f a = b) :
    ∃ v : Vector α n, (v.toList.take l.length).map f = l := by
  obtain ⟨cs, hcs⟩ := list_choose f l h
  have hlen : cs.length = l.length := by rw [← hcs, List.length_map]
  refine ⟨padVec d n cs, ?_⟩
  rw [← hlen, padVec_take d n cs (by omega)]
  exact hcs

theorem val_cast {n : Nat} (h : n < P) : ((n : F P)).val = n :=
  ZMod.val_natCast_of_lt h

/-! ### Canonical words -/

def ECanon (e : OnBytes.E) : Prop := Fmt.Fld.two.okE e.triple = true

def WCanon (w : UInt64) : Prop := Fmt.Fld.two.ok w = true

theorem element_cover (e : OnBytes.E) (h : ECanon e) : ∃ x : Ext (F P), element x = e := by
  refine ⟨⟨OnBytes.Slice.toF e.c0, OnBytes.Slice.toF e.c1, OnBytes.Slice.toF e.c2⟩, ?_⟩
  have h1 : OnBytes.Slice.ofE (toE ⟨OnBytes.Slice.toF e.c0, OnBytes.Slice.toF e.c1,
      OnBytes.Slice.toF e.c2⟩) = e.triple := by
    apply OnBytes.Slice.toE_inj _ _ (okE_ofE _) h
    rw [OnBytes.Slice.toE_ofE]
    rfl
  unfold element
  rw [h1]
  rfl

theorem word_cover (w : UInt64) (h : WCanon w) : ∃ x : F P, OnBytes.Slice.ofF x = w :=
  ⟨OnBytes.Slice.toF w, OnBytes.Slice.toF_inj _ _ (OnBytes.Slice.ok_ofF _) h
    (OnBytes.Slice.toF_ofF _)⟩

theorem zero_ne_one_F : (0 : F P) ≠ 1 := by decide

theorem two_ne_one_F : (2 : F P) ≠ 1 := by decide

theorem part_cover (p : OnBytes.Part) : ∃ x : F P, part x = p := by
  cases p
  · exact ⟨0, by unfold part; rw [if_neg zero_ne_one_F]⟩
  · exact ⟨1, by unfold part; rw [if_pos rfl]⟩

/-! ### Payload predicates: every field word is canonical, every number < P -/

structure TensorCanon (t : OnBytes.Tensor) : Prop where
  scalar : ECanon t.scalar
  pairs : ∀ q ∈ t.pairs, ECanon q.1 ∧ ECanon q.2
  dense : ∀ v ∈ t.denseVars, v < P
  first : t.first < P
  values : ∀ e ∈ t.values.toList, ECanon e

structure FormCanon (f : OnBytes.Form) : Prop where
  tensor : ∀ t ∈ f.tensors, TensorCanon t
  entry : ∀ e ∈ f.entries, e.1 < P ∧ ECanon e.2

def CoeffCanon : OnBytes.Coeffs → Prop
  | .own c => ∀ e ∈ c.toList, ECanon e
  | .stretch v start count => (∀ w ∈ v.toList, WCanon w) ∧ start < P ∧ count < P

structure RunCanon (r : OnBytes.Run) : Prop where
  oracle : r.oracle < P
  first : r.first < P
  step : r.step < P
  coeffs : CoeffCanon r.coeffs

structure RowCanon (r : OnBytes.Row) : Prop where
  term : ∀ t ∈ r.terms.toList, t.oracle < P ∧ TensorCanon t.v
  unit : ∀ u ∈ r.units.toList, u.oracle < P ∧ u.index < P ∧ ECanon u.coeff
  run : ∀ v ∈ r.runs.toList, RunCanon v
  form : ∀ f ∈ r.forms.toList, f.oracle < P ∧ FormCanon f.c

/-- Every capacity is a canonical count. Decidable for a concrete carrier. -/
structure RowSmall (w : RowSize) : Prop where
  terms : w.terms < P
  singles : w.singles < P
  runs : w.runs < P
  forms : w.forms < P
  tensors : w.tensors < P
  entries : w.entries < P
  pairs : w.pairs < P
  dense : w.dense < P
  values : w.values < P
  own : w.own < P
  stretch : w.stretch < P

instance (w : RowSize) : Decidable (RowSmall w) :=
  decidable_of_iff (w.terms < P ∧ w.singles < P ∧ w.runs < P ∧ w.forms < P ∧
      w.tensors < P ∧ w.entries < P ∧ w.pairs < P ∧ w.dense < P ∧ w.values < P ∧
      w.own < P ∧ w.stretch < P)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩

/-! ### Component coverage -/

theorem array_cover {α β : Type} (d : α) (f : α → β) (n : Nat) (a : Array β)
    (hl : a.size ≤ n) (h : ∀ b ∈ a.toList, ∃ x, f x = b) :
    ∃ v : Vector α n, (v.toList.take a.size).toArray.map f = a := by
  obtain ⟨v, hv⟩ := vec_cover d f n a.toList (by simpa only [Array.length_toList] using hl) h
  refine ⟨v, ?_⟩
  rw [List.map_toArray, ← Array.length_toList, hv]

theorem tensor_cover {p d v : Nat} {t : OnBytes.Tensor} (hs : TensorStorage p d v t)
    (hc : TensorCanon t) (hp : p < P) (hd : d < P) (hv : v < P) :
    ∃ x : TensorCells p d v (F P), tensorAbs x = t := by
  obtain ⟨s, hs'⟩ := element_cover _ hc.scalar
  obtain ⟨fs, hfs⟩ := vec_cover (default : Pair (F P))
    (fun q : Pair (F P) => (element q.a, element q.b)) p t.pairs hs.pairCount (by
      intro q hq
      obtain ⟨a, ha⟩ := element_cover _ (hc.pairs q hq).1
      obtain ⟨b, hb⟩ := element_cover _ (hc.pairs q hq).2
      exact ⟨⟨a, b⟩, Prod.ext ha hb⟩)
  obtain ⟨ds, hds⟩ := vec_cover (0 : F P) ZMod.val d t.denseVars hs.denseCount
    (fun n hn => ⟨(n : F P), val_cast (hc.dense n hn)⟩)
  obtain ⟨vs, hvs⟩ := array_cover (default : Ext (F P)) element v t.values hs.valueCount
    (fun e he => element_cover e (hc.values e he))
  refine ⟨⟨s, (t.pairs.length : F P), (t.denseVars.length : F P), (t.values.size : F P),
    fs, ds, (t.first : F P), vs⟩, ?_⟩
  have h1 := val_cast (show t.pairs.length < P by have := hs.pairCount; omega)
  have h2 := val_cast (show t.denseVars.length < P by have := hs.denseCount; omega)
  have h3 := val_cast (show t.values.size < P by have := hs.valueCount; omega)
  have h4 := val_cast hc.first
  simp only [tensorAbs, h1, h2, h3, h4, hs', hfs, hds, hvs]

theorem form_cover {w : RowSize} {f : OnBytes.Form} (hs : FormStorage w f)
    (hc : FormCanon f) (hw : RowSmall w) :
    ∃ x : FormCells w.tensors w.entries w.pairs w.dense w.values (F P), formAbs x = f := by
  obtain ⟨ts, hts⟩ := vec_cover (default : TensorCells w.pairs w.dense w.values (F P))
    tensorAbs w.tensors f.tensors hs.tensorCount (fun t ht =>
      tensor_cover (hs.tensor t ht) (hc.tensor t ht) hw.pairs hw.dense hw.values)
  obtain ⟨es, hes⟩ := vec_cover (default : EntryCells (F P))
    (fun u : EntryCells (F P) => (u.index.val, element u.coeff)) w.entries f.entries
    hs.entryCount (by
      intro e he
      obtain ⟨c, hc'⟩ := element_cover _ (hc.entry e he).2
      exact ⟨⟨(e.1 : F P), c⟩, Prod.ext (val_cast (hc.entry e he).1) hc'⟩)
  refine ⟨⟨(f.tensors.length : F P), (f.entries.length : F P), ts, es⟩, ?_⟩
  have h1 := val_cast (show f.tensors.length < P by have := hs.tensorCount; have := hw.tensors; omega)
  have h2 := val_cast (show f.entries.length < P by have := hs.entryCount; have := hw.entries; omega)
  simp only [formAbs, h1, h2, hts, hes]

theorem run_cover {own stretch : Nat} {r : OnBytes.Run}
    (hs : CoeffStorage own stretch r.coeffs) (hc : RunCanon r)
    (ho : own < P) (hst : stretch < P) :
    ∃ x : RunCells own stretch (F P), runAbs x = r := by
  obtain ⟨o, po⟩ := part_cover r.part
  obtain ⟨oracle, part', first, step, coeffs⟩ := r
  simp only at hs hc po ⊢
  cases coeffs with
  | own c =>
    obtain ⟨cs, hcs⟩ := array_cover (default : Ext (F P)) element own c hs
      (fun e he => element_cover e (hc.coeffs e he))
    refine ⟨⟨(oracle : F P), o, (first : F P), (step : F P), 0, 0, 0, (c.size : F P), 0,
      cs, Vector.replicate _ 0⟩, ?_⟩
    have h1 := val_cast (show c.size < P by simp only [CoeffStorage] at hs; omega)
    simp only [runAbs, val_cast hc.oracle, val_cast hc.first, val_cast hc.step, po,
      if_neg zero_ne_one_F, h1, hcs]
  | stretch v start count =>
    obtain ⟨hw, hstart, hcount⟩ := hc.coeffs
    obtain ⟨vs, hvs⟩ := array_cover (0 : F P) OnBytes.Slice.ofF stretch v hs
      (fun w hw' => word_cover w (hw w hw'))
    refine ⟨⟨(oracle : F P), o, (first : F P), (step : F P), 1, (start : F P), (count : F P),
      0, (v.size : F P), Vector.replicate _ default, vs⟩, ?_⟩
    have h1 := val_cast (show v.size < P by simp only [CoeffStorage] at hs; omega)
    simp only [runAbs, val_cast hc.oracle, val_cast hc.first, val_cast hc.step, po,
      ↓reduceIte, h1, hvs, val_cast hstart, val_cast hcount]

/-- **Row encoding coverage.** Storage inside the carrier and canonical words
give an exact cell row; the framed target is the only difference. -/
theorem rowCells_cover {w : RowSize} {r : OnBytes.Row} (hs : RowStorage w r)
    (hc : RowCanon r) (hw : RowSmall w) :
    ∃ x : RowCells w (F P), { r with target := OnBytes.zeroE } = rowAbs x := by
  obtain ⟨ts, hts⟩ := array_cover (default : TermCells w.pairs w.dense w.values (F P))
    termAbs w.terms r.terms hs.termCount (by
      intro t ht
      obtain ⟨v, hv⟩ := tensor_cover (hs.term t (Array.mem_toList_iff.mp ht))
        (hc.term t ht).2 hw.pairs hw.dense hw.values
      obtain ⟨o, ho⟩ := part_cover t.part
      exact ⟨⟨(t.oracle : F P), o, v⟩, by
        simp only [termAbs, val_cast (hc.term t ht).1, ho, hv]⟩)
  obtain ⟨us, hus⟩ := array_cover (default : SingleCells (F P)) singleAbs w.singles r.units
    hs.singleCount (by
      intro u hu
      obtain ⟨c, hc'⟩ := element_cover _ (hc.unit u hu).2.2
      obtain ⟨o, ho⟩ := part_cover u.part
      exact ⟨⟨(u.oracle : F P), o, (u.index : F P), c⟩, by
        simp only [singleAbs, val_cast (hc.unit u hu).1, val_cast (hc.unit u hu).2.1, ho, hc']⟩)
  obtain ⟨rs, hrs⟩ := array_cover (default : RunCells w.own w.stretch (F P)) runAbs w.runs r.runs
    hs.runCount (fun v hv => run_cover (hs.run v (Array.mem_toList_iff.mp hv)) (hc.run v hv)
      hw.own hw.stretch)
  obtain ⟨fs, hfs⟩ := array_cover
    (default : MainFormCells w.tensors w.entries w.pairs w.dense w.values (F P))
    mainFormAbs w.forms r.forms hs.formCount (by
      intro f hf
      obtain ⟨c, hc'⟩ := form_cover (hs.form f (Array.mem_toList_iff.mp hf)) (hc.form f hf).2 hw
      exact ⟨⟨(f.oracle : F P), c⟩, by simp only [mainFormAbs, val_cast (hc.form f hf).1, hc']⟩)
  let k : F P := match r.kind with
    | .plain => 0
    | .sample => 1
    | .generator => 2
  have hk : (if k = 1 then OnBytes.RowKind.sample else if k = 2 then .generator else .plain) =
      r.kind := by
    unfold k
    cases r.kind
    · rw [if_neg zero_ne_one_F, if_neg (by decide)]
    · rw [if_pos rfl]
    · rw [if_neg two_ne_one_F, if_pos rfl]
  refine ⟨⟨k, (r.terms.size : F P), (r.units.size : F P), (r.runs.size : F P),
    (r.forms.size : F P), ts, us, rs, fs⟩, ?_⟩
  have h1 := val_cast (show r.terms.size < P by have := hs.termCount; have := hw.terms; omega)
  have h2 := val_cast (show r.units.size < P by have := hs.singleCount; have := hw.singles; omega)
  have h3 := val_cast (show r.runs.size < P by have := hs.runCount; have := hw.runs; omega)
  have h4 := val_cast (show r.forms.size < P by have := hs.formCount; have := hw.forms; omega)
  simp only [rowAbs, h1, h2, h3, h4, hts, hus, hrs, hfs, hk]

end FlashVerify.Lane.Prox.PartState
