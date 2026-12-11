import FlashVerify.Lane.Enc.SendRows

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K1-Cr: what fixes a sending's sample rows (uniqueness for the K1 chunk's relation)

`MsgsBound` (K1-1f) fixes a row's target, units and terms from the cells. The other fields of an
upstream `Row` (`kind`, `runs`, `forms`) are constant on the rows `formMade` makes (`formMade_shape`:
`kind = sample`, no runs, no forms), so with `Shaped` a row list bound to the cells is unique:

* `formMade_shape`, `loopRows_shaped`: every row `loopRows` makes is `Shaped`.
* `soundRowsS`: `soundRows` plus `Shaped rs`.
* `msgs_unique`: two `Shaped` row lists bound to the same cells are equal.
* `msgsBound_congr`: `MsgsBound` reads only the drawn cells, the answer cells and the row cells.
* `map_rows_eq`: the bound rows, read back from the state by message number, are the list itself.
-/

namespace FlashVerify.Lane.Enc.Send
open FlashVerify.E3
open FlashVerify.Narrow
open OnBytes Desc.Plain

variable {L : Type}

/-! ## The rows `formMade` makes have one shape -/

theorem foldl_keep {α : Type} (f : Row → α → Row)
    (hf : ∀ r a, (f r a).kind = r.kind ∧ (f r a).runs = r.runs ∧ (f r a).forms = r.forms) :
    ∀ (l : List α) (r : Row),
      (l.foldl f r).kind = r.kind ∧ (l.foldl f r).runs = r.runs ∧ (l.foldl f r).forms = r.forms
  | [], _ => ⟨rfl, rfl, rfl⟩
  | a :: l, r => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := foldl_keep f hf l (f r a)
    obtain ⟨g1, g2, g3⟩ := hf r a
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3⟩

/-- **`formMade`'s row is a sample row with no runs and no forms.** -/
theorem formMade_shape (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed)
    (answer : Nat) (r : Row)
    (h : VerifiableInference.Desc.Own.formMade codes s o seed answer = some r) :
    r.kind = .sample ∧ r.runs = #[] ∧ r.forms = #[] := by
  simp only [VerifiableInference.Desc.Own.formMade, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨places, -, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> repeat' (first | split | dsimp only [Row.add])
  all_goals first
    | (refine (foldl_keep _ ?_ _ _).1; exact fun _ _ => ⟨rfl, rfl, rfl⟩)
    | (refine (foldl_keep _ ?_ _ _).2.1; exact fun _ _ => ⟨rfl, rfl, rfl⟩)
    | (refine (foldl_keep _ ?_ _ _).2.2; exact fun _ _ => ⟨rfl, rfl, rfl⟩)

/-- Every row of every message is a sample row with no runs and no forms. -/
def Shaped (rs : List (ℕ × Array Row)) : Prop :=
  ∀ m ∈ rs, ∀ r ∈ m.2.toList, r.kind = .sample ∧ r.runs = #[] ∧ r.forms = #[]

theorem loopRows_shaped (codes : Codes) (seeds : List SampleSeed) :
    ∀ (l : List (ℕ × OracleShape)) (ys : List E) (rs : List (ℕ × Array Row)) (z : List E),
      loopRows codes seeds l ys = some (rs, z) → Shaped rs
  | [], ys, rs, z, h => by
    simp only [loopRows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro m hm
    simp at hm
  | (o, s) :: l, ys, rs, z, h => by
    simp only [loopRows, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨rows, ys'⟩, hr, ⟨rs', z'⟩, hl, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨-, forms, hfo, hrowsL, -⟩ := (rowsFor_iff codes s o _ _ _ _ _ _).1 hr
    have hrest := loopRows_shaped codes seeds l _ rs' z' hl
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · intro r hr'
      rw [hrowsL] at hr'
      rw [show (#[] : Array Row).toList = [] from rfl, List.nil_append] at hr'
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr'
      have hkf : k < forms.length := by
        simp only [targeted, List.length_zipWith] at hk; omega
      have hkl : k < (List.range s.answers).length := by rw [← formsOf_length hfo]; exact hkf
      obtain ⟨seed, -, hf⟩ := formsOf_get codes s o seeds _ forms hfo k hkf hkl
      simp only [targeted, List.getElem_zipWith]
      exact formMade_shape codes s o seed _ _ hf
    · exact hrest m hm

/-! ## Soundness with the rows' shape -/

/-- **`soundRows` with the rows' shape**: the new rows are also `Shaped`. -/
theorem soundRowsS (Pl : SendPlan) (ms : List MsgPlan) (x : RowsIn Pl.sd Pl.need (cellsL ms) (F P))
    (hx : RowsSpec Pl ms x) (p : GPar) (d : DState L) (sent : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) (pl : PlanSend Pl p d sent) (ht : Tie Pl x.send d r₁ r₂)
    (hm : ms = ((todoOf pl.ids pl.d₁.st).zip pl.shapes).map (msgOf pl.d₁.st.codes)) :
    ∃ d₂ : DState L, Nonempty (Spec groundG p Pl.own d sent r₁ r₂
      (pl.ids, drawnE Pl x.send, answersE Pl x.send, Pl.need, d₂)) ∧
      d₂.roots = x.send.roots.r'.val ∧
      ∃ rs, MsgsBound Pl.bits x ms rs 0 0 ∧ Shaped rs ∧
        ∀ m ∈ rs, ∃ X, d₂.st.oracles[m.1]? = some X ∧ X.sampleRows = m.2 := by
  obtain ⟨hc, hrows⟩ := hx
  have hok : ∀ k : Fin Pl.sd, (x.send.drawn[k.val]).Ok := hc.2.1.1
  obtain ⟨d₂, ⟨sp⟩, hroots⟩ := sound Pl x.send hc p d sent r₁ r₂ pl ht
  refine ⟨d₂, ⟨sp⟩, hroots, ?_⟩
  obtain ⟨ids, d₁, shapes, seeds, an, d₂', h1, h2, h3, -, h5, -, -, h8, h9⟩ := sp
  rw [pl.recv] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨hid, hd₁⟩ := h1
  subst hid hd₁
  rw [pl.shapes_eq] at h2
  simp only [Option.some.injEq] at h2
  subst h2
  simp only [Prod.mk.injEq] at h9
  obtain ⟨-, hdr, han, -, hd2⟩ := h9
  subst han hd2
  obtain ⟨-, hseeds⟩ := (seeds_eq_iff _ _ r₁ seeds).1 h3
  rw [← pl.bits, ← pl.ans, ← hdr] at hseeds
  subst hseeds
  obtain ⟨rs, hlr, had⟩ := (loop_iff groundG p _ _ _ _ _ _).1 h8
  have hsh := loopRows_shaped _ _ _ _ _ _ hlr
  subst hm
  refine ⟨rs, msgs_bound Pl x hok _ _ _ rs [] 0 0 hlr (fun k hk => ?_) hrows, hsh, ?_⟩
  · simp only [answersE, List.getElem_ofFn, Nat.zero_add]
    simp only [answersE, List.length_ofFn] at hk
    rw [vget_of_lt _ _ _ hk]
  · obtain ⟨-, hpw, -⟩ := (stateOk_iff _ _).1 h5
    have hlen := (shapesOf_length _ _ _ pl.shapes_eq).symm
    obtain ⟨-, hfst, -, -⟩ := loopRows_targets _ _ _ _ _ _ hlr
    have e : ((todoOf pl.ids pl.d₁.st).zip pl.shapes).map (·.1) = todoOf pl.ids pl.d₁.st :=
      List.map_fst_zip (by omega)
    apply admitAll_rows p rs _ _ _ had
    rw [hfst, e]
    exact hpw.imp (fun h => Nat.ne_of_lt h)

/-! ## Bound rows are unique, and read only some cells -/

theorem row_eq_of (r r' : Row) (hk : r.kind = r'.kind) (ht : r.terms.toList = r'.terms.toList)
    (hu : r.units.toList = r'.units.toList) (hru : r.runs = r'.runs) (hf : r.forms = r'.forms)
    (hta : r.target = r'.target) : r = r' := by
  obtain ⟨k, t, u, ru, f, ta⟩ := r
  obtain ⟨k', t', u', ru', f', ta'⟩ := r'
  simp only at hk ht hu hru hf hta
  rw [Array.toList_inj] at ht hu
  subst hk ht hu hru hf hta
  rfl

/-- **Two shaped row lists bound to the same cells are equal.** -/
theorem msgs_unique (B : ℕ) {sd na nr : ℕ} (x : RowsIn sd na nr (F P)) :
    ∀ (ms : List MsgPlan) (rs rs' : List (ℕ × Array Row)) (c0 a0 : ℕ),
      MsgsBound B x ms rs c0 a0 → MsgsBound B x ms rs' c0 a0 → Shaped rs → Shaped rs' → rs = rs'
  | [], [], [], _, _, _, _, _, _ => rfl
  | [], [], _ :: _, _, _, _, h, _, _ => by simp [MsgsBound] at h
  | [], _ :: _, _, _, _, h, _, _, _ => by simp [MsgsBound] at h
  | _ :: _, [], _, _, _, h, _, _, _ => by simp [MsgsBound] at h
  | _ :: _, _ :: _, [], _, _, _, h, _, _ => by simp [MsgsBound] at h
  | m :: ms, (o, rows) :: rs, (o', rows') :: rs', c0, a0, h, h', hs, hs' => by
    simp only [MsgsBound] at h h'
    obtain ⟨e1, s1, b1, t1⟩ := h
    obtain ⟨e1', s1', b1', t1'⟩ := h'
    have hrows : rows = rows' := by
      apply Array.ext (by rw [s1, s1'])
      intro i hi hi'
      obtain ⟨a1, a2, a3, -⟩ := b1 i hi
      obtain ⟨a1', a2', a3', -⟩ := b1' i hi'
      obtain ⟨k1, k2, k3⟩ := hs _ (List.mem_cons_self ..) rows[i] (by simp)
      obtain ⟨k1', k2', k3'⟩ := hs' _ (List.mem_cons_self ..) rows'[i] (by simp)
      exact row_eq_of _ _ (k1.trans k1'.symm) (a3.trans a3'.symm) (a2.trans a2'.symm)
        (k2.trans k2'.symm) (k3.trans k3'.symm) (a1.trans a1'.symm)
    rw [e1, e1', hrows, msgs_unique B x ms rs rs' _ _ t1 t1'
      (fun m hm => hs m (List.mem_cons_of_mem _ hm)) (fun m hm => hs' m (List.mem_cons_of_mem _ hm))]

/-- **`MsgsBound` reads only the drawn cells, the answer cells and the row cells.** -/
theorem msgsBound_congr (B : ℕ) {sd na nr : ℕ} (x y : RowsIn sd na nr (F P))
    (hd : x.send.drawn = y.send.drawn) (ha : x.send.answers = y.send.answers) (hr : x.rows = y.rows) :
    ∀ (ms : List MsgPlan) (rs : List (ℕ × Array Row)) (c0 a0 : ℕ),
      MsgsBound B x ms rs c0 a0 → MsgsBound B y ms rs c0 a0
  | [], [], _, _, h => h
  | [], _ :: _, _, _, h => by simp [MsgsBound] at h
  | _ :: _, [], _, _, h => by simp [MsgsBound] at h
  | m :: ms, (o, rows) :: rs, c0, a0, h => by
    simp only [MsgsBound] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, fun i hi => ?_, msgsBound_congr B x y hd ha hr ms rs _ _ h4⟩
    have := h3 i hi
    unfold RowBound RowCells at this ⊢
    rw [hd, ha, hr] at this
    exact this

/-- **The bound rows, read back by message number, are the list.** -/
theorem map_rows_eq (B : ℕ) {sd na nr : ℕ} (x : RowsIn sd na nr (F P)) (f : ℕ → Option (Array Row)) :
    ∀ (ms : List MsgPlan) (rs : List (ℕ × Array Row)) (c0 a0 : ℕ),
      MsgsBound B x ms rs c0 a0 → (∀ m ∈ rs, f m.1 = some m.2) →
      ms.map (fun m => (m.o, (f m.o).getD #[])) = rs
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp [MsgsBound] at h
  | _ :: _, [], _, _, h, _ => by simp [MsgsBound] at h
  | m :: ms, (o, rows) :: rs, c0, a0, h, hf => by
    simp only [MsgsBound] at h
    obtain ⟨e, -, -, t⟩ := h
    have h1 : f o = some rows := hf _ (List.mem_cons_self ..)
    simp only [List.map_cons]
    rw [map_rows_eq B x f ms rs _ _ t (fun m hm => hf m (List.mem_cons_of_mem _ hm)), ← e, h1]
    all_goals rfl

end FlashVerify.Lane.Enc.Send
