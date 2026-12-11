import FlashVerify.Lane.Enc.SendRow
import FlashVerify.Lane.Enc.SendSeeds
import FlashVerify.Lane.Enc.SendRecv

/-!
# K1-1d: the K1 send gadget's spec from its parts (`spec_of_rows`)

`spec_of_rows` builds `Send.Spec groundG …` from the row gadgets' specs and plan-level facts:

* from the cells: `Counts.circuit own` (round numbers; it also gives the seed cut's length and
  `an.length = need`), `NonZero.circuit` per seed (`seedsOk` of the fixed-place `cut`);
* the seed cut is `cut` (`seeds_eq_iff`), the state test is "something to sample"
  (`state_of_recv`), the rows are made (`loopRows_all`, with `RowE` / `Target.circuit` giving
  every row's values: `sampleRow_cells`, `loopRows_forms`, `loopRows_targets`).

Still assumed (plan- or format-level, no transcript value): `recv` succeeds, the shapes are found,
something is to be sampled, every pad fits (`padMade`), the first `need` items are answers, and the
admits pass for the rows made (`admitP_eq_some_iff`: message there, pad, not sampled, sizes).
-/

namespace FlashVerify.Lane.Enc.Send
open OnBytes Desc.Plain

variable {L : Type}

theorem foldl_add_answers : ∀ (l : List OracleShape) (a : Nat),
    l.foldl (fun a s => a + s.answers) a = a + (l.map (·.answers)).sum
  | [], a => by simp
  | s :: l, a => by
    rw [List.foldl_cons, foldl_add_answers l]; simp [Nat.add_assoc]

theorem needOf_eq (shapes : List OracleShape) : needOf shapes = (shapes.map (·.answers)).sum := by
  rw [needOf, foldl_add_answers]; simp

theorem foldl_max_answers : ∀ (l : List OracleShape) (a : Nat),
    a ≤ l.foldl (fun a s => max a s.answers) a ∧
      ∀ s ∈ l, s.answers ≤ l.foldl (fun a s => max a s.answers) a
  | [], a => by simp
  | s :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_max_answers l (max a s.answers)
    rw [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact le_trans (le_max_right _ _) h1
    · exact h2 t ht

theorem le_answersN (shapes : List OracleShape) (s : OracleShape) (hs : s ∈ shapes) :
    s.answers ≤ answersN shapes :=
  (foldl_max_answers shapes 0).2 s hs

theorem shapesOf_length (S : Statement) : ∀ (todo : List Nat) (shapes : List OracleShape),
    shapesOf todo S = some shapes → shapes.length = todo.length
  | [], shapes, h => by simp [shapesOf] at h; subst h; rfl
  | o :: todo, shapes, h => by
    simp only [shapesOf, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, -, xs, hxs, rfl⟩ := h
    simp [shapesOf_length S todo xs hxs]

theorem needL_zip : ∀ (todo : List Nat) (shapes : List OracleShape),
    todo.length = shapes.length → needL (todo.zip shapes) = (shapes.map (·.answers)).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | o :: todo, s :: shapes, h => by
    have := needL_zip todo shapes (by simpa using h)
    simp only [needL, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
    rw [this]

/-- **The K1 send gadget's spec from its rows** (`groundG`, both `own`): the round-number rows
(`Counts.circuit own`), the seed-factor rows (`NonZero.circuit`, through `seedsOk`) and the
plan-level facts give `Spec`; the seeds are the fixed-place `cut`, the sample rows are made
(`loopRows_all`). -/
theorem spec_of_rows (p : GPar) (own : Bool) (d : DState L) (sent : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) (ids : Array Nat) (d₁ d₂ : DState L) (shapes : List OracleShape)
    (an : List E)
    -- plan level
    (hrecv : (groundG : Ground L).recv p d sent = some (ids, d₁))
    (hshapes : shapesOf (todoOf ids d₁.st) d₁.st = some shapes)
    (htodo : todoOf ids d₁.st ≠ [])
    (hpad : ∀ s ∈ shapes, (VerifiableInference.Desc.Own.padMade d₁.st.codes s).isSome)
    -- format level: the first `need` items are answers
    (hans : answersOf { r₂ with vals := r₂.vals.take (needOf shapes) } = some an)
    -- the cells: `Counts.circuit own`'s and `NonZero.circuit`'s specs
    (hcounts : (countsOf d₁.st shapes r₁ r₂ an).ok own = true)
    (hnz : seedsOk (cut (bitsOf d₁.st shapes) (answersN shapes)
      (r₁.drawn.elems.map E.ofTriple)) = true)
    -- the admits of the rows made
    (hadm : ∀ ms, loopRows d₁.st.codes (cut (bitsOf d₁.st shapes) (answersN shapes)
        (r₁.drawn.elems.map E.ofTriple)) ((todoOf ids d₁.st).zip shapes) an = some (ms, []) →
      admitAll groundG p d₁ ms = some d₂) :
    Nonempty (Spec groundG p own d sent r₁ r₂
      (ids, r₁.drawn.elems.map E.ofTriple, an, needOf shapes, d₂)) := by
  have hc := hcounts
  simp only [Counts.ok, countsOf, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hsd⟩, han⟩, -⟩ := hc
  obtain ⟨seeds, hseeds⟩ : ∃ seeds, seeds =
      cut (bitsOf d₁.st shapes) (answersN shapes) (r₁.drawn.elems.map E.ofTriple) := ⟨_, rfl⟩
  rw [← hseeds] at hnz hadm
  have hl : ∀ m ∈ (todoOf ids d₁.st).zip shapes,
      (VerifiableInference.Desc.Own.padMade d₁.st.codes m.2).isSome ∧
        m.2.answers ≤ seeds.length := by
    intro m hm
    have hs : m.2 ∈ shapes := (List.of_mem_zip hm).2
    exact ⟨hpad _ hs, by rw [hseeds, length_cut]; exact le_answersN shapes _ hs⟩
  have hn : an.length = needL ((todoOf ids d₁.st).zip shapes) := by
    rw [needL_zip _ _ (shapesOf_length _ _ _ hshapes).symm, han, needOf_eq]
  obtain ⟨ms, hms⟩ := loopRows_all d₁.st.codes seeds _ an hl hn
  exact ⟨⟨ids, d₁, shapes, seeds, an, d₂, hrecv, hshapes,
    (seeds_eq_iff d₁.st shapes r₁ seeds).2 ⟨hsd, hseeds⟩, hans,
    (state_of_recv p.firstTree d d₁ sent ids hrecv).2 htodo, hcounts, hnz,
    (loop_iff groundG p d₁.st.codes seeds _ an d₁ d₂).2 ⟨ms, hms, hadm ms hms⟩, rfl⟩⟩

end FlashVerify.Lane.Enc.Send
