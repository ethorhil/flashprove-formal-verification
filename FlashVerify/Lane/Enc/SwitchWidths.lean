import FlashVerify.Lane.Enc.SwitchState
import Johnson.Desc.Own.SwitchRows
import Johnson.Desc.Own.Send

/-!
# SW-0c/SW-0e: the rows' sizes and the hand-off's layout at the stored files

Every row's numbers are bounded by plan constants here, and the lead's SW-0e layout (cells, blobs,
recipes; `SwitchState`, section SW-0e) is discharged at the stored inputs.

* **Generator rows** (the class `position`, 657 rows). Their shape is a function of the switch's
  frame alone (codes, the target's shape and cuts, the old rows' code, mask code, masks, kept rows),
  not of the position or the symbols. At the stored files every input is a plan constant: the codes
  are `proofSizedFull.codes`; the target's shape and cuts are those of `reqGroups
  proofSizedFull.request` at group `nSeg` (`TW_shape`/`TW_main`/`TW_rest`: equal by `rfl` to
  `reqGroupAt … nSeg []`, which `decide +kernel` evaluates cheaply, `TWs`). `frame_eq`: the frame is
  `frameW g`. `gen_ok`: every generator row has at most `genLen` numbers (`genLen_eq : genLen =
  384`: main row 384, mask rows 383), each below 2^64 (given `g < 2^64`).
* **The moment-0 tenant** (`sent0W = [(76, 0)]`): its sample rows are upstream's `formMade` at the
  carrying message's shape (one answer, one pad entry, one tensor of at most 23 pairs):
  `sample_ok` (at most `tenRowB = 162` numbers a row), `tenant_ok` (`tenantLen_eq : tenantLen = 166`).
* **The carried row** (`swCarried`): `carried_ok`, it is `carriedRowW` of its parts (`g`, the old
  claim's `c`, `d[0]`, `d[1]`, target). Since SW-0e only `g` and the target are cells
  (`carriedLen = 5` numbers): `formLen old.c`, the lift's pairs and the two written-out mask vectors
  (`cdB_eq : cdB = 49164` numbers) left the cells; `c` and `d[1]` come from K12, outside the
  fragment (`SwitchState.K12RecomputeR I`, SW-0i/0j), `d[0]` is a blob in Batch's byte form (`CanonD`,
  SW-0f).

**SW-0e/SW-0i, the hand-off at the stored files (section 8).** `recipesW`: the carried row's
shape (`carriedRowW`) and the generator rows (`genW`). **Generator rows (SW-0i): recomputed, only
their targets carried.** At the stored frame a generator row is `switchGenerators (frameW g) old x
sym`: a function of the plan, `g` and the draw `x`, except its target, which is the old rows'
symbol read at `x` (upstream `swRows`' `y`, not in the fragment). `gens_setTarget`: with the
targets set to zero the rows are `switchGenerators (frameW g) oldW x (fun _ => 0)`;
**`genAt_eq`**: each row is `genAt g x (k % 3) target`. So the fragment carries the 657 targets as
one blob (one handle) instead of 657 row blobs. `gen_tail` (each row keeps upstream's
`generatorTail` at its draw) stays proved. `swRows_gens`: the rows are the carried claim, then three
generator rows per draw, in the order of the draws. `fragBW g old v s`: the record's laid fragment
(`d[0]` as Batch's blob value `v : CanonD`, the generator rows' targets). **`expand_old`**: its
expansion at the old claim's `c`, `d[1]` is the record's `fragW` (honest side; caller supplies
`FrameAt`, the switch's rows in the last group, the finish's positions, `old.kept = #[]`,
`old.d[0]? = some v.1`). **`expand_stored`** (SW-0j, relational): from K12's
`K12RecomputeR.AtR` (`ShapeOk R.plan (R.slot i) (shape old.c)`, `OrderForm old.c`, `R.rel i old.c`, `d[1] = R.d1 i`), `ExpandsR`: the expansion at some form `c'`
with `R.rel i c'` is `fragW s`. **`fits_stored`**: it fits (`g < 2^64`, `TenantAt`, `PosOk`). With
`SwitchState.frag_of_cellsW_stored` at `recipesW`: equal cells give `frag`s that agree up to the
carried form (`FragAgreeR`), or a collision of the cut/blob hash.

**Plug-in at the call site** (SW-0f, lead decision 3; lane/batch's `MaskCarry` is not on this
branch): `bD := MaskCarry.d0Blob` (`SwitchState.CanonD` is `MaskCarry.CanonArr`), `v :=` the
`CanonArr` of `old.d[0]` (canonical by `MaskCarry.d0_canon`), `hv : old.d[0]? = some v.1` (as in
`MaskCarry.Carried`).

**Sizes.** The hand-off's cells: `SwitchState.widthB_eq : widthB = 1413` (SW-0i, contract 17: the
carried `g` and target 15, two handles 16, the tenant 498, the live positions 884). Option A's
`widthA sW pW = 13042 + sW + pW` (SW-0g) and the seeds' price (section 9) stay as size facts.
-/

namespace FlashVerify.Lane.Enc.SwitchWidths
open OnBytes
open FlashVerify.Pilot FlashVerify.Serial
open FlashVerify.Lane.Enc.SwitchState FlashVerify.Lane.Enc.SwitchSizes

/-! ## 1. Numbers below 2^64, field by field -/

/-- Every number of a list is below 2^64. -/
def L64 (l : List ℕ) : Prop := ∀ x ∈ l, x < 2 ^ 64

theorem L64.nil : L64 [] := fun _ h => by simp at h

theorem L64.append {a b : List ℕ} (ha : L64 a) (hb : L64 b) : L64 (a ++ b) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem L64.cons {n : ℕ} {l : List ℕ} (hn : n < 2 ^ 64) (hl : L64 l) : L64 (n :: l) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | h
  · exact hn
  · exact hl x h

theorem L64.flatMap {α : Type} {l : List α} {f : α → List ℕ} (h : ∀ a ∈ l, L64 (f a)) :
    L64 (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
  exact h a ha x hx

theorem small_nat {n : ℕ} (h : n < 2 ^ 64) : Small n := L64.cons h L64.nil

theorem small_u64 (u : UInt64) : Small u := L64.cons u.toNat_lt L64.nil

theorem small_E (e : E) : Small e := by
  obtain ⟨a, b, c⟩ := e
  show L64 [a.toNat, b.toNat, c.toNat]
  exact L64.cons a.toNat_lt (L64.cons b.toNat_lt (L64.cons c.toNat_lt L64.nil))

theorem small_pair {α β : Type} [Ser α] [Ser β] {a : α} {b : β} (ha : Small a) (hb : Small b) :
    Small (a, b) := L64.append ha hb

theorem small_list {α : Type} [Ser α] {l : List α} (hl : l.length < 2 ^ 64)
    (h : ∀ a ∈ l, Small a) : Small l := L64.cons hl (L64.flatMap h)

theorem small_array {α : Type} [Ser α] {a : Array α} (hl : a.size < 2 ^ 64)
    (h : ∀ x ∈ a.toList, Small x) : Small a :=
  small_list (l := a.toList) (by simpa using hl) h

theorem small_part (p : Part) : Small p := by
  cases p
  · exact L64.cons (by norm_num) L64.nil
  · exact L64.cons (by norm_num) L64.nil

theorem small_kind (k : RowKind) : Small k := by
  cases k
  · exact L64.cons (by norm_num) L64.nil
  · exact L64.cons (by norm_num) (L64.cons (by norm_num) L64.nil)
  · exact L64.cons (by norm_num) (L64.cons (by norm_num) L64.nil)

theorem small_bool (b : Bool) : Small b := by
  cases b
  · exact L64.cons (by norm_num) L64.nil
  · exact L64.cons (by norm_num) L64.nil

theorem small_some {α : Type} [Ser α] {a : α} (h : Small a) : Small (some a) :=
  L64.cons (by norm_num) h

theorem small_none {α : Type} [Ser α] : Small (none : Option α) := L64.cons (by norm_num) L64.nil

/-- A tensor's numbers: its lengths, dense variables and offset. -/
structure TensorOk (t : Tensor) : Prop where
  pairs : t.pairs.length < 2 ^ 64
  dense : t.denseVars.length < 2 ^ 64
  denseLt : ∀ d ∈ t.denseVars, d < 2 ^ 64
  values : t.values.size < 2 ^ 64
  first : t.first < 2 ^ 64

theorem small_tensor {t : Tensor} (h : TensorOk t) : Small t := by
  obtain ⟨s, ps, ds, vs, f⟩ := t
  show L64 (Ser.enc s ++ (Ser.enc ps ++ (Ser.enc ds ++ (Ser.enc vs ++ Ser.enc f))))
  exact L64.append (small_E s) (L64.append (small_list h.pairs fun p _ => small_pair (small_E _) (small_E _))
    (L64.append (small_list h.dense fun d hd => small_nat (h.denseLt d hd))
      (L64.append (small_array h.values fun e _ => small_E e) (small_nat h.first))))

/-- A form's numbers. -/
structure FormOk (c : Form) : Prop where
  tensors : c.tensors.length < 2 ^ 64
  each : ∀ t ∈ c.tensors, TensorOk t
  entries : c.entries.length < 2 ^ 64
  index : ∀ e ∈ c.entries, e.1 < 2 ^ 64

theorem small_form {c : Form} (h : FormOk c) : Small c := by
  obtain ⟨ts, es⟩ := c
  show L64 (Ser.enc ts ++ Ser.enc es)
  exact L64.append (small_list h.tensors fun t ht => small_tensor (h.each t ht))
    (small_list h.entries fun e he => small_pair (small_nat (h.index e he)) (small_E _))

theorem small_coeffs_own (c : Array E) (h : c.size < 2 ^ 64) : Small (Coeffs.own c) :=
  L64.cons (by norm_num) (small_array h fun e _ => small_E e)

theorem small_coeffs_stretch (v : Array F) (s n : ℕ) (hv : v.size < 2 ^ 64) (hs : s < 2 ^ 64)
    (hn : n < 2 ^ 64) : Small (Coeffs.stretch v s n) :=
  L64.cons (by norm_num) (L64.append (small_array hv fun e _ => small_u64 e)
    (L64.append (small_nat hs) (small_nat hn)))

theorem small_term {o : ℕ} {p : Part} {v : Tensor} (ho : o < 2 ^ 64) (hv : TensorOk v) :
    Small (Term.mk o p v) :=
  L64.append (small_nat ho) (L64.append (small_part p) (small_tensor hv))

theorem small_single {o i : ℕ} {p : Part} {c : E} (ho : o < 2 ^ 64) (hi : i < 2 ^ 64) :
    Small (Single.mk o p i c) :=
  L64.append (small_nat ho) (L64.append (small_part p) (L64.append (small_nat hi) (small_E c)))

theorem small_run {o f s : ℕ} {p : Part} {c : Coeffs} (ho : o < 2 ^ 64) (hf : f < 2 ^ 64)
    (hs : s < 2 ^ 64) (hc : Small c) : Small (Run.mk o p f s c) :=
  L64.append (small_nat ho) (L64.append (small_part p) (L64.append (small_nat hf)
    (L64.append (small_nat hs) hc)))

theorem small_mainForm {o : ℕ} {c : Form} (ho : o < 2 ^ 64) (hc : FormOk c) :
    Small (MainForm.mk o c) :=
  L64.append (small_nat ho) (small_form hc)

theorem small_row {r : Row} (ht : r.terms.size < 2 ^ 64) (ht' : ∀ t ∈ r.terms.toList, Small t)
    (hu : r.units.size < 2 ^ 64) (hu' : ∀ u ∈ r.units.toList, Small u)
    (hr : r.runs.size < 2 ^ 64) (hr' : ∀ w ∈ r.runs.toList, Small w)
    (hf : r.forms.size < 2 ^ 64) (hf' : ∀ f ∈ r.forms.toList, Small f) : Small r := by
  obtain ⟨k, ts, us, rs, fs, tg⟩ := r
  show L64 (Ser.enc k ++ (Ser.enc ts ++ (Ser.enc us ++ (Ser.enc rs ++ (Ser.enc fs ++ Ser.enc tg)))))
  exact L64.append (small_kind k) (L64.append (small_array ht ht') (L64.append (small_array hu hu')
    (L64.append (small_array hr hr') (L64.append (small_array hf hf') (small_E tg)))))

/-! ## 2. The numbers of a row under the makers' steps -/

theorem sum_push {α : Type} (a : Array α) (x : α) (f : α → ℕ) :
    ((a.push x).toList.map f).sum = (a.toList.map f).sum + f x := by
  simp [Array.toList_push, List.map_append, List.sum_append]

theorem rowLen_addForm (r : Row) (o : ℕ) (c : Form) :
    rowLen (r.addForm o c) = rowLen r + (1 + formLen c) := by
  simp only [rowLen, Row.addForm, sum_push, mainFormLen]; omega

theorem rowLen_addRun (r : Row) (o : ℕ) (p : Part) (f s : ℕ) (c : Coeffs) :
    rowLen (r.addRun o p f s c) = rowLen r + (4 + coeffsLen c) := by
  simp only [rowLen, Row.addRun, sum_push, runLen]; omega

theorem rowLen_add (r : Row) (o : ℕ) (p : Part) (v : Tensor) :
    rowLen (r.add o p v) = rowLen r + (2 + tensorLen v) := by
  simp only [rowLen, Row.add, sum_push, termLen]; omega

theorem rowLen_addUnit (r : Row) (o : ℕ) (p : Part) (i : ℕ) (c : E) :
    rowLen (r.addUnit o p i c) = rowLen r + 6 := by
  simp only [rowLen, Row.addUnit, Array.size_push]; omega

theorem rowLen_finish (r : Row) (k : RowKind) (t : E) :
    rowLen { r with kind := k, target := t } + kindLen r.kind = rowLen r + kindLen k := by
  simp only [rowLen]; omega

/-- The runs that `switchAddRestF` adds: one stretch of the one vector a piece. -/
def restRunsF (g : ℕ) (part : Part) (pieces : List SwitchPiece) (coeff : Array F) : List Run :=
  pieces.map fun p => ⟨g, part, p.first, p.step, .stretch coeff p.start (p.stop - p.start)⟩

theorem addRestF_eq (r : Row) (g : ℕ) (part : Part) (pieces : List SwitchPiece) (coeff : Array F) :
    switchAddRestF r g part pieces coeff =
      { r with runs := r.runs ++ (restRunsF g part pieces coeff).toArray } := by
  unfold switchAddRestF
  induction pieces generalizing r with
  | nil => cases r; simp [restRunsF]
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    cases r
    simp only [Row.addRun, restRunsF, List.map_cons, Row.mk.injEq, true_and, and_true]
    apply Array.toList_inj.1
    simp

theorem rowLen_runs_append (r : Row) (l : List Run) :
    rowLen { r with runs := r.runs ++ l.toArray } = rowLen r + (l.map runLen).sum := by
  simp only [rowLen, Array.toList_append, List.map_append, List.sum_append]
  try simp only [List.toList_toArray]
  omega

theorem restRunsF_len (g : ℕ) (part : Part) (pieces : List SwitchPiece) (coeff : Array F) :
    ((restRunsF g part pieces coeff).map runLen).sum = pieces.length * (8 + coeff.size) := by
  simp only [restRunsF, List.map_map]
  rw [show (runLen ∘ fun p : SwitchPiece =>
      (⟨g, part, p.first, p.step, .stretch coeff p.start (p.stop - p.start)⟩ : Run)) =
      fun _ => 8 + coeff.size from funext fun _ => by simp [runLen, coeffsLen] <;> omega]
  rw [sum_const_mul]; ring

theorem choicePairs_length : ∀ count value, (choicePairs count value).length = count
  | 0, _ => rfl
  | n + 1, v => by simp [choicePairs, choicePairs_length n]

theorem insertChoice_pairs (v : Tensor) (pos count value : ℕ) :
    (v.insertChoice pos count value).pairs.length = v.pairs.length + count := by
  simp only [Tensor.insertChoice, List.length_append, List.length_take, List.length_drop,
    choicePairs_length]
  omega

theorem tensorLen_insertChoice (v : Tensor) (pos count value : ℕ) :
    tensorLen (v.insertChoice pos count value) = tensorLen v + 6 * count := by
  simp only [tensorLen, insertChoice_pairs]
  simp only [Tensor.insertChoice, List.length_map]
  ring

theorem tensorOk_insertChoice {v : Tensor} (h : TensorOk v) (pos count value : ℕ)
    (hc : v.pairs.length + count < 2 ^ 64) (hd : ∀ d ∈ v.denseVars, d + count < 2 ^ 64) :
    TensorOk (v.insertChoice pos count value) where
  pairs := by rw [insertChoice_pairs]; exact hc
  dense := by simpa [Tensor.insertChoice] using h.dense
  denseLt := by
    intro d hd'
    simp only [Tensor.insertChoice, List.mem_map] at hd'
    obtain ⟨e, he, rfl⟩ := hd'
    split
    · exact hd e he
    · exact h.denseLt e he
  values := h.values
  first := h.first

/-- The numbers of a form, as the sum over its tensors. -/
theorem formLen_eq (c : Form) :
    formLen c = 2 + (c.tensors.map tensorLen).sum + 4 * c.entries.length := by
  simp only [formLen]; omega

theorem insertChoice_tensors_len (c : Form) (pos count value : ℕ) :
    ((c.insertChoice pos count value).tensors.map tensorLen).sum =
      (c.tensors.map tensorLen).sum + 6 * count * c.tensors.length := by
  simp only [Form.insertChoice, List.map_map]
  rw [show (tensorLen ∘ fun t : Tensor => t.insertChoice pos count value) =
      fun t => tensorLen t + 6 * count from funext fun t => tensorLen_insertChoice t pos count value]
  induction c.tensors with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem formLen_insertChoice (c : Form) (pos count value : ℕ) :
    formLen (c.insertChoice pos count value) = formLen c + 6 * count * c.tensors.length := by
  rw [formLen_eq, formLen_eq, insertChoice_tensors_len]
  simp only [Form.insertChoice, List.length_map]
  ring

/-- **The lift adds its pairs to every tensor** (two `insertChoice`s). -/
theorem formLen_lift (c : Form) (vars : ℕ) (cut : RowCut) (trb tb : ℕ) :
    formLen (switchLift c vars cut trb tb) =
      formLen c + 6 * ((trb - cut.bits) + (tb - (vars + (trb - cut.bits)))) * c.tensors.length := by
  simp only [switchLift]
  rw [formLen_insertChoice, formLen_insertChoice]
  simp only [Form.insertChoice, List.length_map]
  ring


/-! ### Small items and a short row give a small row -/

/-- Each term, single entry, run and form of the row is small. -/
def ItemsSmall (r : Row) : Prop :=
  (∀ t ∈ r.terms.toList, Small t) ∧ (∀ u ∈ r.units.toList, Small u) ∧
    (∀ w ∈ r.runs.toList, Small w) ∧ ∀ f ∈ r.forms.toList, Small f

theorem length_le_sum {α : Type} (l : List α) (f : α → ℕ) (h : ∀ a, 1 ≤ f a) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := h a; omega

/-- **Small items and fewer than 2^64 numbers: every number of the row is below 2^64.** -/
theorem small_of_items {r : Row} (h : ItemsSmall r) (hl : rowLen r < 2 ^ 64) : Small r := by
  have ht := length_le_sum r.terms.toList termLen fun _ => by simp only [termLen]; omega
  have hr := length_le_sum r.runs.toList runLen fun _ => by simp only [runLen]; omega
  have hf := length_le_sum r.forms.toList mainFormLen fun _ => by simp only [mainFormLen]; omega
  simp only [Array.length_toList] at ht hr hf
  have : rowLen r = kindLen r.kind + (1 + (r.terms.toList.map termLen).sum) + (1 + 6 * r.units.size) +
    (1 + (r.runs.toList.map runLen).sum) + (1 + (r.forms.toList.map mainFormLen).sum) + 3 := rfl
  exact small_row (by omega) h.1 (by omega) h.2.1 (by omega) h.2.2.1 (by omega) h.2.2.2

theorem items_empty (k : RowKind) : ItemsSmall { kind := k } := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ h <;> simp at h

theorem mem_push_toList {α : Type} {a : Array α} {x y : α} (h : y ∈ (a.push x).toList) :
    y ∈ a.toList ∨ y = x := by
  simpa [Array.toList_push] using h

theorem items_addForm {r : Row} (h : ItemsSmall r) {o : ℕ} {c : Form} (hs : Small (MainForm.mk o c)) :
    ItemsSmall (r.addForm o c) :=
  ⟨h.1, h.2.1, h.2.2.1, fun f hf => (mem_push_toList hf).elim (h.2.2.2 f) fun e => e ▸ hs⟩

theorem items_add {r : Row} (h : ItemsSmall r) {o : ℕ} {p : Part} {v : Tensor}
    (hs : Small (Term.mk o p v)) : ItemsSmall (r.add o p v) :=
  ⟨fun t ht => (mem_push_toList ht).elim (h.1 t) fun e => e ▸ hs, h.2.1, h.2.2.1, h.2.2.2⟩

theorem items_addUnit {r : Row} (h : ItemsSmall r) {o i : ℕ} {p : Part} {c : E}
    (hs : Small (Single.mk o p i c)) : ItemsSmall (r.addUnit o p i c) :=
  ⟨h.1, fun u hu => (mem_push_toList hu).elim (h.2.1 u) fun e => e ▸ hs, h.2.2.1, h.2.2.2⟩

theorem items_runs {r : Row} (h : ItemsSmall r) {l : List Run} (hl : ∀ w ∈ l, Small w) :
    ItemsSmall { r with runs := r.runs ++ l.toArray } := by
  refine ⟨h.1, h.2.1, fun w hw => ?_, h.2.2.2⟩
  simp only [Array.toList_append, List.toList_toArray, List.mem_append] at hw
  exact hw.elim (h.2.2.1 w) (hl w)

theorem items_finish {r : Row} (h : ItemsSmall r) (k : RowKind) (t : E) :
    ItemsSmall { r with kind := k, target := t } := h

/-- The runs of `switchAddRestF` are small where the pieces' numbers and the vector's size are. -/
theorem restRunsF_small {g : ℕ} {part : Part} {pieces : List SwitchPiece} {coeff : Array F}
    (hg : g < 2 ^ 64) (hc : coeff.size < 2 ^ 64)
    (hp : ∀ p ∈ pieces, p.first < 2 ^ 64 ∧ p.step < 2 ^ 64 ∧ p.start < 2 ^ 64 ∧ p.stop < 2 ^ 64) :
    ∀ w ∈ restRunsF g part pieces coeff, Small w := by
  intro w hw
  simp only [restRunsF, List.mem_map] at hw
  obtain ⟨p, hp', rfl⟩ := hw
  obtain ⟨h1, h2, h3, h4⟩ := hp p hp'
  exact small_run hg h1 h2 (small_coeffs_stretch _ _ _ hc h3 (by omega))

/-- The generic count of a generator row: a plain row, its stretch runs, then the kind. -/
theorem rowLen_gen (R : Row) (hk : R.kind = .plain) (g : ℕ) (part : Part) (ps : List SwitchPiece)
    (tail : Array F) (t : E) :
    rowLen { switchAddRestF R g part ps tail with kind := .generator, target := t } =
      rowLen R + ps.length * (8 + tail.size) + 1 := by
  rw [addRestF_eq]
  have h3 := restRunsF_len g part ps tail
  simp only [rowLen, kindLen, hk, Array.toList_append, List.map_append, List.sum_append]
  try simp only [List.toList_toArray]
  omega

theorem items_gen {R : Row} (h : ItemsSmall R) {g : ℕ} {part : Part} {ps : List SwitchPiece}
    {tail : Array F} (t : E) (hg : g < 2 ^ 64) (hc : tail.size < 2 ^ 64)
    (hp : ∀ p ∈ ps, p.first < 2 ^ 64 ∧ p.step < 2 ^ 64 ∧ p.start < 2 ^ 64 ∧ p.stop < 2 ^ 64) :
    ItemsSmall { switchAddRestF R g part ps tail with kind := .generator, target := t } := by
  rw [addRestF_eq]
  exact items_finish (items_runs h (restRunsF_small hg hc hp)) _ _

theorem rowLen_empty : rowLen ({} : Row) = 8 := rfl

theorem tensorLen_product (f : List F) (s : E) : tensorLen (Tensor.product f s) = 7 + 6 * f.length := by
  simp [tensorLen, Tensor.product] <;> omega

theorem tensorOk_product (f : List F) (s : E) (h : f.length < 2 ^ 64) :
    TensorOk (Tensor.product f s) :=
  ⟨by simpa [Tensor.product] using h, by simp [Tensor.product], by simp [Tensor.product],
    by simp [Tensor.product], by simp [Tensor.product]⟩

theorem formLen_ofTensor (v : Tensor) : formLen (Form.ofTensor v) = 2 + tensorLen v := by
  simp [formLen, Form.ofTensor] <;> omega

/-! ## 3. The switch's frame at the stored files -/

open VerifiableInference.PlanWritten (proofSizedFull)
open VerifiableInference.Desc.Own (swFrame swCarried swOldSamples swRows formMade padMade)

/-- The stored request's shape. -/
def reqW : Params.ReqShape := proofSizedFull.request

/-- The stored codes. -/
def codesW : Codes := proofSizedFull.codes

/-- **The last switch's target**: upstream's group `nSeg` of the stored request. -/
def TW : SwitchTarget := ((reqGroups reqW).getD nSeg {}).target

theorem reqGroupsFrom_get (s : Params.ReqShape) : ∀ (count l : ℕ) (alive : List ReqAlive) (i : ℕ),
    i < count → ∃ a, (reqGroupsFrom s count l alive)[i]? = some (reqGroupAt s (l + i) a).1
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | count + 1, l, alive, 0, _ => ⟨alive, rfl⟩
  | count + 1, l, alive, i + 1, h => by
    obtain ⟨a, ha⟩ := reqGroupsFrom_get s count (l + 1) _ i (by omega)
    exact ⟨a, by rw [show l + (i + 1) = l + 1 + i by omega]; exact ha⟩

theorem links_eq : reqW.link.length = 25 := by decide +kernel

/-- The target is that of `reqGroupAt` at `nSeg`, for some list of living messages. -/
theorem TW_at : ∃ a, TW = (reqGroupAt reqW nSeg a).1.target := by
  obtain ⟨a, ha⟩ := reqGroupsFrom_get reqW (reqW.link.length + 1) 0 [] nSeg
    (by rw [links_eq, nSeg_eq]; omega)
  refine ⟨a, ?_⟩
  unfold TW
  rw [reqGroups_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray, ha, Nat.zero_add]
  rfl

/-- **Its shape and cuts do not read the living messages** (upstream `reqGroupAt`: `carried`, the
two cuts). -/
theorem TW_shape : TW.shape = (reqGroupAt reqW nSeg []).1.target.shape := by
  obtain ⟨a, ha⟩ := TW_at; rw [ha]; rfl

theorem TW_main : TW.main = (reqGroupAt reqW nSeg []).1.target.main := by
  obtain ⟨a, ha⟩ := TW_at; rw [ha]; rfl

theorem TW_rest : TW.rest = (reqGroupAt reqW nSeg []).1.target.rest := by
  obtain ⟨a, ha⟩ := TW_at; rw [ha]; rfl

/-- The same target with no living messages (its shape and cuts are `TW`'s; evaluated cheaply, where
`reqGroups` itself costs gigabytes). -/
def TWs : SwitchTarget := (reqGroupAt reqW nSeg []).1.target

/-- The old main code and mask code (the request's), the new group's code. -/
def codeW : Code := codesW.base.getD reqW.code default
def zkW : Code := codesW.mask.getD reqW.maskCode default
def newCodeW : Code := codesW.base.getD TWs.shape.code default

/-- The places of the rest in the new group, the old rows' layout of the rest, the new group's row
bits and table bits, the bits of the table that takes the rest. -/
def placesW : SwitchPlaces := SwitchPlaces.make codesW TWs
def oldW : SingleRows := { code := reqW.code, maskCode := reqW.maskCode, masks := 2 }
def partsW : SwitchParts := switchParts { codes := codesW } oldW
def rbW : ℕ := switchRowBits TWs .main
def tbW : ℕ := rbW + newCodeW.logEll
def restBitsW : ℕ :=
  Statement.tableBits { codes := codesW, oracles := #[{ shape := TWs.shape }] } 0 TWs.rest.part
def boxW : Array (Option SwitchBox) := (Array.range 2).map fun j =>
  if powerOfTwo zkW.ell then switchBox placesW (partsW.maskAt.getD j 0) (ceilLog2 zkW.ell) else none

/-- **The stored frame** (the new group's message `g`). -/
def frameW (g : ℕ) : SwitchFrame :=
  { g := g, restPart := TWs.rest.part, code := codeW, zk := zkW, rowBits := rbW, tableBits := tbW,
    restBits := restBitsW, mainCut := TWs.main, places := placesW, parts := partsW, kept := [],
    mainTail := switchPieces placesW partsW.mainTailAt codeW.r
    keptTail := partsW.keptTailAt.map fun a => switchPieces placesW a codeW.r
    box := boxW
    maskMessage := (Array.range 2).map fun j =>
      if (boxW.getD j none).isSome then [] else switchPieces placesW (partsW.maskAt.getD j 0) zkW.ell
    maskTail := partsW.maskTailAt.map fun a => switchPieces placesW a zkW.r }

/-- **What the caller supplies of the switch's inputs** (K2-2): the statement's codes are the stored
ones, the target's shape and cuts are `TW`'s, the old rows have the request's codes, two masks and no
kept member, and the new group's message `g` has the target's shape. -/
structure FrameAt (S : Statement) (old : SingleRows) (T : SwitchTarget) (g : ℕ) : Prop where
  codes : S.codes = codesW
  shape : T.shape = TW.shape
  main : T.main = TW.main
  rest : T.rest = TW.rest
  code : old.code = reqW.code
  maskCode : old.maskCode = reqW.maskCode
  masks : old.masks = 2
  keptRows : old.keptRows = 0
  kept : switchKept old = #[]
  gShape : (S.oracles[g]?).map (·.shape) = some TW.shape

theorem FrameAt.shape' {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    (h : FrameAt S old T g) : T.shape = TWs.shape := h.shape.trans TW_shape
theorem FrameAt.main' {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    (h : FrameAt S old T g) : T.main = TWs.main := h.main.trans TW_main
theorem FrameAt.rest' {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    (h : FrameAt S old T g) : T.rest = TWs.rest := h.rest.trans TW_rest
theorem FrameAt.gShape' {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    (h : FrameAt S old T g) : (S.oracles[g]?).map (·.shape) = some TWs.shape := by
  rw [h.gShape, TW_shape]; rfl

theorem codeW_some : codesW.base[reqW.code]? = some codeW := by decide +kernel
theorem zkW_some : codesW.mask[reqW.maskCode]? = some zkW := by decide +kernel
theorem newCodeW_some : codesW.base[TWs.shape.code]? = some newCodeW := by
  decide +kernel

theorem places_eq {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    (h : FrameAt S old T g) : SwitchPlaces.make codesW T = placesW := by
  have hT : ∀ p, switchRowLength codesW T p = switchRowLength codesW TWs p := fun p => by
    cases p <;> simp [switchRowLength, h.shape']
  simp only [placesW, SwitchPlaces.make, switchRowBits, hT, h.rest', h.shape']
  all_goals rfl

theorem parts_eq {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    (h : FrameAt S old T g) : switchParts S old = partsW := by
  have hk : switchKept ({ code := reqW.code, maskCode := reqW.maskCode, masks := 2 } : SingleRows) =
    #[] := by decide +kernel
  simp only [partsW, switchParts, h.codes, h.code, h.maskCode, h.masks, h.keptRows, h.kept, oldW,
    hk, Array.foldl_empty]

theorem restBits_eq {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    (h : FrameAt S old T g) : S.tableBits g TWs.rest.part = restBitsW := by
  obtain ⟨x, hx, hxs⟩ := Option.map_eq_some_iff.1 h.gShape'
  simp only [restBitsW, Statement.tableBits, Statement.rowBits, Statement.placeBits, hx,
    h.codes, hxs]
  all_goals rfl

theorem rowBits_eq {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    (h : FrameAt S old T g) : switchRowBits T .main = rbW := by
  simp only [rbW, switchRowBits, h.shape']

/-- **At the stored inputs the frame is `frameW g`.** -/
theorem frame_eq {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ} {anew : Array ℕ}
    {W : SwitchFrame} (h : FrameAt S old T g) (hW : swFrame S old T g anew = some W) :
    W = frameW g := by
  have hp := places_eq h
  have hq := parts_eq h
  have hr := restBits_eq h
  have hb := rowBits_eq h
  unfold swFrame at hW
  simp only [h.codes, h.code, h.maskCode, h.shape', codeW_some, zkW_some, newCodeW_some, h.kept,
    hp, hq, hr, hb, h.masks, h.main', h.rest'] at hW
  by_cases ha : anew.size = 0
  · simp [ha] at hW
    subst hW
    simp [frameW, tbW, boxW]
  · simp [ha] at hW

/-! ## 4. The generator rows at the stored frame -/

/-- The main generator row's bound: the empty row, the lifted message form (one tensor of `logEll`
pairs and the lift's inserted pairs), one stretch run per piece of the main tail, the kind. -/
def mainB : ℕ :=
  8 + (1 + (2 + (7 + 6 * codeW.logEll) + 6 * ((rbW - TWs.main.bits) +
    (tbW - (codeW.logEll + (rbW - TWs.main.bits)))))) +
    (switchPieces placesW partsW.mainTailAt codeW.r).length * (8 + codeW.r) + 1

/-- Mask generator row j's bound (its message is a box: one tensor on the rest's table). -/
def maskB (j : ℕ) : ℕ :=
  match boxW.getD j none with
  | some b => 8 + (2 + (7 + 6 * ceilLog2 zkW.ell + 6 * b.shift +
      6 * (restBitsW - b.shift - ceilLog2 zkW.ell))) +
      ((partsW.maskTailAt.map fun a => switchPieces placesW a zkW.r).getD j []).length *
        (8 + zkW.r) + 1
  | none => 0

/-- **The numbers of a generator row, at most.** -/
def genLen : ℕ := max mainB (max (maskB 0) (maskB 1))

set_option maxRecDepth 100000 in
theorem genLen_eq : genLen = 384 := by decide +kernel

set_option maxRecDepth 100000 in
theorem box_some : ∀ j < 2, (boxW.getD j none).isSome := by decide +kernel

/-- The pieces' numbers (the main tail's, the mask tails') are below 2^64. -/
abbrev PiecesSmall (ps : List SwitchPiece) : Prop :=
  ∀ p ∈ ps, p.first < 2 ^ 64 ∧ p.step < 2 ^ 64 ∧ p.start < 2 ^ 64 ∧ p.stop < 2 ^ 64

set_option maxRecDepth 100000 in
theorem mainTail_small : PiecesSmall (switchPieces placesW partsW.mainTailAt codeW.r) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem maskTail_small : ∀ j < 2,
    PiecesSmall ((partsW.maskTailAt.map fun a => switchPieces placesW a zkW.r).getD j []) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem box_small : ∀ j < 2, (boxW.getD j none).all (fun b => decide (b.shift ≤ 64) &&
    decide (ceilLog2 zkW.ell + b.shift + (restBitsW - b.shift - ceilLog2 zkW.ell) ≤ 64)) = true := by
  decide +kernel

theorem consts_small : codeW.logEll ≤ 64 ∧ codeW.r ≤ 2 ^ 32 ∧ zkW.r ≤ 2 ^ 32 ∧
    rbW - TWs.main.bits + (tbW - (codeW.logEll + (rbW - TWs.main.bits))) ≤ 64 := by
  decide +kernel

theorem size_extract_le {α : Type} (a : Array α) (s n : ℕ) : (a.extract s n).size ≤ n := by
  simp only [Array.size_extract]; omega

theorem tail_le (c : Code) (x : ℕ) : (generatorTail c x).size ≤ c.r := by
  simp only [generatorTail, Array.size_map]; exact size_extract_le _ _ _

/-- **Every generator row at the stored frame has at most `genLen` numbers, each below 2^64.** -/
theorem gen_ok {g : ℕ} (hg : g < 2 ^ 64) {old : SingleRows} (hm : old.masks = 2) (x : ℕ)
    (sym : ℕ → E) : ∀ r ∈ switchGenerators (frameW g) old x sym, rowLen r ≤ genLen ∧ Small r := by
  have hlen := genLen_eq
  intro r hr
  obtain ⟨c1, c2, c3, c4⟩ := consts_small
  rcases List.mem_cons.1 hr with hr | hr
  · -- the main generator row
    subst hr
    dsimp only [frameW]
    have hl := rowLen_gen (({} : Row).addForm g (switchLift (Form.ofTensor (Tensor.product
      ((generatorAt codeW x).f.take codeW.logEll) (ofF (generatorAt codeW x).messageScale)))
      codeW.logEll TWs.main rbW tbW)) rfl g TWs.rest.part (switchPieces placesW partsW.mainTailAt codeW.r)
      (generatorTail codeW x) (sym 0)
    rw [rowLen_addForm, rowLen_empty, formLen_lift, formLen_ofTensor, tensorLen_product] at hl
    have ht := tail_le codeW x
    have hf : ((generatorAt codeW x).f.take codeW.logEll).length ≤ codeW.logEll := by
      simp only [List.length_take]; omega
    have hm := Nat.mul_le_mul_left (switchPieces placesW partsW.mainTailAt codeW.r).length
      (show 8 + (generatorTail codeW x).size ≤ 8 + codeW.r by omega)
    simp only [Form.ofTensor, List.length_singleton, mul_one] at hl
    have hb : mainB ≤ genLen := le_max_left _ _
    have hbound := le_trans (le_of_eq hl) (by unfold mainB at hb; omega : _ ≤ genLen)
    refine ⟨hbound, small_of_items ?_ (lt_of_le_of_lt hbound (by rw [hlen]; norm_num))⟩
    refine items_gen (items_addForm (items_empty _) (small_mainForm hg ⟨by simp [switchLift,
      Form.insertChoice, Form.ofTensor], ?_, by simp [switchLift, Form.insertChoice, Form.ofTensor],
      by simp [switchLift, Form.insertChoice, Form.ofTensor]⟩)) _ hg (by omega) mainTail_small
    intro t ht'
    simp only [switchLift, Form.insertChoice, Form.ofTensor, List.map_cons, List.map_nil,
      List.mem_singleton] at ht'
    subst ht'
    have h0 := tensorOk_product ((generatorAt codeW x).f.take codeW.logEll)
      (ofF (generatorAt codeW x).messageScale) (by omega)
    refine tensorOk_insertChoice (tensorOk_insertChoice h0 _ _ _ ?_ ?_) _ _ _ ?_ ?_
    · simp only [Tensor.product, List.length_map]; omega
    · simp [Tensor.product]
    · rw [insertChoice_pairs]; simp only [Tensor.product, List.length_map]; omega
    · simp [Tensor.insertChoice, Tensor.product]
  · -- a mask generator row (its message is a box)
    rcases List.mem_append.1 hr with hk | hr
    · have hk' : r ∈ ([] : List Row) := hk
      simp at hk'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    have hj : j < 2 := hm ▸ List.mem_range.1 hj
    dsimp only [frameW]
    obtain ⟨b, hbx⟩ := Option.isSome_iff_exists.1 (box_some j hj)
    have hbs := box_small j hj
    simp only [hbx, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at hbs
    obtain ⟨d1, d2⟩ := hbs
    simp only [hbx]
    have hl := rowLen_gen (({} : Row).add g TWs.rest.part (switchOnBox b (Tensor.product
      ((generatorAt zkW (shortPosition zkW.logN x)).f.take (ceilLog2 zkW.ell))
      (ofF (generatorAt zkW (shortPosition zkW.logN x)).messageScale)) (ceilLog2 zkW.ell) restBitsW))
      rfl g TWs.rest.part ((partsW.maskTailAt.map fun a => switchPieces placesW a zkW.r).getD j [])
      (generatorTail zkW (shortPosition zkW.logN x)) (sym (old.maskRow j))
    rw [rowLen_add, rowLen_empty] at hl
    simp only [switchOnBox, tensorLen_insertChoice, tensorLen_product] at hl
    have ht := tail_le zkW (shortPosition zkW.logN x)
    have hf : ((generatorAt zkW (shortPosition zkW.logN x)).f.take (ceilLog2 zkW.ell)).length ≤
        ceilLog2 zkW.ell := by simp only [List.length_take]; omega
    have hm := Nat.mul_le_mul_left
      ((partsW.maskTailAt.map fun a => switchPieces placesW a zkW.r).getD j []).length
      (show 8 + (generatorTail zkW (shortPosition zkW.logN x)).size ≤ 8 + zkW.r by omega)
    have hmj : maskB j ≤ genLen := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hmb : maskB j = 8 + (2 + (7 + 6 * ceilLog2 zkW.ell + 6 * b.shift +
        6 * (restBitsW - b.shift - ceilLog2 zkW.ell))) +
        ((partsW.maskTailAt.map fun a => switchPieces placesW a zkW.r).getD j []).length *
          (8 + zkW.r) + 1 := by simp only [maskB, hbx]
    have hbound := le_trans (le_of_eq hl) (by rw [hmb] at hmj; omega : _ ≤ genLen)
    refine ⟨hbound, small_of_items ?_ (lt_of_le_of_lt hbound (by rw [hlen]; norm_num))⟩
    refine items_gen (items_add (items_empty _) (small_term hg ?_)) _ hg (by omega)
      (maskTail_small j hj)
    have h0 := tensorOk_product ((generatorAt zkW (shortPosition zkW.logN x)).f.take
      (ceilLog2 zkW.ell)) (ofF (generatorAt zkW (shortPosition zkW.logN x)).messageScale) (by omega)
    simp only [switchOnBox]
    refine tensorOk_insertChoice (tensorOk_insertChoice h0 _ _ _ ?_ ?_) _ _ _ ?_ ?_
    · simp only [Tensor.product, List.length_map]; omega
    · simp [Tensor.product]
    · rw [insertChoice_pairs]; simp only [Tensor.product, List.length_map]; omega
    · simp [Tensor.insertChoice, Tensor.product]

/-! ## 5. The switch's rows: the carried claim, then the generator rows -/

theorem mem_of_mapM {α β : Type} (f : α → Option β) (l : List α) :
    ∀ (ys : List β), l.mapM f = some ys → ∀ y ∈ ys, ∃ a ∈ l, f a = some y := by
  induction l with
  | nil =>
    intro ys h y hy
    simp at h
    subst h
    exact absurd hy List.not_mem_nil
  | cons a l ih =>
    intro ys h
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', ha', e⟩ := ih bs hl y hy
          exact ⟨a', List.mem_cons_of_mem _ ha', e⟩

/-- **The rows the switch makes at the stored inputs**: the carried claim first, then generator rows
of the stored frame (there is no kept member, so no old sample row). -/
theorem swRows_shape {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ} {anew : Array ℕ}
    {pos : Positions} {y : Array E} {rows : List Row} (h : FrameAt S old T g)
    (hs : swRows S old T g anew pos y = some rows) :
    ∃ c, swCarried (frameW g) old = some c ∧ ∃ gs, rows = c :: gs ∧
      ∀ r ∈ gs, ∃ x sym, r ∈ switchGenerators (frameW g) old x sym := by
  unfold swRows at hs
  obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨W, hW, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨c, hc, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨samples, hsm, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨gens, hg, hs⟩ := Option.bind_eq_some_iff.1 hs
  cases hs
  have hWe := frame_eq h hW
  subst hWe
  have hsm' : swOldSamples S (frameW g) = some [] := by first | rfl | simp [swOldSamples, frameW]
  rw [hsm'] at hsm
  cases hsm
  refine ⟨c, hc, gens.flatten, rfl, fun r hr => ?_⟩
  obtain ⟨l, hl, hrl⟩ := List.mem_flatten.1 hr
  obtain ⟨x, -, hx⟩ := mem_of_mapM _ _ _ hg l hl
  obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 hx
  cases hi
  exact ⟨x, _, hrl⟩

/-! ## 6. The carried row: the old claim lifted, the old mask coefficients written out -/

/-- The runs that `switchAddRestE` adds: one written-out slice a piece. -/
def restRunsE (g : ℕ) (part : Part) (pieces : List SwitchPiece) (coeff : Array E) : List Run :=
  pieces.map fun p => ⟨g, part, p.first, p.step, .own (coeff.extract p.start p.stop)⟩

theorem addRestE_eq (r : Row) (g : ℕ) (part : Part) (pieces : List SwitchPiece) (coeff : Array E) :
    switchAddRestE r g part pieces coeff =
      { r with runs := r.runs ++ (restRunsE g part pieces coeff).toArray } := by
  unfold switchAddRestE
  induction pieces generalizing r with
  | nil => cases r; simp [restRunsE]
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    cases r
    simp only [Row.addRun, restRunsE, List.map_cons, Row.mk.injEq, true_and, and_true]
    apply Array.toList_inj.1
    simp

/-- The pieces of the two old mask coefficient vectors (each as long as the mask code's message). -/
def dPieces (j : ℕ) : List SwitchPiece := switchPieces placesW (partsW.maskAt.getD j 0) zkW.ell

/-- Their written-out numbers. -/
def cdB : ℕ := ((dPieces 0).map fun p => 6 + 3 * (p.stop - p.start)).sum +
  ((dPieces 1).map fun p => 6 + 3 * (p.stop - p.start)).sum

set_option maxRecDepth 100000 in
theorem cdB_eq : cdB = 49164 := by decide +kernel

theorem carried_eq {g : ℕ} {old : SingleRows} (hm : old.masks = 2) (hk : old.kept = #[]) :
    swCarried (frameW g) old = some { (List.range 2).foldl (fun r j =>
      switchAddRestE r g TWs.rest.part (switchPieces placesW (partsW.maskAt.getD j 0)
        (old.d.getD j #[]).size) (old.d.getD j #[]))
      (({} : Row).addForm g (switchLift old.c codeW.logEll TWs.main rbW tbW)) with
        target := old.target } := by
  simp only [swCarried, frameW, hk, hm]
  first | rfl | simp

/-- **The carried row from its parts** at the stored frame: the claim `c` lifted onto the new group,
the two old mask coefficient vectors `d0`, `d1` written out one run a piece, the target. -/
def carriedRowW (g : ℕ) (c : Form) (d0 d1 : Array E) (t : E) : Row :=
  { switchAddRestE (switchAddRestE (({} : Row).addForm g (switchLift c codeW.logEll TWs.main rbW tbW))
      g TWs.rest.part (switchPieces placesW (partsW.maskAt.getD 0 0) d0.size) d0)
      g TWs.rest.part (switchPieces placesW (partsW.maskAt.getD 1 0) d1.size) d1 with target := t }

/-- **The carried row's numbers that stay cells**: the slot's tag, `g` and the target (SW-0e).
`formLen old.c`, the lift's pairs and `cdB` left the cells: `c` and `d[1]` come from K12
(`K12RecomputeR`, SW-0i/0j; `c` only through a relation), `d[0]` is a blob. -/
def carriedLen : ℕ := 5

theorem carriedLen_eq : carriedW = 3 * carriedLen := rfl

/-- **The carried row is `carriedRowW` of its parts**: `g`, the old claim's `c`, `d[0]`, `d[1]` and
target (no kept form, two masks). -/
theorem carried_ok {g : ℕ} {old : SingleRows} (hm : old.masks = 2) (hk : old.kept = #[]) {c : Row}
    (hc : swCarried (frameW g) old = some c) :
    c = carriedRowW g old.c (old.d.getD 0 #[]) (old.d.getD 1 #[]) old.target := by
  rw [carried_eq hm hk] at hc
  obtain rfl := Option.some.inj hc
  rfl

/-! ## 7. The moment-0 tenant: sample rows of `formMade` at the carrying message's shape -/

theorem rowLen_target (r : Row) (t : E) : rowLen { r with target := t } = rowLen r := rfl

theorem foldl_addUnit {α : Type} (o : ℕ) (f : α → Part) (i : α → ℕ) (c : α → E) :
    ∀ (ps : List α) (R : Row), ItemsSmall R → o < 2 ^ 64 → (∀ p ∈ ps, i p < 2 ^ 64) →
      rowLen (ps.foldl (fun r p => r.addUnit o (f p) (i p) (c p)) R) = rowLen R + 6 * ps.length ∧
      ItemsSmall (ps.foldl (fun r p => r.addUnit o (f p) (i p) (c p)) R)
  | [], R, h, _, _ => by simp [h]
  | p :: ps, R, h, ho, hi => by
    have := foldl_addUnit o f i c ps (R.addUnit o (f p) (i p) (c p))
      (items_addUnit h (small_single ho (hi p (by simp)))) ho (fun q hq => hi q (by simp [hq]))
    simp only [List.foldl_cons, List.length_cons, rowLen_addUnit] at this ⊢
    exact ⟨by rw [this.1]; ring, this.2⟩

-- The carrying message's pad, cube and the sample rows' bound.
set_option maxRecDepth 100000 in
theorem pad_eq : (padMade codesW TWs.shape).map (fun ps => (ps.length, ps.all fun p =>
    decide (p.index < 2 ^ 64))) = some (1, true) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cube_eq : (Send.cube codesW TWs.shape).hasMain = true ∧
    (Send.cube codesW TWs.shape).hasMask = false ∧ (Send.cube codesW TWs.shape).mainBits = 23 := by
  decide +kernel

/-- The numbers of one sample row: the kind, one tensor of at most 23 pairs, one pad entry. -/
def tenRowB : ℕ := 9 + 6 * 1 + (2 + (7 + 6 * 23))

theorem tensorLen_eq (z : List E) (s : E) : tensorLen (Tensor.eq z s) = 7 + 6 * z.length := by
  simp [tensorLen, Tensor.eq] <;> omega

theorem sample_ok {o : ℕ} (ho : o < 2 ^ 64) {seed : SampleSeed} {i : ℕ} {row : Row}
    (h : formMade codesW TWs.shape o seed i = some row) : rowLen row ≤ tenRowB ∧ ItemsSmall row := by
  obtain ⟨c1, c2, c3⟩ := cube_eq
  have hp := pad_eq
  cases hps : padMade codesW TWs.shape with
  | none => simp [hps] at hp
  | some ps =>
    simp only [hps, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.all_eq_true,
      decide_eq_true_eq] at hp
    obtain ⟨hl, hi⟩ := hp
    rcases ps with _ | ⟨p0, _ | ⟨p1, ps⟩⟩
    · simp at hl
    · have hi0 : p0.index < 2 ^ 64 := hi p0 (by simp)
      simp [formMade, hps, c1, c2, c3] at h
      subst h
      have hz : (seed.z.take 23).length ≤ 23 := by simp only [List.length_take]; omega
      have h9 : rowLen ({ kind := .sample } : Row) = 9 := rfl
      constructor
      · rw [rowLen_add, rowLen_addUnit, h9, tensorLen_eq]; simp only [tenRowB]; omega
      · refine items_add (items_addUnit (items_empty _) (small_single ho hi0)) (small_term ho ?_)
        exact ⟨by simp [Tensor.eq] <;> omega, by simp [Tensor.eq], by simp [Tensor.eq],
          by simp [Tensor.eq], by simp [Tensor.eq]⟩
    · simp at hl

/-- **What the caller supplies of the moment-0 tenants** (history): each found tenant's oracle
number is below 2^64, it holds one sample row per answer of the carrying message's shape, each made
by upstream's `formMade` at that shape (the target set by the answer). -/
def TenantAt (s : VerifiableInference.Desc.First.S) : Prop :=
  ∀ x ∈ sent0W, ∀ o b rs, tenantView s x = some (o, b, rs) → o < 2 ^ 64 ∧
    rs.size = TW.shape.answers ∧ ∀ r ∈ rs.toList, ∃ seed i row t,
      formMade codesW TW.shape o seed i = some row ∧ r = { row with target := t }

/-- The numbers of a tenant slot's value. -/
def tenantLen : ℕ := 4 + TW.shape.answers * tenRowB

theorem answers_eq : TW.shape.answers = 1 := by rw [TW_shape]; decide +kernel

theorem sum_le_mul {α : Type} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ a ∈ l, f a ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (by simp); have := ih fun b hb => h b (by simp [hb]); nlinarith

theorem tenant_ok {s : VerifiableInference.Desc.First.S} (ht : TenantAt s) {x : ℕ × ℕ} (hx : x ∈ sent0W) :
    (Ser.enc (tenantView s x)).length ≤ tenantLen ∧ Small (tenantView s x) := by
  cases hv : tenantView s x with
  | none => exact ⟨by rw [enc_tenant_length]; simp only [tenantLen]; omega, small_none⟩
  | some v =>
    obtain ⟨o, b, rs⟩ := v
    obtain ⟨ho, hsz, hrs⟩ := ht x hx o b rs hv
    have hr : ∀ r ∈ rs.toList, rowLen r ≤ tenRowB ∧ Small r := by
      intro r hr
      obtain ⟨seed, i, row, t, hm, rfl⟩ := hrs r hr
      rw [TW_shape] at hm
      have hso := sample_ok ho hm
      refine ⟨by rw [rowLen_target]; exact hso.1, small_of_items hso.2 ?_⟩
      rw [rowLen_target]; have := hso.1; simp only [tenRowB] at this; omega
    have hsum := sum_le_mul rs.toList rowLen tenRowB fun r h => (hr r h).1
    rw [Array.length_toList, hsz] at hsum
    have ha := answers_eq
    refine ⟨?_, small_some (small_pair (small_nat ho) (small_pair (small_bool b)
      (small_array (by rw [hsz, ha]; norm_num) fun r h => (hr r h).2)))⟩
    rw [enc_tenant_length]
    rw [ha, one_mul] at hsum
    simp only [ite_self, tenantLen, ha, one_mul]
    omega

/-- The tenant slot's width: `3 · tenantLen = 498` cells. The position rows alone would need
`3 · (1 + genLen) = 1155` cells a slot. -/
theorem tenantLen_eq : tenantLen = 166 := by
  simp only [tenantLen, answers_eq, tenRowB]


/-! ## 8. The hand-off at the stored files (SW-0e): the recipes and the record's laid fragment -/

/-- **A generator row's stretch tail** (upstream's `generatorTail`) at the draw `x`: the main row (it
has a form) reads the main code's tail at `x`, a mask row (no form) the mask code's at
`x mod 2^logN` (`shortPosition`). -/
def tailAt (x : ℕ) (r : Row) : Array F :=
  if r.forms.isEmpty then generatorTail zkW (shortPosition zkW.logN x) else generatorTail codeW x

/-- A row with its target set to `t`. -/
def setTarget (t : E) (r : Row) : Row := { r with target := t }

/-- **Generator row `m` of the draw `x`, with the target `t`** (SW-0i): the stored frame's row with
the target put in. -/
def genAt (g x m : ℕ) (t : E) : Row :=
  setTarget t (((switchGenerators (frameW g) oldW x fun _ => OnBytes.zeroE)[m]?).getD {})

/-- **The generator rows' recipe**: generator row `k` is row `k % 3` of draw `k / 3`
(`perDraw_eq`). -/
def genW (g : ℕ) : Option Positions → ℕ → E → Row
  | none, _, _ => {}
  | some p, k, t => genAt g ((p.draws.toList[k / 3]?).getD 0) (k % 3) t

/-- **The stored recipes**: the carried row's shape at the stored frame, the generator rows. -/
def recipesW : Recipes := ⟨carriedRowW, genW⟩

/-- A row of the shape `switchAddRestF` makes on a row without runs keeps its tail. -/
theorem setTail_gen (R : Row) (hR : R.runs = #[]) (g : ℕ) (part : Part) (ps : List SwitchPiece)
    (tail : Array F) (k : RowKind) (t : E) :
    setTail tail { switchAddRestF R g part ps tail with kind := k, target := t } =
      { switchAddRestF R g part ps tail with kind := k, target := t } := by
  apply setTail_of_runs
  intro w hw
  rw [addRestF_eq] at hw
  simp only [hR, Array.empty_append, List.mem_toArray, restRunsF, List.mem_map] at hw
  obtain ⟨p, -, rfl⟩ := hw
  rfl

theorem tailAt_main {x : ℕ} {r : Row} (h : r.forms.isEmpty = false) :
    tailAt x r = generatorTail codeW x := by
  rw [tailAt, if_neg (show ¬ (r.forms.isEmpty = true) by simp [h])]

theorem tailAt_mask {x : ℕ} {r : Row} (h : r.forms.isEmpty = true) :
    tailAt x r = generatorTail zkW (shortPosition zkW.logN x) := by
  rw [tailAt, if_pos h]

/-- **Every generator row at the stored frame keeps its tail's recipe.** -/
theorem gen_tail {g : ℕ} {old : SingleRows} (hm : old.masks = 2) (x : ℕ) (sym : ℕ → E) :
    ∀ r ∈ switchGenerators (frameW g) old x sym, setTail (tailAt x r) r = r := by
  intro r hr
  rcases List.mem_cons.1 hr with hr | hr
  · -- the main generator row
    subst hr
    dsimp only [frameW]
    rw [tailAt_main]
    · exact setTail_gen _ (by rfl) _ _ _ _ _ _
    · rw [addRestF_eq]; rfl
  · -- a mask generator row (its message is a box)
    rcases List.mem_append.1 hr with hk | hr
    · have hk' : r ∈ ([] : List Row) := hk
      simp at hk'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    have hj : j < 2 := hm ▸ List.mem_range.1 hj
    dsimp only [frameW]
    obtain ⟨b, hbx⟩ := Option.isSome_iff_exists.1 (box_some j hj)
    simp only [hbx]
    rw [tailAt_mask]
    · exact setTail_gen _ (by rfl) _ _ _ _ _ _
    · rw [addRestF_eq]; rfl

/-- **A draw lays three generator rows** (main, two masks; no kept member). -/
theorem gens_length {g : ℕ} {old : SingleRows} (hm : old.masks = 2) (x : ℕ) (sym : ℕ → E) :
    (switchGenerators (frameW g) old x sym).length = 3 := by
  simp only [switchGenerators, frameW, List.foldl_nil, List.reverse_nil, List.length_append,
    List.length_cons, List.length_nil, List.length_map, List.length_range, hm]

theorem setTarget_setTarget (t t' : E) (r : Row) : setTarget t (setTarget t' r) = setTarget t r :=
  rfl

theorem setTarget_self (r : Row) : setTarget r.target r = r := by
  cases r
  rfl

/-- **Up to their targets, a draw's generator rows read neither the symbols nor `old` beyond its
number of masks** (any frame without kept members). -/
theorem gens_map_setTarget (W : SwitchFrame) (hk : W.kept = []) {old old' : SingleRows}
    (hm : old.masks = old'.masks) (x : ℕ) (sym sym' : ℕ → E) (t : E) :
    (switchGenerators W old x sym).map (setTarget t) =
      (switchGenerators W old' x sym').map (setTarget t) := by
  simp only [switchGenerators, hk, hm, List.foldl_nil, List.reverse_nil, List.map_cons,
    List.map_append, List.map_nil, List.map_map]
  rfl

/-- **A generator row is the plan's but for its target** (SW-0i): with the targets set to zero,
the rows of a draw at the stored frame are those of `oldW` with zero symbols. -/
theorem gens_setTarget {g : ℕ} {old : SingleRows} (hm : old.masks = 2) (x : ℕ) (sym : ℕ → E) :
    (switchGenerators (frameW g) old x sym).map (setTarget OnBytes.zeroE) =
      (switchGenerators (frameW g) oldW x fun _ => OnBytes.zeroE).map (setTarget OnBytes.zeroE) :=
  gens_map_setTarget (frameW g) rfl hm x sym _ _

/-- **Each generator row is its recipe at its target** (SW-0i). -/
theorem genAt_eq {g : ℕ} {old : SingleRows} (hm : old.masks = 2) {x : ℕ} {sym : ℕ → E} {m : ℕ}
    {r : Row} (h : (switchGenerators (frameW g) old x sym)[m]? = some r) :
    genAt g x m r.target = r := by
  have e := congrArg (fun l : List Row => l[m]?) (gens_setTarget (g := g) hm x sym)
  simp only [List.getElem?_map, h, Option.map_some] at e
  cases h0 : (switchGenerators (frameW g) oldW x fun _ => OnBytes.zeroE)[m]? with
  | none => simp [h0] at e
  | some r0 =>
    simp only [h0, Option.map_some, Option.some.injEq] at e
    rw [genAt, h0, Option.getD_some]
    calc setTarget r.target r0 = setTarget r.target (setTarget OnBytes.zeroE r0) := rfl
      _ = setTarget r.target (setTarget OnBytes.zeroE r) := by first | rw [← e] | rw [e]
      _ = r := by rw [setTarget_setTarget, setTarget_self]

theorem mapM_getElem {α β : Type} (f : α → Option β) : ∀ (l : List α) (ys : List β),
    l.mapM f = some ys → ys.length = l.length ∧
      ∀ i (h1 : i < l.length) (h2 : i < ys.length), f l[i] = some ys[i]
  | [], ys, h => by
    simp at h
    subst h
    exact ⟨rfl, fun i h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | a :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        obtain ⟨e, ih⟩ := mapM_getElem f l bs hl
        refine ⟨by simp [e], fun i h1 h2 => ?_⟩
        cases i with
        | zero => simpa using ha
        | succ i => simpa using ih i (by simpa using h1) (by simpa using h2)

theorem flatten_getElem?_three {α : Type} : ∀ (L : List (List α)) (k : ℕ),
    (∀ l ∈ L, l.length = 3) → L.flatten[k]? = (L[k / 3]?).bind fun l => l[k % 3]?
  | [], k, _ => by simp
  | a :: L, k, h => by
    have ha : a.length = 3 := h a (by simp)
    rw [List.flatten_cons]
    by_cases hk : k < 3
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk] <;> simp
    · rw [List.getElem?_append_right (by omega), ha,
        flatten_getElem?_three L (k - 3) (fun l hl => h l (by simp [hl]))]
      have e1 : k / 3 = (k - 3) / 3 + 1 := by omega
      have e2 : k % 3 = (k - 3) % 3 := by omega
      simp only [e1, e2, List.getElem?_cons_succ]

/-- **The rows the switch makes at the stored inputs, draw by draw**: the carried claim, then three
generator rows per draw, in the order of the draws. -/
theorem swRows_gens {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ} {anew : Array ℕ}
    {pos : Positions} {y : Array E} {rows : List Row} (h : FrameAt S old T g)
    (hs : swRows S old T g anew pos y = some rows) :
    ∃ c, swCarried (frameW g) old = some c ∧ ∃ gens : List (List Row), rows = c :: gens.flatten ∧
      gens.length = pos.draws.toList.length ∧
      ∀ i (h1 : i < pos.draws.toList.length) (h2 : i < gens.length),
        ∃ sym, gens[i] = switchGenerators (frameW g) old pos.draws.toList[i] sym := by
  unfold swRows at hs
  obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨W, hW, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨c, hc, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨samples, hsm, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨gens, hg, hs⟩ := Option.bind_eq_some_iff.1 hs
  cases hs
  have hWe := frame_eq h hW
  subst hWe
  have hsm' : swOldSamples S (frameW g) = some [] := by first | rfl | simp [swOldSamples, frameW]
  rw [hsm'] at hsm
  cases hsm
  obtain ⟨hlen, hget⟩ := mapM_getElem _ _ _ hg
  refine ⟨c, hc, gens, rfl, hlen, fun i h1 h2 => ?_⟩
  obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.1 (hget i h1 h2)
  exact ⟨_, (Option.some.inj hk).symm⟩

theorem fragW_eq {f f' : FragW} (h1 : f.carried = f'.carried) (h2 : f.position = f'.position)
    (h3 : f.sample0 = f'.sample0) (h4 : f.positions = f'.positions) : f = f' := by
  obtain ⟨a, b, c, d⟩ := f
  obtain ⟨a', b', c', d'⟩ := f'
  simp only [FragW.mk.injEq]
  exact ⟨h1, h2, h3, h4⟩

/-- **The laid fragment of a record** at the stored inputs (SW-0i): the carried row's `g` and
target from the old claim and its `d[0]` as Batch's blob value `v` (`old.d[0]? = some v.1` in
`expand_stored`), the generator rows' targets, the tenants and positions as in `fragW`. -/
def fragBW (g : ℕ) (old : SingleRows) (v : CanonD) (s : VerifiableInference.Desc.First.S) : FragB :=
  ⟨some (g, old.target, v), (fragW s).position.map (Option.map Row.target), (fragW s).sample0,
    (fragW s).positions⟩

/-- **The record's fragment is the expansion of its laid fragment at the old claim's `c`, `d[1]`**
(honest side, SW-0e/SW-0i/SW-0j): where the last group holds exactly the rows the switch made at
the stored inputs (`FrameAt`, `swRows`), the finish's positions are the switch's, the old claim has
no kept form and `d[0]` is Batch's blob value `v`. -/
theorem expand_old {S0 : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    {anew : Array ℕ} {pos : Positions} {y : Array E} {rows : List Row}
    {s : VerifiableInference.Desc.First.S} (h : FrameAt S0 old T g) (hk : old.kept = #[])
    (hs : swRows S0 old T g anew pos y = some rows)
    (hG : (s.st.groups[nSeg]?).map (fun G => G.rows.toList) = some rows)
    (hp : positionsOf s = some pos) {v : CanonD} (hv : old.d[0]? = some v.1) :
    (fragBW g old v s).expand recipesW old.c (old.d.getD 1 #[]) = fragW s := by
  have hd0 : old.d.getD 0 #[] = v.1 := by
    rw [Array.getD_eq_getD_getElem?, hv, Option.getD_some]
  obtain ⟨c, hc, gens, hrows, hlen, hget⟩ := swRows_gens h hs
  have hrow : ∀ j, rowAt s j = rows[j]? := by
    intro j
    unfold rowAt
    cases hgs : s.st.groups[nSeg]? with
    | none => simp [hgs] at hG
    | some G =>
      simp only [hgs, Option.map_some, Option.some.injEq] at hG
      simp only [Option.bind_some]
      rw [← hG, Array.getElem?_toList]
  have hlen3 : ∀ l ∈ gens, l.length = 3 := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    obtain ⟨sym, hsym⟩ := hget j (hlen ▸ hj) hj
    rw [hsym]
    exact gens_length h.masks _ _
  refine fragW_eq ?_ ?_ rfl rfl
  · show Vector.replicate nCarried (some (carriedRowW g old.c v.1 (old.d.getD 1 #[]) old.target)) =
      (fragW s).carried
    apply Vector.ext
    intro j hj
    have hj0 : j = 0 := Nat.lt_one_iff.1 (nCarried_eq ▸ hj)
    subst hj0
    simp only [Vector.getElem_replicate, fragW, Vector.getElem_ofFn]
    rw [hrow, hrows, List.getElem?_cons_zero, carried_ok h.masks hk hc, hd0]
  · apply Vector.ext
    intro j hj
    simp only [FragB.expand, fragBW, recipesW, Vector.getElem_ofFn, Fin.getElem_fin,
      Vector.getElem_map]
    have e : (fragW s).position[j] = rowAt s (nCarried + j) := by
      simp only [fragW, Vector.getElem_ofFn]
    rw [e, show (fragW s).positions = some pos from hp]
    cases hr : rowAt s (nCarried + j) with
    | none => rfl
    | some r =>
      have hf : gens.flatten[j]? = some r := by
        rw [← hr, hrow, hrows, nCarried_eq, Nat.add_comm, List.getElem?_cons_succ]
      rw [flatten_getElem?_three gens j hlen3] at hf
      obtain ⟨l, hl, hrl⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.1 hl
      have hx : j / 3 < pos.draws.toList.length := hlen ▸ hil
      obtain ⟨sym, hsym⟩ := hget (j / 3) hx hil
      rw [hsym] at hrl
      show some (genAt g ((pos.draws.toList[j / 3]?).getD 0) (j % 3) r.target) = some r
      rw [List.getElem?_eq_getElem hx, Option.getD_some, genAt_eq h.masks hrl]

/-- **The record's fragment is the expansion of its laid fragment, up to the carried form**
(SW-0j, relational `AtR`): where K12's relation accepts the old claim's form and K12's `d[1]` is the
old claim's (`K12RecomputeR.AtR`), the laid fragment expands to `fragW s` at a form `c'` with
`R.rel i c'` (`ExpandsR`: equal everywhere, the carried row being `carriedRowW g c' …`, i.e.
`switchLift c' …`; the witness is the old claim's `c`). Generator rows do not read `c`
(`gens_map_setTarget`). -/
theorem expand_stored {S0 : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    {anew : Array ℕ} {pos : Positions} {y : Array E} {rows : List Row}
    {s : VerifiableInference.Desc.First.S} (h : FrameAt S0 old T g) (hk : old.kept = #[])
    (hs : swRows S0 old T g anew pos y = some rows)
    (hG : (s.st.groups[nSeg]?).map (fun G => G.rows.toList) = some rows)
    (hp : positionsOf s = some pos) {v : CanonD} (hv : old.d[0]? = some v.1) {I : Type}
    (R : K12RecomputeR I) {i : I} (hR : R.AtR i old) :
    (fragBW g old v s).ExpandsR recipesW R i (fragW s) := by
  obtain ⟨-, -, hc, hd⟩ := hR
  refine ⟨old.c, hc, ?_⟩
  rw [← hd]
  exact expand_old h hk hs hG hp hv

/-- **The laid fragment of a record fits** (`FitsShape`): `g` below 2^64, the moment-0 tenants as
`TenantAt` says, the positions of the stored size. -/
theorem fitsShape_stored {old : SingleRows} {g : ℕ} {s : VerifiableInference.Desc.First.S}
    {pos : Positions} (hg : g < 2 ^ 64) (ht : TenantAt s) (hp : positionsOf s = some pos)
    (hpo : PosOk pos) (v : CanonD) : FitsShape (fragBW g old v s) where
  carried c hc := by
    obtain rfl := Option.some.inj hc
    exact hg
  small_t x hx := by
    simp only [fragBW, fragW, Vector.toList_ofFn, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (tenant_ok ht (List.getElem_mem _)).2
  tenant x hx := by
    simp only [fragBW, fragW, Vector.toList_ofFn, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (tenant_ok ht (List.getElem_mem _)).1.trans (le_of_eq tenantLen_eq)
  pos p hp' := by
    have e : some pos = some p := hp.symm.trans hp'
    exact Option.some.inj e ▸ hpo

/-- **SW-0e's `Fits` at the stored files.** -/
theorem fits_stored {old : SingleRows} {g : ℕ} {s : VerifiableInference.Desc.First.S}
    {pos : Positions} (hg : g < 2 ^ 64) (ht : TenantAt s) (hp : positionsOf s = some pos)
    (hpo : PosOk pos) (v : CanonD) : Fits (fragBW g old v s) :=
  fits_of_shape (fitsShape_stored hg ht hp hpo v)

/-! ## 9. Size facts (not carried; see contract 17): SW-0h's SEND seeds at the stored files

Since SW-0i the seeds and the earlier positions are not in the switch fragment (they go into Batch's
per-link delta blobs Δ_i); these are size facts for Batch and Prox to cite.

`HistB.seeds` holds the SEND sample seeds `(z, β)` of every sample row that feeds a batch before
switch 25, kept samples included, each distinct seed once, `3 · (|z| + 1)` cells a seed. A SEND
round draws its seeds once for all the oracles it samples (`Send.verify`: `Blk.close "SEND seed"
.seeds answers`, cut by `seedsOf bits answers`), so the distinct seeds are the rounds' draws, and a
kept sample's seed is the draw of the round that sampled it.

The rounds are the plan's: `rounds_written` (upstream `K2Caller.entries_laid`): in scope, where the
value is laid, the first chain's declared rounds are the written list `entriesW`
(`dryProofFull.1`, 48,293 rounds). Switch 25's block starts at its round "SEND seed", right in front
of the 25th "LOC" (`cutW`); every round "SEND seed" in front of it belongs to link 0 … 24 (link 0's
moment 0 together with the start's message, switches 1 … 24, the links' later moments), and its
sample rows join a group 0 … 24, so they feed a batch before switch 25. Switch 25's own sending and
the last proximity test's come after `cutW`; switch 25's sample rows join group 25 (`sent0W`).

`plan_sends` (decided): 75 such rounds, each with one answer (`drawNZ = 1 = answersMax`, the
`planOk1` test), so each draws one seed of `drawE = |z| + 1` elements (the round view draws `drawE`
elements; `Send.seeds_eq_iff`: `(bits + 1) · answers`), 2,026 elements in all.
**`seedW_eq : seedW = 6078`**. **`widthA_seed : widthA seedW pW = 19120 + pW`** (option A's width).

`plan_before` (decided, for the open producer slot `pW`): in front of `cutW` the chain draws 47,808
elements, 55,387,008 trits and 5,256 positions, and the prover sends 2,477,048 bytes. These are the
inputs of the links' own checks, which make the door (equation) rows' coefficients that `c` reads. -/

open Johnson.G (dryProofFull)

/-- The first chain's written list of rounds, as upstream `K2Caller.entries_laid` states it. -/
def entriesW : List Fmt.Entry := dryProofFull.1.map (·.1.entry)

/-- The places of the rounds named "LOC" in a list of rounds, counted from `i`. -/
def locsFrom : ℕ → List Fmt.Entry → List ℕ
  | _, [] => []
  | i, e :: es => if e.name == "LOC" then i :: locsFrom (i + 1) es else locsFrom (i + 1) es

/-- Where switch 25's block starts: its round "SEND seed", in front of the `nSeg`-th "LOC". -/
def cutW : ℕ := (locsFrom 0 entriesW).getD (nSeg - 1) 0 - 1

/-- The rounds in front of switch 25. -/
def beforeW : List Fmt.Entry := entriesW.take cutW

/-- The SEND rounds in front of switch 25. -/
def sendsW : List Fmt.Entry := beforeW.filter fun e => e.name == "SEND seed"

/-- **The SEND seeds' cells** (`HistB`'s `sW`): three cells an element, each round's draw once. -/
def seedW : ℕ := 3 * (sendsW.map (·.drawE)).sum

/-- **In scope, the first chain's declared rounds are the written list** (upstream
`K2Caller.entries_laid`): `cutW`, `sendsW` and `seedW` are numbers of the live chain. -/
theorem rounds_written {o : ProofFile.SecondHashFunctionArgument} {Z : VerifierAndGoals.PublicFiles}
    {D : OnBytes.Maker.WholeD} {r : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : VerifiableInference.Desc.Chain VerifiableInference.Desc.First.S ProofFile.Cl}
    (hW : VerifierAndGoals.InScope Z = true) (L : P5J.LaidAt o Z.pol Z.lay Z.KL D r Zp Np cF) :
    (cF.blocksInOrder.flatMap (·.rounds)).map (·.entry) = entriesW :=
  VerifiableInference.Desc.First.K2Caller.entries_laid hW L

set_option maxRecDepth 1000000 in
/-- **The SEND rounds in front of switch 25, decided**: 25 rounds "LOC", the 25th at 48,236, switch
25's "SEND seed" right in front of it; 75 SEND rounds before, each with one answer, drawing 2,026
elements. -/
theorem plan_sends :
    (locsFrom 0 entriesW).length = 25 ∧ (locsFrom 0 entriesW).getD 24 0 = 48236 ∧
      (entriesW[48235]?.map (·.name)) = some "SEND seed" ∧
      ((entriesW.take 48235).filter fun e => e.name == "SEND seed").length = 75 ∧
      ((entriesW.take 48235).filter fun e => e.name == "SEND seed").all (·.drawNZ == 1) = true ∧
      (((entriesW.take 48235).filter fun e => e.name == "SEND seed").map (·.drawE)).sum = 2026 := by
  decide +kernel

theorem cutW_eq : cutW = 48235 := by
  have h24 : nSeg - 1 = 24 := by rw [nSeg_eq]
  rw [cutW, h24, plan_sends.2.1]

/-- Every SEND round in front of switch 25 has one answer, so it draws one seed. -/
theorem sendsW_one : sendsW.all (·.drawNZ == 1) = true := by
  rw [sendsW, beforeW, cutW_eq]; exact plan_sends.2.2.2.2.1

theorem sendsW_length : sendsW.length = 75 := by
  rw [sendsW, beforeW, cutW_eq]; exact plan_sends.2.2.2.1

theorem sendsW_drawE : (sendsW.map (·.drawE)).sum = 2026 := by
  rw [sendsW, beforeW, cutW_eq]; exact plan_sends.2.2.2.2.2

/-- **The SEND seeds' slot: 6,078 cells** (75 seeds, 2,026 elements). -/
theorem seedW_eq : seedW = 6078 := by
  rw [seedW, sendsW_drawE]

/-- **Option A's hand-off width with the seeds priced**: `19120 + pW` (the producer slot `pW`
open; not carried since SW-0i). -/
theorem widthA_seed (pW : ℕ) : widthA seedW pW = 19120 + pW := by
  rw [widthA_eq]
  have h := seedW_eq
  omega

set_option maxRecDepth 1000000 in
/-- **What the chain draws and the prover sends in front of switch 25** (decided): 47,808 elements,
55,387,008 trits, 5,256 positions (the 24 earlier switches' `prevPosW`), 2,477,048 message bytes. -/
theorem plan_before :
    ((entriesW.take 48235).map (·.drawE)).sum = 47808 ∧
      ((entriesW.take 48235).map (·.trits)).sum = 55387008 ∧
      ((entriesW.take 48235).map (·.poss)).sum = 5256 ∧
      ((entriesW.take 48235).map (·.msg)).sum = 2477048 := by
  decide +kernel

/-- The positions drawn in front of switch 25 are the earlier switches' (`prevPosW`). -/
theorem beforeW_poss : (beforeW.map (·.poss)).sum = prevPosW := by
  rw [beforeW, cutW_eq, plan_before.2.2.1, prevPosW_eq]

end FlashVerify.Lane.Enc.SwitchWidths
