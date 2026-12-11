import OnBytes.Iop.FixLaws
import OnBytes.Iop.TensorLaws
import OnBytes.Iop.DotLaws
import OnBytes.Iop.Fold
import OnBytes.Iop.Cs
import OnBytes.Iop.Bat
import Johnson.Desc.Own.BatchAgree

/-!
# FV-1: the form `c` as a recipe (D-L)

Upstream (read-only, pinned `9e2bdd8f`): `OnBytes/Iop/Tensor.lean` (`Tensor`, `Form`, `Form.fixLow`,
`Form.insertChoice`, `Form.scale`, `Form.addForm`, `Form.dot`), `OnBytes/Iop/Cs.lean` (`switchLift`),
`OnBytes/Iop/Fold.lean` (`foldOutput`: `c := row.c.fixLow gamma eps`, the kept forms scaled by
`foldKeptFactor eps gamma`), `OnBytes/Iop/Ground.lean` (`addFormTo`, `addTermTo`: a member's form
moved to the group's table by `insertChoice` and scaled by the batch weight). Upstream's laws used,
not re-proved: `Form.fixLow_val`, `Form.fixLow_shape` (FixLaws.lean), `Form.dot_val` (DotLaws.lean),
`Form.entry_val`, `Form.entry_scale`, `Form.entry_plus`, `Form.entry_addForm`, `Form.entry_add`,
`Form.entry_insertChoice`, `Tensor.entry_val` (TensorLaws.lean), `sum_wVal`.

**Why** (contract 16.1, 16.3 (ii)/(iii), 16.6 item 2). `c` holds one product tensor per generator
row since link 0 (55.4k tensors at the last closing). Its pairs are public, fixed by the position and
the code; its scalars are products of public-coin factors. So no chunk carries `c`: it is recomputed
from the challenge history, which is in the core.

**The recipe** (section 1) is a `Form` over a commutative ring `K` (in the circuit `Cb.Gl.E`, the
reading `Model.Reading.gl`): a list of recipe tensors `RT` (a scalar and a list of pairs, entry
`j = scalar · wVal pairs j`, no written-out factor, no single entries). Its operations are upstream's,
on values: `scale`, `insertChoice` (public pairs put in), `fixLow` (the scalar times the factor
`fixK pairs γ = ∏ (lo + γ_t (hi − lo))` times `times`, the fixed pairs dropped), `add`, `plus`,
`addForm`, `switchLift`. Each has its value law in `K` (`RF.val_*`), proved here.

**The tie** (section 2), on values only: `Reads ρ R f` says every entry of the recipe is what entry
`j` of upstream's form reads as. Every operation keeps it (`reads_*`), by upstream's value law on
the form side and the recipe's on the other: **`reads_fixLow`** by `Form.fixLow_val`,
`reads_insertChoice` by `Form.entry_insertChoice`, `reads_switchLift`, `reads_foldOutput`,
`reads_foldOutput_kept`, and **`dot_of_reads`**: upstream's `Form.dot` (the one place a form is
written out, the last K12 test) reads as the recipe's inner product (`Form.dot_val`). A generator
row's tensor `Tensor.product f s` is read by `RT.ofProduct` (`readsT_product`). The shape facts that
upstream's laws need are kept by `Plain` (every tensor has `n` variables and no written-out factor:
`plain_*`) and on the recipe side by `RF.Vars`.

**Designed for FV-2** ("Form by value"): `Reads` speaks of values only, so merging the recipe's
same-pairs tensors after a `fixLow` keeps `Reads` as soon as the merge keeps `RF.val` and
`RF.Vars`; every later use (`reads_fixLow`, `dot_of_reads`, `reads_insertChoice`) needs nothing else.

**The history** (section 3): one closing hands on χ (the BAT draw), ε and γ (`Closing`, 3 cells per
element). `closeRecipe` is the recipe's whole closing step (`fixLow` at γ with ε); it reads no
prover value (`closeRecipe` takes the recipe and the closing only). Cells per link:
`Closing.cells = 3 · (2 + k)`, at most 45 for k ≤ 13 (`cells_le`); the link groups' k is at most 10
(contract 16.1: 2k + 1 ≤ 21), so at most 36.

**The batch** (section 4): **`reads_batch`** (`Own.batch`, = `Bat.combine`): if every row's
terms, single entries and runs lie on quiet places (mask tables, kept members: `RowQuiet`) and each
of its forms has a recipe (`FormR`: nothing for a kept member, else the member form's recipe moved
by `onGroup`), the batched row's `c` reads as `batchRecipe χ` of the rows' recipes. With
`reads_close` this is the whole closing: `c` after the closing is `closeRecipe` of the history.

Not here: the premises for the concrete rows of a link (the switch's carried and generator rows,
K2's sample rows, K9's door row), FV-2's merge, the chunk kind (K10-C).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.FormRecipe

open OnBytes
open OnBytes.Model (Reading)

/-! ## 1. Recipe tensors and forms, in a commutative ring -/

section Ring

variable {K : Type} [CommRing K]

/-- `count` pairs that pick the low `count` bits of `value`, the lowest first: `(0, 1)` for a 1,
`(1, 0)` for a 0 (upstream's `choicePairs`, read). -/
def choiceK : Nat → Nat → List (K × K)
  | 0, _ => []
  | n + 1, value => (if value % 2 = 1 then ((0 : K), (1 : K)) else ((1 : K), (0 : K))) ::
      choiceK n (value / 2)

/-- The factor that fixing the lowest variables at `g` gives: `∏ (lo + g_t (hi − lo))`, as far as
both lists last (upstream's `fixPairs`, read). -/
def fixK : List (K × K) → List K → K
  | p :: ps, x :: xs => (p.1 + x * (p.2 - p.1)) * fixK ps xs
  | _, _ => 1

/-- The weights of the low bits: `((1 − x) lo, x hi)` (upstream's `lowWeights`, read). -/
def lowW : List (K × K) → List K → List (K × K)
  | p :: ps, x :: xs => ((1 - x) * p.1, x * p.2) :: lowW ps xs
  | _, _ => []

/-- The equality weight of `b`'s low bits at `g` (upstream's `eqVal`, read). -/
def eqK (g : List K) (b : Nat) : K := wVal (g.map fun x => (1 - x, x)) b

/-- The sum over the low `|g|` bits, weighted by `eqK g` (upstream's `lowSum`, read). -/
def lowK (g : List K) (p : Nat) (F : Nat → K) : K :=
  ((List.range (2 ^ g.length)).map fun b => eqK g b * F (b + 2 ^ g.length * p)).sum

/-- **A recipe tensor**: entry `j` is `scalar · wVal pairs j`. -/
structure RT (K : Type) where
  scalar : K
  pairs : List (K × K)

namespace RT

/-- Entry `j`. -/
def val (r : RT K) (j : Nat) : K := r.scalar * wVal r.pairs j

/-- The number of variables. -/
def vars (r : RT K) : Nat := r.pairs.length

/-- Every entry times `x`. -/
def scale (r : RT K) (x : K) : RT K := ⟨r.scalar * x, r.pairs⟩

/-- Inserts, before variable `pos`, `count` variables that pick the low `count` bits of `value`. -/
def insertChoice (r : RT K) (pos count value : Nat) : RT K :=
  ⟨r.scalar, r.pairs.take pos ++ choiceK count value ++ r.pairs.drop pos⟩

/-- Fixes the lowest `|g|` variables at `g`, with the factor `times`. -/
def fixLow (r : RT K) (g : List K) (times : K) : RT K :=
  ⟨r.scalar * times * fixK r.pairs g, r.pairs.drop g.length⟩

end RT

/-- **A recipe form**: a sum of recipe tensors (no single entries). -/
structure RF (K : Type) where
  tensors : List (RT K) := []

namespace RF

/-- Entry `j`. -/
def val (R : RF K) (j : Nat) : K := (R.tensors.map fun r => r.val j).sum

/-- All tensors have `n` variables. -/
def Vars (R : RF K) (n : Nat) : Prop := ∀ r ∈ R.tensors, r.vars = n

def ofTensor (r : RT K) : RF K := ⟨[r]⟩
def add (R : RF K) (r : RT K) : RF K := ⟨r :: R.tensors⟩
def plus (R Q : RF K) : RF K := ⟨Q.tensors ++ R.tensors⟩
def scale (R : RF K) (x : K) : RF K := ⟨R.tensors.map (·.scale x)⟩
def addForm (R Q : RF K) (x : K) : RF K := R.plus (Q.scale x)
def insertChoice (R : RF K) (pos count value : Nat) : RF K :=
  ⟨R.tensors.map (·.insertChoice pos count value)⟩
def fixLow (R : RF K) (g : List K) (times : K) : RF K := ⟨R.tensors.map (·.fixLow g times)⟩

/-- Upstream's `switchLift` on the recipe. -/
def switchLift (R : RF K) (vars : Nat) (cut : RowCut) (tableRowBits tableBits : Nat) : RF K :=
  (R.insertChoice cut.bits (tableRowBits - cut.bits) (cut.firstRow / 2 ^ cut.bits)).insertChoice
    (vars + (tableRowBits - cut.bits)) (tableBits - (vars + (tableRowBits - cut.bits))) 0

end RF

/-! ### The weights' laws in `K` -/

theorem wVal_nil (j : Nat) : wVal ([] : List (K × K)) j = 1 := rfl

theorem wVal_cons (w : K × K) (ws : List (K × K)) (j : Nat) :
    wVal (w :: ws) j = (if j % 2 = 1 then w.2 else w.1) * wVal ws (j / 2) := rfl

/-- The second list is picked by the higher bits of the index. -/
theorem wVal_append (a b : List (K × K)) (j : Nat) :
    wVal (a ++ b) j = wVal a j * wVal b (j / 2 ^ a.length) := by
  induction a generalizing j with
  | nil => simp [wVal_nil]
  | cons p a ih =>
    simp only [List.cons_append, wVal_cons, ih, List.length_cons, Nat.pow_succ',
      Nat.div_div_eq_div_mul]
    ring

/-- Only the bits of `j` below the number of pairs count. -/
theorem wVal_mod (a : List (K × K)) (j : Nat) : wVal a (j % 2 ^ a.length) = wVal a j := by
  induction a generalizing j with
  | nil => simp [wVal_nil]
  | cons p a ih =>
    have h1 : j % 2 ^ (a.length + 1) % 2 = j % 2 := by
      rw [Nat.pow_succ', mod_two_mul]
      omega
    have h2 : j % 2 ^ (a.length + 1) / 2 = j / 2 % 2 ^ a.length := by
      rw [Nat.pow_succ', mod_two_mul]
      have := Nat.mod_lt j (by decide : 0 < 2)
      omega
    simp only [wVal_cons, List.length_cons, h1, h2, ih]

theorem choiceK_length (n value : Nat) : (choiceK (K := K) n value).length = n := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih => simp [choiceK, ih]

/-- Choice pairs read as 1 where the index has the chosen bits, and as 0 elsewhere. -/
theorem wVal_choice (n value j : Nat) :
    wVal (choiceK (K := K) n value) j = if j % 2 ^ n = value % 2 ^ n then 1 else 0 := by
  induction n generalizing value j with
  | zero => simp [choiceK, wVal_nil, Nat.mod_one]
  | succ n ih =>
    simp only [choiceK, wVal_cons, ih, mod_pow_succ_eq_iff]
    have hj := Nat.mod_two_eq_zero_or_one j
    have hv := Nat.mod_two_eq_zero_or_one value
    rcases hj with hj | hj <;> rcases hv with hv | hv <;> simp [hj, hv]

/-- With choice pairs put in before pair `pos` (`pos` at most the number of pairs): 0 unless the
index has the chosen bits from bit `pos` on, else the old product at the index without them. -/
theorem wVal_insert (ps : List (K × K)) (pos count value J : Nat) (h : pos ≤ ps.length) :
    wVal (ps.take pos ++ choiceK count value ++ ps.drop pos) J =
      (if J / 2 ^ pos % 2 ^ count = value % 2 ^ count then 1 else 0) *
        wVal ps (unshift pos count J) := by
  have hl : (ps.take pos).length = pos := by rw [List.length_take, Nat.min_eq_left h]
  have e : wVal ps (unshift pos count J) =
      wVal (ps.take pos) J * wVal (ps.drop pos) (J / 2 ^ (pos + count)) := by
    have hm : wVal (ps.take pos) (unshift pos count J) = wVal (ps.take pos) J := by
      have a := wVal_mod (ps.take pos) (unshift pos count J)
      have b := wVal_mod (ps.take pos) J
      rw [hl] at a b
      rw [← a, ← b, unshift_mod]
    conv_lhs => rw [← List.take_append_drop pos ps]
    rw [wVal_append, hl, unshift_div, hm]
  rw [e, wVal_append, wVal_append, List.length_append, hl, choiceK_length, wVal_choice]
  ring

theorem fixK_eq : ∀ (ps : List (K × K)) (g : List K), fixK ps g = wSum (lowW ps g)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, x :: xs => by
    simp only [fixK, lowW, wSum, fixK_eq ps xs]
    ring

theorem lowW_length : ∀ (ps : List (K × K)) (g : List K), g.length ≤ ps.length →
    (lowW ps g).length = g.length
  | _, [], _ => by cases ‹List (K × K)› <;> rfl
  | [], _ :: _, h => by simp at h
  | _ :: ps, _ :: xs, h => by
    simp only [lowW, List.length_cons]
    rw [lowW_length ps xs (by simpa using h)]

theorem eqK_cons (x : K) (g : List K) (b : Nat) :
    eqK (x :: g) b = (if b % 2 = 1 then x else 1 - x) * eqK g (b / 2) := rfl

/-- The weight of `b` at `g` times the pairs' product at `b + 2^|g| p` (upstream's
`eqVal_mul_pairsVal`, in `K`). -/
theorem eqK_mul_wVal : ∀ (g : List K) (ps : List (K × K)) (b p : Nat),
    g.length ≤ ps.length → b < 2 ^ g.length →
    eqK g b * wVal ps (b + 2 ^ g.length * p) = wVal (lowW ps g) b * wVal (ps.drop g.length) p
  | [], ps, b, p, _, hb => by
    have b0 : b = 0 := by simpa using hb
    subst b0
    cases ps <;> simp [eqK, lowW, wVal_nil]
  | _ :: _, [], _, _, h, _ => by simp at h
  | x :: xs, q :: qs, b, p, h, hb => by
    have hb' : b / 2 < 2 ^ xs.length := by
      rw [List.length_cons, Nat.pow_succ] at hb
      omega
    have e0 : 2 ^ (x :: xs).length * p = 2 * (2 ^ xs.length * p) := by
      rw [List.length_cons, Nat.pow_succ]
      ring
    have e1 : (b + 2 ^ (x :: xs).length * p) % 2 = b % 2 := by
      rw [e0]
      omega
    have e2 : (b + 2 ^ (x :: xs).length * p) / 2 = b / 2 + 2 ^ xs.length * p := by
      rw [e0]
      omega
    have ih := eqK_mul_wVal xs qs (b / 2) p (by simpa using h) hb'
    rw [eqK_cons, wVal_cons, e1, e2]
    simp only [lowW, wVal_cons, List.length_cons, List.drop_succ_cons]
    by_cases hb2 : b % 2 = 1
    · simp only [hb2, if_true]
      linear_combination (x * q.2) * ih
    · simp only [hb2, if_false]
      linear_combination ((1 - x) * q.1) * ih

theorem lowK_add (g : List K) (p : Nat) (F G : Nat → K) :
    lowK g p (fun j => F j + G j) = lowK g p F + lowK g p G := by
  unfold lowK
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun b _ => by ring)

theorem lowK_zero (g : List K) (p : Nat) : lowK g p (fun _ => 0) = 0 := by
  unfold lowK
  simp

/-- The sum over the low bits is linear. -/
theorem lowK_sum {α : Type} (g : List K) (p : Nat) (F : α → Nat → K) : ∀ l : List α,
    lowK g p (fun j => (l.map fun a => F a j).sum) = (l.map fun a => lowK g p (F a)).sum
  | [] => by simpa using lowK_zero g p
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [lowK_add, lowK_sum g p F l]

/-! ### The recipe's value laws -/

namespace RT

theorem val_scale (r : RT K) (x : K) (j : Nat) : (r.scale x).val j = r.val j * x := by
  simp only [val, scale]
  ring

theorem vars_scale (r : RT K) (x : K) : (r.scale x).vars = r.vars := rfl

theorem val_insertChoice (r : RT K) (pos count value J : Nat) (h : pos ≤ r.vars) :
    (r.insertChoice pos count value).val J =
      (if J / 2 ^ pos % 2 ^ count = value % 2 ^ count then 1 else 0) *
        r.val (unshift pos count J) := by
  simp only [val, insertChoice, wVal_insert r.pairs pos count value J h]
  ring

theorem vars_insertChoice (r : RT K) (pos count value : Nat) (h : pos ≤ r.vars) :
    (r.insertChoice pos count value).vars = r.vars + count := by
  simp only [vars, insertChoice, List.length_append, List.length_take, List.length_drop,
    choiceK_length]
  unfold vars at h
  omega

/-- **Fixing the lowest variables of a recipe tensor**: entry `p` is `times` times the sum over the
low bits, weighted by `eqK g`, of the tensor's entries. -/
theorem val_fixLow (r : RT K) (g : List K) (times : K) (h : g.length ≤ r.vars) (p : Nat) :
    (r.fixLow g times).val p = lowK g p r.val * times := by
  unfold val fixLow lowK
  dsimp only
  have term : ∀ b ∈ List.range (2 ^ g.length),
      eqK g b * (r.scalar * wVal r.pairs (b + 2 ^ g.length * p)) =
        (r.scalar * wVal (r.pairs.drop g.length) p) * wVal (lowW r.pairs g) b := by
    intro b hb
    have e := eqK_mul_wVal g r.pairs b p h (List.mem_range.1 hb)
    linear_combination r.scalar * e
  rw [List.map_congr_left term, List.sum_map_mul_left]
  have hs := sum_wVal (lowW r.pairs g)
  rw [lowW_length _ _ h] at hs
  rw [hs, fixK_eq]
  ring

theorem vars_fixLow (r : RT K) (g : List K) (times : K) :
    (r.fixLow g times).vars = r.vars - g.length := by
  simp [vars, fixLow]

end RT

namespace RF

theorem val_empty (j : Nat) : (({} : RF K)).val j = 0 := by simp [val]

theorem val_ofTensor (r : RT K) (j : Nat) : (ofTensor r).val j = r.val j := by
  simp [val, ofTensor]

theorem val_add (R : RF K) (r : RT K) (j : Nat) : (R.add r).val j = R.val j + r.val j := by
  simp only [val, add, List.map_cons, List.sum_cons]
  ring

theorem val_plus (R Q : RF K) (j : Nat) : (R.plus Q).val j = R.val j + Q.val j := by
  simp only [val, plus, List.map_append, List.sum_append]
  ring

theorem val_scale (R : RF K) (x : K) (j : Nat) : (R.scale x).val j = R.val j * x := by
  simp only [val, scale, List.map_map, Function.comp_def, RT.val_scale, List.sum_map_mul_right]

theorem val_addForm (R Q : RF K) (x : K) (j : Nat) :
    (R.addForm Q x).val j = R.val j + Q.val j * x := by
  rw [addForm, val_plus, val_scale]

theorem val_insertChoice (R : RF K) (pos count value J : Nat) (h : ∀ r ∈ R.tensors, pos ≤ r.vars) :
    (R.insertChoice pos count value).val J =
      (if J / 2 ^ pos % 2 ^ count = value % 2 ^ count then 1 else 0) *
        R.val (unshift pos count J) := by
  simp only [val, insertChoice, List.map_map, Function.comp_def, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun r hr => RT.val_insertChoice r pos count value J (h r hr)

/-- **Fixing the lowest variables of a recipe form** (the recipe's side of `Form.fixLow_val`). -/
theorem val_fixLow (R : RF K) (g : List K) (times : K) (h : ∀ r ∈ R.tensors, g.length ≤ r.vars)
    (p : Nat) : (R.fixLow g times).val p = lowK g p R.val * times := by
  simp only [val, fixLow, List.map_map, Function.comp_def]
  rw [List.map_congr_left fun r hr => RT.val_fixLow r g times (h r hr) p, List.sum_map_mul_right]
  congr 1
  exact (lowK_sum g p (fun (r : RT K) j => r.val j) R.tensors).symm

theorem vars_scale {R : RF K} {n : Nat} (h : R.Vars n) (x : K) : (R.scale x).Vars n := by
  intro r hr
  obtain ⟨r0, h0, rfl⟩ := List.mem_map.1 hr
  exact h r0 h0

omit [CommRing K] in
theorem vars_add {R : RF K} {n : Nat} (h : R.Vars n) {r : RT K} (hr : r.vars = n) :
    (R.add r).Vars n := by
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · exact hr
  · exact h u hu

omit [CommRing K] in
theorem vars_plus {R Q : RF K} {n : Nat} (hR : R.Vars n) (hQ : Q.Vars n) : (R.plus Q).Vars n := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · exact hQ u hu
  · exact hR u hu

theorem vars_addForm {R Q : RF K} {n : Nat} (hR : R.Vars n) (hQ : Q.Vars n) (x : K) :
    (R.addForm Q x).Vars n := vars_plus hR (vars_scale hQ x)

theorem vars_insertChoice {R : RF K} {n : Nat} (h : R.Vars n) {pos : Nat} (hp : pos ≤ n)
    (count value : Nat) : (R.insertChoice pos count value).Vars (n + count) := by
  intro u hu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
  rw [RT.vars_insertChoice r pos count value (by rw [h r hr]; exact hp), h r hr]

theorem vars_fixLow {R : RF K} {n : Nat} (h : R.Vars n) (g : List K) (times : K) :
    (R.fixLow g times).Vars (n - g.length) := by
  intro u hu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
  rw [RT.vars_fixLow, h r hr]

end RF

end Ring

/-! ## 2. The tie: the recipe reads as upstream's form -/

section Tie

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- A recipe tensor reads as an upstream tensor, entry by entry. -/
def ReadsT (r : RT K) (v : Tensor) : Prop := ∀ j, r.val j = ρ.val (v.entry j)

/-- **The tie**: every entry of the recipe is what upstream's entry reads as. Values only, so
FV-2's merging keeps it. -/
def Reads (R : RF K) (f : Form) : Prop := ∀ j, R.val j = ρ.val (f.entry j)

/-- The shape upstream's laws need: every tensor has `n` variables and no written-out factor. -/
def Plain (f : Form) (n : Nat) : Prop := ∀ v ∈ f.tensors, v.vars = n ∧ v.denseVars = []

/-- A pair, read. -/
def readP (p : E × E) : K × K := (ρ.val p.1, ρ.val p.2)

/-- A tensor, read (its written-out factor, if any, is not). -/
def readT (v : Tensor) : RT K := ⟨ρ.val v.scalar, v.pairs.map (readP ρ)⟩

/-- **The recipe tensor of a generator row** (`Tensor.product f s`, `switchGenerators`): its pairs
`(1, f_t)` are the code's at the position, its scalar `s` the message scale there. -/
def ofProduct (f : List F) (s : K) : RT K := ⟨s, f.map fun x => (1, ρ.val (ofF x))⟩

theorem wVal_read (ps : List (E × E)) (j : Nat) : wVal (ps.map (readP ρ)) j = pairsVal ρ ps j := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, wVal_cons, pairsVal, ih, readP]
    by_cases h : j % 2 = 1
    · simp [h]
    · simp [h]

theorem eqVal_eq (g : List E) (b : Nat) : eqVal ρ g b = eqK (g.map ρ.val) b := by
  unfold eqVal eqK
  rw [← wVal_read]
  simp only [List.map_map, Function.comp_def, readP, ρ.sub, ρ.one]

/-- Upstream's sum over the low bits is the recipe's, at the point read. -/
theorem lowSum_eq (g : List E) (p : Nat) (F : Nat → K) :
    lowSum ρ g p F = lowK (g.map ρ.val) p F := by
  unfold lowSum lowK
  rw [List.length_map]
  exact congrArg List.sum (List.map_congr_left fun b _ => by rw [eqVal_eq])

theorem readsT_read (v : Tensor) (h : v.denseVars = []) : ReadsT ρ (readT ρ v) v := by
  intro j
  rw [Tensor.entry_val ρ v j]
  simp [RT.val, readT, wVal_read, Tensor.denseVal, h]

theorem readT_product (f : List F) (s : E) :
    readT ρ (Tensor.product f s) = ofProduct ρ f (ρ.val s) := by
  simp [readT, Tensor.product, ofProduct, readP, ρ.one, List.map_map, Function.comp_def]

theorem readsT_product (f : List F) (s : E) :
    ReadsT ρ (ofProduct ρ f (ρ.val s)) (Tensor.product f s) := by
  rw [← readT_product]
  exact readsT_read ρ _ rfl

theorem vars_ofProduct (f : List F) (s : K) : (ofProduct ρ f s).vars = f.length := by
  simp [ofProduct, RT.vars]

theorem product_shape (f : List F) (s : E) :
    (Tensor.product f s).vars = f.length ∧ (Tensor.product f s).denseVars = [] := by
  simp [Tensor.product, Tensor.vars]

theorem readsT_scale {r : RT K} {v : Tensor} (h : ReadsT ρ r v) (x : E) :
    ReadsT ρ (r.scale (ρ.val x)) (v.scale x) := fun j => by
  rw [RT.val_scale, Tensor.entry_scale ρ, h j]

theorem readsT_insertChoice {r : RT K} {v : Tensor} (h : ReadsT ρ r v) (pos count value : Nat)
    (hv : pos ≤ v.vars) (hr : pos ≤ r.vars) :
    ReadsT ρ (r.insertChoice pos count value) (v.insertChoice pos count value) := fun J => by
  rw [RT.val_insertChoice r pos count value J hr, Tensor.entry_insertChoice ρ v pos count value J hv,
    h]

/-! ### Every operation keeps the tie -/

theorem reads_empty : Reads ρ ({} : RF K) ({} : Form) := fun j => by
  rw [RF.val_empty, Form.entry_empty]

theorem reads_ofTensor {r : RT K} {v : Tensor} (h : ReadsT ρ r v) :
    Reads ρ (RF.ofTensor r) (Form.ofTensor v) := fun j => by
  rw [RF.val_ofTensor, h j]
  simp [Form.entry_val, Form.ofTensor]

theorem reads_add {R : RF K} {f : Form} (hR : Reads ρ R f) {r : RT K} {v : Tensor}
    (hr : ReadsT ρ r v) : Reads ρ (R.add r) (f.add v) := fun j => by
  rw [RF.val_add, Form.entry_add, hR j, hr j]

theorem reads_plus {R Q : RF K} {f g : Form} (hR : Reads ρ R f) (hQ : Reads ρ Q g) :
    Reads ρ (R.plus Q) (f.plus g) := fun j => by
  rw [RF.val_plus, Form.entry_plus, hR j, hQ j]

theorem reads_scale {R : RF K} {f : Form} (hR : Reads ρ R f) (x : E) :
    Reads ρ (R.scale (ρ.val x)) (f.scale x) := fun j => by
  rw [RF.val_scale, Form.entry_scale, hR j]

theorem reads_addForm {R Q : RF K} {f g : Form} (hR : Reads ρ R f) (hQ : Reads ρ Q g) (x : E) :
    Reads ρ (R.addForm Q (ρ.val x)) (f.addForm g x) := fun j => by
  rw [RF.val_addForm, Form.entry_addForm, hR j, hQ j]

theorem reads_insertChoice {R : RF K} {f : Form} (hR : Reads ρ R f) (pos count value : Nat)
    (hf : ∀ v ∈ f.tensors, pos ≤ v.vars) (hr : ∀ r ∈ R.tensors, pos ≤ r.vars) :
    Reads ρ (R.insertChoice pos count value) (f.insertChoice pos count value) := fun J => by
  rw [RF.val_insertChoice R pos count value J hr, Form.entry_insertChoice ρ f pos count value J hf,
    hR]

/-- **Fixing the lowest variables keeps the tie** (by upstream's `Form.fixLow_val` on the form side
and `RF.val_fixLow` on the recipe's): the recipe needs only the point read, `g.map ρ.val`, and the
factor read, `ρ.val times`. -/
theorem reads_fixLow {R : RF K} {f : Form} (hR : Reads ρ R f) (g : List E) (times : E)
    (hf : ∀ v ∈ f.tensors, g.length ≤ v.vars ∧ v.InOrder)
    (hr : ∀ r ∈ R.tensors, g.length ≤ r.vars) :
    Reads ρ (R.fixLow (g.map ρ.val) (ρ.val times)) (f.fixLow g times) := fun p => by
  rw [Form.fixLow_val ρ f g times hf p, RF.val_fixLow _ _ _ (by simpa using hr) p, lowSum_eq]
  have e : R.val = fun j => ρ.val (f.entry j) := funext hR
  rw [e]

/-- **Upstream's inner product reads as the recipe's** (by `Form.dot_val`): the one place a form
is written out (the last K12 test's BASE positions) needs only the recipe's values. -/
theorem dot_of_reads {R : RF K} {f : Form} {n : Nat} (hR : Reads ρ R f) (hp : Plain f n)
    (a : Array E) :
    ρ.val (f.dot n a) = ∑ j ∈ Finset.range (2 ^ n), R.val j * ρ.val (a.getD j zeroE) := by
  rw [Form.dot_val ρ f n (fun v hv => (hp v hv).1) a]
  exact Finset.sum_congr rfl fun j _ => by rw [hR j]

/-! ### The shapes -/

theorem Plain.inOrder {f : Form} {n : Nat} (h : Plain f n) : ∀ v ∈ f.tensors, v.InOrder :=
  fun v hv => by
    refine ⟨?_, ?_⟩
    · rw [(h v hv).2]
      exact List.nodup_nil
    · intro d hd
      rw [(h v hv).2] at hd
      cases hd

theorem Plain.le {f : Form} {n : Nat} (h : Plain f n) {m : Nat} (hm : m ≤ n) :
    ∀ v ∈ f.tensors, m ≤ v.vars ∧ v.InOrder := fun v hv =>
  ⟨by rw [(h v hv).1]; exact hm, h.inOrder v hv⟩

theorem plain_empty (n : Nat) : Plain ({} : Form) n := fun v hv => by cases hv

theorem plain_ofTensor {v : Tensor} {n : Nat} (hv : v.vars = n) (hd : v.denseVars = []) :
    Plain (Form.ofTensor v) n := fun u hu => by
  simp only [Form.ofTensor, List.mem_cons, List.not_mem_nil, or_false] at hu
  subst hu
  exact ⟨hv, hd⟩

theorem plain_add {f : Form} {n : Nat} (h : Plain f n) {v : Tensor} (hv : v.vars = n)
    (hd : v.denseVars = []) : Plain (f.add v) n := fun u hu => by
  rcases List.mem_cons.1 hu with rfl | hu
  · exact ⟨hv, hd⟩
  · exact h u hu

theorem plain_plus {f g : Form} {n : Nat} (hf : Plain f n) (hg : Plain g n) : Plain (f.plus g) n :=
  fun u hu => by
    rcases List.mem_append.1 hu with hu | hu
    · exact hg u hu
    · exact hf u hu

theorem plain_scale {f : Form} {n : Nat} (h : Plain f n) (x : E) : Plain (f.scale x) n :=
  fun u hu => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact ⟨by rw [Tensor.vars_scale, (h v hv).1], by rw [Tensor.denseVars_scale, (h v hv).2]⟩

theorem plain_addForm {f g : Form} {n : Nat} (hf : Plain f n) (hg : Plain g n) (x : E) :
    Plain (f.addForm g x) n := plain_plus hf (plain_scale hg x)

theorem plain_insertChoice {f : Form} {n : Nat} (h : Plain f n) {pos : Nat} (hp : pos ≤ n)
    (count value : Nat) : Plain (f.insertChoice pos count value) (n + count) := fun u hu => by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  obtain ⟨h1, h2⟩ := h v hv
  refine ⟨?_, ?_⟩
  · simp only [Tensor.insertChoice, Tensor.vars, List.length_append, List.length_take,
      List.length_drop, choicePairs_length]
    unfold Tensor.vars at h1
    omega
  · simp [Tensor.insertChoice, h2]

/-- A tensor without a written-out factor, fixed: its pairs are fixed one by one, none is folded. -/
theorem fixLow_plainT (v : Tensor) (g : List E) (h : v.denseVars = []) :
    (v.fixLow g).denseVars = [] ∧ (v.fixLow g).pairs = (fixPairs v.pairs g v.scalar).2 := by
  unfold Tensor.fixLow Tensor.sliceIsCut
  simp [h]

/-- With no written-out factor, `Form.fixLow` fixes each tensor by itself (no slice is shared). -/
theorem fixLow_tensors (f : Form) (g : List E) (t : E) (h : ∀ v ∈ f.tensors, v.denseVars = []) :
    (f.fixLow g t).tensors = f.tensors.map fun v => (v.scale t).fixLow g := by
  have loop : ∀ (l : List Tensor) (s : List Tensor × Form.FoldedSlices),
      (∀ v ∈ l, v.denseVars = []) →
      (l.foldl (fun s v => Form.fixLowShared g s (v.scale t)) s).1 =
        (l.map fun v => (v.scale t).fixLow g).reverse ++ s.1 := by
    intro l
    induction l with
    | nil => intro s _; simp
    | cons v l ih =>
      intro s hl
      have hv : (v.scale t).sliceIsCut g.length = false := by
        unfold Tensor.sliceIsCut
        rw [Tensor.denseVars_scale, hl v (by simp)]
        rfl
      rw [List.foldl_cons, ih _ (fun w hw => hl w (by simp [hw]))]
      unfold Form.fixLowShared
      rw [if_neg (by rw [hv]; decide)]
      simp
  unfold Form.fixLow
  dsimp only
  rw [loop _ _ h]
  simp

theorem plain_fixLow {f : Form} {n : Nat} (h : Plain f n) (g : List E) (t : E) :
    Plain (f.fixLow g t) (n - g.length) := fun u hu => by
  rw [fixLow_tensors f g t (fun v hv => (h v hv).2)] at hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  obtain ⟨h1, h2⟩ := h v hv
  obtain ⟨d0, p0⟩ := fixLow_plainT (v.scale t) g (by rw [Tensor.denseVars_scale, h2])
  refine ⟨?_, d0⟩
  unfold Tensor.vars
  rw [p0, fixPairs_drop, List.length_drop, Tensor.pairs_scale]
  unfold Tensor.vars at h1
  rw [h1]

/-! ### The switch and the closing -/

/-- The carried claim's move to the new group (`swCarried`, `switchGenerators`) keeps the tie. -/
theorem reads_switchLift {R : RF K} {c : Form} {n : Nat} (hR : Reads ρ R c) (hc : Plain c n)
    (hr : R.Vars n) (vars : Nat) (cut : RowCut) (trb tb : Nat) (hb : cut.bits ≤ n)
    (hv : vars ≤ n) :
    Reads ρ (R.switchLift vars cut trb tb) (switchLift c vars cut trb tb) := by
  unfold RF.switchLift switchLift
  dsimp only
  have h1 := reads_insertChoice ρ hR cut.bits (trb - cut.bits) (cut.firstRow / 2 ^ cut.bits)
    (fun v hv => by rw [(hc v hv).1]; exact hb) (fun r hr' => by rw [hr r hr']; exact hb)
  have hc1 := plain_insertChoice hc hb (trb - cut.bits) (cut.firstRow / 2 ^ cut.bits)
  have hr1 := RF.vars_insertChoice hr hb (trb - cut.bits) (cut.firstRow / 2 ^ cut.bits)
  exact reads_insertChoice ρ h1 _ _ _ (fun v hv => by rw [(hc1 v hv).1]; omega)
    (fun r hr' => by rw [hr1 r hr']; omega)

theorem plain_switchLift {c : Form} {n : Nat} (hc : Plain c n) (vars : Nat) (cut : RowCut)
    (trb tb : Nat) (hb : cut.bits ≤ n) (hv : vars ≤ n) :
    Plain (switchLift c vars cut trb tb)
      (n + (trb - cut.bits) + (tb - (vars + (trb - cut.bits)))) := by
  unfold switchLift
  dsimp only
  exact plain_insertChoice (plain_insertChoice hc hb _ _) (by omega) _ _

theorem vars_switchLift {R : RF K} {n : Nat} (hr : R.Vars n) (vars : Nat) (cut : RowCut)
    (trb tb : Nat) (hb : cut.bits ≤ n) (hv : vars ≤ n) :
    (R.switchLift vars cut trb tb).Vars
      (n + (trb - cut.bits) + (tb - (vars + (trb - cut.bits)))) := by
  unfold RF.switchLift
  exact RF.vars_insertChoice (RF.vars_insertChoice hr hb _ _) (by omega) _ _

/-- **A generator row's form** (`switchGenerators`: the product tensor of the code's row at the
position, moved by `switchLift`): its recipe is the product's, moved by the same public steps. -/
theorem reads_genForm (f : List F) (s : E) (vars : Nat) (cut : RowCut) (trb tb : Nat)
    (hb : cut.bits ≤ f.length) (hv : vars ≤ f.length) :
    Reads ρ ((RF.ofTensor (ofProduct ρ f (ρ.val s))).switchLift vars cut trb tb)
      (switchLift (Form.ofTensor (Tensor.product f s)) vars cut trb tb) :=
  reads_switchLift ρ (reads_ofTensor ρ (readsT_product ρ f s))
    (plain_ofTensor (product_shape f s).1 (product_shape f s).2)
    (fun r hr => by
      simp only [RF.ofTensor, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hr, vars_ofProduct]) vars cut trb tb hb hv

theorem plain_genForm (f : List F) (s : E) (vars : Nat) (cut : RowCut) (trb tb : Nat)
    (hb : cut.bits ≤ f.length) (hv : vars ≤ f.length) :
    Plain (switchLift (Form.ofTensor (Tensor.product f s)) vars cut trb tb)
      (f.length + (trb - cut.bits) + (tb - (vars + (trb - cut.bits)))) :=
  plain_switchLift (plain_ofTensor (product_shape f s).1 (product_shape f s).2) vars cut trb tb hb hv

/-- The fold's new claim on the main row is the batched row's `c` fixed at γ with ε. -/
theorem foldOutput_c (S : Statement) (Fs : FoldShape) (row : GroupRow) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) :
    (foldOutput S Fs row fresh eps gamma claim).c = row.c.fixLow gamma eps := rfl

/-- **The closing keeps the tie**: the recipe of the new `c` is the batched row's recipe fixed at
the read challenges γ with the read ε. -/
theorem reads_foldOutput {R : RF K} {row : GroupRow} {n : Nat} (hR : Reads ρ R row.c)
    (hp : Plain row.c n) (hr : R.Vars n) (S : Statement) (Fs : FoldShape) (fresh : Nat)
    (eps : E) (gamma : List E) (claim : E) (hg : gamma.length ≤ n) :
    Reads ρ (R.fixLow (gamma.map ρ.val) (ρ.val eps))
      (foldOutput S Fs row fresh eps gamma claim).c := by
  rw [foldOutput_c]
  exact reads_fixLow ρ hR gamma eps (hp.le hg) (fun r hr' => by rw [hr r hr']; exact hg)

/-- The kept forms of the new claim: each scaled by `foldKeptFactor eps gamma`. -/
theorem foldOutput_kept (S : Statement) (Fs : FoldShape) (row : GroupRow) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) :
    (foldOutput S Fs row fresh eps gamma claim).kept =
      row.kept.map fun f => { f with c := f.c.scale (foldKeptFactor eps gamma) } := rfl

/-- The kept factor, read: `ε ∏ (1 − γ_t)`. -/
theorem keptFactor_val (gamma : List E) : ∀ eps : E,
    ρ.val (foldKeptFactor eps gamma) = ρ.val eps * (gamma.map fun x => 1 - ρ.val x).prod := by
  induction gamma with
  | nil => intro eps; simp [foldKeptFactor]
  | cons x gamma ih =>
    intro eps
    have e : foldKeptFactor eps (x :: gamma) = foldKeptFactor (mulE eps (subE oneE x)) gamma := by
      unfold foldKeptFactor
      rw [List.foldl_cons]
    rw [e, ih, ρ.mul, ρ.sub, ρ.one, List.map_cons, List.prod_cons]
    ring

/-- A kept form of the new claim, read by its recipe scaled by the read kept factor. -/
theorem reads_kept {R : RF K} {c : Form} (hR : Reads ρ R c) (eps : E) (gamma : List E) :
    Reads ρ (R.scale (ρ.val eps * (gamma.map fun x => 1 - ρ.val x).prod))
      (c.scale (foldKeptFactor eps gamma)) := by
  rw [← keptFactor_val]
  exact reads_scale ρ hR _

end Tie

/-! ## 3. A member's form on the group's table, and the closing's history -/

section Group

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- **A member's form enters the group's `c`** (`addFormTo`, a member that is not kept): moved to the
group's table by `insertChoice` at public positions (the layout's `k`, the member's row bits `a`
and its first row) and scaled by the batch weight. -/
theorem addFormTo_main (S : Statement) (L : GroupLayout) (x : E) (acc : GroupRow) (f : MainForm)
    (i first : Nat) (hi : L.find f.oracle = some i) (hk : L.kept.getD i false = false)
    (hm : L.mainFirst.getD i none = some first) (ha : S.rowBits f.oracle .main ≤ L.k) :
    addFormTo S L x acc f = some { acc with c := acc.c.addForm (f.c.insertChoice
      (S.rowBits f.oracle .main) (L.k - S.rowBits f.oracle .main)
      (first / 2 ^ S.rowBits f.oracle .main)) x } := by
  unfold addFormTo
  simp only [hi, hk, hm, Bool.false_eq_true, if_false, if_neg (Nat.not_lt.2 ha)]

/-- A form on a kept member does not touch `c`. -/
theorem addFormTo_kept (S : Statement) (L : GroupLayout) (x : E) (acc : GroupRow) (f : MainForm)
    (i : Nat) (hi : L.find f.oracle = some i) (hk : L.kept.getD i false = true) :
    addFormTo S L x acc f =
      some { acc with kept := onKept acc.kept f.oracle fun c => c.addForm f.c x } := by
  unfold addFormTo
  simp only [hi, hk, if_true]

/-- The recipe of a member's form on the group's table: the same public moves. -/
def onGroup (Q : RF K) (a k first : Nat) : RF K := Q.insertChoice a (k - a) (first / 2 ^ a)

/-- **`addFormTo` keeps the tie**: the group's recipe gains the member's recipe moved by `onGroup`
and scaled by the read batch weight. -/
theorem reads_addFormTo {R Q : RF K} {S : Statement} {L : GroupLayout} {acc : GroupRow}
    {f : MainForm} {m : Nat} (hR : Reads ρ R acc.c) (hQ : Reads ρ Q f.c) (hf : Plain f.c m)
    (hq : Q.Vars m) (x : E) (i first : Nat) (hi : L.find f.oracle = some i)
    (hk : L.kept.getD i false = false) (hm : L.mainFirst.getD i none = some first)
    (ha : S.rowBits f.oracle .main ≤ L.k) (ham : S.rowBits f.oracle .main ≤ m) :
    ∃ acc', addFormTo S L x acc f = some acc' ∧
      Reads ρ (R.addForm (onGroup Q (S.rowBits f.oracle .main) L.k first) (ρ.val x)) acc'.c := by
  refine ⟨_, addFormTo_main S L x acc f i first hi hk hm ha, ?_⟩
  exact reads_addForm ρ hR (reads_insertChoice ρ hQ _ _ _
    (fun v hv => by rw [(hf v hv).1]; exact ham) (fun r hr => by rw [hq r hr]; exact ham)) x

/-- The batch's recipe: row `i`'s recipe at the weight `χ^i`, as `Own.batch` adds the rows (the
running weight starts at 1 and is multiplied by χ after each row). -/
def batchLoop (chi : K) : List (RF K) → RF K × K → RF K × K
  | [], s => s
  | Q :: Qs, s => batchLoop chi Qs (s.1.addForm Q s.2, s.2 * chi)

def batchRecipe (chi : K) (Qs : List (RF K)) : RF K := (batchLoop chi Qs ({}, 1)).1

theorem batchLoop_val (chi : K) (j : Nat) : ∀ (Qs : List (RF K)) (s : RF K × K),
    (batchLoop chi Qs s).1.val j =
      s.1.val j + s.2 * (Qs.zipIdx.map fun q => chi ^ q.2 * q.1.val j).sum
  | [], s => by simp [batchLoop]
  | Q :: Qs, s => by
    rw [batchLoop, batchLoop_val chi j Qs, RF.val_addForm]
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, pow_zero, one_mul]
    have e : ∀ (l : List (RF K × Nat)),
        (l.map fun q => chi ^ (q.2 + 1) * q.1.val j).sum =
          chi * (l.map fun q => chi ^ q.2 * q.1.val j).sum := by
      intro l
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun q _ => by ring)
    have hz : (Qs.zipIdx 1).map (fun q => chi ^ q.2 * q.1.val j) =
        (Qs.zipIdx.map fun q => (q.1, q.2 + 1)).map (fun q => chi ^ q.2 * q.1.val j) := by
      rw [List.zipIdx_succ]
    rw [hz, List.map_map]
    simp only [Function.comp_def]
    rw [e]
    ring

/-- **The batch's recipe, entry by entry**: `∑_i χ^i · Q_i[j]`. -/
theorem val_batchRecipe (chi : K) (Qs : List (RF K)) (j : Nat) :
    (batchRecipe chi Qs).val j = (Qs.zipIdx.map fun q => chi ^ q.2 * q.1.val j).sum := by
  rw [batchRecipe, batchLoop_val, RF.val_empty, zero_add, one_mul]

theorem batchLoop_vars (chi : K) {n : Nat} : ∀ (Qs : List (RF K)) (s : RF K × K),
    s.1.Vars n → (∀ Q ∈ Qs, Q.Vars n) → (batchLoop chi Qs s).1.Vars n
  | [], _, hs, _ => hs
  | Q :: Qs, s, hs, hQ => batchLoop_vars chi Qs _
      (RF.vars_addForm hs (hQ Q (by simp)) s.2) (fun Q' h => hQ Q' (by simp [h]))

theorem vars_batchRecipe (chi : K) {n : Nat} (Qs : List (RF K)) (hQ : ∀ Q ∈ Qs, Q.Vars n) :
    (batchRecipe chi Qs).Vars n :=
  batchLoop_vars chi Qs _ (fun r hr => by cases hr) hQ

/-- **One closing's history**: the BAT draw χ, ε, and the k fold challenges γ. These are all the
recipe of `c` needs from a closing; everything else is public (the pairs, the layout's moves). -/
structure Closing (K : Type) where
  chi : K
  eps : K
  gamma : List K

/-- Core cells per closing: 3 per element of the cubic extension. -/
def Closing.cells (h : Closing K) : Nat := 3 * (2 + h.gamma.length)

omit [CommRing K] in
/-- **At most 45 cells per link** for k ≤ 13 (the link groups have k ≤ 10: at most 36). -/
theorem cells_le (h : Closing K) (hk : h.gamma.length ≤ 13) : h.cells ≤ 45 := by
  unfold Closing.cells
  omega

/-- The closing read from upstream's values. -/
def Closing.read (x eps : E) (gamma : List E) : Closing K := ⟨ρ.val x, ρ.val eps, gamma.map ρ.val⟩

/-- The recipe's closing step: the batch at χ, then fixed at γ with ε. A function of the rows'
recipes and the closing alone: no prover value enters. -/
def closeRecipe (h : Closing K) (Qs : List (RF K)) : RF K :=
  (batchRecipe h.chi Qs).fixLow h.gamma h.eps

/-- The kept forms' recipe step: scaled by `ε ∏ (1 − γ_t)`. -/
def keptRecipe (h : Closing K) (R : RF K) : RF K := R.scale (h.eps * (h.gamma.map (1 - ·)).prod)

/-- **The closing's `c` is the recipe's** (D-L): if the batched row's `c` reads as the batch of the
rows' recipes at the read BAT draw (K10-C proves this premise from `Own.batch`, row by row with
`reads_addFormTo`), the new claim's `c` reads as `closeRecipe` at the read closing. -/
theorem reads_close {Qs : List (RF K)} {row : GroupRow} {n : Nat} (x : E)
    (hR : Reads ρ (batchRecipe (ρ.val x) Qs) row.c) (hp : Plain row.c n)
    (hq : ∀ Q ∈ Qs, Q.Vars n) (S : Statement) (Fs : FoldShape) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) (hg : gamma.length ≤ n) :
    Reads ρ (closeRecipe (Closing.read ρ x eps gamma) Qs)
      (foldOutput S Fs row fresh eps gamma claim).c :=
  reads_foldOutput ρ hR hp (vars_batchRecipe _ Qs hq) S Fs fresh eps gamma claim hg

/-- The kept forms likewise. -/
theorem reads_keptRecipe {R : RF K} {c : Form} (hR : Reads ρ R c) (x eps : E) (gamma : List E) :
    Reads ρ (keptRecipe (Closing.read ρ x eps gamma) R) (c.scale (foldKeptFactor eps gamma)) := by
  unfold keptRecipe Closing.read
  simp only [List.map_map, Function.comp_def]
  exact reads_kept ρ hR eps gamma

end Group

/-! ## 4. The batch: `Bat.combine` (`Own.batch`) builds `c` as the recipe's batch -/

section Batch

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- A place that never touches `c`: a mask table, or the main table of a kept member. -/
def Quiet (L : GroupLayout) (o : Nat) (part : Part) : Prop :=
  part = .mask ∨ (part = .main ∧ ∃ i, L.find o = some i ∧ L.kept.getD i false = true)

theorem reads_congr {R R' : RF K} {f : Form} (h : Reads ρ R f) (e : ∀ j, R'.val j = R.val j) :
    Reads ρ R' f := fun j => by rw [e j, h j]

theorem ready_c (acc : GroupRow) (L : GroupLayout) : (acc.ready L).c = acc.c := by
  unfold GroupRow.ready
  split <;> rfl

theorem addEntryTo_c {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow} {o : Nat}
    {part : Part} {index : Nat} {coeff : E} (hq : Quiet L o part)
    (h : addEntryTo S L x acc o part index coeff = some acc') : acc'.c = acc.c := by
  unfold addEntryTo at h
  rcases hq with rfl | ⟨rfl, i0, hi0, hk⟩
  · cases hf : L.find o with
    | none => simp only [hf] at h; cases h
    | some i =>
      simp only [hf] at h
      cases hm : L.maskFirst.getD i none with
      | none => simp only [hm] at h; cases h
      | some first =>
        simp only [hm] at h
        split at h
        · cases h; rfl
        · cases h
  · simp only [hi0, hk, if_true] at h
    cases h
    rfl

theorem addTermTo_c {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow} {t : Term}
    (hq : Quiet L t.oracle t.part) (h : addTermTo S L x acc t = some acc') : acc'.c = acc.c := by
  unfold addTermTo at h
  rcases hq with hp | ⟨hp, i0, hi0, hk⟩
  · cases hf : L.find t.oracle with
    | none => simp only [hf] at h; cases h
    | some i =>
      simp only [hf, hp] at h
      cases hm : L.maskFirst.getD i none with
      | none => simp only [hm] at h; cases h
      | some first =>
        simp only [hm] at h
        split at h
        · cases h
        · cases h; rfl
  · simp only [hi0, hp, hk, if_true] at h
    cases h
    rfl

/-- A `foldlM` whose every step keeps `c` keeps `c`. -/
theorem foldlM_c {α : Type} (step : GroupRow → α → Option GroupRow) (P : α → Prop)
    (hs : ∀ acc a acc', P a → step acc a = some acc' → acc'.c = acc.c) :
    ∀ (l : List α) (acc acc' : GroupRow), (∀ a ∈ l, P a) → l.foldlM step acc = some acc' →
      acc'.c = acc.c
  | [], acc, acc', _, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    rw [h]
  | a :: l, acc, acc', hl, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, h2⟩ := h
    rw [foldlM_c step P hs l b acc' (fun a' h' => hl a' (by simp [h'])) h2,
      hs acc a b (hl a (by simp)) h1]

theorem addRunTo_c {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow} {w : Run}
    (hq : Quiet L w.oracle w.part) (h : addRunTo S L x acc w = some acc') : acc'.c = acc.c := by
  unfold addRunTo at h
  exact foldlM_c _ (fun _ => True) (fun _ _ _ _ h' => addEntryTo_c hq h') _ _ _
    (fun _ _ => trivial) h

/-- What a row's form adds to the group's `c`, as a recipe: nothing on a kept member; on another
member, the member form's recipe moved to the group's table (`onGroup`). `n`: the group table's
variables. -/
def FormR (S : Statement) (L : GroupLayout) (n : Nat) (f : MainForm) (Qf : RF K) : Prop :=
  (∃ i, L.find f.oracle = some i ∧ L.kept.getD i false = true ∧ Qf = {}) ∨
  ∃ (i first m : Nat) (Q : RF K), L.find f.oracle = some i ∧ L.kept.getD i false = false ∧
    L.mainFirst.getD i none = some first ∧ S.rowBits f.oracle .main ≤ L.k ∧
    S.rowBits f.oracle .main ≤ m ∧ m + (L.k - S.rowBits f.oracle .main) = n ∧
    Reads ρ Q f.c ∧ Plain f.c m ∧ Q.Vars m ∧ Qf = onGroup Q (S.rowBits f.oracle .main) L.k first

/-- The sum of recipes. -/
def sumR : List (RF K) → RF K
  | [] => {}
  | Q :: Qs => (sumR Qs).plus Q

theorem val_sumR (j : Nat) : ∀ Qs : List (RF K), (sumR Qs).val j = (Qs.map (·.val j)).sum
  | [] => by simp [sumR, RF.val_empty]
  | Q :: Qs => by
    rw [sumR, RF.val_plus, val_sumR j Qs, List.map_cons, List.sum_cons]
    ring

omit [CommRing K] in
theorem vars_sumR {n : Nat} : ∀ Qs : List (RF K), (∀ Q ∈ Qs, Q.Vars n) → (sumR Qs).Vars n
  | [], _ => fun r hr => by cases hr
  | Q :: Qs, h => RF.vars_plus (vars_sumR Qs fun Q' h' => h Q' (by simp [h'])) (h Q (by simp))

theorem FormR.vars {S : Statement} {L : GroupLayout} {n : Nat} {f : MainForm} {Qf : RF K}
    (h : FormR ρ S L n f Qf) : Qf.Vars n := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨i, first, m, Q, -, -, -, -, ham, hn, -, -, hq, rfl⟩
  · exact fun r hr => by cases hr
  · rw [← hn]
    exact RF.vars_insertChoice hq ham _ _

/-- **The forms of a row, added at the weight `w`, add `w` times the sum of their recipes.** -/
theorem forms_fold {S : Statement} {L : GroupLayout} {n : Nat} (w : E) :
    ∀ (fs : List MainForm) (Qfs : List (RF K)) (acc acc' : GroupRow) (R : RF K),
      List.Forall₂ (FormR ρ S L n) fs Qfs → Reads ρ R acc.c → Plain acc.c n →
      fs.foldlM (addFormTo S L w) acc = some acc' →
      Reads ρ (R.addForm (sumR Qfs) (ρ.val w)) acc'.c ∧ Plain acc'.c n
  | [], [], acc, acc', R, _, hR, hp, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    refine ⟨reads_congr ρ hR fun j => ?_, hp⟩
    rw [RF.val_addForm, sumR, RF.val_empty]
    ring
  | [], _ :: _, _, _, _, h2, _, _, _ => by cases h2
  | _ :: _, [], _, _, _, h2, _, _, _ => by cases h2
  | f :: fs, Qf :: Qfs, acc, acc', R, h2, hR, hp, h => by
    obtain ⟨hf, hfs⟩ := List.forall₂_cons.1 h2
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, hb⟩ := h
    have step : Reads ρ (R.addForm Qf (ρ.val w)) b.c ∧ Plain b.c n := by
      rcases hf with ⟨i, hi, hk, rfl⟩ | ⟨i, first, m, Q, hi, hk, hm, ha, ham, hn, hQ, hpf, hq, rfl⟩
      · rw [addFormTo_kept S L w acc f i hi hk] at h1
        cases h1
        exact ⟨reads_congr ρ hR fun j => by rw [RF.val_addForm, RF.val_empty]; ring, hp⟩
      · rw [addFormTo_main S L w acc f i first hi hk hm ha] at h1
        cases h1
        refine ⟨reads_addForm ρ hR (reads_insertChoice ρ hQ _ _ _
          (fun v hv => by rw [(hpf v hv).1]; exact ham) (fun r hr => by rw [hq r hr]; exact ham)) w,
          ?_⟩
        have hpi := plain_insertChoice hpf ham (L.k - S.rowBits f.oracle .main)
          (first / 2 ^ S.rowBits f.oracle .main)
        rw [hn] at hpi
        exact plain_addForm hp hpi w
    obtain ⟨r1, r2⟩ := forms_fold w fs Qfs b acc' _ hfs step.1 step.2 hb
    refine ⟨reads_congr ρ r1 fun j => ?_, r2⟩
    simp only [RF.val_addForm, sumR, RF.val_plus]
    ring

/-- The places of a row's terms, single entries and runs are quiet. -/
def RowQuiet (L : GroupLayout) (r : Row) : Prop :=
  (∀ t ∈ r.terms.toList, Quiet L t.oracle t.part) ∧
  (∀ u ∈ r.units.toList, Quiet L u.oracle u.part) ∧
  (∀ w ∈ r.runs.toList, Quiet L w.oracle w.part)

/-- **One row into the group** (`addToGroupRow`): with quiet terms, entries and runs, it adds `w`
times the sum of its forms' recipes to `c`. -/
theorem reads_addToGroupRow {S : Statement} {L : GroupLayout} {n : Nat} {row : Row}
    {Qfs : List (RF K)} (hq : RowQuiet L row) (hf : List.Forall₂ (FormR ρ S L n) row.forms.toList Qfs)
    {w : E} {acc acc' : GroupRow} {R : RF K} (hR : Reads ρ R acc.c) (hp : Plain acc.c n)
    (h : addToGroupRow S L row w acc = some acc') :
    Reads ρ (R.addForm (sumR Qfs) (ρ.val w)) acc'.c ∧ Plain acc'.c n := by
  obtain ⟨ht, hu, hr⟩ := hq
  unfold addToGroupRow at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, rfl⟩ := h
  rw [← Array.foldlM_toList] at h1 h2 h3 h4
  have e1 := foldlM_c _ (fun t : Term => Quiet L t.oracle t.part)
    (fun _ _ _ hq' h' => addTermTo_c hq' h') _ _ _ ht h1
  have e2 := foldlM_c _ (fun u : Single => Quiet L u.oracle u.part)
    (fun _ _ _ hq' h' => addEntryTo_c hq' h') _ _ _ hu h2
  have e3 := foldlM_c _ (fun w : Run => Quiet L w.oracle w.part)
    (fun _ _ _ hq' h' => addRunTo_c hq' h') _ _ _ hr h3
  rw [ready_c] at e1
  have hR3 : Reads ρ R a3.c := by rw [e3, e2, e1]; exact hR
  have hp3 : Plain a3.c n := by rw [e3, e2, e1]; exact hp
  obtain ⟨r1, r2⟩ := forms_fold ρ w _ _ _ _ _ hf hR3 hp3 h4
  exact ⟨r1, r2⟩

/-! ### The batch's loop -/

/-- A `foldl` whose every step keeps `P` keeps it. -/
theorem foldl_keeps {α β : Type} (P : β → Prop) (Q : α → Prop) (F : β → α → β)
    (hF : ∀ b a, P b → Q a → P (F b a)) : ∀ (l : List α) (b : β), (∀ a ∈ l, Q a) → P b →
      P (l.foldl F b)
  | [], _, _, hb => hb
  | a :: l, b, hl, hb =>
    foldl_keeps P Q F hF l _ (fun a' h' => hl a' (by simp [h'])) (hF b a hb (hl a (by simp)))

/-- Quiet runs stay quiet when another row's runs are added in (`addRunsScaled`: a run is merged
into one that lies as it does, or pushed scaled; oracle and part stay). -/
theorem runs_quiet {L : GroupLayout} (r other : Row) (x : E)
    (hr : ∀ w ∈ r.runs, Quiet L w.oracle w.part) (ho : ∀ w ∈ other.runs, Quiet L w.oracle w.part) :
    ∀ w ∈ (r.addRunsScaled other x).runs, Quiet L w.oracle w.part := by
  unfold Row.addRunsScaled
  dsimp only
  rw [← Array.foldl_toList]
  refine foldl_keeps (fun runs : Array Run => ∀ w ∈ runs, Quiet L w.oracle w.part)
    (fun w : Run => Quiet L w.oracle w.part) _ ?_ _ _
    (fun w hw => ho w (Array.mem_toList_iff.1 hw)) hr
  intro runs a hP hQ
  dsimp only
  split
  · intro w hw
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hw
    rw [Array.getElem_modify]
    split
    · exact hP (runs[k]'(by simpa using hk)) (Array.getElem_mem _)
    · exact hP (runs[k]'(by simpa using hk)) (Array.getElem_mem _)
  · intro w hw
    rcases Array.mem_push.1 hw with hw | rfl
    · exact hP w hw
    · exact hQ

/-- The row of single entries and runs that the batch adds last: no term, no form, quiet places. -/
def LastOk (L : GroupLayout) (r : Row) : Prop :=
  r.terms = #[] ∧ r.forms = #[] ∧ (∀ u ∈ r.units, Quiet L u.oracle u.part) ∧
    ∀ w ∈ r.runs, Quiet L w.oracle w.part

theorem lastOk_addScaled {L : GroupLayout} {r : Row} (hr : LastOk L r) (row : Row)
    (hu : ∀ u ∈ row.units, Quiet L u.oracle u.part) (hw : ∀ w ∈ row.runs, Quiet L w.oracle w.part)
    (x : E) : LastOk L (r.addScaled { units := row.units, runs := row.runs } x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  unfold Row.addScaled
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Row.addRunsScaled, h1]
  · simp [Row.addRunsScaled, h2]
  · intro a ha
    simp only [Array.mem_append, Array.mem_map] at ha
    rcases ha with ha | ⟨b, hb, rfl⟩
    · exact h3 a ha
    · exact hu b hb
  · exact runs_quiet r _ x h4 hw

theorem lastOk_quiet {L : GroupLayout} {r : Row} (h : LastOk L r) : RowQuiet L r :=
  ⟨fun t ht => by rw [h.1] at ht; simp at ht,
   fun u hu => h.2.2.1 u (Array.mem_toList_iff.1 hu),
   fun w hw => h.2.2.2 w (Array.mem_toList_iff.1 hw)⟩

/-- The rows' forms, each row's against its own list of recipes. -/
def RowsR (S : Statement) (L : GroupLayout) (n : Nat) (rows : List Row) (Qfs : List (List (RF K))) :
    Prop :=
  List.Forall₂ (fun r Qf => List.Forall₂ (FormR ρ S L n) r.forms.toList Qf) rows Qfs

/-- The batch's loop over the rows, at the weights `1, x, x^2, …`. `F` is the loop's step,
characterized by `hF` (so that the statement does not depend on how `Bat.combine` spells it). -/
theorem combine_loop {S : Statement} {L : GroupLayout} {n : Nat} (x : E)
    (F : GroupRow × Row × E → Row → Option (GroupRow × Row × E))
    (hF : ∀ s r s', F s r = some s' →
      addToGroupRow S L { r with units := #[], runs := #[] } s.2.2 s.1 = some s'.1 ∧
      s'.2.1 = s.2.1.addScaled { units := r.units, runs := r.runs } s.2.2 ∧
      s'.2.2 = mulE s.2.2 x) :
    ∀ (rows : List Row) (Qfs : List (List (RF K))) (s s' : GroupRow × Row × E) (R : RF K) (c : K),
      RowsR ρ S L n rows Qfs → (∀ r ∈ rows, RowQuiet L r) →
      Reads ρ R s.1.c → Plain s.1.c n → ρ.val s.2.2 = c → LastOk L s.2.1 →
      rows.foldlM F s = some s' →
      Reads ρ (batchLoop (ρ.val x) (Qfs.map sumR) (R, c)).1 s'.1.c ∧ Plain s'.1.c n ∧
        LastOk L s'.2.1
  | [], [], s, s', R, c, _, _, hR, hp, _, hl, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨hR, hp, hl⟩
  | [], _ :: _, _, _, _, _, h2, _, _, _, _, _, _ => by cases h2
  | _ :: _, [], _, _, _, _, h2, _, _, _, _, _, _ => by cases h2
  | r :: rows, Qf :: Qfs, s, s', R, c, h2, hq, hR, hp, hc, hl, h => by
    obtain ⟨hf, hfs⟩ := List.forall₂_cons.1 h2
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, hb⟩ := h
    obtain ⟨e1, e2, e3⟩ := hF s r b h1
    obtain ⟨ht, hu, hw⟩ := hq r (by simp)
    have hq' : RowQuiet L { r with units := #[], runs := #[] } :=
      ⟨ht, fun u hu' => by simp at hu', fun w hw' => by simp at hw'⟩
    obtain ⟨r1, r2⟩ := reads_addToGroupRow ρ hq' hf hR hp e1
    rw [hc] at r1
    have hl' : LastOk L b.2.1 := by
      rw [e2]
      exact lastOk_addScaled hl r (fun u h' => hu u (Array.mem_toList_iff.2 h'))
        (fun w h' => hw w (Array.mem_toList_iff.2 h')) s.2.2
    have hc' : ρ.val b.2.2 = c * ρ.val x := by rw [e3, ρ.mul, hc]
    have := combine_loop x F hF rows Qfs b s' _ _ hfs (fun r' h' => hq r' (by simp [h'])) r1 r2
      hc' hl' hb
    simp only [List.map_cons, batchLoop]
    exact this

/-- **The batch builds `c` as the recipe's batch** (D-L): if every row's terms, single entries and
runs lie on quiet places (mask tables, kept members) and every row's forms have recipes
(`FormR`), the batched row's `c` reads as `batchRecipe` at the read BAT draw, row `i`'s forms at
`χ^i`. -/
theorem reads_combine {S : Statement} {g : Nat} {input : RunInput} {x : E} {out : GroupRow}
    {n : Nat} (Qfs : List (List (RF K))) (h : Bat.combine S g input x = some out)
    (hq : ∀ r ∈ input.rows.toList, RowQuiet input.layout r)
    (hf : RowsR ρ S input.layout n input.rows.toList Qfs) :
    Reads ρ (batchRecipe (ρ.val x) (Qfs.map sumR)) out.c ∧ Plain out.c n := by
  unfold Bat.combine at h
  dsimp only at h
  rw [← Array.foldlM_toList] at h
  obtain ⟨s, hs, hlast⟩ := Option.bind_eq_some_iff.1 h
  have hF : ∀ (s : GroupRow × Row × E) (r : Row) s',
      (do
        let acc ← addToGroupRow S input.layout { r with units := #[], runs := #[] } s.2.2 s.1
        pure (acc, s.2.1.addScaled { units := r.units, runs := r.runs } s.2.2, mulE s.2.2 x) :
        Option (GroupRow × Row × E)) = some s' →
      addToGroupRow S input.layout { r with units := #[], runs := #[] } s.2.2 s.1 = some s'.1 ∧
      s'.2.1 = s.2.1.addScaled { units := r.units, runs := r.runs } s.2.2 ∧
      s'.2.2 = mulE s.2.2 x := by
    intro s r s' h'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h'
    obtain ⟨acc, h1, rfl⟩ := h'
    exact ⟨h1, rfl, rfl⟩
  have h0 : LastOk input.layout ({} : Row) :=
    ⟨rfl, rfl, fun u hu => by simp at hu, fun w hw => by simp at hw⟩
  obtain ⟨r1, r2, r3⟩ := combine_loop ρ x _ hF input.rows.toList Qfs _ s {} 1 hf hq
    (reads_empty ρ) (plain_empty n) ρ.one h0 hs
  obtain ⟨f1, f2⟩ := reads_addToGroupRow ρ (lastOk_quiet r3)
    (by rw [r3.2.1]; exact List.Forall₂.nil) r1 r2 hlast
  refine ⟨reads_congr ρ f1 fun j => ?_, f2⟩
  rw [RF.val_addForm, sumR, RF.val_empty, batchRecipe]
  ring

/-- `reads_combine` for upstream's own text of the batching (`Own.batch`, which K10 runs). -/
theorem reads_batch {S : Statement} {g : Nat} {input : RunInput} {x : E} {out : GroupRow}
    {n : Nat} (Qfs : List (List (RF K))) (h : VerifiableInference.Desc.Own.batch S g input x = some out)
    (hq : ∀ r ∈ input.rows.toList, RowQuiet input.layout r)
    (hf : RowsR ρ S input.layout n input.rows.toList Qfs) :
    Reads ρ (batchRecipe (ρ.val x) (Qfs.map sumR)) out.c ∧ Plain out.c n :=
  reads_combine ρ Qfs (by rw [VerifiableInference.Desc.Own.batch_agrees]; exact h) hq hf

end Batch

end FlashVerify.Lane.Batch.FormRecipe
