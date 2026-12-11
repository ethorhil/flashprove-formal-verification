import FlashVerify.Lane.Prox.Record

/-!
# Exact arithmetic folds in row and form coefficients

These value-level bridges separate the arithmetic fold from dynamic record
reads. They are not a rowL circuit. In particular `rowValue` still reads upstream
tensor entries and run coefficients, which the assembled circuit must compute.
-/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def decode (x : OnBytes.E) : Cb.Gl.E := OnBytes.Slice.toE x.triple

theorem decode_enc (x : Cb.Gl.E) : decode (enc x) = x := OnBytes.Slice.toE_ofE x

/-- Addition reduces all three output words, even for a noncanonical summand. -/
theorem enc_add_decode (s : Cb.Gl.E) (a : OnBytes.E) :
    enc (s + decode a) = OnBytes.addE (enc s) a := by
  apply OnBytes.triple_inj
  rw [OnBytes.addE_triple]
  apply OnBytes.Slice.toE_inj _ _ (okE_ofE _)
  · simp only [Fmt.Fld.okE, Fmt.Fld.addE, Fmt.Fld.ok_add, Bool.and_self]
  · rw [OnBytes.Slice.toE_ofE, OnBytes.Slice.toE_addE]
    change s + decode a = decode (enc s) + decode a
    rw [decode_enc]

theorem fold_add_decode {α : Type} (xs : List α) (enabled : α → Bool)
    (value : α → OnBytes.E) (s : Cb.Gl.E) :
    enc (xs.foldl (fun a x => if enabled x then a + decode (value x) else a) s) =
      xs.foldl (fun a x => if enabled x then OnBytes.addE a (value x) else a) (enc s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases he : enabled x = true
    · simpa only [he, ↓reduceIte, enc_add_decode] using ih (s + decode (value x))
    · have hf : enabled x = false := Bool.eq_false_iff.mpr he
      simpa only [hf, Bool.false_eq_true, ↓reduceIte] using ih s

theorem array_fold_add_decode {α : Type} (xs : Array α) (enabled : α → Bool)
    (value : α → OnBytes.E) (s : Cb.Gl.E) :
    enc (xs.foldl (fun a x => if enabled x then a + decode (value x) else a) s) =
      xs.foldl (fun a x => if enabled x then OnBytes.addE a (value x) else a) (enc s) := by
  simpa only [Array.foldl_toList] using fold_add_decode xs.toList enabled value s

def formValue (f : OnBytes.Form) (j : Nat) : Cb.Gl.E :=
  let s := f.tensors.foldl (fun s t => s + decode (t.entry j)) 0
  f.entries.foldl (fun s u => if u.1 == j then s + decode u.2 else s) s

theorem form_entry_value (f : OnBytes.Form) (j : Nat) :
    enc (formValue f j) = f.entry j := by
  unfold formValue OnBytes.Form.entry
  rw [fold_add_decode]
  have hs := fold_add_decode f.tensors (fun _ => true) (fun t => t.entry j) 0
  simp only [↓reduceIte, enc_zero] at hs
  rw [hs]

def rowValue (r : OnBytes.Row) (o : Nat) (p : OnBytes.Part) (j : Nat) : Cb.Gl.E :=
  let s1 := r.terms.foldl (fun s t =>
    if t.oracle == o && t.part == p then s + decode (t.v.entry j) else s) 0
  let s2 := r.units.foldl (fun s u =>
    if u.oracle == o && u.part == p && u.index == j then s + decode u.coeff else s) s1
  let s3 := r.runs.foldl (fun s w =>
    if w.oracle == o && w.part == p && w.first ≤ j && 0 < w.step &&
        (j - w.first) % w.step == 0 && (j - w.first) / w.step < w.coeffs.size then
      s + decode (w.coeffs.get ((j - w.first) / w.step)) else s) s2
  r.forms.foldl (fun s f =>
    if f.oracle == o && p == .main then s + decode (f.c.entry j) else s) s3

/-- All four upstream folds, including runs, forms, repeated indices, and the
exact order of addition. There is no supplied pad-evaluation equality. -/
theorem row_coefficient_value (r : OnBytes.Row) (o : Nat) (p : OnBytes.Part) (j : Nat) :
    enc (rowValue r o p j) = r.coefficient o p j := by
  unfold rowValue OnBytes.Row.coefficient
  rw [array_fold_add_decode, array_fold_add_decode,
    array_fold_add_decode, array_fold_add_decode, enc_zero]

/-- Every row coefficient is canonical because each contribution is added to
an accumulator initialised at zero. The row's own words may be noncanonical.
Consequently canonicality of pad evaluations never needs to be a caller premise. -/
theorem row_coefficient_canonical (r : OnBytes.Row) (o : Nat) (p : OnBytes.Part) (j : Nat) :
    Fmt.Fld.two.okE (r.coefficient o p j).triple = true := by
  rw [← row_coefficient_value]
  exact okE_ofE _

theorem row_coefficient_zero_iff (r : OnBytes.Row) (o : Nat) (p : OnBytes.Part) (j : Nat) :
    VerifiableInference.Desc.Own.allZero (r.coefficient o p j) = true ↔
      rowValue r o p j = 0 := by
  rw [← row_coefficient_value, allZero_enc]

end FlashVerify.Lane.Prox.Record
