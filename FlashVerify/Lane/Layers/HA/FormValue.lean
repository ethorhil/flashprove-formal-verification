import FlashVerify.Pilot.K3Tie
import FlashVerify.Lane.Layers.K5Sum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G3 `FormValue`: the public part of a plan-shaped form

`Fork.publicPart C` (upstream `OnBytes/Model/Hide.lean:277`) is `C.const + Σ coef · shown(slot)`
over the form's slots, each slot shown. A form here is plan-shaped: its slots and their order are
plan constants; its coefficients are cells (K5: the batch powers, G6) or constants; the shown values
are cells. **Under the write-only ledger (MS-1 r2)** the shown values are not read from a table:
each is a value the chunk carries in `C`, or a premise from an entry blob; the caller supplies the
cell and the fact `F.shown s = some y` it stands for.

* **`FormValue k`** (`k ≥ 1` terms): `T = c + Σ_b w_b · v_b`, a chain of `k` `E3.MAdd` (3k cells,
  degree 2). `formSpec`: `toE T = formM (terms) (toE c)`, the left fold.
* Spec side:
  - `publicPart_eq`: when every slot of `a` is shown, `publicPart a` returns, and its field
    reading is `formM` of the slots' coefficients and shown values from `a.const`;
  - `formValue_tie`: cells meaning `a`'s constant, coefficients and shown values (in `a`'s slot
    order) give an output meaning `F.publicPart a`;
  - `batched_slots`/`batched_const`: K5's `batched n w first step off` has the slots
    `(first + step·b + off, 1 · w_b)` in order and constant 0 (read in the field), so its public part
    is `Σ_b w_b · shown(first + step·b + off)` (`batched_value`).
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3
open FlashVerify.Round (tw tw_add tw_mul tw_zero tw_one)
open OnBytes (E zeroE oneE addE mulE)
open OnBytes.Model (Aff Fork)

/-! ## 1. The fold in the field -/

/-- The public part's fold, read in the field: `c + Σ p.1 · p.2`, left to right. -/
def formM (l : List (Cb.Gl.E × Cb.Gl.E)) (c : Cb.Gl.E) : Cb.Gl.E := l.foldl (fun a p => a + p.1 * p.2) c

theorem formM_append (l : List (Cb.Gl.E × Cb.Gl.E)) (p : Cb.Gl.E × Cb.Gl.E) (c : Cb.Gl.E) :
    formM (l ++ [p]) c = formM l c + p.1 * p.2 := by
  simp [formM, List.foldl_append]

theorem formM_eq : ∀ (l : List (Cb.Gl.E × Cb.Gl.E)) (c : Cb.Gl.E),
    formM l c = c + (l.map fun p => p.1 * p.2).sum
  | [], c => by simp [formM]
  | p :: l, c => by
    show formM l (c + p.1 * p.2) = _
    rw [formM_eq l, List.map_cons, List.sum_cons, add_assoc]

/-! ## 2. The circuit -/

/-- One term: the coefficient and the shown value. -/
structure Term (F : Type) where
  w : Ext F
  v : Ext F
deriving ProvableStruct

/-- The input: the constant, the `k` terms (in the form's slot order). -/
structure FormIn (k : ℕ) (F : Type) where
  c : Ext F
  ts : Vector (Term F) k
deriving ProvableStruct

/-- What the terms mean. -/
def termsM {k : ℕ} (ts : Vector (Term (F P)) k) : List (Cb.Gl.E × Cb.Gl.E) :=
  ts.toList.map fun x => (toE x.w, toE x.v)

def formSpec (k : ℕ) (i : FormIn k (F P)) (o : Ext (F P)) : Prop :=
  toE o = formM (termsM i.ts) (toE i.c)

instance : Inhabited (Term (Expression (F P))) := ⟨⟨zeroV, zeroV⟩⟩

theorem eval_term (env : Environment (F P)) (x : Var Term (F P)) :
    ProvableStruct.eval env x = ⟨ProvableStruct.eval env x.w, ProvableStruct.eval env x.v⟩ := by
  simp only [circuit_norm, explicit_provable_type]

def formMain (k : ℕ) (i : Var (FormIn k) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  .foldl i.ts i.c fun a x => MAdd ⟨a, x.w, x.v⟩

instance formElaborated (k : ℕ) : ElaboratedCircuit (F P) (FormIn k) Ext (formMain k) := by
  elaborate_circuit

theorem formM_take (l : List (Cb.Gl.E × Cb.Gl.E)) (c : Cb.Gl.E) (i : ℕ) (hi : i < l.length) :
    formM (l.take (i + 1)) c = formM (l.take i) c + (l[i]).1 * (l[i]).2 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, formM_append]

theorem form_soundness (k : ℕ) [NeZero k] :
    Soundness (F P) (formMain k) (fun _ => True) (formSpec k) := by
  circuit_proof_start [formMain, MAdd, maddSpec]
  obtain ⟨hc, hts⟩ := h_input
  obtain ⟨h0, hs⟩ := h_holds
  have hk := NeZero.pos k
  have hlen : (termsM input_ts).length = k := by simp [termsM]
  have hT : ∀ b (hb : b < k), (toE (ProvableStruct.eval env input_var_ts[b]).w,
      toE (ProvableStruct.eval env input_var_ts[b]).v) = (termsM input_ts)[b]'(by rw [hlen]; exact hb) := by
    intro b hb
    have e : input_ts[b] = ProvableStruct.eval env input_var_ts[b] := by
      rw [← hts, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
    simp only [termsM, List.getElem_map, Vector.getElem_toList, e]
  let st (b : ℕ) : Cb.Gl.E := toE ⟨env.get (i₀ + b * 3), env.get (i₀ + b * 3 + 1),
    env.get (i₀ + b * 3 + 1 + 1)⟩
  have key : ∀ b (hb : b < k), st b = formM ((termsM input_ts).take (b + 1))
      (toE ⟨input_c_c0, input_c_c1, input_c_c2⟩) := by
    intro b
    induction b with
    | zero =>
      intro hb
      have e := hT 0 hb
      rw [formM_take _ _ 0 (by rw [hlen]; exact hb), List.take_zero, ← congrArg Prod.fst e,
        ← congrArg Prod.snd e]
      have e0 : st 0 = toE ⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ := by simp [st]
      rw [e0, h0]
      rfl
    | succ b ih =>
      intro hb
      have e := hT (b + 1) hb
      rw [formM_take _ _ (b + 1) (by rw [hlen]; exact hb), ← congrArg Prod.fst e,
        ← congrArg Prod.snd e, ← ih (by omega)]
      exact hs b hb
  unfold formSpec
  rw [if_pos hk]
  have hout : toE (ProvableStruct.eval env (⟨var ⟨i₀ + (k - 1) * 3⟩, var ⟨i₀ + (k - 1) * 3 + 1⟩,
      var ⟨i₀ + (k - 1) * 3 + 1 + 1⟩⟩ : Var Ext (F P))) = st (k - 1) := by
    simp [st, circuit_norm, explicit_provable_type]
  rw [hout, key (k - 1) (by omega), show k - 1 + 1 = k by omega,
    List.take_of_length_le (le_of_eq hlen)]

theorem form_completeness (k : ℕ) [NeZero k] :
    Completeness (F P) (formMain k) (fun _ => True) := by
  circuit_proof_start [formMain, MAdd]

/-- **G3 FormValue k**: the public part `c + Σ_b w_b · v_b` of a form with `k` slots, `k` MAdds. -/
def FormValue (k : ℕ) [NeZero k] : FormalCircuit (F P) (FormIn k) Ext where
  main := formMain k
  Spec := formSpec k
  soundness := form_soundness k
  completeness := form_completeness k

/-! ## 3. The spec side: `publicPart` -/

/-- `publicPart`'s fold, when every slot is shown, in the field. -/
theorem foldlM_tw (F : Fork) : ∀ (l : List (ℕ × E)) (c : E),
    (∀ x ∈ l, ∃ y, F.shown x.1 = some y) →
    ∃ T, l.foldlM (fun (v : E) (x : ℕ × E) => (F.shown x.1).map fun y => addE v (mulE x.2 y)) c = some T ∧
      tw T = formM (l.map fun x => (tw x.2, tw ((F.shown x.1).getD zeroE))) (tw c)
  | [], c, _ => ⟨c, rfl, rfl⟩
  | x :: l, c, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨T, hT, hv⟩ := foldlM_tw F l (addE c (mulE x.2 y)) (fun z hz => h z (by simp [hz]))
    refine ⟨T, ?_, ?_⟩
    · simp only [List.foldlM_cons, hy, Option.map_some]
      exact hT
    · rw [hv, List.map_cons, hy]
      show _ = formM _ (tw c + tw x.2 * tw ((some y).getD zeroE))
      rw [tw_add, tw_mul]
      rfl

/-- **The public part, when every slot is shown**: it returns, and its reading is `formM` of the
slots' coefficients and shown values, from the constant. -/
theorem publicPart_eq (F : Fork) (a : Aff) (h : ∀ x ∈ a.slots.toList, ∃ y, F.shown x.1 = some y) :
    ∃ T, F.publicPart a = some T ∧
      tw T = formM (a.slots.toList.map fun x => (tw x.2, tw ((F.shown x.1).getD zeroE))) (tw a.const) := by
  unfold Fork.publicPart
  rw [← Array.foldlM_toList]
  exact foldlM_tw F a.slots.toList a.const h

/-- **`FormValue` means the public part**: cells meaning `a`'s constant, and, slot by slot in `a`'s
order, its coefficient and the shown value, give an output meaning `F.publicPart a`. -/
theorem formValue_tie {k : ℕ} [NeZero k] {i : FormIn k (F P)} {o : Ext (F P)} (h : formSpec k i o)
    (F : Fork) (a : Aff) (hc : toE i.c = tw a.const) (ys : List E)
    (hl : ys.length = a.slots.size)
    (hsh : ∀ b (hb : b < a.slots.size), F.shown (a.slots[b]).1 = some (ys[b]'(by omega)))
    (hts : termsM i.ts = (a.slots.toList.zip ys).map fun p => (tw p.1.2, tw p.2)) :
    ∃ T, F.publicPart a = some T ∧ toE o = tw T := by
  obtain ⟨T, hT, hv⟩ := publicPart_eq F a (fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, hsh b (by simpa using hb)⟩)
  refine ⟨T, hT, ?_⟩
  rw [hv, h, hts, hc]
  congr 1
  apply List.ext_getElem
  · simp [hl]
  · intro b h1 h2
    simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList]
    have hb : b < a.slots.size := by simpa using h2
    rw [hsh b hb]
    rfl

/-! ## 4. K5's batched forms -/

open VerifiableInference.Desc.First.Att.P (batched)

theorem batched_slots (n : ℕ) (w : Array E) (first step off : ℕ) :
    (batched n w first step off).slots.toList =
      (List.range n).map fun b => (first + (step * b + off), mulE oneE (w.getD b zeroE)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [FlashVerify.Lane.Layers.K5.batched_succ, FlashVerify.Pilot.K3Tie.addMul_slots, ih,
      List.range_succ, List.map_append]
    rfl

theorem batched_const (n : ℕ) (w : Array E) (first step off : ℕ) :
    tw (batched n w first step off).const = 0 := by
  induction n with
  | zero => exact tw_zero
  | succ n ih =>
    rw [FlashVerify.Lane.Layers.K5.batched_succ, FlashVerify.Pilot.K3Tie.addMul_const, ih]
    show 0 + tw zeroE * _ = 0
    rw [tw_zero]; ring

/-- **A batched form's public part**: `Σ_b w_b · shown(first + step·b + off)`, when those slots
are shown. -/
theorem batched_value (F : Fork) (n : ℕ) (w : Array E) (first step off : ℕ) (ys : List E)
    (hl : ys.length = n)
    (hsh : ∀ b (hb : b < n), F.shown (first + (step * b + off)) = some (ys[b]'(by omega))) :
    ∃ T, F.publicPart (batched n w first step off) = some T ∧
      tw T = (((List.range n).zip ys).map fun p => tw (w.getD p.1 zeroE) * tw p.2).sum := by
  have hS := batched_slots n w first step off
  obtain ⟨T, hT, hv⟩ := publicPart_eq F (batched n w first step off) (fun x hx => by
    rw [hS] at hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have hb' := List.mem_range.mp hb
    exact ⟨_, hsh b hb'⟩)
  refine ⟨T, hT, ?_⟩
  rw [hv, formM_eq, batched_const, zero_add, hS, List.map_map]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [hl]
  · intro b h1 h2
    have hb : b < n := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Function.comp, List.getElem_zip,
      hsh b hb, Option.getD_some, tw_mul, tw_one, one_mul]

end FlashVerify.Lane.Layers.HA
