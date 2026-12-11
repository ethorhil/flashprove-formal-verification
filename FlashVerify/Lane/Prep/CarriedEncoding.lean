-- Imported from Codex 4.6 prep (build server codex/4-6-lanes @ 9a6362d, Job2/Encoding.lean).
import FlashVerify.Pilot.Ser
import OnBytes.Slice.ProgMle
import Johnson.Desc.First.Base.Ground
import OnBytes.Iop.Wf

/-!
Injective reference encodings of the uncounted frozen row data, over natural numbers.
These keep structural tags/lengths. At canonical field words and bounded indices each
number fits one Goldilocks cell; this file does not discharge those live-state bounds.
Compact recipes can be much smaller; the reference encoding is NOT a proposed way
to log every dense Tensor.values independently.
-/
set_option autoImplicit false
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prep.Carried.Encoding
open OnBytes FlashVerify.Pilot

local instance : Ser E := Ser.ofEquiv (fun e => (e.c0,e.c1,e.c2))
  (fun p => ⟨p.1,p.2.1,p.2.2⟩) (fun _ => rfl)
local instance : Ser Tensor := Ser.ofEquiv
  (fun t => (t.scalar,t.pairs,t.denseVars,t.values,t.first))
  (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩) (fun _ => rfl)
local instance : Ser Form := Ser.ofEquiv (fun f => (f.tensors,f.entries))
  (fun p => ⟨p.1,p.2⟩) (fun _ => rfl)
local instance : Ser Part := Ser.ofEquiv
  (fun p => match p with | .main => false | .mask => true)
  (fun b => if b then .mask else .main) (fun p => by cases p <;> rfl)
local instance : Ser RowKind := Ser.ofEquiv
  (fun k => match k with
    | .plain => (Sum.inl () : Unit ⊕ (Unit ⊕ Unit))
    | .sample => .inr (.inl ()) | .generator => .inr (.inr ()))
  (fun s => match s with
    | .inl _ => .plain | .inr (.inl _) => .sample | .inr (.inr _) => .generator)
  (fun k => by cases k <;> rfl)
local instance : Ser Term := Ser.ofEquiv (fun t => (t.oracle,t.part,t.v))
  (fun p => ⟨p.1,p.2.1,p.2.2⟩) (fun _ => rfl)
local instance : Ser Single := Ser.ofEquiv (fun s => (s.oracle,s.part,s.index,s.coeff))
  (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩) (fun _ => rfl)
local instance : Ser Coeffs := Ser.ofEquiv
  (fun c => match c with
    | .own a => (Sum.inl a : Array E ⊕ (Array F × Nat × Nat))
    | .stretch a s n => .inr (a,s,n))
  (fun p => match p with | .inl a => .own a | .inr (a,s,n) => .stretch a s n)
  (fun c => by cases c <;> rfl)
local instance : Ser Run := Ser.ofEquiv (fun r => (r.oracle,r.part,r.first,r.step,r.coeffs))
  (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩) (fun _ => rfl)
local instance : Ser MainForm := Ser.ofEquiv (fun f => (f.oracle,f.c))
  (fun p => ⟨p.1,p.2⟩) (fun _ => rfl)
local instance : Ser Row := Ser.ofEquiv (fun r => (r.kind,r.terms,r.units,r.runs,r.forms,r.target))
  (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩) (fun _ => rfl)
local instance : Ser Slot := Ser.ofEquiv (fun s => (s.oracle,s.index))
  (fun p => ⟨p.1,p.2⟩) (fun _ => rfl)
local instance : Ser TensorRow := Ser.ofEquiv (fun r => (r.g,r.psi,r.masks,r.target))
  (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩) (fun _ => rfl)
local instance : Ser SampleSeed := Ser.ofEquiv (fun s => (s.z,s.beta))
  (fun p => ⟨p.1,p.2⟩) (fun _ => rfl)
local instance : Ser TableKey := Ser.ofEquiv (fun k => (k.item,k.record,k.seeds))
  (fun p => ⟨p.1,p.2.1,p.2.2⟩) (fun _ => rfl)

def tensorCode (t : Tensor) : List Nat := Ser.enc t
def rowCode (r : Row) : List Nat := Ser.enc r
def pendingCode (r : TensorRow) : List Nat := Ser.enc r
def keyCode (k : TableKey) : List Nat := Ser.enc k

theorem tensorCode_inj : Function.Injective tensorCode := Ser.enc_inj
theorem rowCode_inj : Function.Injective rowCode := Ser.enc_inj
theorem pendingCode_inj : Function.Injective pendingCode := Ser.enc_inj
theorem keyCode_inj : Function.Injective keyCode := Ser.enc_inj

theorem enc_prod {α β : Type} [Ser α] [Ser β] (p : α × β) :
    Ser.enc p = Ser.enc p.1 ++ Ser.enc p.2 := rfl
theorem enc_list {α : Type} [Ser α] (xs : List α) :
    Ser.enc xs = xs.length :: xs.flatMap Ser.enc := rfl
theorem enc_array {α : Type} [Ser α] (xs : Array α) :
    Ser.enc xs = Ser.enc xs.toList := rfl
theorem enc_nat (n : Nat) : Ser.enc n = [n] := rfl
theorem enc_e (e : E) : Ser.enc e = [e.c0.toNat,e.c1.toNat,e.c2.toNat] := rfl
theorem enc_slot (s : Slot) : Ser.enc s = [s.oracle,s.index] := rfl
theorem enc_seed (s : SampleSeed) : Ser.enc s = Ser.enc s.z ++ Ser.enc s.beta := rfl

/-- Both halves of every pair, and the ENTIRE values array, are part of Tensor.
Encoding only the referenced slice is not injective on unrestricted upstream states. -/
theorem tensorCode_length (t : Tensor) :
    (tensorCode t).length = 7 + 6 * t.pairs.length + t.denseVars.length + 3 * t.values.size := by
  change (Ser.enc (t.scalar,t.pairs,t.denseVars,t.values,t.first)).length = _
  simp [enc_prod, enc_list, enc_array, enc_e, enc_nat, List.length_flatMap,
    Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  omega

theorem pendingCode_length (r : TensorRow) :
    (pendingCode r).length = 6 + (r.g.map fun t => (tensorCode t).length).sum +
      3 * r.psi.length + 5 * r.masks.length := by
  change (Ser.enc (r.g,r.psi,r.masks,r.target)).length = _
  simp [tensorCode, enc_prod, enc_list, enc_e, enc_slot, List.length_flatMap,
    Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  omega

theorem keyCode_length (k : TableKey) :
    (keyCode k).length = 3 + 3 * k.record.size +
      (k.seeds.map fun s => 4 + 3 * s.z.length).sum := by
  change (Ser.enc (k.item,k.record,k.seeds)).length = _
  simp [enc_prod, enc_list, enc_array, enc_e, enc_nat, enc_seed, List.length_flatMap,
    List.sum_map_add, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  omega

theorem part_length (p : Part) : (Ser.enc p).length = 1 := by cases p <;> rfl

def kindCells : RowKind → Nat | .plain => 1 | .sample => 2 | .generator => 2
theorem kind_length (k : RowKind) : (Ser.enc k).length = kindCells k := by cases k <;> rfl

theorem term_length (t : Term) : (Ser.enc t).length = 2 + (tensorCode t.v).length := by
  change (Ser.enc (t.oracle,t.part,t.v)).length = _
  simp [enc_prod, enc_nat, part_length, tensorCode]
  omega

theorem single_length (s : Single) : (Ser.enc s).length = 6 := by
  change (Ser.enc (s.oracle,s.part,s.index,s.coeff)).length = _
  simp [enc_prod, enc_nat, part_length, enc_e]

theorem enc_f (f : F) : Ser.enc f = [f.toNat] := rfl

def coeffCells : Coeffs → Nat
  | .own a => 2 + 3 * a.size
  | .stretch a _ _ => 4 + a.size

theorem coeff_length (c : Coeffs) : (Ser.enc c).length = coeffCells c := by
  cases c with
  | own a =>
    change (0 :: Ser.enc a).length = 2 + 3 * a.size
    simp [enc_array, enc_list, enc_e, List.length_flatMap, Nat.mul_comm]
    omega
  | stretch a s n =>
    change (1 :: Ser.enc (a,s,n)).length = 4 + a.size
    simp [enc_prod, enc_nat, enc_array, enc_list, enc_f, List.length_flatMap]
    omega

theorem run_length (r : Run) : (Ser.enc r).length = 4 + coeffCells r.coeffs := by
  change (Ser.enc (r.oracle,r.part,r.first,r.step,r.coeffs)).length = _
  simp [enc_prod, enc_nat, part_length, coeff_length]
  omega

def formCells (f : Form) : Nat :=
  2 + (f.tensors.map fun t => (tensorCode t).length).sum + 4 * f.entries.length

theorem form_length (f : Form) : (Ser.enc f).length = formCells f := by
  change (Ser.enc (f.tensors,f.entries)).length = _
  simp [formCells, tensorCode, enc_prod, enc_list, enc_nat, enc_e,
    List.length_flatMap, Nat.mul_comm]
  omega

theorem mainForm_length (f : MainForm) : (Ser.enc f).length = 1 + formCells f.c := by
  change (Ser.enc (f.oracle,f.c)).length = _
  simp [enc_prod, enc_nat, form_length]
  omega

def rowCells (r : Row) : Nat :=
  kindCells r.kind + 7 +
    (r.terms.toList.map fun t => 2 + (tensorCode t.v).length).sum + 6 * r.units.size +
    (r.runs.toList.map fun x => 4 + coeffCells x.coeffs).sum +
    (r.forms.toList.map fun f => 1 + formCells f.c).sum

theorem rowCode_length (r : Row) : (rowCode r).length = rowCells r := by
  change (Ser.enc (r.kind,r.terms,r.units,r.runs,r.forms,r.target)).length = _
  simp [rowCells, enc_prod, enc_array, enc_list, enc_e, List.length_flatMap,
    kind_length, term_length, single_length, run_length, mainForm_length,
    Nat.mul_comm]
  omega

/-- The source of the dense pending-vector cost; no concrete field values are needed. -/
theorem key_eqPlaces_size (m : Wf.Matrix) (point : List E) :
    (Wf.eqPlaces m point).size = 2 ^ (point.length - m.kCol) := by
  simp [Wf.eqPlaces, OnBytes.Slice.size_eqTable]

/-- Each closed group's open rows are cleared in the upstream state update.
The earlier contract's claim that ALL link mask rows remain to chain 2 is false. -/
theorem begun_groups (S : Statement) (g : Nat) (G : Group) :
    (OnBytes.Slice.begun S g G).groups =
      S.groups.modify g (fun x => { x with inRun := true, rows := #[] }) := by
  have h : ∀ (l : List Nat) (T : Statement),
      (OnBytes.Slice.closeLedgers T l).groups = T.groups := by
    intro l
    induction l with
    | nil => intro T; rfl
    | cons a l ih => intro T; exact ih _
  simp only [OnBytes.Slice.begun, h]

end FlashVerify.Lane.Prep.Carried.Encoding

-- Job 2 axiom audit (kept local to the owned lane).
