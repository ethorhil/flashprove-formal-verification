import FlashVerify.Field.E3
import Johnson.Desc.K12.JoinGuarded

/-!
# K12-7: the guarded base case

The arithmetic uses multiply/add checks. Counts are parameters: neither a
message length nor a number of sampled positions is unrolled by elaboration.
The trace cells are private inputs, so this file does not prescribe a witness generator.
The final refinement targets `guardedProximityTestParts.base`, including its record update.
-/

namespace FlashVerify.Lane.Prox.K12Base

open FlashVerify.E3
open VerifiableInference.Desc

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Canonical upstream words of three native Goldilocks cells. -/
def words (x : Ext (F P)) : Fmt.M1.E := OnBytes.Slice.ofE (toE x)

/-- One arithmetic row: `out = acc + left * right`. -/
structure Row (F : Type) where
  acc : Ext F
  left : Ext F
  right : Ext F
  out : Ext F
deriving ProvableStruct

def rowMain (i : Var Row (F P)) : Circuit (F P) Unit := do
  let v := addV i.acc (mulExpr i.left i.right)
  i.out.c0 === v.c0
  i.out.c1 === v.c1
  i.out.c2 === v.c2

instance rowElaborated : ElaboratedCircuit (F P) Row unit rowMain := by
  elaborate_circuit

def RowOK (i : Row (F P)) : Prop := toE i.out = toE i.acc + toE i.left * toE i.right

theorem row_soundness : FormalAssertion.Soundness (F P) rowMain (fun _ => True) RowOK := by
  circuit_proof_start [rowMain, addV, mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · exact h0
  · exact h1
  · exact h2

theorem row_completeness : FormalAssertion.Completeness (F P) rowMain (fun _ => True) RowOK := by
  circuit_proof_start [rowMain, addV, mulExpr]
  exact ⟨congrArg Code.Cubic.c0 h_spec, congrArg Code.Cubic.c1 h_spec,
    congrArg Code.Cubic.c2 h_spec⟩

def row : FormalAssertion (F P) Row where
  main := rowMain
  Spec := RowOK
  soundness := row_soundness
  completeness := row_completeness

theorem row_words {i : Row (F P)} (h : RowOK i) :
    words i.out = Fmt.Fld.two.addE (words i.acc)
      (Fmt.Fld.two.mulE (words i.left) (words i.right)) := by
  unfold words
  rw [h, ofE_add, ofE_mul]

/-- A generic table of arithmetic rows, usable for dot products, Horner and points. -/
def rowsMain (n : Nat) (i : Var (ProvableVector Row n) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach i fun r => row r

instance rowsElaborated (n : Nat) :
    ElaboratedCircuit (F P) (ProvableVector Row n) unit (rowsMain n) := by
  elaborate_circuit

theorem eval_row {n : Nat} (env : Environment (F P))
    (v : Var (ProvableVector Row n) (F P)) (x : ProvableVector Row n (F P))
    (h : eval env v = x) (k : Fin n) : ProvableStruct.eval env v[k.val] = x[k.val] := by
  rw [← h, eval_vector]
  simp [ProvableStruct.eval_eq_eval]

theorem rows_soundness (n : Nat) :
    FormalAssertion.Soundness (F P) (rowsMain n) (fun _ => True)
      (fun i => ∀ k : Fin n, RowOK i[k]) := by
  circuit_proof_start [rowsMain, row]
  intro k
  have h := h_holds k
  rw [eval_row env input_var input h_input k] at h
  exact h

theorem rows_completeness (n : Nat) :
    FormalAssertion.Completeness (F P) (rowsMain n) (fun _ => True)
      (fun i => ∀ k : Fin n, RowOK i[k]) := by
  circuit_proof_start [rowsMain, row]
  intro k
  rw [eval_row env.toEnvironment input_var input h_input k]
  exact h_spec k

def rows (n : Nat) : FormalAssertion (F P) (ProvableVector Row n) where
  main := rowsMain n
  Spec i := ∀ k : Fin n, RowOK i[k]
  soundness := rows_soundness n
  completeness := rows_completeness n

/-- Dot-product trace. The initial zero and every accumulator link are constrained. -/
structure DotRaw (n s : Nat) (F : Type) where
  c : Vector (Ext F) n
  m : Vector (Ext F) n
  sums : Vector (Ext F) s
deriving ProvableStruct

abbrev Dot (n : Nat) := DotRaw n (n + 1)

def dotMain (n : Nat) (i : Var (Dot n) (F P)) : Circuit (F P) Unit := do
  i.sums[0].c0 === 0
  i.sums[0].c1 === 0
  i.sums[0].c2 === 0
  Circuit.forEach (Vector.ofFn fun k : Fin n =>
    (⟨i.sums[k.val], i.c[k], i.m[k], i.sums[k.val + 1]⟩ : Var Row (F P))) fun r => row r

instance dotElaborated (n : Nat) : ElaboratedCircuit (F P) (Dot n) unit (dotMain n) := by
  elaborate_circuit

def DotOK {n : Nat} (i : Dot n (F P)) : Prop :=
  toE i.sums[0] = 0 ∧ ∀ k : Fin n,
    RowOK ⟨i.sums[k.val], i.c[k], i.m[k], i.sums[k.val + 1]⟩

theorem eval_ext_at {n : Nat} (env : Environment (F P))
    (v : Var (ProvableVector Ext n) (F P)) (x : ProvableVector Ext n (F P))
    (h : eval env v = x) (k : Nat) (hk : k < n) :
    ProvableStruct.eval env v[k] = x[k] := by
  rw [← h, eval_vector]
  simp [ProvableStruct.eval_eq_eval]

theorem dot_soundness (n : Nat) :
    FormalAssertion.Soundness (F P) (dotMain n) (fun _ => True) DotOK := by
  circuit_proof_start [dotMain, row]
  obtain ⟨hc, hm, hs⟩ := h_input
  obtain ⟨h0, h1, h2, hrows⟩ := h_holds
  refine ⟨?_, ?_⟩
  · have hz : toE (ProvableStruct.eval env input_var_sums[0]) = 0 := by
      apply Code.Cubic.ext <;> assumption
    rwa [eval_ext_at env _ _ hs 0 (by omega)] at hz
  · intro k
    have h := hrows k
    simpa only [Vector.getElem_ofFn, RowOK, circuit_norm, explicit_provable_type,
      ← eval_ext_at env _ _ hc k.val k.isLt, ← eval_ext_at env _ _ hm k.val k.isLt,
      ← eval_ext_at env _ _ hs k.val (by omega),
      ← eval_ext_at env _ _ hs (k.val + 1) (by omega)] using h

theorem dot_completeness (n : Nat) :
    FormalAssertion.Completeness (F P) (dotMain n) (fun _ => True) DotOK := by
  circuit_proof_start [dotMain, row]
  obtain ⟨hc, hm, hs⟩ := h_input
  obtain ⟨hz, hr⟩ := h_spec
  rw [← eval_ext_at env.toEnvironment _ _ hs 0 (by omega)] at hz
  refine ⟨congrArg Code.Cubic.c0 hz, congrArg Code.Cubic.c1 hz,
    congrArg Code.Cubic.c2 hz, ?_⟩
  intro k
  have h := hr k
  simpa only [Vector.getElem_ofFn, RowOK, circuit_norm, explicit_provable_type,
    ← eval_ext_at env.toEnvironment _ _ hc k.val k.isLt,
    ← eval_ext_at env.toEnvironment _ _ hm k.val k.isLt,
    ← eval_ext_at env.toEnvironment _ _ hs k.val (by omega),
    ← eval_ext_at env.toEnvironment _ _ hs (k.val + 1) (by omega)] using h

def dot (n : Nat) : FormalAssertion (F P) (Dot n) where
  main := dotMain n
  Spec := DotOK
  soundness := dot_soundness n
  completeness := dot_completeness n

/-! Word-level folds, used to connect native arithmetic to the named executable. -/

theorem dotL_append (a b : List Fmt.M1.E) (acc x y : Fmt.M1.E)
    (hlen : a.length = b.length) :
    Fmt.M1.dotL .two (a ++ [x]) (b ++ [y]) acc =
      Fmt.Fld.two.addE (Fmt.M1.dotL .two a b acc) (Fmt.Fld.two.mulE x y) := by
  induction a generalizing b acc with
  | nil =>
    cases b with
    | nil => exact congrArg (Fmt.Fld.two.addE acc) (Fmt.mulEF_eq .two x y)
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases b with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.cons_append, Fmt.M1.dotL]
      exact ih bs _ (by simpa using hlen)

theorem dot_result {n : Nat} {i : Dot n (F P)} (h : DotOK i) :
    words i.sums[n] = Fmt.M1.dot .two (i.c.toList.map words).toArray
      (i.m.toList.map words).toArray := by
  have hi : ∀ k (hk : k ≤ n), words i.sums[k] = Fmt.M1.dotL .two
      ((i.c.toList.take k).map words) ((i.m.toList.take k).map words) Fmt.Fld.zeroE := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [List.take_zero, List.map_nil, Fmt.M1.dotL, words, h.1]
      rfl
    | succ k ih =>
      intro hk
      have hr := row_words (h.2 ⟨k, by omega⟩)
      dsimp only at hr
      rw [hr, ih (by omega)]
      have hkC : k < i.c.toList.length := by simpa using (show k < n by omega)
      have hkM : k < i.m.toList.length := by simpa using (show k < n by omega)
      simp only [List.take_add_one, List.getElem?_eq_getElem hkC,
        List.getElem?_eq_getElem hkM, Option.toList_some, List.map_append,
        List.map_cons, List.map_nil]
      rw [dotL_append _ _ _ _ _ (by simp)]
      rfl
  simpa only [show i.c.toList.take n = i.c.toList from by
      simpa only [Vector.length_toList] using List.take_length (l := i.c.toList),
    show i.m.toList.take n = i.m.toList from by
      simpa only [Vector.length_toList] using List.take_length (l := i.m.toList)] using
    hi n (Nat.le_refl n)

/-- A Horner trace, with coefficients in ascending order and the zero at its end. -/
structure HornerRaw (n s : Nat) (F : Type) where
  coeff : Vector (Ext F) n
  point : Ext F
  values : Vector (Ext F) s
deriving ProvableStruct

abbrev Horner (n : Nat) := HornerRaw n (n + 1)

def hornerMain (n : Nat) (i : Var (Horner n) (F P)) : Circuit (F P) Unit := do
  i.values[n].c0 === 0
  i.values[n].c1 === 0
  i.values[n].c2 === 0
  Circuit.forEach (Vector.ofFn fun k : Fin n =>
    (⟨i.coeff[k], i.point, i.values[k.val + 1], i.values[k.val]⟩ : Var Row (F P))) fun r => row r

instance hornerElaborated (n : Nat) : ElaboratedCircuit (F P) (Horner n) unit (hornerMain n) := by
  elaborate_circuit

def HornerOK {n : Nat} (i : Horner n (F P)) : Prop :=
  toE i.values[n] = 0 ∧ ∀ k : Fin n,
    RowOK ⟨i.coeff[k], i.point, i.values[k.val + 1], i.values[k.val]⟩

theorem horner_soundness (n : Nat) :
    FormalAssertion.Soundness (F P) (hornerMain n) (fun _ => True) HornerOK := by
  circuit_proof_start [hornerMain, row]
  obtain ⟨hc, hp, hv⟩ := h_input
  obtain ⟨h0, h1, h2, hrows⟩ := h_holds
  refine ⟨?_, ?_⟩
  · have hz : toE (ProvableStruct.eval env input_var_values[n]) = 0 := by
      apply Code.Cubic.ext <;> assumption
    rwa [eval_ext_at env _ _ hv n (by omega)] at hz
  · intro k
    have h := hrows k
    simpa only [Vector.getElem_ofFn, RowOK, circuit_norm, explicit_provable_type,
      ← eval_ext_at env _ _ hc k.val k.isLt,
      ← eval_ext_at env _ _ hv k.val (by omega),
      ← eval_ext_at env _ _ hv (k.val + 1) (by omega), hp] using h

theorem horner_completeness (n : Nat) :
    FormalAssertion.Completeness (F P) (hornerMain n) (fun _ => True) HornerOK := by
  circuit_proof_start [hornerMain, row]
  obtain ⟨hc, hp, hv⟩ := h_input
  obtain ⟨hz, hr⟩ := h_spec
  rw [← eval_ext_at env.toEnvironment _ _ hv n (by omega)] at hz
  refine ⟨congrArg Code.Cubic.c0 hz, congrArg Code.Cubic.c1 hz,
    congrArg Code.Cubic.c2 hz, ?_⟩
  intro k
  have h := hr k
  simpa only [Vector.getElem_ofFn, RowOK, circuit_norm, explicit_provable_type,
    ← eval_ext_at env.toEnvironment _ _ hc k.val k.isLt,
    ← eval_ext_at env.toEnvironment _ _ hv k.val (by omega),
    ← eval_ext_at env.toEnvironment _ _ hv (k.val + 1) (by omega), hp] using h

def horner (n : Nat) : FormalAssertion (F P) (Horner n) where
  main := hornerMain n
  Spec := HornerOK
  soundness := horner_soundness n
  completeness := horner_completeness n

theorem horner_of_steps (z : UInt64) (cs : List Fmt.M1.E) (s : Nat → Fmt.M1.E)
    (hz : s cs.length = Fmt.Fld.zeroE)
    (hs : ∀ k (hk : k < cs.length), s k = Fmt.Fld.two.addE cs[k]
      (Fmt.Fld.two.scaleE z (s (k + 1)))) :
    s 0 = Fmt.M1.hornerE z cs := by
  induction cs generalizing s with
  | nil => exact hz
  | cons c cs ih =>
    rw [hs 0 (by simp)]
    have ht := ih (fun k => s (k + 1)) hz (fun k hk => by
      simpa [Nat.add_assoc] using hs (k + 1) (by simpa using hk))
    simpa [Fmt.M1.hornerE] using congrArg (fun v => Fmt.Fld.two.addE c
      (Fmt.Fld.two.scaleE z v)) ht

theorem horner_result {n : Nat} {i : Horner n (F P)} (h : HornerOK i)
    (z : UInt64) (hp : words i.point = Fmt.Fld.ofF z) :
    words i.values[0] = Fmt.M1.hornerE z (i.coeff.toList.map words) := by
  let s (k : Nat) := words (i.values.toList.getD k ⟨0, 0, 0⟩)
  have hs (k : Nat) (hk : k ≤ n) : s k = words i.values[k] := by
    simp [s, hk]
  have hz : s (i.coeff.toList.map words).length = Fmt.Fld.zeroE := by
    simp only [List.length_map, Vector.length_toList, hs n (Nat.le_refl n), words, h.1]
    rfl
  have hr : ∀ k (hk : k < (i.coeff.toList.map words).length), s k =
      Fmt.Fld.two.addE (i.coeff.toList.map words)[k] (Fmt.Fld.two.scaleE z (s (k + 1))) := by
    intro k hk
    have hk' : k < n := by simpa using hk
    have hr := row_words (h.2 ⟨k, hk'⟩)
    dsimp only at hr
    rw [hp, Fmt.mulE_ofF] at hr
    simpa only [hs k (by omega), hs (k + 1) (by omega), List.getElem_map,
      Vector.getElem_toList] using hr
  simpa only [hs 0 (Nat.zero_le _)] using horner_of_steps z _ s hz hr

/-- Bit representation of a drawn position and the products for its code point. -/
structure PointRaw (a s : Nat) (F : Type) where
  bits : Vector F a
  products : Vector F s
deriving ProvableStruct

abbrev Point (a : Nat) := PointRaw a (a + 1)

def root (k : Nat) : F P := OnBytes.Slice.toF (Fmt.M1.rootOf2 (k + 1))

def pointMain (a : Nat) (i : Var (Point a) (F P)) : Circuit (F P) Unit := do
  i.products[0] === 7
  Circuit.forEach (Vector.ofFn fun k : Fin a => i.bits[k] * (i.bits[k] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin a =>
    i.products[k.val + 1] - i.products[k.val] *
      (1 + i.bits[k] * (Expression.const (root k.val) - 1))) assertZero

instance pointElaborated (a : Nat) : ElaboratedCircuit (F P) (Point a) unit (pointMain a) := by
  elaborate_circuit

def PointOK {a : Nat} (i : Point a (F P)) : Prop :=
  i.products[0] = 7 ∧
  (∀ k : Fin a, i.bits[k] * (i.bits[k] - 1) = 0) ∧
  ∀ k : Fin a, i.products[k.val + 1] = i.products[k.val] * (1 + i.bits[k] * (root k.val - 1))

theorem point_soundness (a : Nat) :
    FormalAssertion.Soundness (F P) (pointMain a) (fun _ => True) PointOK := by
  circuit_proof_start [pointMain]
  obtain ⟨hb, hp⟩ := h_input
  simp only [Vector.ext_iff, Vector.getElem_map] at hb hp
  obtain ⟨h0, hbits, hsteps⟩ := h_holds
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← hp 0 (by omega)] using h0
  · intro k
    simpa only [Vector.getElem_ofFn, circuit_norm, ← hb k.val k.isLt] using hbits k
  · intro k
    have h := hsteps k
    simpa only [Vector.getElem_ofFn, circuit_norm, sub_eq_zero,
      ← hb k.val k.isLt, ← hp k.val (by omega), ← hp (k.val + 1) (by omega)] using h

theorem point_completeness (a : Nat) :
    FormalAssertion.Completeness (F P) (pointMain a) (fun _ => True) PointOK := by
  circuit_proof_start [pointMain]
  obtain ⟨hb, hp⟩ := h_input
  simp only [Vector.ext_iff, Vector.getElem_map] at hb hp
  obtain ⟨h0, hbits, hsteps⟩ := h_spec
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← hp 0 (by omega)] using h0
  · intro k
    simpa only [Vector.getElem_ofFn, circuit_norm, ← hb k.val k.isLt] using hbits k
  · intro k
    simpa only [Vector.getElem_ofFn, circuit_norm, sub_eq_zero,
      ← hb k.val k.isLt, ← hp k.val (by omega), ← hp (k.val + 1) (by omega)] using hsteps k

def point (a : Nat) : FormalAssertion (F P) (Point a) where
  main := pointMain a
  Spec := PointOK
  soundness := point_soundness a
  completeness := point_completeness a

theorem pointFrom_steps (x n k : Nat) (acc : UInt64) (s : Nat → F P)
    (hstart : s k = OnBytes.Slice.toF acc)
    (hstep : ∀ j, k ≤ j → j < k + n → s (j + 1) =
      if x.testBit j then s j * root j else s j) :
    s (k + n) = OnBytes.Slice.toF (Fmt.M1.pointFrom x n k acc) := by
  induction n generalizing k acc with
  | zero => simpa [Fmt.M1.pointFrom] using hstart
  | succ n ih =>
    simp only [Fmt.M1.pointFrom]
    have hnext := hstep k (Nat.le_refl k) (by omega)
    have hnext' : s (k + 1) = OnBytes.Slice.toF
        (if x.testBit k then Fmt.Fld.two.mul acc (Fmt.M1.rootOf2 (k + 1)) else acc) := by
      rw [hnext, hstart]
      split <;> simp [OnBytes.Slice.toF_mul, root]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (k + 1) _ hnext' (fun j hj hn => hstep j (by omega) (by omega))

/-- Bits are bound to the transcript's position by the caller's representation relation.
The field point itself is computed and constrained, not assumed. -/
theorem point_result {a : Nat} {i : Point a (F P)} (h : PointOK i) (x : Nat)
    (hbits : ∀ k : Fin a, i.bits[k] = if x.testBit k.val then 1 else 0) :
    i.products[a] = OnBytes.Slice.toF (Fmt.M1.point a x) := by
  let s (k : Nat) := i.products.toList.getD k 0
  have hs (k : Nat) (hk : k ≤ a) : s k = i.products[k] := by
    simp [s, hk]
  have hstart : s 0 = OnBytes.Slice.toF 7 := by
    rw [hs 0 (Nat.zero_le _), h.1]
    rfl
  have hstep : ∀ k, 0 ≤ k → k < 0 + a → s (k + 1) =
      if x.testBit k then s k * root k else s k := by
    intro k _ hk
    rw [hs (k + 1) (by omega), hs k (by omega), h.2.2 ⟨k, by omega⟩,
      hbits ⟨k, by omega⟩]
    split <;> simp
  simpa [Fmt.M1.point, hs a (Nat.le_refl a)] using pointFrom_steps x a 0 7 s hstart hstep

/-- The linear claim's final equality, after its two dot products. -/
structure Linear (F : Type) where
  dotC : Ext F
  dotD : Ext F
  tau : Ext F
  tauS : Ext F
  lam : Ext F
deriving ProvableStruct

def linearMain (i : Var Linear (F P)) : Circuit (F P) Unit := do
  let lhs := addV i.dotC i.dotD
  let rhs := addV i.tauS (mulExpr i.lam i.tau)
  lhs.c0 === rhs.c0
  lhs.c1 === rhs.c1
  lhs.c2 === rhs.c2

instance linearElaborated : ElaboratedCircuit (F P) Linear unit linearMain := by
  elaborate_circuit

def LinearOK (i : Linear (F P)) : Prop :=
  toE i.dotC + toE i.dotD = toE i.tauS + toE i.lam * toE i.tau

theorem linear_soundness : FormalAssertion.Soundness (F P) linearMain (fun _ => True) LinearOK := by
  circuit_proof_start [linearMain, addV, mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · exact h0
  · exact h1
  · exact h2

theorem linear_completeness : FormalAssertion.Completeness (F P) linearMain (fun _ => True) LinearOK := by
  circuit_proof_start [linearMain, addV, mulExpr]
  exact ⟨congrArg Code.Cubic.c0 h_spec, congrArg Code.Cubic.c1 h_spec,
    congrArg Code.Cubic.c2 h_spec⟩

def linear : FormalAssertion (F P) Linear where
  main := linearMain
  Spec := LinearOK
  soundness := linear_soundness
  completeness := linear_completeness

theorem linear_of_dots {n m : Nat} {c : Dot n (F P)} {d : Dot m (F P)}
    {tau tauS lam : Ext (F P)} (hc : DotOK c) (hd : DotOK d)
    (hl : LinearOK ⟨c.sums[n], d.sums[m], tau, tauS, lam⟩) :
    Prox.linearOk (c.c.toList.map words).toArray (d.c.toList.map words).toArray
      (words tau) (words tauS) (words lam) (c.m.toList.map words) (d.m.toList.map words) = true := by
  unfold Prox.linearOk
  apply decide_eq_true
  rw [← dot_result hc, ← dot_result hd]
  unfold words
  rw [← ofE_add, ← ofE_mul, ← ofE_add]
  exact congrArg OnBytes.Slice.ofE hl

theorem symbol_of_horner {n : Nat} (C : Fmt.M1.Code) (x : Nat) (M R : List Fmt.M1.E)
    {i : Horner n (F P)} {lam w star : Ext (F P)}
    (h : HornerOK i) (hp : words i.point = Fmt.Fld.ofF (Fmt.M1.point C.a x))
    (hcoeff : i.coeff.toList.map words = Fmt.M1.fitL Fmt.Fld.zeroE C.r R ++
      Fmt.M1.fitL Fmt.Fld.zeroE C.l M)
    (hmix : RowOK ⟨star, lam, w, i.values[0]⟩) :
    Fmt.M1.symE C x M R = Fmt.Fld.two.addE (words star)
      (Fmt.Fld.two.mulE (words lam) (words w)) := by
  rw [← row_words hmix, horner_result h _ hp, hcoeff]
  rfl

theorem pointFrom_ok (x : Nat) : ∀ (n k : Nat) (acc : UInt64),
    Fmt.Fld.two.ok acc = true → Fmt.Fld.two.ok (Fmt.M1.pointFrom x n k acc) = true
  | 0, _, _, h => h
  | n + 1, k, acc, h => by
    apply pointFrom_ok x n (k + 1)
    split
    · exact Fmt.Fld.ok_mul _ _ _
    · exact h

theorem point_words {a : Nat} {i : Point a (F P)} (h : PointOK i) (x : Nat)
    (hbits : ∀ k : Fin a, i.bits[k] = if x.testBit k.val then 1 else 0) :
    words ⟨i.products[a], 0, 0⟩ = Fmt.Fld.ofF (Fmt.M1.point a x) := by
  have hp := point_result h x hbits
  have hc : Fmt.Fld.two.ok (Fmt.M1.point a x) = true :=
    pointFrom_ok x a 0 7 (by decide)
  have hw : OnBytes.Slice.ofF i.products[a] = Fmt.M1.point a x :=
    OnBytes.Slice.toF_inj _ _ (OnBytes.Slice.ok_ofF _) hc (by
      rw [OnBytes.Slice.toF_ofF]; exact hp)
  change (OnBytes.Slice.ofF i.products[a], OnBytes.Slice.ofF 0, OnBytes.Slice.ofF 0) = _
  rw [hw]
  rfl

/-- One code's sampled symbol. Its evaluation point is wired from the bit-product trace. -/
structure SymbolRaw (n s a p : Nat) (F : Type) where
  coeff : Vector (Ext F) n
  values : Vector (Ext F) s
  position : PointRaw a p F
  w : Ext F
  star : Ext F
  lam : Ext F
deriving ProvableStruct

abbrev Symbol (n a : Nat) := SymbolRaw n (n + 1) a (a + 1)

def symbolHorner {n a : Nat} {F : Type} [Zero F] (i : Symbol n a F) : Horner n F :=
  ⟨i.coeff, ⟨i.position.products[a], 0, 0⟩, i.values⟩

def symbolMain (n a : Nat) (i : Var (Symbol n a) (F P)) : Circuit (F P) Unit := do
  point a i.position
  horner n (symbolHorner i)
  row ⟨i.star, i.lam, i.w, i.values[0]⟩

instance symbolElaborated (n a : Nat) :
    ElaboratedCircuit (F P) (Symbol n a) unit (symbolMain n a) := by
  elaborate_circuit

def SymbolOK {n a : Nat} (i : Symbol n a (F P)) : Prop :=
  PointOK i.position ∧ HornerOK (symbolHorner i) ∧
    RowOK ⟨i.star, i.lam, i.w, i.values[0]⟩

theorem symbol_soundness (n a : Nat) :
    FormalAssertion.Soundness (F P) (symbolMain n a) (fun _ => True) SymbolOK := by
  circuit_proof_start [symbolMain, point, horner, row, symbolHorner]
  have ep := congrArg (fun v : Vector (F P) (a + 1) => v[a]) h_input.2.2.1.2
  simp only [Vector.getElem_map] at ep
  have ev := eval_ext_at env _ _ h_input.2.1 0 (by omega)
  simp_all only [SymbolOK, symbolHorner, PointOK, HornerOK, RowOK,
    circuit_norm, explicit_provable_type]

theorem symbol_completeness (n a : Nat) :
    FormalAssertion.Completeness (F P) (symbolMain n a) (fun _ => True) SymbolOK := by
  circuit_proof_start [symbolMain, point, horner, row, symbolHorner]
  have ep := congrArg (fun v : Vector (F P) (a + 1) => v[a]) h_input.2.2.1.2
  simp only [Vector.getElem_map] at ep
  have ev := eval_ext_at env.toEnvironment _ _ h_input.2.1 0 (by omega)
  simp_all only [SymbolOK, symbolHorner, PointOK, HornerOK, RowOK,
    circuit_norm, explicit_provable_type]

def symbol (n a : Nat) : FormalAssertion (F P) (Symbol n a) where
  main := symbolMain n a
  Spec := SymbolOK
  soundness := symbol_soundness n a
  completeness := symbol_completeness n a

theorem symbol_result {n : Nat} (C : Fmt.M1.Code) {i : Symbol n C.a (F P)}
    (h : SymbolOK i) (x : Nat) (M R : List Fmt.M1.E)
    (hbits : ∀ k : Fin C.a, i.position.bits[k] = if x.testBit k.val then 1 else 0)
    (hcoeff : i.coeff.toList.map words = Fmt.M1.fitL Fmt.Fld.zeroE C.r R ++
      Fmt.M1.fitL Fmt.Fld.zeroE C.l M) :
    Fmt.M1.symE C x M R = Fmt.Fld.two.addE (words i.star)
      (Fmt.Fld.two.mulE (words i.lam) (words i.w)) :=
  symbol_of_horner C x M R h.2.1 (point_words h.1 x hbits) hcoeff h.2.2

/-- All sampled symbols of one code share the coefficients and the same challenge. -/
structure SymbolsRaw (n s a p t : Nat) (F : Type) where
  coeff : Vector (Ext F) n
  lam : Ext F
  items : Vector (SymbolRaw n s a p F) t
deriving ProvableStruct

abbrev Symbols (n a t : Nat) := SymbolsRaw n (n + 1) a (a + 1) t

def symbolsMain (n a t : Nat) (i : Var (Symbols n a t) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach i.items fun s => do
    symbol n a s
    assertEquals (M := ProvableVector Ext n) s.coeff i.coeff
    s.lam === i.lam

instance symbolsElaborated (n a t : Nat) :
    ElaboratedCircuit (F P) (Symbols n a t) unit (symbolsMain n a t) := by
  elaborate_circuit

def SymbolsOK {n a t : Nat} (i : Symbols n a t (F P)) : Prop :=
  ∀ k : Fin t, SymbolOK i.items[k] ∧ i.items[k].coeff = i.coeff ∧ i.items[k].lam = i.lam

theorem eval_symbol_at {n a t : Nat} (env : Environment (F P))
    (v : Var (ProvableVector (Symbol n a) t) (F P)) (x : ProvableVector (Symbol n a) t (F P))
    (h : eval env v = x) (k : Fin t) : ProvableStruct.eval env v[k.val] = x[k.val] := by
  rw [← h, eval_vector]
  simp [ProvableStruct.eval_eq_eval]

theorem symbols_soundness (n a t : Nat) :
    FormalAssertion.Soundness (F P) (symbolsMain n a t) (fun _ => True) SymbolsOK := by
  circuit_proof_start [symbolsMain, symbol]
  intro k
  have e := eval_symbol_at env _ _ h_input.2.2 k
  have ec := congrArg SymbolRaw.coeff e
  have el := congrArg SymbolRaw.lam e
  simp only [circuit_norm, explicit_provable_type] at ec el
  have h := h_holds k
  simp_all only [circuit_norm, explicit_provable_type]

theorem symbols_completeness (n a t : Nat) :
    FormalAssertion.Completeness (F P) (symbolsMain n a t) (fun _ => True) SymbolsOK := by
  circuit_proof_start [symbolsMain, symbol]
  intro k
  have e := eval_symbol_at env.toEnvironment _ _ h_input.2.2 k
  have ec := congrArg SymbolRaw.coeff e
  have el := congrArg SymbolRaw.lam e
  simp only [circuit_norm, explicit_provable_type] at ec el
  have h := h_spec k
  simp_all only [circuit_norm, explicit_provable_type]

def symbols (n a t : Nat) : FormalAssertion (F P) (Symbols n a t) where
  main := symbolsMain n a t
  Spec := SymbolsOK
  soundness := symbols_soundness n a t
  completeness := symbols_completeness n a t

/-- Private base-case cells. All vector sizes come from the fixed code parameters. -/
structure BaseRaw (lc dc lz dz rc rz nc sc ac pc nz sz az pz t : Nat) (F : Type) where
  c : DotRaw lc dc F
  d : DotRaw lz dz F
  tailC : Vector (Ext F) rc
  tailZ : Vector (Ext F) rz
  tau : Ext F
  tauS : Ext F
  lam : Ext F
  sampleC : Vector (SymbolRaw nc sc ac pc F) t
  sampleZ : Vector (SymbolRaw nz sz az pz F) t
deriving ProvableStruct

abbrev Base (C Z : Fmt.M1.Code) (t : Nat) :=
  BaseRaw C.l (C.l + 1) Z.l (Z.l + 1) C.r Z.r
    (C.r + C.l) (C.r + C.l + 1) C.a (C.a + 1)
    (Z.r + Z.l) (Z.r + Z.l + 1) Z.a (Z.a + 1) t

def baseMain (C Z : Fmt.M1.Code) (t : Nat) (i : Var (Base C Z t) (F P)) : Circuit (F P) Unit := do
  dot C.l i.c
  dot Z.l i.d
  linear ⟨i.c.sums[C.l], i.d.sums[Z.l], i.tau, i.tauS, i.lam⟩
  symbols (C.r + C.l) C.a t ⟨i.tailC ++ i.c.m, i.lam, i.sampleC⟩
  symbols (Z.r + Z.l) Z.a t ⟨i.tailZ ++ i.d.m, i.lam, i.sampleZ⟩

instance baseElaborated (C Z : Fmt.M1.Code) (t : Nat) :
    ElaboratedCircuit (F P) (Base C Z t) unit (baseMain C Z t) := by
  elaborate_circuit

def BaseOK {C Z : Fmt.M1.Code} {t : Nat} (i : Base C Z t (F P)) : Prop :=
  DotOK i.c ∧ DotOK i.d ∧
  LinearOK ⟨i.c.sums[C.l], i.d.sums[Z.l], i.tau, i.tauS, i.lam⟩ ∧
  SymbolsOK ⟨i.tailC ++ i.c.m, i.lam, i.sampleC⟩ ∧
  SymbolsOK ⟨i.tailZ ++ i.d.m, i.lam, i.sampleZ⟩

theorem eval_ext_append {m n : Nat} (env : Environment (F P))
    (a : Vector (Ext (Expression (F P))) m) (b : Vector (Ext (Expression (F P))) n) :
    eval env (a ++ b : ProvableVector Ext (m + n) (Expression (F P))) =
      ((eval env a : Vector (Ext (F P)) m) ++ (eval env b : Vector (Ext (F P)) n)) := by
  simp only [eval_vector, Vector.map_append]

theorem base_soundness (C Z : Fmt.M1.Code) (t : Nat) :
    FormalAssertion.Soundness (F P) (baseMain C Z t) (fun _ => True) BaseOK := by
  circuit_proof_start [baseMain, dot, linear, symbols]
  have ec := eval_ext_at env _ _ h_input.1.2.2 C.l (by omega)
  have ed := eval_ext_at env _ _ h_input.2.1.2.2 Z.l (by omega)
  have eaC := eval_ext_append env input_var_tailC input_var_c_m
  have eaZ := eval_ext_append env input_var_tailZ input_var_d_m
  simp_all only [BaseOK, circuit_norm, explicit_provable_type]

theorem base_completeness (C Z : Fmt.M1.Code) (t : Nat) :
    FormalAssertion.Completeness (F P) (baseMain C Z t) (fun _ => True) BaseOK := by
  circuit_proof_start [baseMain, dot, linear, symbols]
  have ec := eval_ext_at env.toEnvironment _ _ h_input.1.2.2 C.l (by omega)
  have ed := eval_ext_at env.toEnvironment _ _ h_input.2.1.2.2 Z.l (by omega)
  have eaC := eval_ext_append env.toEnvironment input_var_tailC input_var_c_m
  have eaZ := eval_ext_append env.toEnvironment input_var_tailZ input_var_d_m
  simp_all only [BaseOK, circuit_norm, explicit_provable_type]

def circuit (C Z : Fmt.M1.Code) (t : Nat) : FormalAssertion (F P) (Base C Z t) where
  main := baseMain C Z t
  Spec := BaseOK
  soundness := base_soundness C Z t
  completeness := base_completeness C Z t

def claim {C Z : Fmt.M1.Code} {t : Nat} (i : Base C Z t (F P)) : Prox.BaseClaim :=
  ⟨(i.c.c.toList.map words).toArray, (i.d.c.toList.map words).toArray, words i.tau⟩

def sent {C Z : Fmt.M1.Code} {t : Nat} (i : Base C Z t (F P)) : List Fmt.M1.E :=
  i.c.m.toList.map words ++ i.d.m.toList.map words ++
    i.tailC.toList.map words ++ i.tailZ.toList.map words

def opened {C Z : Fmt.M1.Code} {t : Nat} (i : Base C Z t (F P)) (k : Fin t) :
    Fmt.M1.E × Fmt.M1.E × Fmt.M1.E × Fmt.M1.E :=
  (words i.sampleC[k].w, words i.sampleC[k].star,
    words i.sampleZ[k].w, words i.sampleZ[k].star)

theorem sent_parts {C Z : Fmt.M1.Code} {t : Nat} (i : Base C Z t (F P)) :
    (sent i).take C.l = i.c.m.toList.map words ∧
    ((sent i).drop C.l).take Z.l = i.d.m.toList.map words ∧
    ((sent i).drop (C.l + Z.l)).take C.r = i.tailC.toList.map words ∧
    (sent i).drop (C.l + Z.l + C.r) = i.tailZ.toList.map words := by
  refine ⟨by simp [sent],
    by simp [sent],
    by simp [sent, List.take_append, List.drop_append], ?_⟩
  simpa only [sent, List.length_append, List.length_map, Vector.length_toList,
    List.append_assoc, Nat.add_assoc] using
    (List.drop_left (l₁ := i.c.m.toList.map words ++ i.d.m.toList.map words ++
      i.tailC.toList.map words) (l₂ := i.tailZ.toList.map words))

theorem symbols_of_spec {C Z : Fmt.M1.Code} {t : Nat} {i : Base C Z t (F P)}
    (h : BaseOK i) (xs : Vector Nat t)
    (hc : ∀ j : Fin t, ∀ k : Fin C.a,
      i.sampleC[j].position.bits[k] = if (xs[j]).testBit k.val then 1 else 0)
    (hz : ∀ j : Fin t, ∀ k : Fin Z.a,
      i.sampleZ[j].position.bits[k] = if (Fmt.M1.cp Z xs[j]).testBit k.val then 1 else 0)
    (j : Fin t) :
    Prox.symbolsOk C Z (words i.lam) (i.c.m.toList.map words) (i.d.m.toList.map words)
      (i.tailC.toList.map words) (i.tailZ.toList.map words) xs[j] (opened i j) = true := by
  have hC := h.2.2.2.1 j
  have hZ := h.2.2.2.2 j
  have ec : i.sampleC[j].coeff.toList.map words =
      Fmt.M1.fitL Fmt.Fld.zeroE C.r (i.tailC.toList.map words) ++
        Fmt.M1.fitL Fmt.Fld.zeroE C.l (i.c.m.toList.map words) := by
    rw [hC.2.1]
    simp [Fmt.M1.fitL, List.take_of_length_le]
  have ez : i.sampleZ[j].coeff.toList.map words =
      Fmt.M1.fitL Fmt.Fld.zeroE Z.r (i.tailZ.toList.map words) ++
        Fmt.M1.fitL Fmt.Fld.zeroE Z.l (i.d.m.toList.map words) := by
    rw [hZ.2.1]
    simp [Fmt.M1.fitL, List.take_of_length_le]
  have sC := symbol_result C hC.1 xs[j] _ _ (hc j) ec
  have sZ := symbol_result Z hZ.1 (Fmt.M1.cp Z xs[j]) _ _ (hz j) ez
  rw [hC.2.2] at sC
  rw [hZ.2.2] at sZ
  simp only [Prox.symbolsOk, opened, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨sC, sZ⟩

/-- The complete arithmetic check, against upstream's named `baseChecks`. -/
theorem baseChecks_of_spec {C Z : Fmt.M1.Code} {t : Nat} {i : Base C Z t (F P)}
    (h : BaseOK i) (xs : Vector Nat t)
    (hc : ∀ j : Fin t, ∀ k : Fin C.a,
      i.sampleC[j].position.bits[k] = if (xs[j]).testBit k.val then 1 else 0)
    (hz : ∀ j : Fin t, ∀ k : Fin Z.a,
      i.sampleZ[j].position.bits[k] = if (Fmt.M1.cp Z xs[j]).testBit k.val then 1 else 0)
    (col : Nat → Option (Fmt.M1.E × Fmt.M1.E × Fmt.M1.E × Fmt.M1.E))
    (hcol : ∀ j : Fin t, col xs[j] = some (opened i j)) :
    Prox.baseChecks C Z (claim i).c (claim i).d (claim i).tau (words i.tauS) (words i.lam)
      ((sent i).take C.l) (((sent i).drop C.l).take Z.l)
      (((sent i).drop (C.l + Z.l)).take C.r) ((sent i).drop (C.l + Z.l + C.r))
      xs.toList col = true := by
  obtain ⟨hm0, hm1, hr0, hr1⟩ := sent_parts i
  rw [hm0, hm1, hr0, hr1]
  have hl := linear_of_dots h.1 h.2.1 h.2.2.1
  simp only [Prox.baseChecks, claim, List.length_map, Vector.length_toList,
    and_self, decide_true, Bool.true_and, hl, List.all_eq_true]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < t := by simpa using hj
  change (match col xs[j] with
    | some o => Prox.symbolsOk C Z (words i.lam) (i.c.m.toList.map words)
        (i.d.m.toList.map words) (i.tailC.toList.map words) (i.tailZ.toList.map words) xs[j] o
    | none => false) = true
  rw [show col xs[j] = some (opened i ⟨j, hj'⟩) from hcol ⟨j, hj'⟩]
  exact symbols_of_spec h xs hc hz ⟨j, hj'⟩

theorem baseDecide_of_checks (P : Prox.BasePar) (cl : Prox.BaseClaim)
    (rL rB : Fmt.RoundView) (g : List (Nat × List UInt64))
    (tauS lam : Fmt.M1.E) (sent : List Fmt.M1.E)
    (hvals : rL.vals = [.e tauS]) (hdraw : rL.drawn.elems = [lam])
    (hsent : Prox.elems rB.vals = some sent)
    (hc : cl.c.size = P.C.l) (hd : cl.d.size = P.Z.l)
    (hchecks : Prox.baseChecks P.C P.Z cl.c cl.d cl.tau tauS lam
      (sent.take P.C.l) ((sent.drop P.C.l).take P.Z.l)
      ((sent.drop (P.C.l + P.Z.l)).take P.C.r)
      (sent.drop (P.C.l + P.Z.l + P.C.r)) rB.drawn.poss
      (fun x => (g.find? (·.1 == x)).bind fun y => Prox.four y.2) = true) :
    Prox.baseDecide P cl [rL, rB] [g] = .ok cl := by
  simp [Prox.baseDecide, hvals, hdraw, hsent, hc, hd, hchecks]

/-- Bind cells to the two decoded round views and the opened columns. The column
lookup is upstream's first-match lookup; repeated draws therefore cannot choose
different openings. These bindings belong to the transcript/forest caller. -/
structure ViewBindings (P : Prox.BasePar) (i : Base P.C P.Z P.t (F E3.P))
    (rL rB : Fmt.RoundView) (g : List (Nat × List UInt64)) (xs : Vector Nat P.t) : Prop where
  vals : rL.vals = [.e (words i.tauS)]
  draw : rL.drawn.elems = [words i.lam]
  message : Prox.elems rB.vals = some (sent i)
  positions : rB.drawn.poss = xs.toList
  bitsC : ∀ j : Fin P.t, ∀ k : Fin P.C.a,
    i.sampleC[j].position.bits[k] = if (xs[j]).testBit k.val then 1 else 0
  bitsZ : ∀ j : Fin P.t, ∀ k : Fin P.Z.a,
    i.sampleZ[j].position.bits[k] = if (Fmt.M1.cp P.Z xs[j]).testBit k.val then 1 else 0
  columns : ∀ j : Fin P.t,
    ((g.find? (·.1 == xs[j])).bind fun y => Prox.four y.2) = some (opened i j)

/-- Circuit arithmetic and decoded-view bindings imply the named upstream decision. -/
theorem baseDecide_of_spec (P : Prox.BasePar) (i : Base P.C P.Z P.t (F E3.P))
    (h : BaseOK i) (rL rB : Fmt.RoundView) (g : List (Nat × List UInt64))
    (xs : Vector Nat P.t) (v : ViewBindings P i rL rB g xs) :
    Prox.baseDecide P (claim i) [rL, rB] [g] = .ok (claim i) := by
  apply baseDecide_of_checks P (claim i) rL rB g (words i.tauS) (words i.lam)
    (sent i) v.vals v.draw v.message
  · simp [claim]
  · simp [claim]
  · rw [v.positions]
    exact baseChecks_of_spec h xs v.bitsC v.bitsZ _ v.columns

/-- Direct constraints-to-executable soundness; no arithmetic success is assumed. -/
theorem baseDecide_of_circuit (P : Prox.BasePar) (offset : Nat) (env : Environment (F E3.P))
    (iv : Var (Base P.C P.Z P.t) (F E3.P)) (i : Base P.C P.Z P.t (F E3.P))
    (hi : eval env iv = i)
    (h : ConstraintsHold.Soundness env ((baseMain P.C P.Z P.t iv).operations offset))
    (rL rB : Fmt.RoundView) (g : List (Nat × List UInt64)) (xs : Vector Nat P.t)
    (v : ViewBindings P i rL rB g xs) :
    Prox.baseDecide P (claim i) [rL, rB] [g] = .ok (claim i) :=
  baseDecide_of_spec P i ((base_soundness P.C P.Z P.t offset env iv i hi trivial h).1)
    rL rB g xs v

/-- The exact state change made by `baseJ5`, including both mutable records. -/
def finish (t : K12.T12) (star a : Nat) : K12.T12 :=
  { t with
    st := { t.st with oracles := t.st.oracles.modify star fun x => { x with spentAsMask := true } }
    book := { t.book with trees := t.book.trees.modify a fun x => { x with lists := x.lists + 1 } }
    pass := .nothing, mask := none }

/-- The guarded part's transition, with its non-arithmetic obligations named explicitly.
These are caller bindings/guards, not conclusions of the arithmetic row circuit. -/
theorem guarded_base_of_decide (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (dL dB : Fmt.DeclaredRound) (t : K12.T12) (rL rB : Fmt.RoundView)
    (g : List (Nat × List UInt64)) (r : OnBytes.GroupRow) (L : OnBytes.GroupLayout)
    (c : OnBytes.Params.IoppStage) (cl : Prox.BaseClaim) (m star a : Nat)
    (hpass : t.pass = .claim r L)
    (hstage : K12.stageAt p j cur = some c)
    (hclaim : K12.claimAt t.st.codes c r = some cl)
    (hform : ((t.st.codes.base[c.code]?).any fun k =>
      Own.formFits (r.c.fixLow [OnBytes.zeroE]) (OnBytes.ceilLog2 k.ell)) = true)
    (hbase : Prox.baseDecide (K12.basePar p cur) cl [rL, rB] [g] = .ok cl)
    (hcolumns : g.map (·.1) = Fmt.listOf rB.drawn.poss)
    (hmember : K12.lastMember L = some m)
    (hmask : t.mask = some star)
    (hpair : K12.lastPairOk (K12.basePar p cur) t.st c m star = true)
    (htree : K12.lastTree (K12.basePar p cur) t.book m star = some a)
    (hrange : K12.inRange [dL, dB] [rL, rB] = true) :
    (K12.guardedProximityTestParts.base p j cur [dL, dB]).decide t [rL, rB] [g] =
      .ok (finish t star a) := by
  simp [K12.guardedProximityTestParts, K12.ranged, K12.baseJ5, hpass, hstage,
    hclaim, hform, hbase, hcolumns, hmember, hmask, hpair, htree, hrange,
    named, need, finish, bind, Except.bind, pure, Except.pure]

/-- The remaining record obligations of the guarded part. They are explicit
premises for stage integration; the arithmetic circuit does not decide these. -/
structure Guards (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (dL dB : Fmt.DeclaredRound) (t : K12.T12) (rL rB : Fmt.RoundView)
    (g : List (Nat × List UInt64)) where
  r : OnBytes.GroupRow
  layout : OnBytes.GroupLayout
  stage : OnBytes.Params.IoppStage
  member : Nat
  star : Nat
  tree : Nat
  pass : t.pass = .claim r layout
  stageAt : K12.stageAt p j cur = some stage
  columns : g.map (·.1) = Fmt.listOf rB.drawn.poss
  lastMember : K12.lastMember layout = some member
  mask : t.mask = some star
  pair : K12.lastPairOk (K12.basePar p cur) t.st stage member star = true
  lastTree : K12.lastTree (K12.basePar p cur) t.book member star = some tree
  range : K12.inRange [dL, dB] [rL, rB] = true
  plan : (K12.guardedProximityTestParts.base p j cur [dL, dB]).planOk = true

/-- The K12-7 refinement at the deployed guarded parts record. The plan and all
record guards remain visible in `G`; the circuit pays the arithmetic decision. -/
theorem guarded_base_of_circuit (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (dL dB : Fmt.DeclaredRound) (t : K12.T12)
    (offset : Nat) (env : Environment (F P))
    (iv : Var (Base cur.C cur.Z cur.t) (F P)) (i : Base cur.C cur.Z cur.t (F P))
    (hi : eval env iv = i)
    (h : ConstraintsHold.Soundness env ((baseMain cur.C cur.Z cur.t iv).operations offset))
    (rL rB : Fmt.RoundView) (g : List (Nat × List UInt64)) (xs : Vector Nat cur.t)
    (v : ViewBindings (K12.basePar p cur) i rL rB g xs)
    (G : Guards p j cur dL dB t rL rB g)
    (hclaim : K12.claimAt t.st.codes G.stage G.r = some (claim i))
    (hform : ((t.st.codes.base[G.stage.code]?).any fun k =>
      Own.formFits (G.r.c.fixLow [OnBytes.zeroE]) (OnBytes.ceilLog2 k.ell)) = true) :
    (K12.guardedProximityTestParts.base p j cur [dL, dB]).planOk = true ∧
    (K12.guardedProximityTestParts.base p j cur [dL, dB]).decide t [rL, rB] [g] =
      .ok (finish t G.star G.tree) := by
  refine ⟨G.plan, ?_⟩
  exact guarded_base_of_decide p j cur dL dB t rL rB g G.r G.layout G.stage (claim i)
    G.member G.star G.tree G.pass G.stageAt hclaim hform
    (baseDecide_of_circuit (K12.basePar p cur) offset env iv i hi h rL rB g xs v)
    G.columns G.lastMember G.mask G.pair G.lastTree G.range

#print axioms baseDecide_of_spec
#print axioms baseDecide_of_circuit
#print axioms guarded_base_of_circuit
#print axioms baseDecide_of_checks
#print axioms guarded_base_of_decide
#print axioms row_soundness
#print axioms row_completeness
#print axioms row_words
#print axioms eval_row
#print axioms rows_soundness
#print axioms rows_completeness
#print axioms eval_ext_at
#print axioms dot_soundness
#print axioms dot_completeness
#print axioms dotL_append
#print axioms dot_result
#print axioms horner_soundness
#print axioms horner_completeness
#print axioms horner_of_steps
#print axioms horner_result
#print axioms point_soundness
#print axioms point_completeness
#print axioms pointFrom_steps
#print axioms point_result
#print axioms linear_soundness
#print axioms linear_completeness
#print axioms linear_of_dots
#print axioms symbol_of_horner
#print axioms pointFrom_ok
#print axioms point_words
#print axioms symbol_soundness
#print axioms symbol_completeness
#print axioms symbol_result
#print axioms eval_symbol_at
#print axioms symbols_soundness
#print axioms symbols_completeness
#print axioms base_soundness
#print axioms eval_ext_append
#print axioms base_completeness
#print axioms sent_parts
#print axioms symbols_of_spec
#print axioms baseChecks_of_spec

end FlashVerify.Lane.Prox.K12Base
