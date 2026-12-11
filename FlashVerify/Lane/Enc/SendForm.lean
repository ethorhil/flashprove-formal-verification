import FlashVerify.Field.Horner
import FlashVerify.Lane.Enc.Send
import OnBytes.Slice.ProgField
import Johnson.Desc.First.Look.KeyLaw.RowCoef

/-!
# K1-1c: the sample rows' left sides (`formMade`) as rows, and the book update

`formMade codes s o seed answer` (upstream `Johnson/Desc/Own/Send.lean:72`) builds the left side
of a sample row. Its only values that come from the transcript are the seed's point `z` and factor
`beta`; every index, bit, pad place and basis is fixed by the plan (codes, shape). Read in
`Cb.Gl.E` (`OnBytes.Slice.readE`):

* the two tensors are `Tensor.eq` at a prefix of `z`: pairs `(1 - x, x)` (linear in the cells, no
  row) and the scalar `front` = a start (`top` or `1 - top`) times a product of `1 - x`
  (`readE_front`);
* each pad unit's coefficient is `(beta · θ_t or 0) - entry`, and the entry of an equality tensor
  is its scalar times a product of plan-chosen `x` / `1 - x` (`readE_eq_entry`).

Rows (reusing `FlashVerify.E3`, no new field gadget):
* `ProdE n`: `s · f₀ · … · f_{n-1}`, a chain of `n` `E3.Mul` gadgets (3n cells, 3n constraints);
  sound and complete. It makes both `front` and every entry.
* `Coeff.circuit hit basis`: `(hit ? beta · basis : 0) - e` (3 cells, 3 constraints, degree 1).
* `front_rows`, `entry_rows`, `coeff_rows`: those gadgets' specs at cells reading the seed are
  exactly `readE` of what `formMade` computes.
* `formMade_units`: the units of `formMade`'s row, place by place (the pad places are
  `padMade`'s, plan-fixed), and its terms are the two tensors.

The book update (`recvP_book`): after `recvP` the whole state is a function of the state before,
`sent` and `firstTree` alone: no transcript value enters. At a plan-fixed point the tree laying
and book are constants (no rows); `roots` is `Roots.circuit` (K1-1b).
-/

namespace FlashVerify.Lane.Enc.Send
open OnBytes Desc.Plain
open OnBytes.Slice (readE readE_mul readE_sub readE_one readE_zero)

variable {L : Type}

/-! ## `formMade`'s values in `Cb.Gl.E` -/

/-- The equality-vector factors at index `j`: `x` where bit `t` of `j` is set, else `1 - x`. -/
def eqFactors : List Cb.Gl.E → Nat → List Cb.Gl.E
  | [], _ => []
  | x :: xs, j => (if j % 2 = 1 then x else 1 - x) :: eqFactors xs (j / 2)

theorem pairsAt_eq (z : List E) : ∀ (j : Nat),
    Lk6.Mid.pairsAt (Lk6.Mid.readPairs (z.map fun x => (subE oneE x, x))) j =
      (eqFactors (z.map readE) j).prod := by
  induction z with
  | nil => intro j; rfl
  | cons x z ih =>
    intro j
    simp only [Lk6.Mid.readPairs, List.map_cons, Lk6.Mid.pairsAt, eqFactors, List.prod_cons]
    rw [← ih (j / 2)]
    congr 1
    split_ifs <;> simp [readE_sub, readE_one]

/-- **An entry of an equality tensor:** its scalar times the plan-chosen factors (upstream
`Lk6.Mid.entry_read`). -/
theorem readE_eq_entry (z : List E) (s : E) (j : Nat) :
    readE ((Tensor.eq z s).entry j) = readE s * (eqFactors (z.map readE) j).prod := by
  rw [Lk6.Mid.entry_read (Tensor.eq z s) rfl j, ← pairsAt_eq]
  rfl

theorem readE_foldl_one_sub : ∀ (l : List E) (f : E),
    readE (l.foldl (fun f x => mulE f (subE oneE x)) f) =
      readE f * (l.map fun x => 1 - readE x).prod
  | [], f => by simp
  | x :: l, f => by
    rw [List.foldl_cons, readE_foldl_one_sub l, readE_mul, readE_sub, readE_one]
    simp [mul_assoc]

/-- **The tensors' scalar `front`:** 1 unless the cube has both tables; then `top` (mask) or
`1 - top` (main) times `1 - x` over the plan-fixed coordinates `tableBits .. bits - 2`. -/
theorem readE_front (z : List E) (c : SampleCube) (tb : Nat) (mask : Bool) :
    readE (Send.front z c tb mask) =
      if !(c.hasMain && c.hasMask) then 1 else
        (if mask then readE (z.getD (c.bits - 1) zeroE) else 1 - readE (z.getD (c.bits - 1) zeroE)) *
          (((z.take (c.bits - 1)).drop tb).map fun x => 1 - readE x).prod := by
  unfold Send.front
  split
  · exact readE_one
  · rw [readE_foldl_one_sub]
    cases mask <;> simp [readE_sub, readE_one]

/-- **A pad unit's coefficient** in `formMade`. -/
theorem readE_coeff (hit : Bool) (beta basis u : E) :
    readE (subE (if hit then mulE beta basis else zeroE) u) =
      (if hit then readE beta * readE basis else 0) - readE u := by
  cases hit <;> simp [readE_sub, readE_mul, readE_zero]

/-! ## `formMade`'s row, place by place -/

/-- The unit `formMade` adds for one pad place. -/
def unitOf (o answer : Nat) (beta : E) (onMain onMask : Tensor) (p : PadPlace) : Single :=
  ⟨o, p.part, p.index,
    subE (if p.answer == answer then mulE beta p.basis else zeroE)
      ((if p.part == .main then onMain else onMask).entry p.index)⟩

theorem units_foldl (o answer : Nat) (beta : E) (onMain onMask : Tensor) :
    ∀ (places : List PadPlace) (r : Row),
      (places.foldl (fun (r : Row) p =>
        r.addUnit o p.part p.index
          (subE (if p.answer == answer then mulE beta p.basis else zeroE)
            ((if p.part == .main then onMain else onMask).entry p.index))) r).units.toList =
        r.units.toList ++ places.map (unitOf o answer beta onMain onMask)
  | [], r => by simp
  | p :: ps, r => by
    rw [List.foldl_cons, units_foldl o answer beta onMain onMask ps]
    simp [Row.addUnit, unitOf]

/-- **`formMade`, cut:** its row has exactly the pad's units (`unitOf`, one per `padMade` place,
in order) and, as terms, the main tensor (if the cube has main rows) then the mask tensor (if it
has mask rows); both tensors are `Tensor.eq` at a prefix of the seed's point with scalar `front`. -/
theorem formMade_units (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed)
    (answer : Nat) (r : Row)
    (h : VerifiableInference.Desc.Own.formMade codes s o seed answer = some r) :
    let c := Send.cube codes s
    let onMain := Tensor.eq (seed.z.take c.mainBits) (Send.front seed.z c c.mainBits false)
    let onMask := Tensor.eq (seed.z.take c.maskBits) (Send.front seed.z c c.maskBits true)
    ∃ places, VerifiableInference.Desc.Own.padMade codes s = some places ∧
      r.units.toList = places.map (unitOf o answer seed.beta onMain onMask) ∧
      r.terms.toList = (if c.hasMain then [⟨o, .main, onMain⟩] else []) ++
        (if c.hasMask then [⟨o, .mask, onMask⟩] else []) := by
  intro c onMain onMask
  simp only [VerifiableInference.Desc.Own.formMade, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨places, hp, rfl⟩ := h
  refine ⟨places, hp, ?_, ?_⟩
  · have hu := units_foldl o answer seed.beta onMain onMask places { kind := .sample }
    split <;> split <;> simp_all [Row.add, onMain, onMask, c]
  · have ht : ∀ (pl : List PadPlace) (r : Row), (pl.foldl (fun (r : Row) p =>
        r.addUnit o p.part p.index
          (subE (if p.answer == answer then mulE seed.beta p.basis else zeroE)
            ((if p.part == .main then onMain else onMask).entry p.index))) r).terms = r.terms := by
      intro pl; induction pl with
      | nil => intro r; rfl
      | cons p ps ih => intro r; rw [List.foldl_cons, ih]; rfl
    split <;> split <;> simp_all [Row.add, onMain, onMask, c]

/-! ## Rows: a product chain in E -/

open FlashVerify.E3 in
structure ProdIn (n : ℕ) (F : Type) where
  s : Ext F
  f : Vector (Ext F) n
deriving ProvableStruct

open FlashVerify.E3

def prodMain (n : ℕ) (i : Var (ProdIn n) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  .foldl i.f i.s fun r a => E3.Mul ⟨r, a⟩

instance prodElaborated (n : ℕ) : ElaboratedCircuit (F P) (ProdIn n) Ext (prodMain n) := by
  elaborate_circuit

def prodSpec (n : ℕ) (i : ProdIn n (F P)) (o : Ext (F P)) : Prop :=
  toE o = toE i.s * (i.f.toList.map toE).prod

theorem prod_soundness (n : ℕ) [NeZero n] :
    Soundness (F P) (prodMain n) (fun _ => True) (prodSpec n) := by
  circuit_proof_start [prodMain, E3.Mul, mulSpec]
  obtain ⟨-, hf⟩ := h_input
  set S := toE ⟨input_s_c0, input_s_c1, input_s_c2⟩ with hSdef
  obtain ⟨h_init, h_succ⟩ := h_holds
  have hfk : ∀ k (hk : k < n), toE (ProvableStruct.eval env input_var_f[k]) = toE input_f[k] := by
    intro k hk
    rw [← hf, ← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_map]
  let R : List Cb.Gl.E := input_f.toList.map toE
  have hRlen : R.length = n := by simp [R]
  have hR : ∀ k (hk : k < n), R[k]'(by omega) = toE input_f[k] := by
    intro k hk; simp [R]
  let st (i : ℕ) : Cb.Gl.E := toE ⟨env.get (i₀ + i * 3), env.get (i₀ + i * 3 + 1),
    env.get (i₀ + i * 3 + 1 + 1)⟩
  have hind : ∀ i (hi : i < n), st i = S * (R.take (i + 1)).prod := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := h_init
      rw [hfk 0 hi] at this
      rw [show R.take 1 = [R[0]'(by omega)] by
        rw [List.take_add_one, List.take_zero, List.nil_append, List.getElem?_eq_getElem]; rfl]
      simp only [List.prod_cons, List.prod_nil, mul_one, hR 0 hi]
      simpa [st] using this
    | succ i ih =>
      intro hi
      have h := h_succ i hi
      rw [hfk (i + 1) hi] at h
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, hR (i + 1) hi, ← mul_assoc,
        ← ih (by omega)]
      exact h
  have hfin := hind (n - 1) (by have := NeZero.pos n; omega)
  have htake : List.take (n - 1 + 1) R = R := by
    rw [show n - 1 + 1 = R.length by have := NeZero.pos n; omega]; exact List.take_length
  rw [htake] at hfin
  simp only [prodSpec]
  rw [if_pos (NeZero.pos n)]
  have hout : toE (ProvableStruct.eval env (⟨var ⟨i₀ + (n - 1) * 3⟩, var ⟨i₀ + (n - 1) * 3 + 1⟩,
      var ⟨i₀ + (n - 1) * 3 + 1 + 1⟩⟩ : Var Ext (F P))) = st (n - 1) := by
    simp [st, circuit_norm, explicit_provable_type]
  rw [hout, hfin]

theorem prod_completeness (n : ℕ) [NeZero n] :
    Completeness (F P) (prodMain n) (fun _ => True) := by
  circuit_proof_start [prodMain, E3.Mul]

/-- **A product chain in E:** `s · f₀ · … · f_{n-1}` (`n` `E3.Mul` gadgets). -/
def ProdE (n : ℕ) [NeZero n] : FormalCircuit (F P) (ProdIn n) Ext where
  main := prodMain n
  Spec := prodSpec n
  soundness := prod_soundness n
  completeness := prod_completeness n

/-! ## Rows: a pad unit's coefficient -/

structure CoeffIn (F : Type) where
  beta : Ext F
  e : Ext F
deriving ProvableStruct

/-- A plan-fixed element as constant cells. -/
def constV (b : Ext (F P)) : Var Ext (F P) := ⟨.const b.c0, .const b.c1, .const b.c2⟩

def zeroV' : Var Ext (F P) := ⟨0, 0, 0⟩

def coeffMain (hit : Bool) (basis : Ext (F P)) (i : Var CoeffIn (F P)) :
    Circuit (F P) (Var Ext (F P)) :=
  witnessEq (subV (if hit then mulExpr i.beta (constV basis) else zeroV') i.e)

instance coeffElaborated (hit : Bool) (basis : Ext (F P)) :
    ElaboratedCircuit (F P) CoeffIn Ext (coeffMain hit basis) := by
  elaborate_circuit

def coeffSpec (hit : Bool) (basis : Ext (F P)) (i : CoeffIn (F P)) (o : Ext (F P)) : Prop :=
  toE o = (if hit then toE i.beta * toE basis else 0) - toE i.e

/-- **A pad unit's coefficient, as rows:** `(hit ? beta · basis : 0) - e`, with `hit` and `basis`
plan-fixed (3 cells, 3 linear constraints). -/
def Coeff.circuit (hit : Bool) (basis : Ext (F P)) : FormalCircuit (F P) CoeffIn Ext where
  main := coeffMain hit basis
  Spec := coeffSpec hit basis
  soundness := by
    cases hit
    · circuit_proof_start [coeffMain, witnessEq, subV, zeroV']
      obtain ⟨h0, h1, h2⟩ := h_holds
      apply Code.Cubic.ext
      · simp only [toE, Code.Cubic.sub_c0]; simpa using h0
      · simp only [toE, Code.Cubic.sub_c1]; simpa using h1
      · simp only [toE, Code.Cubic.sub_c2]; simpa using h2
    · circuit_proof_start [coeffMain, witnessEq, subV, mulExpr, constV]
      obtain ⟨h0, h1, h2⟩ := h_holds
      apply Code.Cubic.ext
      · simp only [toE, Code.Cubic.sub_c0, Code.Cubic.mul_c0]; exact h0
      · simp only [toE, Code.Cubic.sub_c1, Code.Cubic.mul_c1]; exact h1
      · simp only [toE, Code.Cubic.sub_c2, Code.Cubic.mul_c2]; exact h2
  completeness := by
    cases hit
    · circuit_proof_start [coeffMain, witnessEq, subV, zeroV']; simp_all
    · circuit_proof_start [coeffMain, witnessEq, subV, mulExpr, constV]; simp_all

/-! ## The gadgets' specs are `formMade`'s values -/

/-- **`front` as rows:** `ProdE` with start `top` / `1 - top` and factors `1 - x` over the
plan-fixed coordinates gives `readE` of `front` (both tables present). -/
theorem front_rows (z : List E) (c : SampleCube) (tb : Nat) (mask : Bool)
    (hboth : (c.hasMain && c.hasMask) = true) (st : Cb.Gl.E) (fs : List Cb.Gl.E)
    (hst : st = if mask then readE (z.getD (c.bits - 1) zeroE)
      else 1 - readE (z.getD (c.bits - 1) zeroE))
    (hfs : fs = ((z.take (c.bits - 1)).drop tb).map fun x => 1 - readE x)
    (o : Cb.Gl.E) (ho : o = st * fs.prod) :
    o = readE (Send.front z c tb mask) := by
  rw [readE_front, hboth]; subst ho hst hfs; rfl

/-- **An entry as rows:** `ProdE` with start the tensor's scalar and factors the plan-chosen
`x` / `1 - x` gives `readE` of the entry. -/
theorem entry_rows (z : List E) (s : E) (j : Nat) (o : Cb.Gl.E)
    (ho : o = readE s * (eqFactors (z.map readE) j).prod) :
    o = readE ((Tensor.eq z s).entry j) := by
  rw [readE_eq_entry, ho]

/-- **A unit's coefficient as rows:** `Coeff.circuit` at cells reading `beta` and the entry gives
`readE` of `formMade`'s coefficient. -/
theorem coeff_rows (hit : Bool) (beta basis u : E) (o : Cb.Gl.E)
    (ho : o = (if hit then readE beta * readE basis else 0) - readE u) :
    o = readE (subE (if hit then mulE beta basis else zeroE) u) := by
  rw [readE_coeff, ho]

end FlashVerify.Lane.Enc.Send

namespace FlashVerify.Lane.Enc.Send
open OnBytes Desc.Plain

variable {L : Type}

/-- **The book update after `recvP`:** the new state is a function of the old state, `sent` and
`firstTree` alone (trees laid by `treesMade`, places appended, roots grown). No transcript value
enters, so at a plan-fixed point the book is a constant; `roots` is `Roots.circuit`. -/
theorem recvP_book (ft : Nat) (d d₁ : DState L) (sent : Array OracleNotice) (ids : Array Nat)
    (h : VerifiableInference.Desc.Ground.recvP ft d sent = some (ids, d₁)) :
    ∃ lay, VerifiableInference.Desc.Own.treesMade d.st.codes sent = some lay ∧
      d₁ = { d with
        st := OnBytes.Slice.stSent d.st sent
        book :=
          { trees := OnBytes.Slice.partsLaid sent lay d.st.oracles.size
              d.book.trees.size
              (OnBytes.Slice.treesSent ft lay.shapes.toList d.roots d.book.trees)
            place := d.book.place ++ (Array.range sent.size).map fun i =>
              (d.book.trees.size + lay.tree.getD i 0, lay.part.getD i 0) }
        roots := d.roots + lay.shapes.size } := by
  simp only [VerifiableInference.Desc.Ground.recvP] at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨lay, hl, -, rfl⟩ := h
    exact ⟨lay, hl, rfl⟩
  · exact absurd h (by simp)

end FlashVerify.Lane.Enc.Send
