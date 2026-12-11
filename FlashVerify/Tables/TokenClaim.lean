import FlashVerify.Tables.TokenRead
import Clean.Gadgets.Bits

/-!
# The token-read circuit (docs/tables-design.md B3)

The embedding claim's token factor is `wsDot V psi (eqTab z)` (`TokenRead`), and by the fibre lemma
it is Σ_t eq_t · L(tokv[t]) with L(v) = eqW nb X v, an eq-product over the bits of the token id.

* `BitEq nb`: Π_b (1 − X_b + bit_b (2X_b − 1)) for nb bit cells and nb points of E: per bit one
  `Mul` (r·X_b) and one `BitSel` (r − m + bit (2m − r)), degree 2.
* `TokL nb V`: the token word as nb bits (`Gadgets.toBits`), `V − 1 − w` range-checked to nb bits
  (so w < V), then `BitEq`. Spec: w < V and the output is eqW nb X w.
* `TokenClaim lt nb V`: `EqTable lt` on the position point, `TokL` per position, the products, and
  their sum. Spec: every token is below V, and the output is Σ_t eqW lt pos t · eqW nb X tok_t.
* `tokenClaim_eq_psi`: that output is `readE (wsDot V psi (eqTab z))` of FlashProve's arrays.

Points are passed lowest bit first (the circuit's `EqTable` order): the caller wires FlashProve's
point reversed (`eqTab` gives coordinate 0 to the top bit).
-/

namespace FlashVerify.Tables.Tok
open FlashVerify.E3

instance : Fact (P > 2) := ⟨by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num⟩

/-! ## One bit of the eq product -/

structure SelIn (F : Type) where
  r : Ext F
  m : Ext F
  b : F
deriving ProvableStruct

/-- r − m + b (2m − r), coordinate-wise: r·(1 − x) if b = 0, m = r·x if b = 1. -/
def selExpr (i : Var SelIn (F P)) : Var Ext (F P) :=
  ⟨i.r.c0 - i.m.c0 + i.b * (i.m.c0 + i.m.c0 - i.r.c0),
   i.r.c1 - i.m.c1 + i.b * (i.m.c1 + i.m.c1 - i.r.c1),
   i.r.c2 - i.m.c2 + i.b * (i.m.c2 + i.m.c2 - i.r.c2)⟩

def selMain (i : Var SelIn (F P)) : Circuit (F P) (Var Ext (F P)) := witnessEq (selExpr i)

instance selElaborated : ElaboratedCircuit (F P) SelIn Ext selMain := by elaborate_circuit

/-- The base-field cell b in E. -/
def baseE (b : F P) : Cb.Gl.E := ⟨b, 0, 0⟩

def selSpec (i : SelIn (F P)) (c : Ext (F P)) : Prop :=
  toE c = toE i.r - toE i.m + baseE i.b * (toE i.m + toE i.m - toE i.r)

theorem sel_soundness : Soundness (F P) selMain (fun _ => True) selSpec := by
  circuit_proof_start [selMain, witnessEq, selExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · simp only [toE, baseE, Code.Cubic.add_c0, Code.Cubic.sub_c0, Code.Cubic.mul_c0]; rw [h0]; ring
  · simp only [toE, baseE, Code.Cubic.add_c1, Code.Cubic.sub_c1, Code.Cubic.mul_c1]; rw [h1]; ring
  · simp only [toE, baseE, Code.Cubic.add_c2, Code.Cubic.sub_c2, Code.Cubic.mul_c2]; rw [h2]; ring

theorem sel_completeness : Completeness (F P) selMain (fun _ => True) := by
  circuit_proof_start [selMain, witnessEq, selExpr]
  simp_all

def BitSel : FormalCircuit (F P) SelIn Ext where
  main := selMain
  Spec := selSpec
  soundness := sel_soundness
  completeness := sel_completeness

/-! ## The eq product over bits -/

structure BitIn (nb : ℕ) (F : Type) where
  bits : Vector F nb
  X : Vector (Ext F) nb
deriving ProvableStruct

def bitStep (b : Expression (F P)) (x r : Var Ext (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let m ← Mul ⟨r, x⟩
  BitSel ⟨r, m, b⟩

def bitMain (nb : ℕ) (i : Var (BitIn nb) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  .foldl (i.bits.zip i.X) oneV fun r bx => bitStep bx.1 bx.2 r

instance bitElaborated (nb : ℕ) : ElaboratedCircuit (F P) (BitIn nb) Ext (bitMain nb) := by
  elaborate_circuit

/-- One factor: 1 − x + b (2x − 1); for b ∈ {0, 1} it is x if b = 1, 1 − x if b = 0. -/
def fac (b : F P) (x : Cb.Gl.E) : Cb.Gl.E := 1 - x + baseE b * (x + x - 1)

def bitSpec (nb : ℕ) (i : BitIn nb (F P)) (o : Ext (F P)) : Prop :=
  E3.toE o = ∏ t ∈ Finset.range nb, fac (i.bits.toList.getD t 0) (E3.toE (i.X.toList.getD t ⟨0, 0, 0⟩))

theorem bit_soundness (nb : ℕ) [NeZero nb] :
    Soundness (F P) (bitMain nb) (fun _ => True) (bitSpec nb) := by
  circuit_proof_start [bitMain, bitStep, E3.Mul, mulSpec, BitSel, selSpec]
  obtain ⟨hb, hx⟩ := h_input
  obtain ⟨⟨h0m, h0r⟩, h_succ⟩ := h_holds
  have hB : ∀ t (ht : t < nb), Expression.eval env (input_var_bits.zip input_var_X)[t].1 =
      input_bits[t] := by
    intro t ht
    rw [Vector.getElem_zip, ← hb, Vector.getElem_map]
  have hX : ∀ t (ht : t < nb), E3.toE (ProvableStruct.eval env (input_var_bits.zip input_var_X)[t].2) =
      E3.toE input_X[t] := by
    intro t ht
    rw [Vector.getElem_zip, ← hx, ← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_map]
  have h1 : E3.toE (ProvableStruct.eval env oneV) = 1 := by
    apply Code.Cubic.ext <;> simp [E3.toE, oneV, circuit_norm, explicit_provable_type]
  let Bt (t : ℕ) : F P := input_bits.toList.getD t 0
  let Xt (t : ℕ) : Cb.Gl.E := E3.toE (input_X.toList.getD t ⟨0, 0, 0⟩)
  have hBt : ∀ t (ht : t < nb), input_bits[t] = Bt t := by
    intro t ht; simp [Bt, List.getD_eq_getElem?_getD, ht]
  have hXt : ∀ t (ht : t < nb), E3.toE input_X[t] = Xt t := by
    intro t ht; simp [Xt, List.getD_eq_getElem?_getD, ht]
  have hstep : ∀ (R M : Cb.Gl.E) (b : F P) (x : Cb.Gl.E), M = R * x →
      R - M + baseE b * (M + M - R) = R * fac b x := by
    intro R M b x hM; rw [hM]; simp only [fac]; ring
  let st (i : ℕ) : Cb.Gl.E :=
    E3.toE ⟨env.get (i₀ + i * 6 + 3), env.get (i₀ + i * 6 + 3 + 1), env.get (i₀ + i * 6 + 3 + 1 + 1)⟩
  have hind : ∀ i (hi : i < nb), st i = ∏ t ∈ Finset.range (i + 1), fac (Bt t) (Xt t) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hr := h0r
      rw [h1, hB 0 hi, hBt 0 hi] at hr
      rw [h1, hX 0 hi, hXt 0 hi] at h0m
      rw [Finset.prod_range_one, ← one_mul (fac _ _), ← hstep _ _ _ _ h0m]
      simpa [st] using hr
    | succ i ih =>
      intro hi
      obtain ⟨hm, hr⟩ := h_succ i hi
      rw [hB (i + 1) hi, hBt (i + 1) hi] at hr
      rw [hX (i + 1) hi, hXt (i + 1) hi] at hm
      rw [Finset.prod_range_succ, ← ih (by omega), ← hstep _ _ _ _ hm]
      exact hr
  have hfin := hind (nb - 1) (by have := NeZero.pos nb; omega)
  rw [show nb - 1 + 1 = nb by have := NeZero.pos nb; omega] at hfin
  simp only [bitSpec]
  rw [if_pos (NeZero.pos nb)]
  have hout : E3.toE (ProvableStruct.eval env (⟨var ⟨i₀ + (nb - 1) * 6 + 3⟩, var ⟨i₀ + (nb - 1) * 6 + 3 + 1⟩, var ⟨i₀ + (nb - 1) * 6 + 3 + 1 + 1⟩⟩ : Var Ext (F P))) = st (nb - 1) := by
    simp [st, circuit_norm, explicit_provable_type]
  rw [hout, hfin]

theorem bit_completeness (nb : ℕ) [NeZero nb] :
    Completeness (F P) (bitMain nb) (fun _ => True) := by
  circuit_proof_start [bitMain, bitStep, E3.Mul, BitSel]

@[circuit_norm] theorem sel_channelsWithRequirements : BitSel.channelsWithRequirements = [] := rfl

/-- **The eq product over nb bit cells**: Π_b (1 − X_b + bit_b (2X_b − 1)). 6 cells per bit. -/
def BitEq (nb : ℕ) [NeZero nb] : FormalCircuit (F P) (BitIn nb) Ext where
  main := bitMain nb
  Spec := bitSpec nb
  soundness := bit_soundness nb
  completeness := bit_completeness nb

/-! ## One position: the token word, its bits, w < V, and L(w) -/

structure TokIn (nb : ℕ) (F : Type) where
  w : F
  X : Vector (Ext F) nb
deriving ProvableStruct

theorem two_pow_lt {nb : ℕ} (hn2 : 2 ^ (nb + 1) < P) : 2 ^ nb < P := by
  have : 2 ^ nb < 2 ^ (nb + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

def tokMain (nb V : ℕ) [NeZero nb] (hn2 : 2 ^ (nb + 1) < P) (i : Var (TokIn nb) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let bits ← Gadgets.toBits nb (two_pow_lt hn2) i.w
  Gadgets.ToBits.rangeCheck nb (two_pow_lt hn2) (Expression.const ((V - 1 : ℕ) : F P) - i.w)
  BitEq nb ⟨bits, i.X⟩

instance tokElaborated (nb V : ℕ) [NeZero nb] (hn2 : 2 ^ (nb + 1) < P) :
    ElaboratedCircuit (F P) (TokIn nb) Ext (tokMain nb V hn2) := by
  elaborate_circuit

/-- The point's coordinates, read in E. -/
def ptE {k : ℕ} (v : Vector (Ext (F P)) k) : ℕ → Cb.Gl.E := fun j => E3.toE (v.toList.getD j ⟨0, 0, 0⟩)

/-- w and V − 1 − w both below 2^nb, with 2^(nb+1) < p: then w < V. -/
theorem lt_of_range {nb V : ℕ} (hV1 : 1 ≤ V) (hVn : V ≤ 2 ^ nb) (hn2 : 2 ^ (nb + 1) < P)
    (w : F P) (hw : w.val < 2 ^ nb) (hd : (((V - 1 : ℕ) : F P) - w).val < 2 ^ nb) : w.val < V := by
  have e : (((V - 1 : ℕ) : F P) - w) + w = ((V - 1 : ℕ) : F P) := sub_add_cancel _ _
  have hv := congrArg ZMod.val e
  have hpow : 2 ^ (nb + 1) = 2 ^ nb + 2 ^ nb := by rw [pow_succ]; omega
  rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  omega

theorem baseE_zero : baseE 0 = 0 := by apply Code.Cubic.ext <;> rfl
theorem baseE_one : baseE 1 = 1 := by apply Code.Cubic.ext <;> rfl

/-- The product over the bits of w is FlashProve's weight `eqW nb X w`. -/
theorem prod_fac_bits (nb : ℕ) (w : F P) (X : ℕ → Cb.Gl.E) :
    ∏ t ∈ Finset.range nb, fac ((Utils.Bits.fieldToBits nb w).toList.getD t 0) (X t) =
      OnBytes.Slice.eqW nb X w.val := by
  rw [OnBytes.Slice.eqW_def, Finset.prod_range]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem t.isLt,
    Option.getD_some, Utils.Bits.getElem_fieldToBits _ _ t.isLt, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (w.val / 2 ^ t.val) with h | h
  · simp only [h, Nat.cast_zero, fac, baseE_zero, zero_mul, add_zero]; simp
  · simp only [h, Nat.cast_one, fac, baseE_one, one_mul]; simp

def tokSpec (nb V : ℕ) (i : TokIn nb (F P)) (o : Ext (F P)) : Prop :=
  i.w.val < V ∧ E3.toE o = OnBytes.Slice.eqW nb (ptE i.X) i.w.val

theorem tok_soundness (nb V : ℕ) [NeZero nb] (hV1 : 1 ≤ V) (hVn : V ≤ 2 ^ nb)
    (hn2 : 2 ^ (nb + 1) < P) :
    GeneralFormalCircuit.Soundness (F P) (tokMain nb V hn2) (fun _ _ => True)
      (fun i o _ => tokSpec nb V i o) := by
  circuit_proof_start [tokMain, Gadgets.toBits, Gadgets.ToBits.rangeCheck, BitEq, bitSpec]
  obtain ⟨⟨hw, hbits⟩, hd, hp⟩ := h_holds
  refine ⟨lt_of_range hV1 hVn hn2 _ hw hd, ?_⟩
  rw [hbits, prod_fac_bits] at hp
  exact hp

theorem tok_completeness (nb V : ℕ) [NeZero nb] (hVn : V ≤ 2 ^ nb) (hn2 : 2 ^ (nb + 1) < P) :
    GeneralFormalCircuit.Completeness (F P) (tokMain nb V hn2)
      (fun i _ _ => i.w.val < V) (fun _ _ _ => True) := by
  circuit_proof_start [tokMain, Gadgets.toBits, Gadgets.ToBits.rangeCheck, BitEq, bitSpec]
  have hp := two_pow_lt hn2
  refine ⟨by omega, ?_⟩
  have e : ((V - 1 : ℕ) : F P) - input_w = ((V - 1 - input_w.val : ℕ) : F P) := by
    rw [Nat.cast_sub (show input_w.val ≤ V - 1 by omega), ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- **One token position**: the word w as nb bits, w < V (V − 1 − w has nb bits too), and
L = eqW nb X w = Π_b (X_b if bit b of w is 1, else 1 − X_b). Soundness assumes nothing; completeness
needs w < V. About 8 nb cells. -/
def TokL (nb V : ℕ) [NeZero nb] (hV1 : 1 ≤ V) (hVn : V ≤ 2 ^ nb) (hn2 : 2 ^ (nb + 1) < P) :
    GeneralFormalCircuit (F P) (TokIn nb) Ext where
  main := tokMain nb V hn2
  Spec i o _ := tokSpec nb V i o
  ProverAssumptions i _ _ := i.w.val < V
  soundness := tok_soundness nb V hV1 hVn hn2
  completeness := tok_completeness nb V hVn hn2

/-! ## The claim: Σ_t eq(pos, t) · L(tok_t) -/

/-- n = 2^lt positions (the deriving handler fails on a size `2 ^ lt`, so n is a parameter). -/
structure ClaimIn (lt nb n : ℕ) (F : Type) where
  pos : Vector (Ext F) lt
  X : Vector (Ext F) nb
  tok : Vector F n
deriving ProvableStruct

/-- Constant words 1, for a plain sum with `DotConst`. -/
def ones (n : ℕ) : Fin n → F P := fun _ => 1

def claimMain (lt nb V : ℕ) [NeZero nb] (hV1 : 1 ≤ V) (hVn : V ≤ 2 ^ nb) (hn2 : 2 ^ (nb + 1) < P)
    (i : Var (ClaimIn lt nb (2 ^ lt)) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let T ← EqTable lt i.pos
  let L ← Circuit.map i.tok fun w => TokL nb V hV1 hVn hn2 ⟨w, i.X⟩
  let M ← Circuit.map (T.zip L) fun el => E3.Mul ⟨el.1, el.2⟩
  DotConst (2 ^ lt) (ones (2 ^ lt)) M

instance claimElaborated (lt nb V : ℕ) [NeZero nb] (hV1 : 1 ≤ V) (hVn : V ≤ 2 ^ nb)
    (hn2 : 2 ^ (nb + 1) < P) :
    ElaboratedCircuit (F P) (ClaimIn lt nb (2 ^ lt)) Ext (claimMain lt nb V hV1 hVn hn2) := by
  elaborate_circuit

def claimSpec (lt nb V : ℕ) (i : ClaimIn lt nb (2 ^ lt) (F P)) (o : Ext (F P)) : Prop :=
  (∀ t (ht : t < 2 ^ lt), i.tok[t].val < V) ∧
  E3.toE o = ((List.finRange (2 ^ lt)).map fun t =>
    OnBytes.Slice.eqW lt (ptE i.pos) t.val * OnBytes.Slice.eqW nb (ptE i.X) i.tok[t].val).sum

theorem claim_soundness (lt nb V : ℕ) [NeZero nb] (hV1 : 1 ≤ V) (hVn : V ≤ 2 ^ nb)
    (hn2 : 2 ^ (nb + 1) < P) :
    GeneralFormalCircuit.Soundness (F P) (claimMain lt nb V hV1 hVn hn2) (fun _ _ => True)
      (fun i o _ => claimSpec lt nb V i o) := by
  circuit_proof_start [claimMain, TokL, tokSpec, E3.Mul, mulSpec, DotConst, dotSpec]
  obtain ⟨hT, hL, hM, hD⟩ := h_holds
  obtain ⟨hpos, hX, htok⟩ := h_input
  have htk : ∀ t (ht : t < 2 ^ lt), Expression.eval env input_var_tok[t] = input_tok[t] := by
    intro t ht; rw [← htok, Vector.getElem_map]
  unfold claimSpec
  refine ⟨⟨fun t ht => ?_, ?_⟩, ?_⟩
  · rw [← htk t ht]; exact (hL ⟨t, ht⟩).1
  · have hTs := eqTable_spec lt (hT (eqTable_assumptions lt _))
    refine hD.trans ?_
    congr 1
    apply List.map_congr_left
    intro t _
    rw [ones, one_smul]
    have hm := hM t
    simp only [Vector.getElem_zip] at hm
    rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector _ _ _ t.isLt, hTs t.val t.isLt] at hm
    rw [Vector.getElem_mapIdx] at hm
    rw [(hL t).2, htk t.val t.isLt] at hm
    refine Eq.trans ?_ hm
    rw [← getElem_eval_vector _ _ _ t.isLt, Vector.getElem_mapIdx]
    simp [circuit_norm, explicit_provable_type]
  · exact Or.inr (eqTable_assumptions lt _)

theorem claim_completeness (lt nb V : ℕ) [NeZero nb] (hV1 : 1 ≤ V) (hVn : V ≤ 2 ^ nb)
    (hn2 : 2 ^ (nb + 1) < P) :
    GeneralFormalCircuit.Completeness (F P) (claimMain lt nb V hV1 hVn hn2)
      (fun i _ _ => ∀ t (ht : t < 2 ^ lt), i.tok[t].val < V) (fun _ _ _ => True) := by
  circuit_proof_start [claimMain, TokL, E3.Mul, DotConst]
  obtain ⟨-, -, htok⟩ := h_input
  refine ⟨eqTable_assumptions lt _, fun t => ?_⟩
  rw [← htok] at h_assumptions
  have := h_assumptions t.val t.isLt
  rwa [Vector.getElem_map] at this

/-- **The embedding claim's token factor**: with n = 2^lt positions, the position point `pos` (lt
coordinates), the column point `X` (nb coordinates) and the token words `tok`: every token is below
V, and the output is Σ_t eqW lt pos t · eqW nb X tok_t. Soundness assumes nothing; completeness
needs every token below V. About 3·2^lt + 2^lt (8 nb + 6) cells. -/
def TokenClaim (lt nb V : ℕ) [NeZero nb] (hV1 : 1 ≤ V) (hVn : V ≤ 2 ^ nb) (hn2 : 2 ^ (nb + 1) < P) :
    GeneralFormalCircuit (F P) (ClaimIn lt nb (2 ^ lt)) Ext where
  main := claimMain lt nb V hV1 hVn hn2
  Spec i o _ := claimSpec lt nb V i o
  ProverAssumptions i _ _ := ∀ t (ht : t < 2 ^ lt), i.tok[t].val < V
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [claimMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [(eqTableP lt).2.2.2]
  soundness := claim_soundness lt nb V hV1 hVn hn2
  completeness := claim_completeness lt nb V hV1 hVn hn2

/-! ## Against FlashProve's embedding claim -/

/-- **The circuit computes the embedding claim's token factor.** If cell j of `pos` reads as
coordinate j of FlashProve's position point `u` reversed, cell b of `X` as coordinate b of the column
point `z` reversed (`onColumns` passes `z = (X (t − 1 − s))_s`), and the token words are `tokv`, then
every token is below V (`claimE`'s test) and the output reads as
`wsDot V psi (eqTab z)` with `psi` built by `claimE` from `et = eqTab u` (`TokenRead`). -/
theorem tokenClaim_eq_psi (lt nb V : ℕ) (i : ClaimIn lt nb (2 ^ lt) (F P)) (o : Ext (F P))
    (h : claimSpec lt nb V i o) (u z : Array OnBytes.E) (hu : u.size = lt) (hz : z.size = nb)
    (hpos : ∀ j (hj : j < lt), E3.toE i.pos[j] = OnBytes.Slice.readL u.toList.reverse j)
    (hX : ∀ b (hb : b < nb), E3.toE i.X[b] = OnBytes.Slice.readL z.toList.reverse b)
    (tokv : Array ℕ) (htv : ∀ t (ht : t < 2 ^ lt), tokv.getD t 0 = i.tok[t].val)
    (hV : V ≤ 2 ^ nb) :
    (∀ t, t < 2 ^ lt → tokv.getD t 0 < V) ∧
      E3.toE o = OnBytes.Slice.readE (TokenRead.dotBody V
        (TokenRead.psiBody V (2 ^ lt) tokv (OnBytes.Model.eqTab u)) (OnBytes.Model.eqTab z)) := by
  obtain ⟨hlt, ho⟩ := h
  have htok : ∀ t, t < 2 ^ lt → tokv.getD t 0 < V := fun t ht => by rw [htv t ht]; exact hlt t ht
  refine ⟨htok, ?_⟩
  rw [TokenRead.readE_dot_psi_eqTab V (2 ^ lt) tokv _ z htok (by rw [hz]; exact hV), ho,
    ← Fin.sum_univ_def, Finset.sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [TokenRead.readV_eqTab u t (by rw [hu]; exact t.isLt), hu, hz, htv t.val t.isLt]
  have hp : ∀ j, j < lt → ptE i.pos j = OnBytes.Slice.readL u.toList.reverse j := by
    intro j hj
    rw [← hpos j hj, ptE, List.getD_eq_getElem?_getD, Vector.getElem?_toList,
      Vector.getElem?_eq_getElem hj, Option.getD_some]
  have hx : ∀ b, b < nb → ptE i.X b = OnBytes.Slice.readL z.toList.reverse b := by
    intro b hb
    rw [← hX b hb, ptE, List.getD_eq_getElem?_getD, Vector.getElem?_toList,
      Vector.getElem?_eq_getElem hb, Option.getD_some]
  rw [eqW_congr lt _ _ hp, eqW_congr nb _ _ hx]
  rfl

end FlashVerify.Tables.Tok
