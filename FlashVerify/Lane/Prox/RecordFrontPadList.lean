import FlashVerify.Lane.Prox.RecordFrontPadShape

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def padIndex (codes : OnBytes.Codes) (s : OnBytes.OracleShape) (k : Nat) : Nat :=
  padRows s - 1 + (padLength codes s - padEach s * s.answers + k) *
    2 ^ OnBytes.ceilLog2 (padRows s)

theorem padOk_iff {n : Nat} (codes : OnBytes.Codes) (i : PadInput n (F P)) :
    padOk codes i ↔
      padEach (shapeAbs i.shape) * i.shape.answers.val ≤ padLength codes (shapeAbs i.shape) ∧
      min i.count.val n = padEach (shapeAbs i.shape) * i.shape.answers.val ∧
      ∀ k : Fin n, k.val < i.count.val →
        (part i.data[k].part, i.data[k].index.val) =
          (padPart (shapeAbs i.shape), padIndex codes (shapeAbs i.shape) k.val) := by
  rw [padOk, padMade_data]
  simp only [show (shapeAbs i.shape).answers = i.shape.answers.val from rfl]
  by_cases hfit : padLength codes (shapeAbs i.shape) <
      padEach (shapeAbs i.shape) * i.shape.answers.val
  · simp [hfit, show ¬padEach (shapeAbs i.shape) * i.shape.answers.val ≤
      padLength codes (shapeAbs i.shape) from by omega]
  rw [if_neg hfit, Option.some.injEq]
  constructor
  · intro he
    have hl := congrArg List.length he
    simp only [padData, List.length_map, List.length_range, padAbs,
      List.length_take, Vector.length_toList] at hl
    change padEach (shapeAbs i.shape) * i.shape.answers.val = min i.count.val n at hl
    refine ⟨by omega, hl.symm, ?_⟩
    intro k hk
    have hkn : k.val < min i.count.val n := by omega
    have hka : k.val < padEach (shapeAbs i.shape) * i.shape.answers.val := by omega
    have hv := congrArg (fun l => l[k.val]?) he
    simpa [padData, padAbs, padIndex, List.getElem?_take,
      show (shapeAbs i.shape).answers = i.shape.answers.val from rfl, hk, k.isLt, hka] using hv.symm
  · rintro ⟨_, hl, hs⟩
    apply List.ext_getElem
    · simpa [padData, padAbs] using hl.symm
    · intro k hka hkb
      have hk : k < min i.count.val n := by simpa [padAbs] using hkb
      have hkc : k < i.count.val := by omega
      have hkn : k < n := by omega
      simpa [padData, padAbs, padIndex] using (hs ⟨k, hkn⟩ hkc).symm

theorem stride_bounds (rows : Nat) (h : rows < 2 ^ 32) :
    0 < 2 ^ OnBytes.ceilLog2 rows ∧ rows ≤ 2 ^ OnBytes.ceilLog2 rows ∧
      2 ^ OnBytes.ceilLog2 rows ≤ 2 ^ 32 := by
  have hp := Nat.two_pow_pos (OnBytes.ceilLog2 rows)
  have hr : ¬2 ^ OnBytes.ceilLog2 rows < rows := by
    rw [ceilLog2_threshold]
    omega
  have hn : OnBytes.ceilLog2 rows ≤ 32 := by
    by_contra hh
    have := (ceilLog2_threshold rows 32).mpr (by omega)
    omega
  exact ⟨hp, by omega, Nat.pow_le_pow_right (by decide) hn⟩

theorem padIndex_lt (codes : OnBytes.Codes) (s : ShapeCells (F P))
    (h : padShapeSmall codes s) (k : Nat)
    (hk : k < padEach (shapeAbs s) * s.answers.val) :
    padIndex codes (shapeAbs s) k < P := by
  obtain ⟨hp, hr, hs⟩ := stride_bounds _ h.2.2.1
  exact pad_index_lt _ _ _ _ k (padLength_small codes _ h.1 h.2.1) hs hp hr h.2.2.2.2 hk

theorem pred_cast (x : F P) :
    x - 1 + (if x = 0 then 1 else 0) = ((x.val - 1 : Nat) : F P) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hn : 1 ≤ x.val := by
      have : x.val ≠ 0 := fun h => hx ((val_eq_iff x 0).mp (by simpa using h))
      omega
    rw [if_neg hx, add_zero, Nat.cast_sub hn, Nat.cast_one, ZMod.natCast_zmod_val]

def padWant {F : Type} [Sub F] [Add F] [Mul F] [OfNat F 1]
    (g : PadShape F) (zeroRows k : F) : F :=
  g.rows - 1 + zeroRows + (g.len - g.amount + k) * g.stride

theorem padWant_value (codes : OnBytes.Codes) (s : ShapeCells (F P))
    (g : PadShape (F P)) (h : padShapeSpec codes s g) (zeroRows : F P)
    (hz : zeroRows = if g.rows = 0 then 1 else 0) (k : Nat) :
    padWant g zeroRows (k : F P) = (padIndex codes (shapeAbs s) k : F P) := by
  obtain ⟨hsmall, hm, hr, hl, ha, hs⟩ := h
  have hp : (g.rows.val - 1 : Nat) = padRows (shapeAbs s) - 1 := by
    rw [hr, ZMod.val_natCast_of_lt (padRows_lt s)]
  unfold padWant padIndex
  rw [hz, pred_cast, hp, hl, ha, hs]
  simp only [show (shapeAbs s).answers = s.answers.val from rfl,
    Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsmall.2.2.2.2]

def padListMain (codes : OnBytes.Codes) (n : Nat) (hn : n < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P)
    (i : Var (PadInput n) (F P)) : Circuit (F P) Unit := do
  let g ← padShape codes hb hz i.shape
  let len ← count n hn.le i.count
  len === g.amount
  let active ← prefixCircuit n hn.le i.count
  let zeroRows ← Gadgets.IsZeroField.circuit g.rows
  Circuit.forEach (Vector.ofFn fun k : Fin n =>
    (k.val, active[k], i.data[k].part, i.data[k].index)) fun z =>
    padStep ⟨z.2.1, z.2.2.1, z.2.2.2, g.mask,
      padWant g zeroRows (.const (z.1 : F P))⟩

instance padListElaborated (codes : OnBytes.Codes) (n : Nat) (hn : n < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    ElaboratedCircuit (F P) (PadInput n) unit (padListMain codes n hn hb hz) := by
  elaborate_circuit

theorem part_mask_iff (p : F P) (s : ShapeCells (F P)) :
    (if p = 1 then (1 : F P) else 0) = bit (decide (0 < s.maskRows.val)) ↔
      part p = padPart (shapeAbs s) := by
  by_cases hp : p = 1 <;> by_cases hm : 0 < s.maskRows.val <;>
    simp [hp, hm, bit, part, padPart, shapeAbs]

theorem padList_value {n : Nat} (codes : OnBytes.Codes) (hn : n < P)
    (i : PadInput n (F P)) (g : PadShape (F P)) (len zeroRows : F P)
    (active : Vector (F P) n) (hg : padShapeSpec codes i.shape g)
    (hl : countSpec n i.count len) (he : len = g.amount)
    (ha : prefixSpec i.count active)
    (hz : zeroRows = if g.rows = 0 then 1 else 0)
    (hs : ∀ k : Fin n, padStepSpec
      ⟨active[k], i.data[k].part, i.data[k].index, g.mask,
        padWant g zeroRows (k.val : F P)⟩) :
    padShapeSmall codes i.shape ∧ padOk codes i := by
  refine ⟨hg.1, (padOk_iff codes i).mpr ⟨hg.1.2.2.2.2, ?_, ?_⟩⟩
  · have hcast : ((min i.count.val n : Nat) : F P) =
        ((padEach (shapeAbs i.shape) * i.shape.answers.val : Nat) : F P) :=
      hl.symm.trans (he.trans hg.2.2.2.2.1)
    have hbound : padEach (shapeAbs i.shape) * i.shape.answers.val < P :=
      lt_of_le_of_lt hg.1.2.2.2.2
        (lt_trans (padLength_small codes _ hg.1.1 hg.1.2.1) (record_pow_lt 32 (by omega)))
    have hv := congrArg ZMod.val hcast
    simpa only [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.min_le_right ..) hn),
      ZMod.val_natCast_of_lt hbound] using hv
  · intro k hk
    have hactive : active[k] ≠ 0 := by rw [ha k, if_pos hk]; exact one_ne_zero
    obtain ⟨hp, hi⟩ := hs k hactive
    have hp' : part i.data[k].part = padPart (shapeAbs i.shape) :=
      (part_mask_iff _ _).mp (hp.trans hg.2.1)
    have hlen : min i.count.val n = padEach (shapeAbs i.shape) * i.shape.answers.val := by
      have hcast := congrArg ZMod.val (hl.symm.trans (he.trans hg.2.2.2.2.1))
      rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.min_le_right ..) hn),
        ZMod.val_natCast_of_lt (lt_of_le_of_lt hg.1.2.2.2.2
          (lt_trans (padLength_small codes _ hg.1.1 hg.1.2.1) (record_pow_lt 32 (by omega))))] at hcast
      exact hcast
    rw [padWant_value codes i.shape g hg zeroRows hz k.val] at hi
    have hki : k.val < padEach (shapeAbs i.shape) * i.shape.answers.val := by omega
    exact Prod.ext hp' ((cast_eq_iff _ _ (padIndex_lt codes _ hg.1 k.val hki)).mp hi)

theorem padList_reverse {n : Nat} (codes : OnBytes.Codes) (i : PadInput n (F P))
    (g : PadShape (F P)) (zeroRows : F P) (active : Vector (F P) n)
    (hg : padShapeSpec codes i.shape g) (hok : padOk codes i)
    (ha : prefixSpec i.count active) (hz : zeroRows = if g.rows = 0 then 1 else 0) :
    ((min i.count.val n : Nat) : F P) = g.amount ∧
      ∀ k : Fin n, padStepSpec
        ⟨active[k], i.data[k].part, i.data[k].index, g.mask,
          padWant g zeroRows (k.val : F P)⟩ := by
  obtain ⟨hfit, hlen, hs⟩ := (padOk_iff codes i).mp hok
  refine ⟨(congrArg (fun t : Nat => (t : F P)) hlen).trans hg.2.2.2.2.1.symm, ?_⟩
  intro k hk
  have hactive : k.val < i.count.val := by
    by_contra hh
    have hz := ha k
    rw [if_neg hh] at hz
    exact hk hz
  have hp := hs k hactive
  refine ⟨((part_mask_iff _ _).mpr (congrArg Prod.fst hp)).trans hg.2.1.symm, ?_⟩
  change i.data[k].index = padWant g zeroRows (k.val : F P)
  have hi : i.data[k].index.val = padIndex codes (shapeAbs i.shape) k.val := congrArg Prod.snd hp
  rw [padWant_value codes i.shape g hg zeroRows hz k.val, ← hi, ZMod.natCast_zmod_val]

theorem padList_soundness (codes : OnBytes.Codes) (n : Nat) (hn : n < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    FormalAssertion.Soundness (F P) (padListMain codes n hn hb hz) (fun _ => True)
      (fun i => padShapeSmall codes i.shape ∧ padOk codes i) := by
  circuit_proof_start [padListMain, padShape, count, prefixCircuit,
    Gadgets.IsZeroField.circuit, padStep, padWant]
  obtain ⟨hg, hl, he, ha, hz, hs⟩ := h_holds
  have hd : eval env input_var_data = input_data := by tauto
  apply padList_value codes hn
    ⟨input_guard,
      ⟨input_shape_code, input_shape_mainRows, input_shape_mainDeg, input_shape_maskRows,
        input_shape_maskCode, input_shape_answers⟩, input_count, input_data⟩ _ _ _ _ hg hl he ha hz
  intro k
  simpa only [padWant, ← hd, eval_vector, Vector.getElem_map,
    Vector.getElem_ofFn, Fin.getElem_fin, circuit_norm] using hs k

theorem padList_completeness (codes : OnBytes.Codes) (n : Nat) (hn : n < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    FormalAssertion.Completeness (F P) (padListMain codes n hn hb hz) (fun _ => True)
      (fun i => padShapeSmall codes i.shape ∧ padOk codes i) := by
  circuit_proof_start [padListMain, padShape, count, prefixCircuit,
    Gadgets.IsZeroField.circuit, padStep, padWant]
  obtain ⟨hg, hl, ha, hz⟩ := h_env
  have hd : eval env.toEnvironment input_var_data = input_data := by tauto
  have hg' := hg h_spec.1
  have hv := padList_reverse codes
    ⟨input_guard,
      ⟨input_shape_code, input_shape_mainRows, input_shape_mainDeg, input_shape_maskRows,
        input_shape_maskCode, input_shape_answers⟩, input_count, input_data⟩ _ _ _ hg' h_spec.2 ha hz
  refine ⟨h_spec.1, hl.trans hv.1, ?_⟩
  intro k
  simpa only [padWant, ← hd, eval_vector, Vector.getElem_map,
    Vector.getElem_ofFn, Fin.getElem_fin, circuit_norm] using hv.2 k

def padList (codes : OnBytes.Codes) (n : Nat) (hn : n < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    FormalAssertion (F P) (PadInput n) where
  main := padListMain codes n hn hb hz
  Spec i := padShapeSmall codes i.shape ∧ padOk codes i
  soundness := padList_soundness codes n hn hb hz
  completeness := padList_completeness codes n hn hb hz

end FlashVerify.Lane.Prox.RecordFront
