import FlashVerify.Lane.Layers.HA.Row
import FlashVerify.Contract.Channels
import OnBytes.Slice.ProgField

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G10 `NonZero` + `Scale`: a value is not 0, its inverse, a form scaled

Two callers test a value for 0 (HA-1 inventory row 15):
* **K3: Y's β** (`sumV`, `ProdV.level`: `isZeroE (h.r.getLastD zeroE)` refuses), 491 per place.
* **K4: the coin `ε`** of the second token sum (`hearTerms`: `En.check "coin-zero"`), then
  `KT = row.scale (−ε⁻¹)` (row 16).

**K3's 491 tests are free (checked here).** β is the one element "PSC Y" draws, an entry with
`drawNZ = 1` (`MaskedSum.entries`; `K3ChunkKey`'s Y shapes declare `never0 = 1`). The round
channel's guarantee `RoundOK` says the drawn cells are `Fmt.drawRound` of the round's row, and
`drawRound` draws such an element with `Fmt.drawNZ`, which never returns `(0, 0, 0)`
(`drawNZ_ne`). So every pulled round fact already carries "β ≠ 0" (`nz_of_roundOK`: in the field and
as upstream's `isZeroE … = false`, the exact test `sumV` and `level` make). The round-fact row
(`Pilot.RoundFactD.row`) pays for it once, with `DrawNZE` (its `NonZero`); the hearing step needs no
cell.

For K4 (no such entry: `ε` is a plain draw):
* **`NzInv`**: `c = a⁻¹` and `a ≠ 0`, from the constraint `a·c = 1` (`E3.Inv`'s circuit, 3 cells,
  degree 2), **sound with no assumption** (`E3.Inv`'s own spec gives only `c = a⁻¹`). It is a
  `GeneralFormalCircuit` with `a ≠ 0` in `ProverAssumptions` only, so a caller can use it as a test.
  `isZeroE_of_tw`: a value read non-zero passes `isZeroE`; `inv_tie`: `c` reads `invE a`.
* **`ScaleBy n`**: `n` coefficients times one cell `s` (`n` `E3.Mul`, `3n` cells). With `s = −c`
  (linear) it is `KT`'s scale. `scale_tw`: `Aff.scale a k` read in the field is `a`'s slots times
  `k` and its constant times `k`; `kt_tie`: `ScaleBy` at `s = −a⁻¹` gives `row.scale (negE (invE a))`.
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3
open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_one tw_zero toE_zero_ext toE_eval_subV)
open OnBytes (E zeroE oneE addE subE mulE isZeroE negE invE)
open OnBytes.Model (Aff)
open FlashVerify.Contract (RoundMsg RoundOK drawnOf extWordsOf u64OfF)

/-! ## 1. β ≠ 0 comes with the round fact -/

/-- **`Fmt.drawNZ` never draws `(0, 0, 0)`** (at most two tries, then `1`). -/
theorem drawNZ_ne (f : Fmt.Fld) (row : Fmt.Row) (c : ℕ) : (Fmt.drawNZ f row c).1 ≠ (0, 0, 0) := by
  unfold Fmt.drawNZ Fmt.Dr.bind Fmt.Dr.pure
  beta_reduce
  by_cases h : (Fmt.drawE f row c).1 = (0, 0, 0)
  · rw [if_pos h]
    by_cases h' : (Fmt.drawE f row (Fmt.drawE f row c).2).1 = (0, 0, 0)
    · rw [if_pos h']; simp
    · rw [if_neg h']; exact h'
  · rw [if_neg h]; exact h

/-- What `n` draws give: `n` values, each one of what the draw gives. -/
theorem times_spec {α : Type} (x : Fmt.Dr α) (p : α → Prop) (hx : ∀ row c, p (x row c).1) :
    ∀ (n : ℕ) (row : Fmt.Row) (c : ℕ), ((x.times n) row c).1.length = n ∧ ∀ y ∈ ((x.times n) row c).1, p y
  | 0, _, _ => ⟨rfl, by simp [Fmt.Dr.times, Fmt.Dr.pure]⟩
  | n + 1, row, c => by
    obtain ⟨h1, h2⟩ := times_spec x p hx n row (x row c).2
    simp only [Fmt.Dr.times, Fmt.Dr.bind, Fmt.Dr.pure]
    refine ⟨by simp [h1], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx row c
    · exact h2 y hy

/-- **A round's drawn elements, outside the kind `seeds`**: the plain ones, then `drawNZ` ones,
none of these `(0, 0, 0)`. -/
theorem drawRound_elems (f : Fmt.Fld) (e : Fmt.Entry) (k : Fmt.Kind) (row : Fmt.Row) (hk : k ≠ .seeds) :
    ∃ xs ys : List Fmt.Ext, (Fmt.drawRound f e k row).elems = xs ++ ys ∧
      xs.length = e.drawE - e.drawNZ ∧ ys.length = e.drawNZ ∧ ∀ y ∈ ys, y ≠ (0, 0, 0) := by
  let c1 := (Fmt.drawPoss e.logN e.poss row 0).2
  let c2 := ((Fmt.drawE f).times (e.drawE - e.drawNZ) row c1).2
  obtain ⟨hx, -⟩ := times_spec (Fmt.drawE f) (fun _ => True) (fun _ _ => trivial) (e.drawE - e.drawNZ) row c1
  obtain ⟨hy1, hy2⟩ := times_spec (Fmt.drawNZ f) (fun y => y ≠ (0, 0, 0)) (drawNZ_ne f)
    e.drawNZ row c2
  refine ⟨_, _, ?_, hx, hy1, hy2⟩
  simp only [Fmt.drawRound, Fmt.drawRoundD, Fmt.drawElems, if_neg hk, Fmt.drawPlainNZ, Fmt.Dr.bind,
    Fmt.Dr.pure]
  rfl

theorem toE_ne_of_words {y : Ext (F P)} (h : extWordsOf y ≠ (0, 0, 0)) : toE y ≠ 0 := by
  intro hz
  apply h
  have h0 := congrArg Code.Cubic.c0 hz
  have h1 := congrArg Code.Cubic.c1 hz
  have h2 := congrArg Code.Cubic.c2 hz
  simp only [toE, Code.Cubic.zero_c0, Code.Cubic.zero_c1, Code.Cubic.zero_c2] at h0 h1 h2
  simp [extWordsOf, u64OfF, h0, h1, h2]

theorem isZeroE_ofTriple (t : Fmt.Ext) (h : t ≠ (0, 0, 0)) : isZeroE (OnBytes.E.ofTriple t) = false := by
  obtain ⟨a, b, c⟩ := t
  cases hz : isZeroE (OnBytes.E.ofTriple (a, b, c)) with
  | false => rfl
  | true =>
    exfalso
    simp only [isZeroE, OnBytes.E.ofTriple, OnBytes.E.mk3, Bool.and_eq_true, beq_iff_eq] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    exact h (by rw [h1, h2, h3])

/-- **A pulled round fact carries "not 0"** for its last `drawNZ` drawn elements (outside the kind
`seeds`): in the field, and as upstream's `isZeroE` on the element the decision reads. For K3's
"PSC Y" (`drawE = drawNZ = 1`) this is β: the hearing step's test costs no cell. -/
theorem nz_of_roundOK {n : ℕ} {e : Fmt.Entry} {sealed : Bool} {k : Fmt.Kind} {w K : ℕ}
    {m : RoundMsg n e sealed (F P)} (hk : k ≠ .seeds) (h : RoundOK k w K m) (i : ℕ) (hi : i < e.drawE)
    (hz : e.drawE - e.drawNZ ≤ i) :
    toE m.drawn.elems[i] ≠ 0 ∧ isZeroE (OnBytes.E.ofTriple (extWordsOf m.drawn.elems[i])) = false := by
  obtain ⟨blocks, -, hd⟩ := h
  obtain ⟨xs, ys, he, hxl, hyl, hy⟩ := drawRound_elems .two e k (Fmt.rowOf blocks) hk
  have hl := congrArg Fmt.Drawn.elems hd
  rw [he] at hl
  simp only [drawnOf] at hl
  have hlen : e.drawE = xs.length + ys.length := by
    have := congrArg List.length hl; simpa using this
  have hw : extWordsOf m.drawn.elems[i] = ys[i - xs.length]'(by omega) := by
    have e1 : (m.drawn.elems.toList.map extWordsOf)[i]'(by simp; omega) = extWordsOf m.drawn.elems[i] := by
      simp
    rw [← e1]
    simp only [hl]
    rw [List.getElem_append_right (by omega)]
  have hne : extWordsOf m.drawn.elems[i] ≠ (0, 0, 0) := by
    rw [hw]; exact hy _ (List.getElem_mem _)
  exact ⟨toE_ne_of_words hne, isZeroE_ofTriple _ hne⟩

/-- **K3's Y draw**: the round fact of a one-element `drawNZ` entry gives β ≠ 0. -/
theorem beta_ne_zero {n : ℕ} {e : Fmt.Entry} {sealed : Bool} {k : Fmt.Kind} {w K : ℕ}
    {m : RoundMsg n e sealed (F P)} (hk : k ≠ .seeds) (h : RoundOK k w K m) (h1 : e.drawE = 1)
    (hnz : e.drawNZ = 1) :
    toE (m.drawn.elems[0]'(by omega)) ≠ 0 ∧
      isZeroE (OnBytes.E.ofTriple (extWordsOf (m.drawn.elems[0]'(by omega)))) = false :=
  nz_of_roundOK hk h 0 (by omega) (by omega)

/-! ## 2. `NzInv`: not 0, and the inverse -/

theorem nzInv_soundness : Soundness (F P) invMain (fun _ => True)
    (fun a c => toE a ≠ 0 ∧ toE c = (toE a)⁻¹) := by
  circuit_proof_start [invMain, mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  have hm : toE ⟨input_c0, input_c1, input_c2⟩ * toE ⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ = 1 := by
    apply Code.Cubic.ext
    · simp only [toE, Code.Cubic.mul_c0, Code.Cubic.one_c0]; exact h0
    · simp only [toE, Code.Cubic.mul_c1, Code.Cubic.one_c1]; exact h1
    · simp only [toE, Code.Cubic.mul_c2, Code.Cubic.one_c2]; exact h2
  refine ⟨fun hz => ?_, eq_inv_of_mul_eq_one_right hm⟩
  rw [hz, zero_mul] at hm
  exact zero_ne_one hm

/-- `NzInv`'s soundness in `GeneralFormalCircuit` form: no assumption; the constraints alone give
`a ≠ 0 ∧ c = a⁻¹`. -/
theorem nzInv_gsoundness :
    GeneralFormalCircuit.Soundness (Input := Ext) (Output := Ext) (F P) invMain
      (fun _ _ => True) (fun a c _ => toE a ≠ 0 ∧ toE c = (toE a)⁻¹) := by
  circuit_proof_start [invMain, mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  have hm : toE ⟨input_c0, input_c1, input_c2⟩ * toE ⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ = 1 := by
    apply Code.Cubic.ext
    · simp only [toE, Code.Cubic.mul_c0, Code.Cubic.one_c0]; exact h0
    · simp only [toE, Code.Cubic.mul_c1, Code.Cubic.one_c1]; exact h1
    · simp only [toE, Code.Cubic.mul_c2, Code.Cubic.one_c2]; exact h2
  refine ⟨fun hz => ?_, eq_inv_of_mul_eq_one_right hm⟩
  rw [hz, zero_mul] at hm
  exact zero_ne_one hm

theorem nzInv_gcompleteness :
    GeneralFormalCircuit.Completeness (Input := Ext) (Output := Ext) (F P) invMain
      (fun a _ _ => toE a ≠ 0) (fun _ _ _ => True) := by
  intro i₀ env a_var hw a ha hnz
  exact ⟨inv_completeness i₀ env a_var hw a ha hnz, trivial⟩

/-- **G10 `NzInv`**: `c = a⁻¹` and `a ≠ 0` (3 cells, degree 2). **A test**: soundness has no
assumption (the Spec `a ≠ 0 ∧ c = a⁻¹` follows from the constraints alone); `a ≠ 0` is only the
honest prover's condition (`ProverAssumptions`), needed for completeness. -/
def NzInv : GeneralFormalCircuit (F P) Ext Ext where
  main := invMain
  elaborated := invElaborated
  Spec a c _ := toE a ≠ 0 ∧ toE c = (toE a)⁻¹
  ProverAssumptions a _ _ := toE a ≠ 0
  ProverSpec _ _ _ := True
  soundness := nzInv_gsoundness
  completeness := nzInv_gcompleteness

/-- A value read non-zero passes upstream's test. -/
theorem isZeroE_of_tw (a : E) (h : tw a ≠ 0) : isZeroE a = false := by
  cases hz : isZeroE a
  · rfl
  · exact absurd (OnBytes.Slice.readE_of_isZeroE a hz) h

/-- **`NzInv` against upstream**: cells meaning `a` give `isZeroE a = false` and an output reading
`invE a`. -/
theorem inv_tie {x c : Ext (F P)} (h : toE x ≠ 0 ∧ toE c = (toE x)⁻¹) (a : E) (hx : toE x = tw a) :
    isZeroE a = false ∧ toE c = tw (invE a) := by
  refine ⟨isZeroE_of_tw a (hx ▸ h.1), ?_⟩
  rw [h.2, hx]
  exact (OnBytes.Slice.readE_inv a).symm

/-! ## 3. `ScaleBy n`: coefficients times one cell -/

/-- The scale and the `n` coefficients. -/
structure ScaleIn (n : ℕ) (F : Type) where
  s : Ext F
  w : Vector (Ext F) n
deriving ProvableStruct

def scaleMain (n : ℕ) (i : Var (ScaleIn n) (F P)) : Circuit (F P) (Var (ProvableVector Ext n) (F P)) :=
  Circuit.map i.w fun x => E3.Mul ⟨x, i.s⟩

instance scaleElaborated (n : ℕ) : ElaboratedCircuit (F P) (ScaleIn n) (ProvableVector Ext n) (scaleMain n) := by
  elaborate_circuit

def scaleSpec (n : ℕ) (i : ScaleIn n (F P)) (o : Vector (Ext (F P)) n) : Prop :=
  ∀ b (hb : b < n), toE o[b] = toE i.w[b] * toE i.s

theorem scale_soundness (n : ℕ) : Soundness (F P) (scaleMain n) (fun _ => True) (scaleSpec n) := by
  circuit_proof_start [scaleMain, E3.Mul, mulSpec]
  obtain ⟨-, hw⟩ := h_input
  intro b hb
  have e := h_holds ⟨b, hb⟩
  have ew : ProvableStruct.eval env input_var_w[b] = input_w[b] := by
    rw [← hw, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  simp only [ew] at e
  rw [eval_vector, Vector.getElem_map, Vector.getElem_mapIdx]
  simp only [circuit_norm, explicit_provable_type] at e ⊢
  exact e

theorem scale_completeness (n : ℕ) : Completeness (F P) (scaleMain n) (fun _ => True) := by
  circuit_proof_start [scaleMain, E3.Mul]

/-- **G10 `ScaleBy n`**: `n` coefficients times `s` (`3n` cells, degree 2). -/
def ScaleBy (n : ℕ) : FormalCircuit (F P) (ScaleIn n) (ProvableVector Ext n) where
  main := scaleMain n
  Spec := scaleSpec n
  soundness := scale_soundness n
  completeness := scale_completeness n

/-- **A scaled form, read in the field**: its slots' coefficients and its constant times `k`. -/
theorem scale_tw (a : Aff) (k : E) :
    slotsTw (Aff.scale a k) = (slotsTw a).map (fun x => (x.1, x.2 * tw k)) ∧
      tw (Aff.scale a k).const = tw a.const * tw k := by
  refine ⟨?_, ?_⟩
  · unfold slotsTw
    rw [show Aff.scale a k = Aff.addMul {} a k from rfl, FlashVerify.Pilot.K3Tie.addMul_slots]
    simp only [List.nil_append, List.map_map, Function.comp_def, tw_mul]
  · rw [show Aff.scale a k = Aff.addMul {} a k from rfl, FlashVerify.Pilot.K3Tie.addMul_const]
    simp only [tw_zero, zero_add]

/-- **K4's `KT = row.scale (−ε⁻¹)`**: `ScaleBy` at `s` meaning `−ε⁻¹` (`−c`, `c` from `NzInv`), on
cells meaning the row's coefficients in slot order, gives `KT`'s coefficients. -/
theorem kt_tie {n : ℕ} {i : ScaleIn n (F P)} {o : Vector (Ext (F P)) n} (h : scaleSpec n i o)
    (row : Aff) (eps : E) (hs : toE i.s = -(tw eps)⁻¹) (hn : row.slots.size = n)
    (hw : ∀ b (hb : b < n), toE i.w[b] = tw (row.slots[b]'(by omega)).2) :
    slotsTw (row.scale (negE (invE eps))) = (List.finRange n).map
      (fun b => ((row.slots[b.val]'(by omega)).1, toE o[b.val])) := by
  have key : tw (negE (invE eps)) = -(tw eps)⁻¹ := by
    have := OnBytes.Slice.readE_neg (invE eps)
    rw [OnBytes.Slice.readE_inv] at this
    exact this
  rw [(scale_tw row _).1, key]
  apply List.ext_getElem (by simp [slotsTw, hn])
  intro b h1 h2
  have hb : b < n := by simpa using h2
  simp only [slotsTw, List.getElem_map, List.getElem_finRange, Array.getElem_toList]
  refine Prod.ext rfl ?_
  show tw (row.slots[b]'(by omega)).2 * -(tw eps)⁻¹ = toE o[b]
  rw [h b hb, hw b hb, hs]

end FlashVerify.Lane.Layers.HA
