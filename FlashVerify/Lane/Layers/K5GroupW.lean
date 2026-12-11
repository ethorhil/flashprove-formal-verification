import FlashVerify.Lane.Layers.K5GroupDutyR

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: slot writes and pads in the log; the values family (PSC values, codes `d`, `p`)

* `wcV`/`wcF`: `n` slot writes at `slot, slot + 1, …` (HA-1 G1's cells), `wcF_means`: they mean
  upstream's `runW`; `padV`/`padC`: the row pads' constant cells, `pad_small`;
* `vStep n keep`: the gated round fact, `n` elements, one gated log update (the writes with factor
  β, then the pads), `keep`: the odd 20 elements become the carried values; `vDuty`.
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE addE subE mulE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev evOfW)
open FlashVerify.Pilot.K3Tie (W runW)
open FlashVerify.Round (tw)
open Air.Flat

attribute [local irreducible] planG

/-! ## 1. Writes -/

/-- `n` slot writes at `slot + i`, values `vs`, factor `f` (cells). -/
def wcV {n : ℕ} (slot : Expression (F P)) (vs : Vector (Var Ext (F P)) n) (f : Var Ext (F P)) :
    Vector (Var HA.WCell (F P)) n :=
  Vector.ofFn fun i => ⟨slot + Expression.const ((i.val : ℕ) : F P), vs[i], f⟩

def wcF {n : ℕ} (slot : F P) (vs : Vector (Ext (F P)) n) (f : Ext (F P)) : Vector (HA.WCell (F P)) n :=
  Vector.ofFn fun i => ⟨slot + ((i.val : ℕ) : F P), vs[i], f⟩

theorem eval_wcV {n : ℕ} (env : Environment (F P)) (slot : Expression (F P))
    (vs : Vector (Var Ext (F P)) n) (f : Var Ext (F P)) :
    (wcV slot vs f).map (ProvableStruct.eval env) =
      wcF (Expression.eval env slot) (vs.map (ProvableStruct.eval env)) (ProvableStruct.eval env f) := by
  apply Vector.ext
  intro i hi
  simp [wcV, wcF, circuit_norm, explicit_provable_type]

/-- The writes as a list. -/
def wl : ℕ → List (Ext (F P)) → Ext (F P) → List (HA.WCell (F P))
  | _, [], _ => []
  | s, v :: l, f => ⟨(s : F P), v, f⟩ :: wl (s + 1) l f

theorem wl_length : ∀ (s : ℕ) (l : List (Ext (F P))) (f : Ext (F P)), (wl s l f).length = l.length
  | _, [], _ => rfl
  | s, _ :: l, f => by simp [wl, wl_length (s + 1) l f]

theorem wl_get : ∀ (s : ℕ) (l : List (Ext (F P))) (f : Ext (F P)) (i : ℕ) (h1 : i < (wl s l f).length)
    (h2 : i < l.length), (wl s l f)[i] = ⟨((s + i : ℕ) : F P), l[i], f⟩
  | _, [], _, _, _, h2 => absurd h2 (by simp)
  | s, v :: l, f, 0, _, _ => rfl
  | s, v :: l, f, i + 1, h1, h2 => by
    show (wl (s + 1) l f)[i]'(by simp [wl_length] at h1 ⊢; omega) = _
    rw [wl_get (s + 1) l f i _ (by simpa using h2)]
    simp only [List.getElem_cons_succ]
    congr 2
    omega

theorem wcF_toList {n : ℕ} (s : ℕ) (vs : Vector (Ext (F P)) n) (f : Ext (F P)) :
    (wcF (s : F P) vs f).toList = wl s vs.toList f := by
  apply List.ext_getElem (by simp [wl_length])
  intro i h1 h2
  rw [wl_get _ _ _ _ h2 (by simpa using h1)]
  simp [wcF]

theorem wl_means : ∀ (s : ℕ) (l : List (Ext (F P))) (f : Ext (F P)) (fE : E), toE f = tw fE →
    List.Forall₂ HA.Means (wl s l f) (runW s (l.map eOfExt) fE)
  | _, [], _, _, _ => .nil
  | s, v :: l, f, fE, hf => by
    refine .cons ⟨rfl, (K3Cells.tw_eOfExt v).symm, hf⟩ (wl_means (s + 1) l f fE hf)

/-- **The write cells are the codes of upstream's run.** -/
theorem wcF_enc {n : ℕ} (s : ℕ) (vs : Vector (Ext (F P)) n) (f : Ext (F P)) (fE : E) (hf : toE f = tw fE) :
    (HA.evF (wcF (s : F P) vs f)).toList =
      (((runW s (vs.toList.map eOfExt) fE).map evOfW).flatMap Ser.enc).map (fun (n : ℕ) => (n : F P)) := by
  apply HA.evF_enc
  rw [wcF_toList]
  exact wl_means s _ f fE hf

theorem enc_write (j : ℕ) (y m : E) : Ser.enc (Ev.write j y m) =
    [0, j, y.c0.toNat, y.c1.toNat, y.c2.toNat, m.c0.toNat, m.c1.toNat, m.c2.toNat] := rfl

theorem runW_small : ∀ (s : ℕ) (l : List E) (fE : E), s + l.length < P → (∀ v ∈ l, canonE v) →
    canonE fE → ∀ n ∈ ((runW s l fE).map evOfW).flatMap Ser.enc, n < P
  | _, [], _, _, _, _ => by simp [runW]
  | s, v :: l, fE, hs, hv, hf => by
    intro n hn
    simp only [runW, List.map_cons, List.flatMap_cons, List.mem_append] at hn
    rcases hn with hn | hn
    · rw [show evOfW (s, v, fE) = Ev.write s v fE from rfl, enc_write] at hn
      have hP : 0 < P := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num
      have hv0 := hv v (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      simp only [List.length_cons] at hs
      rcases hn with h | h | h | h | h | h | h | h <;> rw [h]
      · exact hP
      · omega
      · exact hv0.1
      · exact hv0.2.1
      · exact hv0.2.2
      · exact hf.1
      · exact hf.2.1
      · exact hf.2.2
    · exact runW_small (s + 1) l fE (by simp at hs; omega) (fun u hu => hv u (by simp [hu])) hf n hn

/-! ## 2. Pads -/

/-- The pads' cells. -/
def padC (c : ℕ) : List (F P) := ((padEv c).flatMap Ser.enc).map (fun (n : ℕ) => (n : F P))

theorem padC_len (c : ℕ) : (padC c).length = padLen c := by
  simp only [padC, padEv, padLen, List.length_map, List.length_flatMap, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  exact rowPad_len k

def padV (c : ℕ) : Vector (Expression (F P)) (padLen c) :=
  ⟨((padC c).map Expression.const).toArray, by simp [padC_len]⟩

def padF (c : ℕ) : Vector (F P) (padLen c) := ⟨(padC c).toArray, by simp [padC_len]⟩

theorem eval_padV (env : Environment (F P)) (c : ℕ) : (padV c).map (Expression.eval env) = padF c := by
  apply Vector.toList_inj.mp
  simp only [padV, padF, Vector.toList_map, Vector.toList_mk, List.toList_toArray, List.map_map]
  rw [show (Expression.eval env ∘ Expression.const : F P → F P) = id from rfl, List.map_id]

theorem padF_toList (c : ℕ) : (padF c).toList = padC c := by simp [padF]

theorem padsOf_le (c k : ℕ) (h : k ∈ padsOf c) : k ≤ 4 := by
  unfold padsOf at h
  split at h <;> simp at h <;> omega

theorem slot0_enc : Ser.enc ((0 : ℕ), zeroE) = [0, 0, 0, 0] := rfl

theorem rep_enc : ∀ k : ℕ, (List.replicate k ((0 : ℕ), zeroE)).flatMap Ser.enc = List.replicate (4 * k) 0
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, rep_enc k, slot0_enc,
      show 4 * (k + 1) = 4 + 4 * k by ring, List.replicate_add]
    rfl

theorem pad_small (c : ℕ) : ∀ n ∈ (padEv c).flatMap Ser.enc, n < P := by
  intro n hn
  obtain ⟨e, he, hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  have hk4 := padsOf_le c k hk
  have hP : 4 < P := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num
  rw [rowPad_enc, rep_enc, show Ser.enc zeroE = [0, 0, 0] from rfl] at hn
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hn
  omega

/-- The count moves by `m` blocks without wrapping. -/
theorem cnt_add {c : F P} (h : c.val < 2 ^ 32) (m : ℕ) (hm : m < 2 ^ 32) :
    (c + ((m : ℕ) : F P)).val = c.val + m := by
  have hP : 2 ^ 33 < P := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num
  rw [ZMod.val_add_of_lt, ZMod.val_natCast_of_lt (by omega)]
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

end FlashVerify.Lane.Layers.K5G
