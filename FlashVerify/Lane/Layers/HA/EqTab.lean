import FlashVerify.Field.EqTable
import FlashVerify.Tables.TokenRead
import FlashVerify.Round.Psc

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G12 `EqTab`: the equality table of a drawn point (wiring)

K3's table root (`messagesV`: `ej = eqTab rhoT`, `rhoT = (drawsV mu).reverse`, 64 entries) and K4's
`normsStart`/`gatedC`/`joinStart` read upstream's `Model.eqTab z` (`OnBytes/Model/Frame.lean:112`),
which doubles by interleaving: **coordinate 0 of `z` is the top bit**. The circuit exists:
`E3.EqTable k` (`FlashVerify/Field/EqTable.lean`, `2^k − 1` products, soundness and completeness
there), whose entry `i` is `eqW k z i` with **coordinate 0 the low bit**. The wiring is to feed it
`z` reversed (`TokenRead.readV_eqTab`: `eqTab z` reads `eqW` at `z` reversed).

* **`EqTab k`** = `E3.EqTable k` on the point's cells in reversed order.
* `eqTab_tie`: cells meaning `z.reverse` give entries meaning `(eqTab z)[i]`.
* `eqTab_draws_tie` (K3): with `z = ds.reverse` (`rhoT` of the draws `ds`), the cells are the draws
  **in drawn order**: no reordering at all.
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3
open FlashVerify.Round (tw)
open OnBytes (E zeroE)

/-- **G12 `EqTab k`**: the table of all equality weights of a point of `k` coordinates (`E3.EqTable`),
fed the point's coordinates reversed. -/
abbrev EqTab (k : ℕ) : FormalCircuit (F P) (ProvableVector Ext k) (ProvableVector Ext (2 ^ k)) := EqTable k

theorem eqW_congr' (n : ℕ) (f g : ℕ → Cb.Gl.E) (h : ∀ t, t < n → f t = g t) (i : ℕ) :
    OnBytes.Slice.eqW n f i = OnBytes.Slice.eqW n g i := by
  rw [OnBytes.Slice.eqW_def, OnBytes.Slice.eqW_def]
  exact Finset.prod_congr rfl fun t _ => by rw [h t.val t.isLt]

/-- **`EqTab` means upstream's `eqTab`**: cells meaning `z` reversed (cell `t` is coordinate
`k − 1 − t`) give entry `i` meaning `(eqTab z)[i]`. -/
theorem eqTab_tie {k : ℕ} {zc : Vector (Ext (F P)) k} {o : Vector (Ext (F P)) (2 ^ k)}
    (h : (EqTab k).Spec zc o) (z : Array E) (hk : z.size = k)
    (hz : ∀ t (ht : t < k), toE zc[t] = tw (z.toList.reverse[t]'(by simp [hk, ht]))) :
    ∀ i (hi : i < 2 ^ k), toE o[i] = tw ((OnBytes.Model.eqTab z).getD i zeroE) := by
  intro i hi
  have hs := eqTable_spec k h i hi
  have hr := FlashVerify.Tables.TokenRead.readV_eqTab z i (by rw [hk]; exact hi)
  rw [hs]
  show _ = OnBytes.Slice.readV (OnBytes.Model.eqTab z) i
  rw [hr, hk]
  apply eqW_congr'
  intro t ht
  simp only [OnBytes.Slice.readL]
  rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getD_eq_getElem _ _ (by simp [hk, ht]),
    Vector.getElem_toList, hz t ht]
  rfl

/-- **K3's table root** (`rhoT = ds.reverse`): the cells are the draws in drawn order. -/
theorem eqTab_draws_tie {k : ℕ} {zc : Vector (Ext (F P)) k} {o : Vector (Ext (F P)) (2 ^ k)}
    (h : (EqTab k).Spec zc o) (ds : List E) (hk : ds.length = k)
    (hz : ∀ t (ht : t < k), toE zc[t] = tw (ds[t]'(by omega))) :
    ∀ i (hi : i < 2 ^ k), toE o[i] = tw ((OnBytes.Model.eqTab ds.reverse.toArray).getD i zeroE) :=
  eqTab_tie h ds.reverse.toArray (by simp [hk]) (fun t ht => by
    rw [hz t ht]; simp)

end FlashVerify.Lane.Layers.HA
