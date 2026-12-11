import FlashVerify.Contract.Repr
import Johnson.Desc.Block

/-!
# Opened-column words are below the field prime

`colWords_belowPrime` and `colsWords_belowPrime` supply the opened-column conjunct of upstream's
`viewWordsBelowPrime` (`Johnson/Desc/Block.lean`) from column-cell well-formedness (`ColOk`).
They are consumed in K12's chunk soundness, where the column cells are in hand; not at `OpensTie`,
which is `∀ inputs` and so cannot have the cells.

The proof uses only the `w.value < P` half of `IsFieldWord`: since `P = 2^64 - 2^32 + 1 =
fieldPrimeWord.toNat < 2^64`, `UInt64.ofNat w.value` does not wrap, so the UInt64 comparison is the
ℕ one. (`w.Ok` would be needed only for the reverse implication, which is not proved here.)

The primed variants (`colWords_belowPrime'`, `colsWords_belowPrime'`) take the `IsFieldWord` family
directly: `ColOk`'s `IsFlag` half is never needed. The unprimed ones are corollaries, kept for
callers who already hold `ColOk`.
-/

namespace FlashVerify.Contract

open FlashVerify.Narrow (Word)

theorem P_eq_fieldPrimeWord_toNat : P = VerifiableInference.Desc.fieldPrimeWord.toNat := by
  show Code.pGold = _
  unfold Code.pGold VerifiableInference.Desc.fieldPrimeWord
  rfl

theorem wordOf_lt_fieldPrimeWord (w : Word (F P)) (h : w.value < P) :
    wordOf w < VerifiableInference.Desc.fieldPrimeWord := by
  have hP := P_eq_fieldPrimeWord_toNat
  have hsize : P < UInt64.size := by
    show Code.pGold < _
    unfold Code.pGold
    decide
  have hval : (wordOf w).toNat = w.value := by
    show (UInt64.ofNat w.value).toNat = w.value
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h hsize)
  rw [UInt64.lt_iff_toNat_lt, hval, ← hP]
  exact h

theorem colWords_belowPrime' {W : ℕ} (c : ColCells W (F P))
    (h : ∀ i : Fin W, IsFieldWord c.words[i]) :
    ((colOf c).2.2).all (· < VerifiableInference.Desc.fieldPrimeWord) = true := by
  rw [List.all_eq_true]
  intro x hx
  simp only [colOf, List.mem_map] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.mp hw)
  have hf : (c.words[i]).value < P := (h ⟨i, hi⟩).2
  exact decide_eq_true (wordOf_lt_fieldPrimeWord _ hf)

theorem colWords_belowPrime {W : ℕ} (c : ColCells W (F P)) (h : ColOk c) :
    ((colOf c).2.2).all (· < VerifiableInference.Desc.fieldPrimeWord) = true :=
  colWords_belowPrime' c h.2

theorem colsWords_belowPrime' {W : ℕ} (cs : List (ColCells W (F P)))
    (h : ∀ c ∈ cs, ∀ i : Fin W, IsFieldWord c.words[i]) :
    (colsOf cs).all (fun o => o.2.2.all (· < VerifiableInference.Desc.fieldPrimeWord)) = true := by
  rw [List.all_eq_true]
  intro o ho
  simp only [colsOf, List.mem_map, List.mem_filter] at ho
  obtain ⟨c, ⟨hc, _⟩, rfl⟩ := ho
  exact colWords_belowPrime' c (h c hc)

theorem colsWords_belowPrime {W : ℕ} (cs : List (ColCells W (F P)))
    (h : ∀ c ∈ cs, ColOk c) :
    (colsOf cs).all (fun o => o.2.2.all (· < VerifiableInference.Desc.fieldPrimeWord)) = true :=
  colsWords_belowPrime' cs fun c hc => (h c hc).2

end FlashVerify.Contract
