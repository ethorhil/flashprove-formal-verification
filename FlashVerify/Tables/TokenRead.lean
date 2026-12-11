import FlashVerify.Tables.TableAt
import OnBytes.Model.Frame

/-!
# Token-indexed reads: the fibre lemma

The embedding claim (`claimE`, `OnBytes/Model/LayerPanels.lean:494`) builds a vector psi over the
vocabulary: `psi[tokv[t]] += et[t]` for the T positions t, with `et = eqTab tok`. Its only use is
the token group's factor on the columns of W, `wsDot V psi (eqTab colPoint)`
(`WsFac.onColumns`, `OnBytes/Model/Weights.lean:372`; docs/tables-design.md B3). So the verifier
needs Σ_v psi[v]·B[v] for B = an eq table, and that is Σ_t et[t]·B[tokv[t]]: no V-sized vector.

`OnBytes.Model.LayerPanels` and `OnBytes.Model.Weights` are not built, so the lemmas are stated on
the written-out bodies: `psiBody` is `claimE`'s `psi` (LayerPanels.lean:502–504), `dotBody` is
`wsDot` (Weights.lean:51). The link is by `unfold` once those modules are built.
-/

namespace FlashVerify.Tables.TokenRead
open OnBytes OnBytes.Slice FlashVerify.Tables

/-- `claimE`'s psi: entry tokv[t] gets et[t] added, for t < T. -/
def psiBody (V T : ℕ) (tokv : Array ℕ) (et : Array E) : Array E :=
  (List.range T).foldl
    (fun (a : Array E) t => a.modify (tokv.getD t 0) fun x => addE x (et.getD t zeroE))
    (Array.replicate V zeroE)

/-- `wsDot n a b`: Σ_{i < n} a[i] b[i]. -/
def dotBody (n : ℕ) (a b : Array E) : E :=
  (List.range n).foldl (fun s i => maddE s (a.getD i zeroE) (b.getD i zeroE)) zeroE

theorem readE_dotBody (n : ℕ) (a b : Array E) :
    readE (dotBody n a b) = ∑ i ∈ Finset.range n, readV a i * readV b i := by
  unfold dotBody
  induction n with
  | zero => simp [readE_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, readE_maddE, ih,
      Finset.sum_range_succ]
    rfl

/-- One step of psi: adding x at a place k < V adds x·b(k) to the weighted sum. -/
theorem sum_modify (V : ℕ) (b : ℕ → Cb.Gl.E) (a : Array E) (k : ℕ) (hk : k < a.size) (x : E) :
    ∑ v ∈ Finset.range V, readV (a.modify k fun y => addE y x) v * b v =
      (∑ v ∈ Finset.range V, readV a v * b v) + (if k < V then readE x * b k else 0) := by
  have hv : ∀ v, readV (a.modify k fun y => addE y x) v =
      readV a v + (if v = k then readE x else 0) := by
    intro v
    unfold readV
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases h : v = k
    · subst h
      rw [Array.getElem?_eq_getElem hk]
      simp [readE_add]
    · have h' : ¬ k = v := fun e => h e.symm
      simp [h, h']
  simp only [hv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  rw [Finset.sum_ite_eq' (Finset.range V) k]
  simp

theorem size_psiFold (T : ℕ) (tokv : Array ℕ) (et : Array E) (a : Array E) :
    ((List.range T).foldl
      (fun (a : Array E) t => a.modify (tokv.getD t 0) fun x => addE x (et.getD t zeroE)) a).size =
      a.size := by
  induction T with
  | zero => rfl
  | succ T ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.size_modify, ih]

/-- **The fibre lemma**: Σ_{v<V} psi[v]·b(v) = Σ_{t<T} et[t]·b(tokv[t]), when every token is below V
(`claimE` refuses otherwise, LayerPanels.lean:496). -/
theorem sum_psi (V T : ℕ) (tokv : Array ℕ) (et : Array E) (b : ℕ → Cb.Gl.E)
    (htok : ∀ t, t < T → tokv.getD t 0 < V) :
    ∑ v ∈ Finset.range V, readV (psiBody V T tokv et) v * b v =
      ∑ t ∈ Finset.range T, readV et t * b (tokv.getD t 0) := by
  unfold psiBody
  induction T with
  | zero =>
    refine Finset.sum_eq_zero fun v hv => ?_
    have hv' : v < V := Finset.mem_range.mp hv
    simp [readV, Array.getD_eq_getD_getElem?, hv', readE_zero]
  | succ T ih =>
    have hs := size_psiFold T tokv et (Array.replicate V zeroE)
    rw [Array.size_replicate] at hs
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      sum_modify V b _ _ (by rw [hs]; exact htok T (by omega)),
      ih (fun t ht => htok t (by omega)), if_pos (htok T (by omega)), Finset.sum_range_succ]
    rfl

/-- **The embedding's token factor, read in E**: `wsDot V psi B` is Σ_t et[t]·B[tokv[t]]. -/
theorem readE_dot_psi (V T : ℕ) (tokv : Array ℕ) (et B : Array E)
    (htok : ∀ t, t < T → tokv.getD t 0 < V) :
    readE (dotBody V (psiBody V T tokv et) B) =
      ∑ t ∈ Finset.range T, readV et t * readV B (tokv.getD t 0) := by
  rw [readE_dotBody, sum_psi V T tokv et _ htok]

/-- Entry v of FlashProve's `eqTab z` (`OnBytes/Model/Frame.lean:112`), read in E: the bit product
`eqW` at z reversed (coordinate 0 of z goes with the top bit). -/
theorem readV_eqTab (z : Array E) (v : ℕ) (hv : v < 2 ^ z.size) :
    readV (OnBytes.Model.eqTab z) v = eqW z.size (fun j => readL z.toList.reverse j) v := by
  have e : OnBytes.Model.eqTab z = eqTabBody z := by
    unfold OnBytes.Model.eqTab OnBytes.Model.eqTabStep eqTabBody; rfl
  rw [e, readV_eq_readL, eqTabBody_toList, readL_tabL _ _ (by simpa using hv), Array.length_toList]

/-- **With the column eq table**: the token factor of the embedding claim on the columns is
Σ_t et[t] · eqW (the column point reversed) (tokv[t]), an eq-product over the bits of each token. -/
theorem readE_dot_psi_eqTab (V T : ℕ) (tokv : Array ℕ) (et z : Array E)
    (htok : ∀ t, t < T → tokv.getD t 0 < V) (hV : V ≤ 2 ^ z.size) :
    readE (dotBody V (psiBody V T tokv et) (OnBytes.Model.eqTab z)) =
      ∑ t ∈ Finset.range T,
        readV et t * eqW z.size (fun j => readL z.toList.reverse j) (tokv.getD t 0) := by
  rw [readE_dot_psi V T tokv et _ htok]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [readV_eqTab z _ (lt_of_lt_of_le (htok t (Finset.mem_range.mp ht)) hV)]

end FlashVerify.Tables.TokenRead
