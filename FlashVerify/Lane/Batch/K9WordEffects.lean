import FlashVerify.Lane.Batch.K9WordRows
import FlashVerify.Lane.Batch.K9GuardRows

/-! Exact upstream word effects from physical arithmetic rows. These bridges consume circuit
specifications, not an addOne/addList-success premise. Nested tree/run routing and full fork
frame/counter/mark composition remain to be connected to these word-array outputs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9WordEffects

open FlashVerify.Contract (P)
open FlashVerify.E3 (Ext toE)
open OnBytes.Model
open OnBytes (E addE mulE)
open OnBytes.Slice (readE)
open K9WordRows

theorem exact_of_read {x : Ext (F P)} {e : E} (hc : FlashVerify.Log.canonE e)
    (h : toE x = readE e) : K9Batch.eOf x = e :=
  OnBytes.Slice.readE_inj _ _ (K9Sums.okE_of_canonE (canon_eOf x))
    (K9Sums.okE_of_canonE hc) ((read_eOf x).trans h)

/-- The physical Mul chain computes the exact canonical word weight, including eqFirst. -/
theorem weight_words (f : Fork) (cl : VerifiableInference.Desc.Claim)
    (W : Nat → Ext (F P)) (theta : Ext (F P))
    (ht : toE theta = readE f.theta) (h0 : toE (W 0) = 1)
    (hs : ∀ i < K9Sums.expOf f cl, E3.mulSpec ⟨W i, theta⟩ (W (i + 1))) :
    K9Batch.eOf (W (K9Sums.expOf f cl)) = K9Sums.wOf f cl := by
  apply exact_of_read
  · rw [K9Sums.wOf_eq]
    exact canonE_powE _ _
  · exact K9Sums.weight_rows f cl W theta ht h0 hs

/-- The run factor Mul row produces exactly upstream's mulE, not merely its residue. -/
theorem run_factor_words {i : E3.Pair (F P)} {o : Ext (F P)} {w coef : E}
    (hs : E3.mulSpec i o) (hw : K9Batch.eOf i.a = w) (hc : K9Batch.eOf i.b = coef) :
    K9Batch.eOf o = mulE w coef := by
  apply exact_of_read (canonE_mulE _ _)
  rw [OnBytes.Slice.readE_mul, ← hw, ← hc, read_eOf, read_eOf]
  exact hs

/-- The complete physical slot-array update, with every untouched coefficient copied. -/
theorem slot_words {n : Nat} (hn : n ≤ P) {x : UpdateIn n (F P)}
    {o : Vector (Ext (F P)) n} {f : Fork} {a : Nat × E} {w : E}
    (hs : UpdateSpec x o) (hl : words x.words = f.LS) (hi : x.address.val = a.1)
    (hw : K9Batch.eOf x.weight = w) (hc : K9Batch.eOf x.coefficient = a.2) :
    words o = K9AddRows.slotWord w f.LS a := by
  rw [update_words hn hs, hl, hi, hw, hc]
  rfl

/-- A column-vector update at the checked row-relative address. The enclosing tree-row
replacement must keep the row's non-L fields and all other rows. -/
theorem column_words {n : Nat} (hn : n ≤ P) {x : UpdateIn n (F P)}
    {o : Vector (Ext (F P)) n} {r : HRow} {a : Ent} {w : E}
    (hs : UpdateSpec x o) (hl : words x.words = r.L) (hi : x.address.val = a.idx - r.L0)
    (hw : K9Batch.eOf x.weight = w) (hc : K9Batch.eOf x.coefficient = a.coef) :
    words o = r.L.modify (a.idx - r.L0) (fun v => addE v (mulE w a.coef)) := by
  rw [update_words hn hs, hl, hi, hw, hc]

/-- Constant update at the matching address, using the same physical MAdd row. -/
theorem constant_words {x : CellIn (F P)} {o : Ext (F P)} {f : Fork}
    {cl : VerifiableInference.Desc.Claim} {w : E}
    (hs : CellSpec x o) (hi : x.address = x.key) (ha : K9Batch.eOf x.old = f.c0)
    (hw : K9Batch.eOf x.weight = w) (hc : K9Batch.eOf x.coefficient = cl.form.const) :
    K9Batch.eOf o = addE f.c0 (mulE w cl.form.const) := by
  rw [cell_words hs, if_pos hi, ha, hw, hc]

/-- A mark is an exact canonical extension word. The selected mark is zero by nextC;
adding the word one sets it to true using the same physical update kernel. -/
def markWord (b : Bool) : E := if b then OnBytes.oneE else OnBytes.zeroE

theorem marks_modify (f : Fork) (hn : K9Sums.NextOk f) :
    (f.kapMapF.map markWord).modify f.nClaim
        (fun v => addE v (mulE OnBytes.oneE OnBytes.oneE)) =
      (f.kapMapF.set! f.nClaim true).map markWord := by
  have hk : f.nClaim < f.kapMapF.size := by rw [hn.2.2.2.1]; exact hn.2.2.1
  have hf : f.kapMapF[f.nClaim] = false := by
    have h := hn.2.2.2.2
    simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk,
      Option.getD_some] using h
  apply Array.ext
  · simp [Array.set!_eq_setIfInBounds]
  · intro j hj ho
    simp only [Array.getElem_modify, Array.getElem_map, Array.set!_eq_setIfInBounds]
    by_cases he : f.nClaim = j
    · subst j
      simp only [↓reduceIte, hf, Array.getElem_setIfInBounds_self, markWord,
        Bool.false_eq_true]
      decide
    · have hj' : j < f.kapMapF.size := by simpa using hj
      simp only [he, ↓reduceIte, Array.getElem_setIfInBounds_ne hj' he]

theorem mark_words {n : Nat} (hn : n ≤ P) {x : UpdateIn n (F P)}
    {o : Vector (Ext (F P)) n} {f : Fork} {nx : K9GuardRows.NextCells (F P)}
    (hs : UpdateSpec x o) (ht : K9GuardRows.NextTie nx f) (hg : K9GuardRows.NextSpec nx)
    (hl : words x.words = f.kapMapF.map markWord) (hi : x.address.val = f.nClaim)
    (hw : K9Batch.eOf x.weight = OnBytes.oneE)
    (hc : K9Batch.eOf x.coefficient = OnBytes.oneE) :
    words o = (f.kapMapF.set! f.nClaim true).map markWord := by
  rw [update_words hn hs, hl, hi, hw, hc]
  exact marks_modify f (K9GuardRows.next_of_spec ht hg)

/-- The same checked next-claim row excludes wrap in the physical counter increment. -/
theorem counter_next {nx : K9GuardRows.NextCells (F P)} {f : Fork}
    (ht : K9GuardRows.NextTie nx f) (hg : K9GuardRows.NextSpec nx) :
    (nx.number + 1).val = f.nClaim + 1 := by
  have hnext := K9GuardRows.next_of_spec ht hg
  have hplan : f.planClaimsF < P := by rw [← ht.2.2.2.1]; exact ZMod.val_lt _
  have hb : nx.number.val + 1 < P := by
    have := hnext.2.2.1
    have := ht.2.2.1
    omega
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hb, ht.2.2.1]

structure Op (F : Type) where
  address : F
  weight : Ext F
  coefficient : Ext F
deriving ProvableStruct

/-- The preceding output vector is wired directly into the next row's input. -/
def rowInput {n : Nat} (v : Vector (Ext (F P)) n) (op : Op (F P)) : UpdateIn n (F P) :=
  ⟨op.address, v, op.weight, op.coefficient⟩

def sequenceWords (initial : Array E) (ops : Nat → Op (F P)) : Nat → Array E
  | 0 => initial
  | k + 1 => (sequenceWords initial ops k).modify (ops k).address.val
      (fun v => addE v (mulE (K9Batch.eOf (ops k).weight) (K9Batch.eOf (ops k).coefficient)))

/-- Every intermediate word vector is an output constrained by updateC and an input of the
next row. No equality to a semantic intermediate array is assumed. Address/operand provenance
and the full-fork frame still belong to the enclosing oneWords composition. -/
theorem sequence_words {n : Nat} (hn : n ≤ P) (ops : Nat → Op (F P))
    (v : Nat → Vector (Ext (F P)) n) : ∀ k,
    (∀ i < k, UpdateSpec (rowInput (v i) (ops i)) (v (i + 1))) →
      words (v k) = sequenceWords (words (v 0)) ops k
  | 0, _ => rfl
  | k + 1, hs => by
    have hi := sequence_words hn ops v k (fun i h => hs i (by omega))
    rw [update_words hn (hs k (by omega))]
    change (words (v k)).modify (ops k).address.val _ = _
    rw [hi]
    rfl

end FlashVerify.Lane.Batch.K9WordEffects
