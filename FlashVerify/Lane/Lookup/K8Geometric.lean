import FlashVerify.Lane.Lookup.K8Ties

/-! A linear distinctness check for nonzero geometric row weights. This is
separate from the quadratic reference circuit, whose word bridge is useful
for proving the replacement. No assumption about the challenge's order is
made: the circuit checks it. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Weights
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2 Arith Checks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem geometric_nodup_iff (x : Cb.Gl.E) (as : List Cb.Gl.E)
    (hp : ∀ i (hi : i < as.length), as[i] = x^i)
    (hn : ∀ i (hi : i < as.length), as[i] ≠ 0) :
    as.Nodup ↔ ∀ j, 0 < j → (hj : j < as.length) → as[j] ≠ 1 := by
  constructor
  · intro hd j hj hlen he
    have h0 : 0 < as.length := by omega
    have eq : as[0] = as[j] := by rw [hp 0 h0, pow_zero, he]
    have := hd.getElem_inj_iff.mp eq
    omega
  · intro hd
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj he
    have hi : i < as.length := by omega
    have eq : as[i] = as[j] := by
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at he
      exact Option.some.inj he
    have hn' : x^i ≠ 0 := by rw [← hp i hi]; exact hn i hi
    have hsum : i+(j-i) = j := by omega
    have hu : x^(j-i) = 1 := by
      apply mul_left_cancel₀ hn'
      rw [← pow_add, hsum, mul_one, ← hp j hj, ← hp i hi, eq]
    exact hd (j-i) (by omega) (by omega) (by rw [hp _ (by omega), hu])

def firstDistinctRules {n : Nat} (as : Array (Term n)) : List (Rule n) :=
  (List.range (as.size-1)).flatMap fun j =>
    [Checks.nonzero (.sub (as.getD (j+1) (.literal 0)) (as.getD 0 (.literal 0)))]

theorem firstDistinctRules_iff {n : Nat} (xs : Vector E n)
    (as : Array (Term n)) :
    Holds (firstDistinctRules as) (xs.map Self.readExt) ↔
      ∀ j, 0 < j → j < as.size →
        OnBytes.Slice.readE ((termsWord xs as).getD j zeroE) ≠
          OnBytes.Slice.readE ((termsWord xs as).getD 0 zeroE) := by
  simp only [firstDistinctRules, holds_flatMap, List.mem_range, holds_nonzero,
    Term.value, sub_ne_zero, ← word_value, termsWord_getD]
  constructor
  · intro h j hj hlen
    have he : j-1+1 = j := by omega
    simpa only [he] using h (j-1) (by omega)
  · intro h j hj
    exact h (j+1) (by omega) (by omega)

theorem read_powersAgain (theta : E) (np2 count r : Nat) (hr : r < count) :
    OnBytes.Slice.readE ((powersAgain theta np2 count).getD r zeroE) =
      (OnBytes.Slice.readE theta ^ np2)^r := by
  have hh : r/128 < (count+127)/128 := by omega
  have hl : r%128 < 128 := Nat.mod_lt _ (by decide)
  simp only [powersAgain]
  simp [Array.getD, hr, hh, hl, OnBytes.Slice.readE_mul, OnBytes.Slice.readE_pow,
    ← pow_add, ← pow_mul]
  congr 1
  calc
    np2*128*(r/128)+np2*(r%128) = np2*(128*(r/128)+r%128) := by ring
    _ = np2*r := by rw [Nat.div_add_mod]

theorem firstDistinct_geometric {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (as : Array (Term n)) (x : Cb.Gl.E)
    (hp : ∀ j, j < as.size →
      OnBytes.Slice.readE ((termsWord xs as).getD j zeroE) = x^j)
    (hn : ∀ j, j < as.size → OnBytes.Slice.readE ((termsWord xs as).getD j zeroE) ≠ 0) :
    Holds (firstDistinctRules as) (xs.map Self.readExt) ↔
      Holds (distinctRules as.toList) (xs.map Self.readExt) := by
  let ws := (termsWord xs as).toList
  let vs := ws.map OnBytes.Slice.readE
  have hsize : vs.length = as.size := by simp [vs, ws, termsWord]
  have get (j : Nat) (hj : j < as.size) :
      vs[j]'(by omega) = OnBytes.Slice.readE ((termsWord xs as).getD j zeroE) := by
    simp [vs, ws, Array.getD, termsWord_size, hj]
  have hp' : ∀ j (hj : j < vs.length), vs[j] = x^j := by
    intro j hj
    rw [get j (by omega), hp j (by omega)]
  have hn' : ∀ j (hj : j < vs.length), vs[j] ≠ 0 := by
    intro j hj
    rw [get j (by omega)]
    exact hn j (by omega)
  have nodup : ws.Nodup ↔ vs.Nodup := by
    constructor
    · intro h
      apply List.Nodup.map_on (d := h)
      intro a ha b hb he
      have canon (a : E) (ha : a ∈ ws) : okE a = true := by
        obtain ⟨t,_,rfl⟩ : ∃ t ∈ as, Term.word xs t = a := by
          simpa [ws,termsWord] using ha
        exact word_ok xs hx t
      exact OnBytes.Slice.readE_inj a b (canon a ha) (canon b hb) he
    · exact List.Nodup.of_map OnBytes.Slice.readE
  have hmap : as.toList.map (Term.word xs) = ws := by simp [ws,termsWord]
  rw [firstDistinctRules_iff, distinctRules_iff xs hx, hmap,
    nodup, geometric_nodup_iff x vs hp' hn']
  by_cases he : as.size = 0
  · simp [hsize, he]
  · have hz : 0 < as.size := by omega
    rw [hp 0 hz, pow_zero]
    exact forall_congr' fun j => imp_congr_right fun _ =>
      ⟨fun h hj => by rw [get j (by omega)]; exact h (by omega),
        fun h hj => by have := h (by omega); rwa [get j hj] at this⟩

end FlashVerify.Lane.Lookup.K8Claims.Weights
