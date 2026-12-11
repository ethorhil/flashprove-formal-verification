import Johnson.Road.HeadLaid
import Johnson.AtFull.Head.LayoutAtFull
import FlashVerify.Lane.Head.K6Step

/-!
# K6-C2: the stored-file bounds of K6-1 (`n < 2 ^ 41`, `V ≤ n`, `zj.size = lJ`)

K6-1's `logits_claim` / K6Step's `k6_tokens_claim` take, at HD0's segment, `hbig : n < 2 ^ 41`
(`2 ^ (topBit + 1)`) and `hVn : V ≤ n`, and at the call's column point `zj.size = lJ`. HD0's length
is the layout's `JV` (`OnBytes/Model/HeadLayout.lean` `segments`: `("HD0", "R16", L.JV)`).

* `hd0_bounds`: at any layout the verifier's `layout` returns, `JV < 2 ^ (topBit + 1)` and `V ≤ JV`
  (upstream `admittedH_of_layout`, `segments_lt`, `AdmittedH.JV`, `roundUp_bounds`). Class (c) at
  any shape whose layout returns; at the stored files `hd0_bounds_stored` (upstream
  `AtFull.Head.layout_returns`).
* `zjOf_size`: `zjOf L g1 q` (upstream `HeadHeard.lean`, an `extract 0 lJ`) has `lJ` coordinates as
  soon as the call's key point has at least `lJ` (Lookup's own test "internal-forest-point":
  `zk[c].size = calls[c].n = lJ + lt`).
-/

namespace FlashVerify.Lane.Head.K6Bounds

open OnBytes OnBytes.Model

/-- HD0 is one of the head's segments, of length `JV`. -/
theorem hd0_mem (h : Head.Shape) (L : Head.HL) : ("HD0", "R16", L.JV) ∈ Head.segments h L := by
  simp [Head.segments]

/-- **HD0's length bounds at a returned layout**: `JV < 2 ^ (topBit + 1)` (= 2 ^ 41) and `V ≤ JV`. -/
theorem hd0_bounds {h : Head.Shape} {tauFC : Array F} {L : Head.HL}
    (hy : Head.layout h tauFC = .ok L) : L.JV < 2 ^ (topBit + 1) ∧ h.V ≤ L.JV := by
  have A := OnBytes.Road.Hd.admittedH_of_layout hy
  refine ⟨OnBytes.Road.Hd.segments_lt A _ (hd0_mem h L), ?_⟩
  have hS0 : 0 < h.S2 := Nat.pow_pos (by norm_num)
  rw [A.JV]
  exact (OnBytes.Road.Hd.roundUp_bounds h.V hS0).1

/-- **At the stored files** (upstream `AtFull.Head.layout_returns`): the stored head layout returns,
and HD0's bounds hold there. -/
theorem hd0_bounds_stored {y : Layer.Lay} (h1 : y.lPd = 13) (hT : y.tauFC = OnBytes.Road.Hd.tauFCw) :
    ∃ HLy, Head.layout (Verify.headShape AtFull.Head.PW y) y.tauFC = .ok HLy ∧
      HLy.JV < 2 ^ (topBit + 1) ∧ (Verify.headShape AtFull.Head.PW y).V ≤ HLy.JV := by
  obtain ⟨HLy, hy, -⟩ := AtFull.Head.layout_returns h1 hT
  exact ⟨HLy, hy, hd0_bounds hy⟩

/-- **The call's column point has `lJ` coordinates** when its key point has at least `lJ`. -/
theorem zjOf_size (L : Head.HL) (g1 : Forest.Heard) (q : ℕ)
    (hk : (L.calls.getD q default).lJ ≤ (g1.zk.getD q #[]).size) :
    (Head.zjOf L g1 q).size = (L.calls.getD q default).lJ := by
  unfold Head.zjOf
  rw [Array.size_extract]
  omega

section Tokens
open FlashVerify.Tables FlashVerify.Tables.Dense FlashVerify.Tables.TokenRead
open FlashVerify.Lane.Head.K6Dense OnBytes.Slice

/-- **K6's weights claim at a returned layout** (`k6_tokens_claim` at HD0: `n = JV`, `V = h.V`):
`hbig` and `hVn` come from `hd0_bounds`. -/
theorem k6_tokens_claim_laid {h : Head.Shape} {tauFC : Array F} {L : Head.HL}
    (hy : Head.layout h tauFC = .ok L) (Lp : List ℕ) (s T : ℕ) (hn : Lp.getD s 0 = L.JV)
    (zj z : Array E) (sR wx0 : E)
    (eH : Array E) (hOn : Array Bool) (win : Array ℕ) (hV0 : 0 < h.V)
    (hwin : ∀ t, t < T → hOn.getD t false = true → win.getD t 0 < h.V) (hV : h.V ≤ 2 ^ z.size)
    (hpos : ∀ v, v < h.V →
      (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow Lp (OnBytes.Model.topBit + 1) 0).1 s
        L.JV).getD v 0 < 2 ^ zj.size)
    (lv : ℕ) (hl1 : lv ≤ zj.size) (hl2 : lv ≤ z.size) :
    readE (dotBody h.V (avBody h.V T sR wx0
        ((OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow Lp (OnBytes.Model.topBit + 1) 0).1 s
          L.JV).map fun p => (OnBytes.Model.eqTab zj).getD p zeroE) eH hOn win)
        (OnBytes.Model.eqTab z)) =
      readE wx0 * ∑ t ∈ Finset.range T,
          readV (etM T hOn eH) t * eqW z.size (colPt z) ((tokM T hOn win).getD t 0) -
        readE sR * denseRec lv zj.size z.size (colPt zj) (colPt z)
          (fun i => (OnBytes.Model.columnsOf (OnBytes.Model.piecesBelow Lp
            (OnBytes.Model.topBit + 1) 0).1 s L.JV).getD i 0) h.V :=
  K6Step.k6_tokens_claim Lp s L.JV h.V T hn (hd0_bounds hy).1 (hd0_bounds hy).2 zj z sR wx0 eH hOn
    win hV0 hwin hV hpos lv hl1 hl2

end Tokens

end FlashVerify.Lane.Head.K6Bounds
