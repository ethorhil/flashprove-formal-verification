import FlashVerify.Lane.Prox.K12Coins

/-!
# K12-COIN: the gadget "drawn stage coins = the decl block entries"

A K12 stage chunk includes `stageCheck`: equality of its drawn-coin cells with the declC cells at
the plan-fixed offsets of `K12Coins.Layout`. Kind (a), belongs to Prox.

* `cellEq N n a b`: generic assertion `xs[a q] = xs[b q]` for `q < n` on one cell vector
  (no count unrolled in a proof); soundness and completeness.
* `stageCheck L j N dOff cOff`: `cellEq` at stage `j`'s offsets: drawn cells from `dOff`, declC cells
  from `cOff` (the K12 block starts at `cOff + L.base`).
* `stage_of_check`: the check's spec gives `drawnAt L.ks (cellsOf xs dOff) j =
  stageAt L (cellsOf xs cOff) j` (drawn record = declared record).
-/

namespace FlashVerify.Lane.Prox.K12CoinCheck

open FlashVerify.E3
open FlashVerify.Lane.Prox.K12Coins

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## A generic cell-equality assertion -/

def cellEqMain (N n : Nat) (a b : Fin n → Fin N) (xs : Var (fields N) (F P)) :
    Circuit (F P) Unit :=
  Circuit.forEach (Vector.ofFn fun q : Fin n =>
    xs[(a q).val]'(a q).isLt - xs[(b q).val]'(b q).isLt) fun x => x === 0

instance cellEqElaborated (N n : Nat) (a b : Fin n → Fin N) :
    ElaboratedCircuit (F P) (fields N) unit (cellEqMain N n a b) := by
  elaborate_circuit

def CellEq (N n : Nat) (a b : Fin n → Fin N) (xs : Vector (F P) N) : Prop :=
  ∀ q : Fin n, xs[(a q).val]'(a q).isLt = xs[(b q).val]'(b q).isLt

theorem cellEq_soundness (N n : Nat) (a b : Fin n → Fin N) :
    FormalAssertion.Soundness (F P) (cellEqMain N n a b) (fun _ => True) (CellEq N n a b) := by
  circuit_proof_start [cellEqMain]
  intro q
  have h := h_holds q
  have ha := congrArg (fun xs : Vector (F P) N => xs[(a q).val]'(a q).isLt) h_input
  have hb := congrArg (fun xs : Vector (F P) N => xs[(b q).val]'(b q).isLt) h_input
  simp only [Vector.getElem_map] at ha hb
  rw [← ha, ← hb]
  simpa [circuit_norm, sub_eq_zero] using h

theorem cellEq_completeness (N n : Nat) (a b : Fin n → Fin N) :
    FormalAssertion.Completeness (F P) (cellEqMain N n a b) (fun _ => True) (CellEq N n a b) := by
  circuit_proof_start [cellEqMain]
  intro q
  have ha := congrArg (fun xs : Vector (F P) N => xs[(a q).val]'(a q).isLt) h_input
  have hb := congrArg (fun xs : Vector (F P) N => xs[(b q).val]'(b q).isLt) h_input
  simp only [Vector.getElem_map] at ha hb
  have hs := h_spec q
  simpa [circuit_norm, sub_eq_zero, ha, hb] using hs

def cellEq (N n : Nat) (a b : Fin n → Fin N) : FormalAssertion (F P) (fields N) where
  main := cellEqMain N n a b
  Spec := CellEq N n a b
  soundness := cellEq_soundness N n a b
  completeness := cellEq_completeness N n a b

/-! ## Stage `j`'s check at the plan-fixed offsets -/

/-- Cells of a vector from `off` on (0 past the end). -/
def cellsOf {N : Nat} (xs : Vector (F P) N) (off : Nat) : Nat → F P :=
  fun q => if h : off + q < N then xs[off + q] else 0

/-- Cells checked for stage `j`. -/
abbrev width (L : Layout) (j : Nat) : Nat := 3 * localW L.ks j

/-- Bounds: both ranges lie inside the chunk's cell vector. -/
structure Fits (L : Layout) (j N dOff cOff : Nat) : Prop where
  drawn : dOff + width L j ≤ N
  decl : cOff + (L.base + 3 * shift L.ks j + width L j) ≤ N

def drawnIdx (L : Layout) (j N dOff cOff : Nat) (hf : Fits L j N dOff cOff) :
    Fin (width L j) → Fin N :=
  fun q => ⟨dOff + q.val, by have := hf.drawn; have := q.isLt; omega⟩

def declIdx (L : Layout) (j N dOff cOff : Nat) (hf : Fits L j N dOff cOff) :
    Fin (width L j) → Fin N :=
  fun q => ⟨cOff + (L.base + 3 * shift L.ks j + q.val), by have := hf.decl; have := q.isLt; omega⟩

/-- **The stage coin check** (kind (a), Prox): drawn coin cells = declC cells at stage `j`'s
plan-fixed offsets. -/
def stageCheck (L : Layout) (j N dOff cOff : Nat) (hf : Fits L j N dOff cOff) :
    FormalAssertion (F P) (fields N) :=
  cellEq N (width L j) (drawnIdx L j N dOff cOff hf) (declIdx L j N dOff cOff hf)

/-- **Drawn record = declared record** from the check's spec. -/
theorem stage_of_check {L : Layout} {j N dOff cOff : Nat} (hf : Fits L j N dOff cOff)
    (xs : Vector (F P) N)
    (h : CellEq N (width L j) (drawnIdx L j N dOff cOff hf) (declIdx L j N dOff cOff hf) xs) :
    drawnAt L.ks (cellsOf xs dOff) j = stageAt L (cellsOf xs cOff) j := by
  apply drawn_eq_stageAt
  intro q hq
  have h1 := h ⟨q, hq⟩
  have hd : dOff + 3 * localW L.ks j ≤ N := hf.drawn
  have hc : cOff + (L.base + 3 * shift L.ks j + 3 * localW L.ks j) ≤ N := hf.decl
  unfold cellsOf
  rw [dif_pos (show dOff + q < N by omega),
    dif_pos (show cOff + (L.base + 3 * shift L.ks j + q) < N by omega)]
  exact h1

/-- The spec of `stageCheck` is `CellEq` (for chunk proofs that hold the sub-assertion's spec). -/
theorem stageCheck_spec (L : Layout) (j N dOff cOff : Nat) (hf : Fits L j N dOff cOff) :
    (stageCheck L j N dOff cOff hf).Spec =
      CellEq N (width L j) (drawnIdx L j N dOff cOff hf) (declIdx L j N dOff cOff hf) := rfl

end FlashVerify.Lane.Prox.K12CoinCheck
