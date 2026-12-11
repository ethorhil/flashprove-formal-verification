import FlashVerify.Transcript.Positions
import OnBytes.Iop.Ground

/-!
# SW-1: the drawn positions of a switch and G34

`circuit k hk m`: from `m` limb words, `m` position cells, each through
`Transcript.Positions.circuit k hk` (one cell, 32 range bits). Spec: cell `i` is word `i` mod `2^k`.

* **G34** (`K2C/Kind.lean` `inRange`: every drawn position `< 2^logN`) holds BY CONSTRUCTION: the
  range check gives `y.val < 2^k` (`g34`); no further constraint.
* **`Positions.ofDraws logN drawn.poss`**: `drawn.poss = List.ofFn fun i => (r i).toNat % 2^logN`
  (`Draws.drawPoss_eq`), so the cells give the upstream value (`ofDraws_eq`). The layout carries the
  draws only: `all` (`listOfT`, sorted, each once) is a function of them, recomputed by the
  abstraction function, not a cell.
-/

namespace FlashVerify.Lane.Enc.Positions
open FlashVerify.Narrow
open FlashVerify.Draw (P P_eq)

abbrev Pos := FlashVerify.Transcript.Positions.circuit

@[circuit_norm] theorem pos_channelsWithRequirements (k : ℕ) (hk : k ≤ 32) :
    (Pos k hk).channelsWithRequirements = [] := rfl

@[circuit_norm] theorem ofFn_nil_flatten' (m : ℕ) :
    (List.ofFn fun (_ : Fin m) => ([] : List (RawChannel (F P)))).flatten = [] := by simp

theorem eval_at {m : ℕ} (env : Environment (F P)) (v : Var (ProvableVector Word m) (F P))
    (x : ProvableVector Word m (F P)) (h : eval env v = x) (i : Fin m) :
    ProvableStruct.eval env v[i.val] = x[i.val] := by
  rw [← h, eval_vector]; simp [ProvableStruct.eval_eq_eval]

def main (k : ℕ) (hk : k ≤ 32) (m : ℕ) (xs : Var (ProvableVector Word m) (F P)) :
    Circuit (F P) (Var (fields m) (F P)) :=
  Circuit.map xs fun x => Pos k hk x

instance elaborated (k : ℕ) (hk : k ≤ 32) (m : ℕ) :
    ElaboratedCircuit (F P) (ProvableVector Word m) (fields m) (main k hk m) := by
  elaborate_circuit

def Spec (k m : ℕ) (xs : ProvableVector Word m (F P)) (ys : fields m (F P)) : Prop :=
  ∀ i : Fin m, ys[i].val = (xs[i]).toU.toNat % 2 ^ k

theorem soundness (k : ℕ) (hk : k ≤ 32) (m : ℕ) :
    GeneralFormalCircuit.Soundness (Input := ProvableVector Word m) (Output := fields m) (F P)
      (main k hk m) (fun xs _ => ∀ i : Fin m, (xs[i]).Ok) (fun xs ys _ => Spec k m xs ys) := by
  circuit_proof_start [main, Pos, FlashVerify.Transcript.Positions.circuit,
    FlashVerify.Transcript.Positions.Spec]
  intro i
  have e := eval_at env input_var input h_input i
  have := h_holds i (by rw [e]; exact h_assumptions i)
  rw [e] at this; simpa [Vector.getElem_mapIdx] using this

theorem completeness (k : ℕ) (hk : k ≤ 32) (m : ℕ) :
    GeneralFormalCircuit.Completeness (Input := ProvableVector Word m) (Output := fields m) (F P)
      (main k hk m) (fun xs _ _ => ∀ i : Fin m, (xs[i]).Ok) (fun xs ys _ => Spec k m xs ys) := by
  circuit_proof_start [main, Pos, FlashVerify.Transcript.Positions.circuit,
    FlashVerify.Transcript.Positions.Spec]
  have e : ∀ i : Fin m, ProvableStruct.eval env.toEnvironment input_var[i.val] = input[i.val] := by
    intro i; exact eval_at _ input_var input h_input i
  exact ⟨fun i => by rw [e]; exact h_assumptions i,
    fun i => by
      have := (h_env i (by rw [e]; exact h_assumptions i)).2
      rw [e] at this; simpa [Vector.getElem_mapIdx] using this⟩

/-- **The switch's positions from limb words** (`k ≤ 32`): `m` cells, `32 m` range bits. -/
def circuit (k : ℕ) (hk : k ≤ 32) (m : ℕ) :
    GeneralFormalCircuit (F P) (ProvableVector Word m) (fields m) where
  main := main k hk m
  elaborated := elaborated k hk m
  Assumptions xs _ := ∀ i : Fin m, (xs[i]).Ok
  Spec xs ys _ := Spec k m xs ys
  ProverAssumptions xs _ _ := ∀ i : Fin m, (xs[i]).Ok
  ProverSpec xs ys _ := Spec k m xs ys
  soundness := soundness k hk m
  completeness := completeness k hk m

/-- The draws as numbers. -/
def drawsOf {m : ℕ} (ys : fields m (F P)) : List ℕ := List.ofFn fun i : Fin m => ys[i].val

/-- **G34**: every drawn position lies below `2^k` (`inRange`'s test on one round). -/
theorem g34 {k m : ℕ} {xs : ProvableVector Word m (F P)} {ys : fields m (F P)} (h : Spec k m xs ys) :
    (drawsOf ys).all (fun x => decide (x < 2 ^ k)) = true := by
  simp only [drawsOf, List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
  rintro x ⟨i, rfl⟩
  rw [h i]; exact Nat.mod_lt _ (Nat.two_pow_pos k)

/-- **`Positions.ofDraws`**: at words that are the round's row (`xs[i].toU = r i`), the cells give
upstream's positions of the drawn list `List.ofFn fun i => (r i).toNat % 2^k` (= `drawn.poss`,
`Draws.drawPoss_eq` at `c = 0`). -/
theorem ofDraws_eq {k m : ℕ} {xs : ProvableVector Word m (F P)} {ys : fields m (F P)}
    (h : Spec k m xs ys) (r : Fmt.Row) (hr : ∀ i : Fin m, (xs[i]).toU = r i) :
    OnBytes.Positions.ofDraws k (drawsOf ys) =
      OnBytes.Positions.ofDraws k (List.ofFn fun i : Fin m => (r i).toNat % 2 ^ k) := by
  congr 1
  simp only [drawsOf]
  congr 1; funext i; rw [h i, hr i]

end FlashVerify.Lane.Enc.Positions
