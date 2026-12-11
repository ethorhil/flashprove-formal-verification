import FlashVerify.Lane.Enc.K2ChunkStep
import FlashVerify.Lane.Enc.K2ChunkLeaf

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-Cf, part 2: one opened column of the position step bound to its root

`colG`: a `K2ChunkStep.LeafG` for one opened column. The column's `W` words are the logged cells
`c[o + 2k]`, `c[o + 2k + 1]` (low, high limb) of the step's hint; the slot's position is the logged
cell `c[op]`. Its own cells (`ColH`): the position bits `b`, the path, the salt and the label's
index word. The configuration digest `cfg` and the leaf hash's start words `start` are constants
(public-file facts of the opened tree). The row

* runs `K2ChunkLeaf.LeafCol.circuit` on (cfg, the step's roots `R`, `b`, path, start, column, salt,
  index), so the leaf hash opens under `R` at the position `b` spells (`forestChannelP`);
* ties the index word to the bits: `idx.hi = 0`, `idx.lo = 2^a + Σ b_t 2^t`;
* ties the logged position cell to the bits: `c[op] = Σ b_t 2^t`.

`Bound` (**forward clause**): some leaf digest is the leaf hash of the logged column at the logged
position (`posN b`), it opens under `R` at that position (`ForestGTP`), and `c[op] = posN b`.
-/

namespace FlashVerify.Lane.Enc.K2ChunkLeafG

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Lane.Enc.K2ChunkStep
open FlashVerify.Lane.Enc.K2ChunkLeaf
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Merkle.GridRow (plE plF plN posN BitsN eval_plE plF_eq plN_lt)

/-- The idx word's value from the two ties. -/
theorem idx_value (a : ℕ) (ha : 2 ^ (a + 1) < P) (b : Vector (F P) a) (hb : BitsN b) (w : Word (F P))
    (hhi : w.hi = 0) (hlo : w.lo = ((2 ^ a : ℕ) : F P) + plF b a 0) : w.value = 2 ^ a + posN b := by
  have hlt : plN b a 0 < 2 ^ a := plN_lt hb a 0
  have e : w.lo = ((2 ^ a + posN b : ℕ) : F P) := by
    rw [hlo, plF_eq hb a 0]; push_cast; rfl
  unfold Word.value
  rw [hhi, e, ZMod.val_zero, ZMod.val_cast_of_lt]
  · simp
  · have : posN b < 2 ^ a := hlt
    have : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
    omega

theorem col_get {W : ℕ} (env : Environment (F P)) (v : Var (ProvableVector Word W) (F P))
    (ws : Vector (Word (F P)) W) (h : eval env v = ws) (i : Fin W) :
    ProvableStruct.eval env v[i.val] = ws[i.val] := by
  rw [← h, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]

theorem cells_get {n : ℕ} (env : Environment (F P)) (v : Vector (Expression (F P)) n) (c : Vector (F P) n)
    (h : Vector.map (Expression.eval env) v = c) (k : ℕ) (hk : k < n) :
    Expression.eval env v[k] = c[k] := by
  rw [← h, Vector.getElem_map]

theorem const_eval {n : ℕ} (env : Environment (F P)) (c : Vector (F P) n) :
    Vector.map (Expression.eval env) (Vector.map Expression.const c) = c := by
  rw [Vector.map_map]
  apply Vector.ext; intro i hi
  simp [circuit_norm]

/-- The column's words, read from the logged cells. -/
def colOf {α : Type} (W Lc o : ℕ) (ho : o + 2 * W ≤ Lc) (c : Vector α Lc) : Vector (Word α) W :=
  Vector.ofFn fun k : Fin W => ⟨c[o + 2 * k.val]'(by omega), c[o + 2 * k.val + 1]'(by omega)⟩

variable (sh : Fmt.Shape) (a T d W s8 : ℕ) (h4 : 4 ≤ Leaf.L W s8) (h64 : 8 * Leaf.L W s8 < 2 ^ 64)
  (Lc o op : ℕ) (ho : o + 2 * W ≤ Lc) (hop : op < Lc)
  (cfg : Vector (F P) 32) (start : Vector (Word (F P)) 4)

/-- The column's own cells are a whole `LeafCol.In` (tied to the step's cells by the row). -/
abbrev ColH := LeafCol.In a T d W s8

def main (x : Var (SH Lc T (ColH a T d W s8)) (F P)) : Circuit (F P) Unit := do
  LeafCol.circuit sh a T d W s8 h4 h64 x.lh
  assertEquals (M := ProvableVector (fields 32) T) x.lh.R x.R
  assertEquals (M := fields 32) x.lh.cfg (ProvableType.const cfg)
  assertEquals (M := ProvableVector Word 4) x.lh.leaf.start (ProvableType.const start)
  Circuit.forEach (Vector.ofFn fun k : Fin W =>
    x.lh.leaf.col[k.val].lo - x.c[o + 2 * k.val]'(by omega)) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin W =>
    x.lh.leaf.col[k.val].hi - x.c[o + 2 * k.val + 1]'(by omega)) assertZero
  assertZero x.lh.leaf.idx.hi
  assertZero (x.lh.leaf.idx.lo - (Expression.const ((2 ^ a : ℕ) : F P) + plE x.lh.b a 0))
  assertZero (x.c[op]'hop - plE x.lh.b a 0)

instance elaborated : ElaboratedCircuit (F P) (SH Lc T (ColH a T d W s8)) unit
    (main sh a T d W s8 h4 h64 Lc o op ho hop cfg start) := by
  elaborate_circuit

/-- The row's facts, as the circuit gives them. -/
def Raw (x : SH Lc T (ColH a T d W s8) (F P)) : Prop :=
  LeafCol.Spec sh a T d W s8 x.lh ∧ x.lh.R = x.R ∧ x.lh.cfg = cfg ∧ x.lh.leaf.start = start ∧
    (∀ k : Fin W, x.lh.leaf.col[k.val].lo = x.c[o + 2 * k.val]'(by omega)) ∧
    (∀ k : Fin W, x.lh.leaf.col[k.val].hi = x.c[o + 2 * k.val + 1]'(by omega)) ∧
    x.lh.leaf.idx.hi = 0 ∧ x.lh.leaf.idx.lo = ((2 ^ a : ℕ) : F P) + plF x.lh.b a 0 ∧
    x.c[op]'hop = plF x.lh.b a 0

/-- **The column's binding** (forward clause): some leaf digest is the leaf hash (at the constant
start) of the logged column `colOf c` at the logged position `posN b`, it opens under the step's
roots `R` at that position, and the logged position cell is `posN b`. -/
def Bound (x : SH Lc T (ColH a T d W s8) (F P)) : Prop :=
  ∃ lf : Vector (F P) 32,
    ForestGTP d ⟨⟨cfg, #v[x.lh.b], #v[lf], x.R⟩, #v[x.lh.path]⟩ ∧
    digestOf lf = Merkle.leafHash Fmt.formatHash sh (wordsBA (start.toList.map Word.toU)) (posN x.lh.b)
      ((colOf W Lc o ho x.c).toList.map Word.toU, wordsBA (x.lh.leaf.salt.toList.map Word.toU)) ∧
    x.c[op]'hop = (posN x.lh.b : F P)

/-- **Raw facts give the binding** (needs `2^(a+1) < P`). -/
theorem bound_of (ha : 2 ^ (a + 1) < P) (hsa : sh.a = a) (x : SH Lc T (ColH a T d W s8) (F P))
    (h : Raw sh a T d W s8 Lc o op ho hop cfg start x) :
    Bound sh a T d W s8 Lc o op ho hop cfg start x := by
  obtain ⟨⟨lf, hF, hL⟩, hR, hc, hs, hlo, hhi, hih, hil, hp⟩ := h
  have hb : BitsN x.lh.b := by
    obtain ⟨V, hV, -⟩ := hF
    exact hV.1 ⟨0, by omega⟩
  have hv := idx_value a ha x.lh.b hb x.lh.leaf.idx hih hil
  refine ⟨lf, ?_, ?_, ?_⟩
  · have e : (LeafCol.msg a T d W s8 x.lh lf) = ⟨⟨cfg, #v[x.lh.b], #v[lf], x.R⟩, #v[x.lh.path]⟩ := by
      unfold LeafCol.msg; rw [hR, hc]
    rw [← e]; exact hF
  · have ec : x.lh.leaf.col = colOf W Lc o ho x.c := by
      apply Vector.ext
      intro k hk
      simp only [colOf, Vector.getElem_ofFn]
      rw [← hlo ⟨k, hk⟩, ← hhi ⟨k, hk⟩]
    rw [hL (posN x.lh.b) (by rw [hsa]; exact hv), hs, ec]
  · rw [hp, plF_eq hb a 0]; rfl

/-- What the honest prover gives: the leaf circuit's duty and the ties. -/
def ProverReq (x : SH Lc T (ColH a T d W s8) (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) :
    Prop :=
  (LeafCol.circuit sh a T d W s8 h4 h64).ProverAssumptions x.lh data hint ∧
    x.lh.R = x.R ∧ x.lh.cfg = cfg ∧ x.lh.leaf.start = start ∧
    (∀ k : Fin W, x.lh.leaf.col[k.val].lo = x.c[o + 2 * k.val]'(by omega)) ∧
    (∀ k : Fin W, x.lh.leaf.col[k.val].hi = x.c[o + 2 * k.val + 1]'(by omega)) ∧
    x.lh.leaf.idx.hi = 0 ∧ x.lh.leaf.idx.lo = ((2 ^ a : ℕ) : F P) + plF x.lh.b a 0 ∧
    x.c[op]'hop = plF x.lh.b a 0

set_option maxHeartbeats 4000000 in
theorem soundness : GeneralFormalCircuit.Soundness (Input := SH Lc T (ColH a T d W s8)) (Output := unit)
    (F P) (main sh a T d W s8 h4 h64 Lc o op ho hop cfg start)
    (fun _ _ => True) (fun x _ _ => Raw sh a T d W s8 Lc o op ho hop cfg start x) := by
  circuit_proof_start [main, LeafCol.circuit]
  obtain ⟨hL, hR, hc, hs, hlo, hhi, hih, hil, hp⟩ := h_holds
  obtain ⟨ec, -, -, -, eb, -, -, ecol, -, -, -⟩ := h_input
  have gb : Expression.eval env (plE input_var_lh_b a 0) = plF input_lh_b a 0 := by
    rw [eval_plE, eb]
  refine ⟨hL, hR, ?_, hs, fun k => ?_, fun k => ?_, hih, ?_, ?_⟩
  · rw [hc, const_eval]
  · have h := hlo k
    rw [col_get env _ _ ecol k, cells_get env _ _ ec _ (by omega)] at h
    exact sub_eq_zero.1 h
  · have h := hhi k
    rw [col_get env _ _ ecol k, cells_get env _ _ ec _ (by omega)] at h
    exact sub_eq_zero.1 h
  · rw [gb] at hil; exact sub_eq_zero.1 hil
  · rw [cells_get env _ _ ec op hop, gb] at hp; exact sub_eq_zero.1 hp

set_option maxHeartbeats 4000000 in
theorem completeness : GeneralFormalCircuit.Completeness (Input := SH Lc T (ColH a T d W s8))
    (Output := unit) (F P) (main sh a T d W s8 h4 h64 Lc o op ho hop cfg start)
    (fun x dt ht => ProverReq sh a T d W s8 h4 h64 Lc o op ho hop cfg start x dt ht) (fun _ _ _ => True) := by
  circuit_proof_start [main, LeafCol.circuit, ProverReq]
  obtain ⟨hA, hR, hc, hs, hlo, hhi, hih, hil, hp⟩ := h_assumptions
  obtain ⟨ec, -, -, -, eb, -, -, ecol, -, -, -⟩ := h_input
  have gb : Expression.eval env.toEnvironment (plE input_var_lh_b a 0) = plF input_lh_b a 0 := by
    rw [eval_plE, eb]
  refine ⟨hA, hR, ?_, hs, fun k => ?_, fun k => ?_, hih, ?_, ?_⟩
  · rw [hc, const_eval]
  · rw [col_get env.toEnvironment _ _ ecol k, cells_get env.toEnvironment _ _ ec _ (by omega), hlo k, sub_self]
  · rw [col_get env.toEnvironment _ _ ecol k, cells_get env.toEnvironment _ _ ec _ (by omega), hhi k, sub_self]
  · rw [gb, hil, sub_self]
  · rw [cells_get env.toEnvironment _ _ ec op hop, gb, hp, sub_self]

/-- **One opened column's binding row** (sound for any cells; the honest prover's ties hold). -/
def circuit : GeneralFormalCircuit (F P) (SH Lc T (ColH a T d W s8)) unit where
  main := main sh a T d W s8 h4 h64 Lc o op ho hop cfg start
  elaborated := elaborated sh a T d W s8 h4 h64 Lc o op ho hop cfg start
  Spec x _ _ := Raw sh a T d W s8 Lc o op ho hop cfg start x
  ProverAssumptions x dt ht := ProverReq sh a T d W s8 h4 h64 Lc o op ho hop cfg start x dt ht
  ProverSpec _ _ _ := True
  soundness := soundness sh a T d W s8 h4 h64 Lc o op ho hop cfg start
  completeness := completeness sh a T d W s8 h4 h64 Lc o op ho hop cfg start

/-- **K2-Cf: the column's leaf-binding gadget** for the position step (`K2ChunkStep.LeafG`):
`Bound` is the leaf hash of the logged column at the logged position opening under the step's
roots. With `K2ChunkStep.step_binds`, a position row binds this column's leaf to the roots behind
the cut's `frH`. -/
def colG (ha : 2 ^ (a + 1) < P) (hsa : sh.a = a) : LeafG Lc T (ColH a T d W s8) where
  circuit := circuit sh a T d W s8 h4 h64 Lc o op ho hop cfg start
  assume _ _ := trivial
  Bound := Bound sh a T d W s8 Lc o op ho hop cfg start
  sound x _ _ h := bound_of sh a T d W s8 Lc o op ho hop cfg start ha hsa x h

end FlashVerify.Lane.Enc.K2ChunkLeafG
