import FlashVerify.Narrow.FPull
import FlashVerify.Slice.Ensemble

/-!
# The narrow vertex row and its ensemble (docs/layout-narrow.md, Task C)

* `DWord.circuit`: one digest word (limbs) back to eight byte cells: witnessed, range-checked
  through `bytes`, and constrained to pack to the word's limbs.
* `NVertex.row` / `NVertex.component`: the narrow vertex row (demand mode on `vertex`). It
  range-checks `cfg, l, r` (96 byte pulls), XORs `IV.h4..h7` with the four `cfg` words (4 `xor64`
  pulls), pulls one `blake2b_f` fact (`FPull.circuit`) for the vertex compression (block
  `166, 0, l, r, 0…`, counter 80, final flag), turns the first four output words into the 32
  digest bytes `d` (`DWord`), and pushes `(cfg, l, r, d)` with the slice's guarantee `VertexOK`.
  Soundness via `NVertex.vchain` (`FOK` and the XOR facts give `Vertex.Spec`, using
  `formatHash_vertex` and `bytes32_toBA`); completeness for byte inputs.
* `NVertex.ensemble`: tables `[vertex, blake2b_f, blake2b_g, xor64, bytes, byte_xor]` (each
  puller before its pusher), the slice's verifier; `NVertex.ensemble_soundness`: every public
  tuple satisfies `VertexOK`, as `Slice.soundness` (so `Slice.sliceSpec_vertexW` applies).
-/

namespace FlashVerify.Narrow
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)
open Witgen
open FlashVerify.Bytes
open Run.Blake2b (State ChainingValue MessageBlock IV compress)
open GPull (splitV)

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
set_option linter.unusedSectionVars false

/-! ## One digest word back to bytes -/

namespace DWord

/-- Byte `k` of a u64 witness value. -/
def byteE (x : U64Expr (F p)) (k : ℕ) : FExpr (F p) := ((x / (256 ^ k : ℕ)) % (256 : ℕ)).toField

/-- The eight bytes of a limb word, as witness expressions. -/
def bytesE (w : Word (Expression (F p))) : U64 (FExpr (F p)) :=
  ⟨byteE (GPull.wordU w) 0, byteE (GPull.wordU w) 1, byteE (GPull.wordU w) 2,
    byteE (GPull.wordU w) 3, byteE (GPull.wordU w) 4, byteE (GPull.wordU w) 5,
    byteE (GPull.wordU w) 6, byteE (GPull.wordU w) 7⟩

def main (w : Var Word (F p)) : Circuit (F p) (Var U64 (F p)) := do
  let d ← witness (bytesE w)
  checkNormalized d
  assertZero (lo d - w.lo)
  assertZero (hi d - w.hi)
  return d

instance elaborated : ElaboratedCircuit (F p) Word U64 main := by
  elaborate_circuit

def Spec (w : Word (F p)) (d : U64 (F p)) : Prop := d.Normalized ∧ packV d = w

omit p_large_enough in
/-- Two `Ok` words with the same `UInt64` are equal. -/
theorem word_eq {w w' : Word (F p)} (h : w.Ok) (h' : w'.Ok) (e : w.toU = w'.toU) : w = w' := by
  obtain ⟨hl, hh⟩ := h
  obtain ⟨hl', hh'⟩ := h'
  have hv : w.value = w'.value := by
    have := congrArg UInt64.toNat e
    simp only [Word.toU, UInt64.toNat_ofNat'] at this
    unfold Word.value at this ⊢
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  unfold Word.value at hv
  have e1 : w.lo.val = w'.lo.val := by omega
  have e2 : w.hi.val = w'.hi.val := by omega
  cases w; cases w'
  simp only [Word.mk.injEq]
  exact ⟨ZMod.val_injective _ e1, ZMod.val_injective _ e2⟩

theorem eval_lo (env : Environment (F p)) (w : U64 (Expression (F p))) :
    Expression.eval env (lo w) = (packV (eval env w)).lo := by
  rw [← eval_pack]; simp only [pack, circuit_norm, explicit_provable_type]

theorem eval_hi (env : Environment (F p)) (w : U64 (Expression (F p))) :
    Expression.eval env (hi w) = (packV (eval env w)).hi := by
  rw [← eval_pack]; simp only [pack, circuit_norm, explicit_provable_type]

omit p_large_enough p_32 in
theorem byte_eval (x : UInt64) (k : ℕ) (hk : k < 8) :
    (FiniteField.fromNat ((x / UInt64.ofNat (256 ^ k)) % UInt64.ofNat 256).toNat : F p) =
      ((x.toNat / 256 ^ k % 256 : ℕ) : F p) := by
  have e : (UInt64.ofNat (256 ^ k)).toNat = 256 ^ k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have : 256 ^ k ≤ 256 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (256 : ℕ) ^ 7 < 2 ^ 64 := by norm_num
    omega
  rw [UInt64.toNat_mod, UInt64.toNat_div, e]
  rfl

omit p_large_enough in
theorem eval_bytesE (env : ProverEnvironment (F p)) (w : Word (Expression (F p))) :
    Witgen.eval { env := env } (bytesE w) = U64.fromUInt64 (GPull.wE env.toEnvironment w) := by
  have h : ∀ k (hk : k < 8), FExpr.eval { env := env } (byteE (GPull.wordU w) k) =
      (((GPull.wE env.toEnvironment w).toNat / 256 ^ k % 256 : ℕ) : F p) := fun k hk =>
    byte_eval (GPull.wE env.toEnvironment w) k hk
  simp only [bytesE, circuit_norm, explicit_provable_type]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  simp only [U64.fromUInt64, U64.decomposeNat, UInt64.toFin_val, pow_zero, pow_one, Nat.div_one]

theorem soundness : GeneralFormalCircuit.Soundness (F p) main (fun _ _ => True)
    (fun w d _ => Spec w d) := by
  circuit_proof_start [main, Spec, checkNormalized]
  obtain ⟨e0, e1⟩ := h_input
  obtain ⟨hn, hl, hh⟩ := h_holds
  rw [eval_lo] at hl
  rw [eval_hi] at hh
  refine ⟨hn, ?_⟩
  have a := sub_eq_zero.mp hl
  have b := sub_eq_zero.mp hh
  rw [← a, ← b]

theorem completeness : GeneralFormalCircuit.Completeness (F p) main (fun w _ _ => w.Ok)
    (fun w d _ => Spec w d) := by
  circuit_proof_start [main, Spec, checkNormalized]
  obtain ⟨e0, e1⟩ := h_input
  rw [eval_bytesE] at h_env
  have hw : GPull.wE env.toEnvironment ⟨input_var_lo, input_var_hi⟩ =
      (⟨input_lo, input_hi⟩ : Word (F p)).toU := by
    rw [GPull.wE_eq _ _ (by rw [GPull.eval_wordE]; simp only [e0, e1]; exact h_assumptions),
      GPull.eval_wordE]
    simp only [e0, e1]
  rw [hw] at h_env
  have hn := U64.fromUInt64_normalized (p := p) (⟨input_lo, input_hi⟩ : Word (F p)).toU
  have key : packV (U64.fromUInt64 (⟨input_lo, input_hi⟩ : Word (F p)).toU) = ⟨input_lo, input_hi⟩ :=
    word_eq (packV_ok hn).1 h_assumptions (by rw [(packV_ok hn).2]; exact toU_virt _)
  rw [eval_lo, eval_hi, h_env, key]
  exact ⟨⟨hn, sub_self _, sub_self _⟩, hn, rfl⟩

def circuit : GeneralFormalCircuit (F p) Word U64 where
  main := main
  elaborated := elaborated
  Spec w d _ := Spec w d
  ProverAssumptions w _ _ := w.Ok
  ProverSpec w d _ := Spec w d
  soundness := soundness
  completeness := completeness

end DWord

/-! ## The narrow vertex row -/

namespace NVertex
open Slice (VertexOK vertexChannel)

structure Row (F : Type) where
  cfg : Vector F 32
  l : Vector F 32
  r : Vector F 32
  mult : F
deriving ProvableStruct

/-- Eight bytes of a vector as a limb word (linear forms). -/
def wAt (v : Vector (Expression (F p)) 32) (k : ℕ) (hk : k + 8 ≤ 32) : Word (Expression (F p)) :=
  pack (wordAt v k hk)

/-- The vertex compression's inputs: chaining value `H0, IV1..IV3, h4..h7`, block
`166, 0, l, r, 0…`, counter 80, final flag. -/
def fIn (l r : Vector (Expression (F p)) 32) (h4 h5 h6 h7 : Word (Expression (F p))) :
    Var FPull.Inputs (F p) :=
  ⟨#v[constW H0, constW IV.h1, constW IV.h2, constW IV.h3, h4, h5, h6, h7],
    #v[constW 166, constW 0, wAt l 0 (by norm_num), wAt l 8 (by norm_num), wAt l 16 (by norm_num), wAt l 24 (by norm_num), wAt r 0 (by norm_num), wAt r 8 (by norm_num), wAt r 16 (by norm_num), wAt r 24 (by norm_num), constW 0, constW 0, constW 0, constW 0, constW 0, constW 0],
    constW 80, constW 0, constW ones, constW 0⟩

/-- The 32 digest bytes: the first four words' bytes. -/
def dBytes {α : Type} (a b c d : U64 α) : Vector α 32 :=
  #v[a.x0, a.x1, a.x2, a.x3, a.x4, a.x5, a.x6, a.x7, b.x0, b.x1, b.x2, b.x3, b.x4, b.x5, b.x6, b.x7, c.x0, c.x1, c.x2, c.x3, c.x4, c.x5, c.x6, c.x7, d.x0, d.x1, d.x2, d.x3, d.x4, d.x5, d.x6, d.x7]

def main (i : Var Row (F p)) : Circuit (F p) Unit := do
  Circuit.forEach i.cfg fun x => bytes.channel.pull x
  Circuit.forEach i.l fun x => bytes.channel.pull x
  Circuit.forEach i.r fun x => bytes.channel.pull x
  let h4 ← XPull.circuit ⟨constW IV.h4, wAt i.cfg 0 (by norm_num)⟩
  let h5 ← XPull.circuit ⟨constW IV.h5, wAt i.cfg 8 (by norm_num)⟩
  let h6 ← XPull.circuit ⟨constW IV.h6, wAt i.cfg 16 (by norm_num)⟩
  let h7 ← XPull.circuit ⟨constW IV.h7, wAt i.cfg 24 (by norm_num)⟩
  let o ← FPull.circuit (fIn i.l i.r h4 h5 h6 h7)
  let d0 ← DWord.circuit (o.get 0)
  let d1 ← DWord.circuit (o.get 1)
  let d2 ← DWord.circuit (o.get 2)
  let d3 ← DWord.circuit (o.get 3)
  vertexChannel.emit i.mult ⟨i.cfg, i.l, i.r, dBytes d0 d1 d2 d3⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
instance elaborated : ElaboratedCircuit (F p) Row unit main := by
  elaborate_circuit

/-- `fIn` on values. -/
def fInV (l r : Vector (F p) 32) (h4 h5 h6 h7 : Word (F p)) : FPull.Inputs (F p) :=
  ⟨#v[splitV H0, splitV IV.h1, splitV IV.h2, splitV IV.h3, h4, h5, h6, h7],
    #v[splitV 166, splitV 0, packV (wordAt l 0 (by norm_num)), packV (wordAt l 8 (by norm_num)), packV (wordAt l 16 (by norm_num)), packV (wordAt l 24 (by norm_num)), packV (wordAt r 0 (by norm_num)), packV (wordAt r 8 (by norm_num)), packV (wordAt r 16 (by norm_num)), packV (wordAt r 24 (by norm_num)), splitV 0, splitV 0, splitV 0, splitV 0, splitV 0, splitV 0],
    splitV 80, splitV 0, splitV ones, splitV 0⟩

theorem eval_wAt (env : Environment (F p)) (v : Vector (Expression (F p)) 32) (k : ℕ)
    (hk : k + 8 ≤ 32) :
    ProvableStruct.eval env (wAt v k hk) = packV (wordAt (v.map (Expression.eval env)) k hk) := by
  rw [wAt, eval_pack, Vertex.eval_wordAt]

theorem eval_fIn (env : Environment (F p)) (l r : Vector (Expression (F p)) 32)
    (a b c d : Word (Expression (F p))) :
    ProvableStruct.eval env (fIn l r a b c d) = fInV (l.map (Expression.eval env))
      (r.map (Expression.eval env)) (ProvableStruct.eval env a) (ProvableStruct.eval env b)
      (ProvableStruct.eval env c) (ProvableStruct.eval env d) := by
  simp only [fIn, fInV, ← eval_wAt]
  simp only [circuit_norm, Compress.eval_mk, explicit_provable_type]
  simp only [peval_constW, and_self]

omit p_large_enough p_32 in
theorem peval_get {n : ℕ} (env : Environment (F p)) (v : Vector (Word (Expression (F p))) n)
    (k : Fin n) : ProvableStruct.eval env (v.get k) = (Eval.eval env v)[k.val] :=
  get_peval env rfl k

omit p_large_enough p_32 in
theorem peval_varW (env : Environment (F p)) (i j : ℕ) :
    ProvableStruct.eval env ({ lo := var ⟨i⟩, hi := var ⟨j⟩ } : Word (Expression (F p))) =
      ⟨env.get i, env.get j⟩ := by
  rw [← ProvableStruct.eval_eq_eval, eval_varW]

omit p_large_enough p_32 in
theorem map_dBytes (env : Environment (F p)) (a b c d : U64 (Expression (F p))) :
    (dBytes a b c d).map (Expression.eval env) =
      dBytes (eval env a) (eval env b) (eval env c) (eval env d) := by
  simp only [dBytes, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil, circuit_norm,
    explicit_provable_type]

/-- The row's facts on values give the `vertex` guarantee. -/
theorem vchain {c l r : Vector (F p) 32} (hc : AllBytes c) (hl : AllBytes l) (hr : AllBytes r)
    {h4 h5 h6 h7 : Word (F p)} {o : Vector (Word (F p)) 8} {d0 d1 d2 d3 : U64 (F p)}
    (q4 : XOK ⟨splitV IV.h4, packV (wordAt c 0 (by norm_num)), h4⟩)
    (q5 : XOK ⟨splitV IV.h5, packV (wordAt c 8 (by norm_num)), h5⟩)
    (q6 : XOK ⟨splitV IV.h6, packV (wordAt c 16 (by norm_num)), h6⟩)
    (q7 : XOK ⟨splitV IV.h7, packV (wordAt c 24 (by norm_num)), h7⟩)
    (hF : FOK (FPull.msg (fInV l r h4 h5 h6 h7) o))
    (D0 : DWord.Spec o[0] d0) (D1 : DWord.Spec o[1] d1) (D2 : DWord.Spec o[2] d2)
    (D3 : DWord.Spec o[3] d3) :
    VertexOK ⟨c, l, r, dBytes d0 d1 d2 d3⟩ := by
  obtain ⟨-, -, -, -, -, -, -, E⟩ := hF
  have pw : ∀ (v : Vector (F p) 32) (hv : AllBytes v) (k : ℕ) (hk : k + 8 ≤ 32),
      (packV (wordAt v k hk)).toU = G.toU (wordAt v k hk) :=
    fun v hv k hk => (packV_ok (wordAt_normalized hv k hk)).2
  have e4 : h4.toU = IV.h4 ^^^ G.toU (wordAt c 0 (by norm_num)) := by
    rw [q4.2.2.2, iv_toU, pw c hc]
  have e5 : h5.toU = IV.h5 ^^^ G.toU (wordAt c 8 (by norm_num)) := by
    rw [q5.2.2.2, iv_toU, pw c hc]
  have e6 : h6.toU = IV.h6 ^^^ G.toU (wordAt c 16 (by norm_num)) := by
    rw [q6.2.2.2, iv_toU, pw c hc]
  have e7 : h7.toU = IV.h7 ^^^ G.toU (wordAt c 24 (by norm_num)) := by
    rw [q7.2.2.2, iv_toU, pw c hc]
  have hs : stateW (FPull.msg (fInV l r h4 h5 h6 h7) o) = vState c := by
    simp only [stateW, FPull.msg, fInV, vState, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, iv_toU, e4, e5, e6, e7]
  have hb : blockW (FPull.msg (fInV l r h4 h5 h6 h7) o) = vBlock l r := by
    simp only [blockW, FPull.msg, fInV, vBlock, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, iv_toU, pw l hl, pw r hr]
  rw [hs, hb] at E
  have t : ∀ (k : ℕ) (hk : k < 8) (d : U64 (F p)), DWord.Spec o[k] d → o[k].toU = G.toU d :=
    fun k hk d hd => by rw [← hd.2, (packV_ok hd.1).2]
  have n0 := D0.1
  have n1 := D1.1
  have n2 := D2.1
  have n3 := D3.1
  refine ⟨hc, hl, hr, ?_, ?_⟩
  · obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := n0
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := n1
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := n2
    obtain ⟨d0', d1', d2', d3', d4, d5, d6, d7⟩ := n3
    intro j; fin_cases j <;> assumption
  · show toBA (dBytes d0 d1 d2 d3) = _
    rw [formatHash_vertex c l r hc hl hr, ← E]
    simp only [cvW, FPull.msg, t 0 (by omega) d0 D0, t 1 (by omega) d1 D1, t 2 (by omega) d2 D2,
      t 3 (by omega) d3 D3]
    exact (bytes32_toBA n0 n1 n2 n3 _ _ _ _).symm

theorem soundness : GeneralFormalCircuit.Soundness (Input := Row) (Output := unit) (F p) main
    (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, XPull.circuit, XPull.Spec, FPull.circuit, FPull.Spec, DWord.circuit,
    bytes, vertexChannel]
  obtain ⟨hic, hil, hir, -⟩ := h_input
  obtain ⟨bc, bl, br, q4, q5, q6, q7, hF, D0, D1, D2, D3⟩ := h_holds
  have hc := (Slice.allBytes_iff hic).2 bc
  have hl := (Slice.allBytes_iff hil).2 bl
  have hr := (Slice.allBytes_iff hir).2 br
  simp only [peval_constW, eval_wAt, eval_fIn, peval_varW, peval_get, hic, hil, hir, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod] at q4 q5 q6 q7 hF D0 D1 D2 D3
  rw [map_dBytes]
  intro _
  exact vchain hc hl hr q4 q5 q6 q7 hF D0 D1 D2 D3

theorem fInV_ok {l r : Vector (F p) 32} (hl : AllBytes l) (hr : AllBytes r)
    {h4 h5 h6 h7 : Word (F p)} (k4 : h4.Ok) (k5 : h5.Ok) (k6 : h6.Ok) (k7 : h7.Ok) :
    FPull.Assumptions (fInV l r h4 h5 h6 h7) := by
  have s : ∀ c : UInt64, (splitV (p := p) c).Ok := fun c => (GPull.splitV_ok c).1
  have w : ∀ (v : Vector (F p) 32) (hv : AllBytes v) (k : ℕ) (hk : k + 8 ≤ 32),
      (packV (wordAt v k hk)).Ok := fun v hv k hk => (packV_ok (wordAt_normalized hv k hk)).1
  refine ⟨?_, ?_, s _, s _, s _, s _⟩
  · intro j
    fin_cases j
    all_goals simp only [fInV, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
    all_goals first | exact s _ | assumption
  · intro j
    fin_cases j
    all_goals simp only [fInV, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
    all_goals first | exact s _ | exact w _ hl _ _ | exact w _ hr _ _

theorem completeness : GeneralFormalCircuit.Completeness (Input := Row) (Output := unit) (F p) main
    (fun i _ _ => AllBytes i.cfg ∧ AllBytes i.l ∧ AllBytes i.r) (fun _ _ _ => True) := by
  circuit_proof_start [main, XPull.circuit, XPull.Spec, FPull.circuit, FPull.Spec,
    FPull.Assumptions, DWord.circuit, bytes, vertexChannel]
  have hE := h_env
  obtain ⟨hic, hil, hir, -⟩ := h_input
  obtain ⟨hc, hl, hr⟩ := h_assumptions
  simp only [peval_constW, eval_wAt, eval_fIn, peval_varW, peval_get, hic, hil, hir, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hE ⊢
  obtain ⟨-, -, f4, f5, f6, f7, fF, -⟩ := hE
  have s : ∀ c : UInt64, (splitV (p := p) c).Ok := fun c => (GPull.splitV_ok c).1
  have w : ∀ (v : Vector (F p) 32) (hv : AllBytes v) (k : ℕ) (hk : k + 8 ≤ 32),
      (packV (wordAt v k hk)).Ok := fun v hv k hk => (packV_ok (wordAt_normalized hv k hk)).1
  have q4 := f4 ⟨s _, w _ hc _ _⟩
  have q5 := f5 ⟨s _, w _ hc _ _⟩
  have q6 := f6 ⟨s _, w _ hc _ _⟩
  have q7 := f7 ⟨s _, w _ hc _ _⟩
  have A := fInV_ok hl hr q4.2.2.1 q5.2.2.1 q6.2.2.1 q7.2.2.1
  have hF := fF A
  exact ⟨(Slice.allBytes_iff hic).1 hc, (Slice.allBytes_iff hil).1 hl, (Slice.allBytes_iff hir).1 hr,
    ⟨s _, w _ hc _ _⟩, ⟨s _, w _ hc _ _⟩, ⟨s _, w _ hc _ _⟩, ⟨s _, w _ hc _ _⟩, A,
    hF.2.2.2.2.2.2.1 ⟨0, by omega⟩, hF.2.2.2.2.2.2.1 ⟨1, by omega⟩,
    hF.2.2.2.2.2.2.1 ⟨2, by omega⟩, hF.2.2.2.2.2.2.1 ⟨3, by omega⟩⟩

/-- The narrow vertex row: range checks, 4 `xor64` pulls, one `blake2b_f` pull, the digest
bytes, and the push of `(cfg, l, r, d)` with `VertexOK`. -/
def row : GeneralFormalCircuit (F p) Row unit where
  name := "vertex"
  main := main
  elaborated := elaborated
  ProverAssumptions i _ _ := AllBytes i.cfg ∧ AllBytes i.l ∧ AllBytes i.r
  Spec _ _ _ := True
  channelsWithRequirements := [vertexChannel.toRaw]
  soundness := soundness
  completeness := completeness

/-- A row's input cells, from the message it answers. -/
def rowInputOf (msg : Var Slice.Msg (F p)) : Row (Cell (F p)) :=
  ⟨msg.cfg.map Slice.cell, msg.l.map Slice.cell, msg.r.map Slice.cell, .multiplicity⟩

/-- One narrow vertex row per distinct tuple the verifier pulls. -/
def component : Component (F p) where
  circuit := row
  generation := .demand {
    trigger := .pull
    channel := vertexChannel
    input msg := pure (rowInputOf msg)
  }

/-! ## Channels of each table -/

theorem row_guar (c : RawChannel (F p)) (h : c ∈ (row (p := p)).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [row, elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left] at h
  aesop

theorem fRow_guar (c : RawChannel (F p)) (h : c ∈ (fRow (p := p)).channelsWithGuarantees) :
    c = xChannel.toRaw ∨ c = gChannel.toRaw := by
  revert h
  simp only [fRow, fRowElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left] at h
  aesop

theorem gRow_guar (c : RawChannel (F p)) (h : c ∈ (Narrow.row (p := p)).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = byteXor.channel.toRaw := by
  revert h
  simp only [Narrow.row, rowElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left, List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem xRow_guar (c : RawChannel (F p)) (h : c ∈ (xRow (p := p)).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = byteXor.channel.toRaw := by
  revert h
  simp only [xRow, xRowElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left] at h
  aesop

/-! ## The narrow ensemble -/

/-- Tables: the narrow vertex row, the `blake2b_f`, `blake2b_g` and `xor64` chips, and the
`bytes` and `byte_xor` lookups (each table that pulls a channel comes before its pusher). The
verifier pulls the `n` public tuples from `vertex`, as in the vertex slice. -/
def ensemble (n : ℕ) : Ensemble (F p) (Slice.Public n) where
  tables := [component, fComponent, gComponent, xComponent, bytes.component, byteXor.component]
  unique_names := by
    simp [circuit_norm, component, row, fComponent, fRow, gComponent, Narrow.row, xComponent, xRow,
      bytes, byteXor]
  channels := [vertexChannel.toRaw, fChannel.toRaw, gChannel.toRaw, xChannel.toRaw,
    bytes.channel.toRaw, byteXor.channel.toRaw]
  unique_channel_names := by
    simp [circuit_norm, vertexChannel, fChannel, gChannel, xChannel, bytes, byteXor]
  verifier := Slice.verifier n
  tables_channels := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases row_guar c hc with rfl | rfl | rfl <;> simp
      · have hc' : c ∈ [vertexChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases fRow_guar c hc with rfl | rfl <;> simp
      · have hc' : c ∈ [fChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases gRow_guar c hc with rfl | rfl <;> simp
      · have hc' : c ∈ [gChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases xRow_guar c hc with rfl | rfl <;> simp
      · have hc' : c ∈ [xChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · simp [circuit_norm]
    · simp [circuit_norm]
  verifier_channels := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [Slice.pullAll_guarantees _ _ hc]; simp
    · have hc' : c ∈ (Slice.pullAll (varFromOffset (F := F p) (Slice.Public n) 0).toList).operations.channelsWithRequirements := hc
      rw [Slice.pullAll_requirements] at hc'; simp at hc'

theorem R0 (n : ℕ) (h : 0 < (ensemble (p := p) n).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble (p := p) n).tables[0]'h) =
      [vertexChannel.toRaw] := rfl
theorem R1 (n : ℕ) (h : 1 < (ensemble (p := p) n).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble (p := p) n).tables[1]'h) =
      [fChannel.toRaw] := rfl
theorem R2 (n : ℕ) (h : 2 < (ensemble (p := p) n).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble (p := p) n).tables[2]'h) =
      [gChannel.toRaw] := rfl
theorem R3 (n : ℕ) (h : 3 < (ensemble (p := p) n).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble (p := p) n).tables[3]'h) =
      [xChannel.toRaw] := rfl

/-- **Ensemble soundness.** For any balance check: if a witness for the public tuples satisfies
all table constraints and balances every channel, every public tuple is a correct vertex hash
(`VertexOK`: FlashProve's `Fmt.formatHash 166 0 0 cfg (l ++ r)`). -/
theorem ensemble_soundness (n : ℕ) (balance : Balance (F p)) :
    (ensemble n).Soundness balance (fun _ _ => True) (Slice.SliceSpec n) := by
  apply Ensemble.soundness_of_tableSoundness_and_specConsistency
  · apply Ensemble.tableSoundness_of_soundChannels
    refine ⟨[vertexChannel.toRaw, fChannel.toRaw, gChannel.toRaw, xChannel.toRaw,
      bytes.channel.toRaw, byteXor.channel.toRaw], List.Subset.refl _, ?_, ?_, ?_⟩
    · rw [Ensemble.channelsWithGuarantees_subset_iff]
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [Slice.pullAll_guarantees _ _ hc]; simp
      · intro t ht
        simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · intro c hc; rcases row_guar c hc with rfl | rfl | rfl <;> simp
        · intro c hc; rcases fRow_guar c hc with rfl | rfl <;> simp
        · intro c hc; rcases gRow_guar c hc with rfl | rfl <;> simp
        · intro c hc; rcases xRow_guar c hc with rfl | rfl <;> simp
        · simp [circuit_norm]
        · simp [circuit_norm]
    · intro c hc
      have noReq : c ∉ (Slice.verifier (p := p) n).channelsWithRequirements := fun h => by
        have h' : c ∈ (Slice.pullAll (varFromOffset (F := F p) (Slice.Public n) 0).toList).operations.channelsWithRequirements := h
        rw [Slice.pullAll_requirements] at h'; simp at h'
      refine ⟨Or.inr noReq, ?_, Or.inr ?_⟩
      · intro i hi j hj hg hr
        simp only [ensemble, List.length_cons, List.length_nil] at hi hj
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | omega
          | (simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hg
             simp [circuit_norm] at hg
             done)
          | (simp only [R0, R1, R2, R3, List.mem_cons, List.not_mem_nil, or_false] at hr
             simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hg
             subst hr
             first
               | (rcases row_guar _ hg with h | h | h)
               | (rcases fRow_guar _ hg with h | h)
               | (rcases gRow_guar _ hg with h | h)
               | (rcases xRow_guar _ hg with h | h)
             all_goals
               have := congrArg RawChannel.name h
               simp [Channel.toRaw, Lookup.channel, vertexChannel, fChannel, gChannel, xChannel,
                 bytes, byteXor] at this)
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact noReq
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · intro _ _ _ t ht input data
    simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro witness h
    have hv := h.1
    simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hv
    exact hv

end NVertex

end FlashVerify.Narrow
