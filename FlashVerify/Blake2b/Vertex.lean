import FlashVerify.Blake2b.Compress
import FlashVerify.Blake2b.Bytes
import Fmt.Rules7
import Fmt.Rules23Laws

/-!
# One Merkle vertex hash as a CLean circuit

Inputs: the configuration's digest `cfg` and the two children `l`, `r`, 32 byte cells each.
Output: 32 byte cells. The circuit regroups the cells into words (no constraints), xors the
salt and personalization words into `IV.h4..h7` (four `Xor64`), and runs one proved `Compress` on
the vertex block. Spec: the output bytes are FlashProve's `Fmt.formatHash 166 0 0 cfg (l ++ r)`.
-/

namespace FlashVerify.Vertex
open FlashVerify.G (toU)
open FlashVerify.Bytes
open FlashVerify.Compress (constU64)
open Run.Blake2b (IV compress)

set_option maxRecDepth 8000

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

structure Inputs (F : Type) where
  cfg : Vector F 32
  l : Vector F 32
  r : Vector F 32
deriving ProvableStruct

@[reducible] def Output := fields 32

/-- The 32 bytes of the first four words. -/
def outBytes {α : Type} (o : Vector (U64 α) 8) : Vector α 32 :=
  #v[o[0].x0, o[0].x1, o[0].x2, o[0].x3, o[0].x4, o[0].x5, o[0].x6, o[0].x7,
    o[1].x0, o[1].x1, o[1].x2, o[1].x3, o[1].x4, o[1].x5, o[1].x6, o[1].x7,
    o[2].x0, o[2].x1, o[2].x2, o[2].x3, o[2].x4, o[2].x5, o[2].x6, o[2].x7,
    o[3].x0, o[3].x1, o[3].x2, o[3].x3, o[3].x4, o[3].x5, o[3].x6, o[3].x7]

/-- The compression's inputs for a vertex, from the cells and the four salted words. -/
def cInputs (l r : Vector (Expression (F p)) 32) (h4 h5 h6 h7 : Var U64 (F p)) :
    Var Compress.Inputs (F p) :=
  { h := #v[constU64 H0, constU64 IV.h1, constU64 IV.h2, constU64 IV.h3, h4, h5, h6, h7]
    m := #v[constU64 166, constU64 0, wordAt l 0 (by norm_num), wordAt l 8 (by norm_num),
      wordAt l 16 (by norm_num), wordAt l 24 (by norm_num), wordAt r 0 (by norm_num),
      wordAt r 8 (by norm_num), wordAt r 16 (by norm_num), wordAt r 24 (by norm_num),
      constU64 0, constU64 0, constU64 0, constU64 0, constU64 0, constU64 0]
    t0 := constU64 80
    t1 := constU64 0
    f0 := constU64 ones
    f1 := constU64 0 }

def main (i : Var Inputs (F p)) : Circuit (F p) (Var Output (F p)) := do
  let h4 ← Xor64.circuit ⟨constU64 IV.h4, wordAt i.cfg 0 (by norm_num)⟩
  let h5 ← Xor64.circuit ⟨constU64 IV.h5, wordAt i.cfg 8 (by norm_num)⟩
  let h6 ← Xor64.circuit ⟨constU64 IV.h6, wordAt i.cfg 16 (by norm_num)⟩
  let h7 ← Xor64.circuit ⟨constU64 IV.h7, wordAt i.cfg 24 (by norm_num)⟩
  let o ← Compress.circuit (cInputs i.l i.r h4 h5 h6 h7)
  return outBytes o

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
@[reducible] instance elaborated : ElaboratedCircuit (F p) Inputs Output main := by
  elaborate_circuit_with {
    localLength _ := 32 + 13984
    channelsWithGuarantees := [bytes.channel.toRaw, byteXor.channel.toRaw]
    output input i0 := main input |>.output i0
  } using (by
    refine ⟨fun _ => by ac_rfl, fun _ _ => rfl, ?_⟩
    try simp only [circuit_norm]
    intro c hc
    simp only [List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_cons, List.not_mem_nil,
      or_false] at hc ⊢
    by_contra hne
    simp only [not_or] at hne
    simp only [hne.1, hne.2, or_self, or_false, false_or] at hc
    all_goals
      obtain ⟨_, ⟨_, rfl⟩, hl⟩ := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
      exact hne.1 hl)

def Assumptions (i : Inputs (F p)) : Prop := AllBytes i.cfg ∧ AllBytes i.l ∧ AllBytes i.r

def Spec (i : Inputs (F p)) (o : Output (F p)) : Prop :=
  AllBytes o ∧ toBA o = Fmt.formatHash 166 0 0 (toBA i.cfg) (toBA i.l ++ toBA i.r)

/-! ## Soundness on values -/

/-- The compression's inputs on values. -/
def cVals (l r : Vector (F p) 32) (h4 h5 h6 h7 : U64 (F p)) : Compress.Inputs (F p) :=
  { h := #v[U64.fromUInt64 H0, U64.fromUInt64 IV.h1, U64.fromUInt64 IV.h2, U64.fromUInt64 IV.h3,
      h4, h5, h6, h7]
    m := #v[U64.fromUInt64 166, U64.fromUInt64 0, wordAt l 0 (by norm_num), wordAt l 8 (by norm_num),
      wordAt l 16 (by norm_num), wordAt l 24 (by norm_num), wordAt r 0 (by norm_num),
      wordAt r 8 (by norm_num), wordAt r 16 (by norm_num), wordAt r 24 (by norm_num),
      U64.fromUInt64 0, U64.fromUInt64 0, U64.fromUInt64 0, U64.fromUInt64 0, U64.fromUInt64 0,
      U64.fromUInt64 0]
    t0 := U64.fromUInt64 80
    t1 := U64.fromUInt64 0
    f0 := U64.fromUInt64 ones
    f1 := U64.fromUInt64 0 }

omit p_large_enough in
theorem nI (w : UInt64) : (U64.fromUInt64 (p := p) w).Normalized := U64.fromUInt64_normalized w

open FlashVerify.Compress (toU_fromUInt64 xor_step allNorm16) in
/-- The sub-circuit specs, wired as in `main`, give `Spec`; and the wiring meets every
sub-circuit's assumptions. -/
theorem chain {c l r : Vector (F p) 32} (hc : AllBytes c) (hl : AllBytes l) (hr : AllBytes r)
    {h4 h5 h6 h7 : U64 (F p)} {o : Vector (U64 (F p)) 8}
    (q4 : Gadgets.Xor64.Assumptions ⟨U64.fromUInt64 IV.h4, wordAt c 0 (by norm_num)⟩ →
      Gadgets.Xor64.Spec ⟨U64.fromUInt64 IV.h4, wordAt c 0 (by norm_num)⟩ h4)
    (q5 : Gadgets.Xor64.Assumptions ⟨U64.fromUInt64 IV.h5, wordAt c 8 (by norm_num)⟩ →
      Gadgets.Xor64.Spec ⟨U64.fromUInt64 IV.h5, wordAt c 8 (by norm_num)⟩ h5)
    (q6 : Gadgets.Xor64.Assumptions ⟨U64.fromUInt64 IV.h6, wordAt c 16 (by norm_num)⟩ →
      Gadgets.Xor64.Spec ⟨U64.fromUInt64 IV.h6, wordAt c 16 (by norm_num)⟩ h6)
    (q7 : Gadgets.Xor64.Assumptions ⟨U64.fromUInt64 IV.h7, wordAt c 24 (by norm_num)⟩ →
      Gadgets.Xor64.Spec ⟨U64.fromUInt64 IV.h7, wordAt c 24 (by norm_num)⟩ h7) :
    Compress.Assumptions (cVals l r h4 h5 h6 h7) ∧
    (Compress.Spec (cVals l r h4 h5 h6 h7) o → Spec ⟨c, l, r⟩ (outBytes o)) := by
  obtain ⟨e4, n4⟩ := xor_step q4 (nI _) (wordAt_normalized hc 0 (by norm_num))
  obtain ⟨e5, n5⟩ := xor_step q5 (nI _) (wordAt_normalized hc 8 (by norm_num))
  obtain ⟨e6, n6⟩ := xor_step q6 (nI _) (wordAt_normalized hc 16 (by norm_num))
  obtain ⟨e7, n7⟩ := xor_step q7 (nI _) (wordAt_normalized hc 24 (by norm_num))
  refine ⟨⟨?_, ?_, nI _, nI _, nI _, nI _⟩, ?_⟩
  · intro j; fin_cases j
    all_goals first
      | exact nI _
      | assumption
  · exact allNorm16 (nI _) (nI _) (wordAt_normalized hl 0 (by norm_num))
      (wordAt_normalized hl 8 (by norm_num)) (wordAt_normalized hl 16 (by norm_num))
      (wordAt_normalized hl 24 (by norm_num)) (wordAt_normalized hr 0 (by norm_num))
      (wordAt_normalized hr 8 (by norm_num)) (wordAt_normalized hr 16 (by norm_num))
      (wordAt_normalized hr 24 (by norm_num)) (nI _) (nI _) (nI _) (nI _) (nI _) (nI _)
  · rintro ⟨hcv, ho⟩
    have hs : Compress.state (cVals l r h4 h5 h6 h7) = vState c := by
      simp only [Compress.state, cVals, vState, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, e4, e5, e6, e7, toU_fromUInt64]
    have hb : Compress.block (cVals l r h4 h5 h6 h7) = vBlock l r := by
      simp only [Compress.block, cVals, vBlock, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, toU_fromUInt64]
    rw [hs, hb] at hcv
    have hout : toBA (outBytes o) = (compress (vState c) (vBlock l r)).h.bytes 32 := by
      rw [← hcv]
      exact (bytes32_toBA (ho 0) (ho 1) (ho 2) (ho 3) _ _ _ _).symm
    refine ⟨?_, ?_⟩
    · obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := ho 0
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := ho 1
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := ho 2
      obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := ho 3
      intro j; fin_cases j <;> assumption
    · rw [hout, formatHash_vertex c l r hc hl hr]

/-! ## From variables to values -/

omit p_large_enough in
theorem eval_u64 (env : Environment (F p)) (x : Var U64 (F p)) :
    eval env x = ⟨x.x0.eval env, x.x1.eval env, x.x2.eval env, x.x3.eval env, x.x4.eval env,
      x.x5.eval env, x.x6.eval env, x.x7.eval env⟩ := by
  simp only [circuit_norm, explicit_provable_type]

omit p_large_enough in
theorem eval_wordAt (env : Environment (F p)) (v : Vector (Expression (F p)) 32) (k : ℕ)
    (hk : k + 8 ≤ 32) : eval env (wordAt v k hk) = wordAt (v.map (Expression.eval env)) k hk := by
  rw [eval_u64]; simp [wordAt]

omit p_large_enough in
theorem eval_outBytes (env : Environment (F p)) (o : Var (ProvableVector U64 8) (F p)) :
    (outBytes o).map (Expression.eval env) = outBytes (eval env o) := by
  rw [eval_vector]
  simp only [outBytes, Vector.getElem_map, circuit_norm, explicit_provable_type]

omit p_large_enough in
theorem eval_constU64 (env : Environment (F p)) (x : UInt64) :
    eval env (constU64 (p := p) x) = U64.fromUInt64 x := by
  simp only [constU64, ProvableType.eval_const]

theorem eval_cInputs (env : Environment (F p)) (l r : Vector (Expression (F p)) 32)
    (a b c d : Var U64 (F p)) :
    ProvableStruct.eval env (cInputs l r a b c d) =
      cVals (l.map (Expression.eval env)) (r.map (Expression.eval env)) (eval env a) (eval env b)
        (eval env c) (eval env d) := by
  simp only [cInputs, cVals, circuit_norm, Compress.eval_mk, constU64, ProvableType.eval_const,
    eval_wordAt]

theorem soundness : Soundness (F p) main Assumptions Spec := by
  circuit_proof_start [Compress.circuit, Xor64.circuit]
  obtain ⟨hc, hl, hr⟩ := h_assumptions
  obtain ⟨hic, hil, hir⟩ := h_input
  rw [eval_outBytes]
  simp only [eval_cInputs, constU64, ProvableType.eval_const, eval_wordAt, hic, hil, hir] at h_holds
  obtain ⟨q4, q5, q6, q7, C⟩ := h_holds
  obtain ⟨A, S⟩ := chain hc hl hr q4 q5 q6 q7
  exact S (C A)

theorem completeness : Completeness (F p) main Assumptions := by
  circuit_proof_start [Compress.circuit, Xor64.circuit]
  obtain ⟨hc, hl, hr⟩ := h_assumptions
  obtain ⟨hic, hil, hir⟩ := h_input
  simp only [eval_cInputs, constU64, ProvableType.eval_const, eval_wordAt, hic, hil, hir] at h_env ⊢
  obtain ⟨q4, q5, q6, q7, -⟩ := h_env
  exact ⟨⟨nI _, wordAt_normalized hc 0 (by norm_num)⟩, ⟨nI _, wordAt_normalized hc 8 (by norm_num)⟩,
    ⟨nI _, wordAt_normalized hc 16 (by norm_num)⟩, ⟨nI _, wordAt_normalized hc 24 (by norm_num)⟩,
    (chain (o := default) hc hl hr q4 q5 q6 q7).1⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- **The vertex circuit.** Constraints ⇒ the 32 output cells are bytes, and they are FlashProve's
`Fmt.formatHash 166 0 0 cfg (l ++ r)` of the input cells. -/
def circuit : FormalCircuit (F p) Inputs Output where
  main
  elaborated
  Assumptions
  Spec
  soundness
  completeness

/-! ## Against the verifier's hash: `vertexW` over the oracle -/

/-- A vertex's hash is in `formatHash`'s domain: number 166, tree 0, index 0, a 32-byte start
and 64 bytes. -/
theorem hDom_vertex (c l r : ByteArray) (hc : c.size = 32) (hl : l.size = 32) (hr : r.size = 32) :
    Fmt.hDom 166 0 0 c (l ++ r) = true := by
  simp [Fmt.hDom, Fmt.isNumber, Fmt.numbers, Fmt.treeBound, Fmt.hasTree, Fmt.idxOK, Fmt.hasStart,
    Fmt.leafOK, Fmt.isLeaf, hc, hl, hr, ByteArray.size_append]

omit [Fact p.Prime] p_large_enough in
/-- **The vertex circuit against FlashProve's verifier.** If the circuit's spec holds, its output
bytes are `Fmt.vertexW (HO Fmt.oracle) cfg l r`: the vertex hash as the verifier computes it, over
the realised oracle. -/
theorem spec_vertexW {i : Inputs (F p)} {o : Output (F p)} (h : Spec i o) :
    toBA o = Fmt.vertexW (m := Id) (Fmt.HO Fmt.oracle) (toBA i.cfg) (toBA i.l) (toBA i.r) := by
  unfold Fmt.vertexW
  rw [Fmt.HO_oracle _ _ _ _ _ (hDom_vertex _ _ _ (size_toBA _) (size_toBA _) (size_toBA _))]
  exact h.2

end FlashVerify.Vertex
