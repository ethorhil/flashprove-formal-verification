import FlashVerify.Blake2b.GBridge

/-!
# One BLAKE2b round, proved equal to FlashProve's `Run.Blake2b.ROUND`

Eight `G.circuit` calls wired exactly as `ROUND` in Run/Blake2b/Compress.lean: four columns, then
four diagonals. The message words come in the round's schedule order (`s[k]` is `ROUND`'s `sk`).
-/

namespace FlashVerify.Round
open FlashVerify.G (toU)
open Run.Blake2b (WorkVector ROUND)

-- Eight G calls (1,152 cells) exceed the default recursion depth of CLean's proof automation.
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

structure Inputs (F : Type) where
  v : Vector (U64 F) 16
  s : Vector (U64 F) 16
deriving ProvableStruct

@[reducible] def Output := ProvableVector U64 16

def main (i : Var Inputs (F p)) : Circuit (F p) (Var Output (F p)) := do
  let v := i.v
  let s := i.s
  let g0 ← G.circuit ⟨s[0], s[1], v[0], v[4], v[8], v[12]⟩
  let g1 ← G.circuit ⟨s[2], s[3], v[1], v[5], v[9], v[13]⟩
  let g2 ← G.circuit ⟨s[4], s[5], v[2], v[6], v[10], v[14]⟩
  let g3 ← G.circuit ⟨s[6], s[7], v[3], v[7], v[11], v[15]⟩
  let g4 ← G.circuit ⟨s[8], s[9], g0.a, g1.b, g2.c, g3.d⟩
  let g5 ← G.circuit ⟨s[10], s[11], g1.a, g2.b, g3.c, g0.d⟩
  let g6 ← G.circuit ⟨s[12], s[13], g2.a, g3.b, g0.c, g1.d⟩
  let g7 ← G.circuit ⟨s[14], s[15], g3.a, g0.b, g1.c, g2.d⟩
  return #v[g4.a, g5.a, g6.a, g7.a, g7.b, g4.b, g5.b, g6.b,
    g6.c, g7.c, g4.c, g5.c, g5.d, g6.d, g7.d, g4.d]

@[reducible] instance elaborated : ElaboratedCircuit (F p) Inputs Output main := by
  elaborate_circuit_with {
    output input i0 := main input |>.output i0
  }

/-- Sixteen circuit words as FlashProve's work vector. -/
def wv (v : Vector (U64 (F p)) 16) : WorkVector :=
  ⟨toU v[0], toU v[1], toU v[2], toU v[3], toU v[4], toU v[5], toU v[6], toU v[7],
    toU v[8], toU v[9], toU v[10], toU v[11], toU v[12], toU v[13], toU v[14], toU v[15]⟩

def AllNormalized (v : Vector (U64 (F p)) 16) : Prop := ∀ j : Fin 16, v[j].Normalized

def Assumptions (i : Inputs (F p)) : Prop := AllNormalized i.v ∧ AllNormalized i.s

def Spec (i : Inputs (F p)) (o : Output (F p)) : Prop :=
  wv o = ROUND (toU i.s[0]) (toU i.s[1]) (toU i.s[2]) (toU i.s[3]) (toU i.s[4]) (toU i.s[5])
    (toU i.s[6]) (toU i.s[7]) (toU i.s[8]) (toU i.s[9]) (toU i.s[10]) (toU i.s[11])
    (toU i.s[12]) (toU i.s[13]) (toU i.s[14]) (toU i.s[15]) (wv i.v) ∧
  AllNormalized o

theorem toU_eq {x : U64 (F p)} {X : UInt64} (h : x.value = X.toNat) : toU x = X := by
  unfold toU; rw [h, UInt64.ofNat_toNat]

/-- One G call: its outputs as FlashProve's `G` components, and normalized. -/
theorem g_step {i : G.Inputs (F p)} {o : G.Outputs (F p)} (hi : G.Assumptions i)
    (h : G.Assumptions i → G.Spec i o) :
    (toU o.a = (Run.Blake2b.G (toU i.s0) (toU i.s1) (toU i.a) (toU i.b) (toU i.c) (toU i.d)).a ∧
     toU o.b = (Run.Blake2b.G (toU i.s0) (toU i.s1) (toU i.a) (toU i.b) (toU i.c) (toU i.d)).b ∧
     toU o.c = (Run.Blake2b.G (toU i.s0) (toU i.s1) (toU i.a) (toU i.b) (toU i.c) (toU i.d)).c ∧
     toU o.d = (Run.Blake2b.G (toU i.s0) (toU i.s1) (toU i.a) (toU i.b) (toU i.c) (toU i.d)).d) ∧
    o.a.Normalized ∧ o.b.Normalized ∧ o.c.Normalized ∧ o.d.Normalized := by
  have hs := h hi
  obtain ⟨ea, eb, ec, ed⟩ := G.spec_eq_G hi hs
  obtain ⟨-, na, nb, nc, nd⟩ := hs
  exact ⟨⟨toU_eq ea, toU_eq eb, toU_eq ec, toU_eq ed⟩, na, nb, nc, nd⟩

/-- The eight G specs, wired as in `main`, give `Spec`. -/
theorem chain {v s : Vector (U64 (F p)) 16} {g0 g1 g2 g3 g4 g5 g6 g7 : G.Outputs (F p)}
    (hv : AllNormalized v) (hs : AllNormalized s)
    (h0 : G.Assumptions ⟨s[0], s[1], v[0], v[4], v[8], v[12]⟩ →
      G.Spec ⟨s[0], s[1], v[0], v[4], v[8], v[12]⟩ g0)
    (h1 : G.Assumptions ⟨s[2], s[3], v[1], v[5], v[9], v[13]⟩ →
      G.Spec ⟨s[2], s[3], v[1], v[5], v[9], v[13]⟩ g1)
    (h2 : G.Assumptions ⟨s[4], s[5], v[2], v[6], v[10], v[14]⟩ →
      G.Spec ⟨s[4], s[5], v[2], v[6], v[10], v[14]⟩ g2)
    (h3 : G.Assumptions ⟨s[6], s[7], v[3], v[7], v[11], v[15]⟩ →
      G.Spec ⟨s[6], s[7], v[3], v[7], v[11], v[15]⟩ g3)
    (h4 : G.Assumptions ⟨s[8], s[9], g0.a, g1.b, g2.c, g3.d⟩ →
      G.Spec ⟨s[8], s[9], g0.a, g1.b, g2.c, g3.d⟩ g4)
    (h5 : G.Assumptions ⟨s[10], s[11], g1.a, g2.b, g3.c, g0.d⟩ →
      G.Spec ⟨s[10], s[11], g1.a, g2.b, g3.c, g0.d⟩ g5)
    (h6 : G.Assumptions ⟨s[12], s[13], g2.a, g3.b, g0.c, g1.d⟩ →
      G.Spec ⟨s[12], s[13], g2.a, g3.b, g0.c, g1.d⟩ g6)
    (h7 : G.Assumptions ⟨s[14], s[15], g3.a, g0.b, g1.c, g2.d⟩ →
      G.Spec ⟨s[14], s[15], g3.a, g0.b, g1.c, g2.d⟩ g7) :
    Spec ⟨v, s⟩ #v[g4.a, g5.a, g6.a, g7.a, g7.b, g4.b, g5.b, g6.b,
      g6.c, g7.c, g4.c, g5.c, g5.d, g6.d, g7.d, g4.d] := by
  obtain ⟨e0, na0, nb0, nc0, nd0⟩ := g_step ⟨hs 0, hs 1, hv 0, hv 4, hv 8, hv 12⟩ h0
  obtain ⟨e1, na1, nb1, nc1, nd1⟩ := g_step ⟨hs 2, hs 3, hv 1, hv 5, hv 9, hv 13⟩ h1
  obtain ⟨e2, na2, nb2, nc2, nd2⟩ := g_step ⟨hs 4, hs 5, hv 2, hv 6, hv 10, hv 14⟩ h2
  obtain ⟨e3, na3, nb3, nc3, nd3⟩ := g_step ⟨hs 6, hs 7, hv 3, hv 7, hv 11, hv 15⟩ h3
  obtain ⟨e4, na4, nb4, nc4, nd4⟩ := g_step ⟨hs 8, hs 9, na0, nb1, nc2, nd3⟩ h4
  obtain ⟨e5, na5, nb5, nc5, nd5⟩ := g_step ⟨hs 10, hs 11, na1, nb2, nc3, nd0⟩ h5
  obtain ⟨e6, na6, nb6, nc6, nd6⟩ := g_step ⟨hs 12, hs 13, na2, nb3, nc0, nd1⟩ h6
  obtain ⟨e7, na7, nb7, nc7, nd7⟩ := g_step ⟨hs 14, hs 15, na3, nb0, nc1, nd2⟩ h7
  obtain ⟨a0, b0, c0, d0⟩ := e0
  obtain ⟨a1, b1, c1, d1⟩ := e1
  obtain ⟨a2, b2, c2, d2⟩ := e2
  obtain ⟨a3, b3, c3, d3⟩ := e3
  obtain ⟨a4, b4, c4, d4⟩ := e4
  obtain ⟨a5, b5, c5, d5⟩ := e5
  obtain ⟨a6, b6, c6, d6⟩ := e6
  obtain ⟨a7, b7, c7, d7⟩ := e7
  constructor
  · simp only [wv, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ]
    rw [a4, a5, a6, a7, b7, b4, b5, b6, c6, c7, c4, c5, d5, d6, d7, d4]
    rw [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3]
    rfl
  · intro j
    fin_cases j <;> assumption

theorem soundness : Soundness (F p) main Assumptions Spec := by
  circuit_proof_start [G.circuit]
  obtain ⟨hv, hs⟩ := h_assumptions
  obtain ⟨hiv, his⟩ := h_input
  simp only [getElem_eval_vector, hiv, his] at h_holds
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h_holds
  have hS := chain hv hs h0 h1 h2 h3 h4 h5 h6 h7
  rw [eval_vector]
  dsimp only at hS
  simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil]
  exact hS

theorem completeness : Completeness (F p) main Assumptions := by
  circuit_proof_start [G.circuit]
  obtain ⟨hv, hs⟩ := h_assumptions
  obtain ⟨hiv, his⟩ := h_input
  simp only [getElem_eval_vector, hiv, his] at h_env ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, -⟩ := h_env
  have A0 : G.Assumptions ⟨input_s[0], input_s[1], input_v[0], input_v[4], input_v[8], input_v[12]⟩ :=
    ⟨hs 0, hs 1, hv 0, hv 4, hv 8, hv 12⟩
  have A1 : G.Assumptions ⟨input_s[2], input_s[3], input_v[1], input_v[5], input_v[9], input_v[13]⟩ :=
    ⟨hs 2, hs 3, hv 1, hv 5, hv 9, hv 13⟩
  have A2 : G.Assumptions ⟨input_s[4], input_s[5], input_v[2], input_v[6], input_v[10], input_v[14]⟩ :=
    ⟨hs 4, hs 5, hv 2, hv 6, hv 10, hv 14⟩
  have A3 : G.Assumptions ⟨input_s[6], input_s[7], input_v[3], input_v[7], input_v[11], input_v[15]⟩ :=
    ⟨hs 6, hs 7, hv 3, hv 7, hv 11, hv 15⟩
  obtain ⟨-, na0, nb0, nc0, nd0⟩ := h0 A0
  obtain ⟨-, na1, nb1, nc1, nd1⟩ := h1 A1
  obtain ⟨-, na2, nb2, nc2, nd2⟩ := h2 A2
  obtain ⟨-, na3, nb3, nc3, nd3⟩ := h3 A3
  exact ⟨A0, A1, A2, A3, ⟨hs 8, hs 9, na0, nb1, nc2, nd3⟩, ⟨hs 10, hs 11, na1, nb2, nc3, nd0⟩,
    ⟨hs 12, hs 13, na2, nb3, nc0, nd1⟩, ⟨hs 14, hs 15, na3, nb0, nc1, nd2⟩⟩

def circuit : FormalCircuit (F p) Inputs Output where
  main
  elaborated
  Assumptions
  Spec
  soundness
  completeness

end FlashVerify.Round
