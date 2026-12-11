import FlashVerify.Narrow.GChip
import FlashVerify.Blake2b.Round

/-!
# Toward the `blake2b_f` compression chip (docs/layout-narrow.md)

Proved pieces, all on 32-bit limb words (`Word`):
* `GPullG.circuit`: `GPull` as a general circuit; soundness needs no assumption, and the honest
  prover's spec is the `blake2b_g` guarantee (so completeness chains through the round).
* `xChannel` / `xRow` / `xComponent`: an `xor64` chip (two words as bytes, range-checked, CLean's
  `Xor64`), guarantee `XOK`: limbs below `2^32` and `z = x ^^^ y`. `XPull.circuit` pulls one fact.
* `NRound.circuit`: one BLAKE2b round as eight G pulls, spec against FlashProve's `ROUND`
  (`NRound.chain`, via `Round.chain` on virtual words). Its output is pinned in closed form.
* `fChannel` with guarantee `FOK`: limbs below `2^32` and `out = (Run.Blake2b.compress ...).h`.
  `fchain`: the 32 sub-facts of a compression row (4 counter/flag XORs, 12 rounds, 16
  feed-forward XORs) give `FOK`.
* `NRounds4.circuit` (four rounds, the message words as four inputs) and `FFinal.circuit` (the
  16 feed-forward XOR pulls): pinned sub-circuits, so the row's proofs destructure 8 facts, not 32.
  `fchain4`: `fchain` at that level.
* `fRowMain` / `fRowElaborated`: the compression row (4 XOR pulls, 3 × `NRounds4`, `FFinal`, the
  push; 865 columns, same cells as the flat 32-call version). `fRow`: its `GeneralFormalCircuit`,
  sound (`fRow_soundness`: every push satisfies `FOK`) and complete (`fRow_completeness`: an honest
  prover with `Ok` limbs). `fComponent`: the chip in demand mode on `blake2b_f`.
-/

namespace FlashVerify.Narrow
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)
open Witgen

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
set_option linter.unusedSectionVars false

/-! ## G pulls without soundness assumptions -/

namespace GPullG

/-- `GPull` as a general circuit: soundness needs no assumption (the guarantee gives the input
range too); completeness needs `Ok` inputs. -/
def circuit : GeneralFormalCircuit (F p) GPull.Inputs GPull.Outputs where
  main := GPull.main
  elaborated := GPull.elaborated
  Spec i o _ := GPull.Spec i o
  ProverAssumptions i _ _ := GPull.Assumptions i
  ProverSpec i o _ := GPull.Spec i o
  soundness := by
    circuit_proof_start [GPull.main, GPull.Spec, gChannel]
    obtain ⟨⟨e0, e1⟩, ⟨e2, e3⟩, ⟨e4, e5⟩, ⟨e6, e7⟩, ⟨e8, e9⟩, e10, e11⟩ := h_input
    subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    convert h_holds using 1
    rw [← ProvableStruct.eval_eq_eval]
    simp only [GPull.msg, circuit_norm, explicit_provable_type]
  completeness := by
    circuit_proof_start [GPull.main, GPull.Spec, gChannel]
    obtain ⟨⟨e0, e1⟩, ⟨e2, e3⟩, ⟨e4, e5⟩, ⟨e6, e7⟩, ⟨e8, e9⟩, e10, e11⟩ := h_input
    subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    rw [GPull.prog_eval'] at h_env
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h_assumptions
    have hw : ∀ x y : Expression (F p),
        (⟨x.eval env.toEnvironment, y.eval env.toEnvironment⟩ : Word (F p)).Ok →
        GPull.wE env.toEnvironment ⟨x, y⟩ =
          (⟨x.eval env.toEnvironment, y.eval env.toEnvironment⟩ : Word (F p)).toU := by
      intro x y h; rw [← GPull.wU_eq h]; rfl
    simp only [hw _ _ h0, hw _ _ h1, hw _ _ h2, hw _ _ h3, hw _ _ h4, hw _ _ h5] at h_env
    simp only [GPull.Outputs.mk.injEq] at h_env
    obtain ⟨ea, eb, ec, ed⟩ := h_env
    have key := GPull.gok_split h0 h1 h2 h3 h4 h5
    rw [← ea, ← eb, ← ec, ← ed] at key
    refine ⟨?_, key⟩
    rw [← ProvableStruct.eval_eq_eval]
    simp only [GPull.msg, circuit_norm, explicit_provable_type]
    exact key

end GPullG

/-! ## The `xor64` chip -/

/-- An `xor64` message: `z = x xor y`, words as limbs. -/
structure XMsg (F : Type) where
  x : Word F
  y : Word F
  z : Word F
deriving ProvableStruct

/-- The `xor64` guarantee: limbs below `2^32` and `z = x ^^^ y` as `UInt64`. -/
def XOK (m : XMsg (F p)) : Prop :=
  m.x.Ok ∧ m.y.Ok ∧ m.z.Ok ∧ m.z.toU = m.x.toU ^^^ m.y.toU

def xChannel : Channel (F p) XMsg where
  name := "xor64"
  Guarantees m _ := XOK m

theorem xok_of {x y z : U64 (F p)} (hx : x.Normalized) (hy : y.Normalized)
    (hs : Gadgets.Xor64.Spec ⟨x, y⟩ z) : XOK ⟨packV x, packV y, packV z⟩ := by
  obtain ⟨hz, nz⟩ := hs
  obtain ⟨kx, ux⟩ := packV_ok hx
  obtain ⟨ky, uy⟩ := packV_ok hy
  obtain ⟨kz, uz⟩ := packV_ok nz
  refine ⟨kx, ky, kz, ?_⟩
  rw [ux, uy, uz]
  apply toU_eq
  rw [UInt64.toNat_xor, G.toU_toNat hx, G.toU_toNat hy, hz]

/-- An `xor64` chip row: two words as bytes, and the multiplicity. -/
structure XRow (F : Type) where
  x : U64 F
  y : U64 F
  m : F
deriving ProvableStruct

def xRowMain (r : Var XRow (F p)) : Circuit (F p) Unit := do
  checkNormalized r.x
  checkNormalized r.y
  let z ← Xor64.circuit ⟨r.x, r.y⟩
  xChannel.emit r.m ⟨pack r.x, pack r.y, pack z⟩

instance xRowElaborated : ElaboratedCircuit (F p) XRow unit xRowMain := by
  elaborate_circuit

/-- The `xor64` chip's circuit: every push carries a message that satisfies `XOK`. -/
def xRow : GeneralFormalCircuit (F p) XRow unit where
  name := "xor64"
  main := xRowMain
  elaborated := xRowElaborated
  ProverAssumptions r _ _ := r.x.Normalized ∧ r.y.Normalized
  Spec _ _ _ := True
  channelsWithRequirements := [xChannel.toRaw]
  soundness := by
    circuit_proof_start [xRowMain, checkNormalized, Xor64.circuit, xChannel]
    obtain ⟨e0, e1, -⟩ := h_input
    obtain ⟨n0, n1, hX⟩ := h_holds
    intro _
    simp only [eval_pack, e0, e1]
    exact xok_of n0 n1 (hX ⟨n0, n1⟩)
  completeness := by
    circuit_proof_start [xRowMain, checkNormalized, Xor64.circuit, xChannel]
    obtain ⟨n0, n1⟩ := h_assumptions
    refine ⟨n0, n1, ?_⟩
    show input_x.Normalized ∧ input_y.Normalized
    exact ⟨n0, n1⟩

/-- The `xor64` chip: one row per distinct XOR fact pulled from `xor64`. -/
def xComponent : Component (F p) where
  circuit := xRow
  generation := .demand {
    trigger := .pull
    channel := xChannel
    input msg := pure ⟨wordCells msg.x, wordCells msg.y, .multiplicity⟩
  }

/-! ## Pulling one XOR fact -/

namespace XPull

structure Inputs (F : Type) where
  x : Word F
  y : Word F
deriving ProvableStruct

def main (i : Var Inputs (F p)) : Circuit (F p) (Var Word (F p)) := do
  let z ← witness (GPull.split (.lxor (GPull.wordU i.x) (GPull.wordU i.y)))
  xChannel.pull ⟨i.x, i.y, z⟩
  return z

instance elaborated : ElaboratedCircuit (F p) Inputs Word main := by
  elaborate_circuit

def Spec (i : Inputs (F p)) (z : Word (F p)) : Prop := XOK ⟨i.x, i.y, z⟩

def circuit : GeneralFormalCircuit (F p) Inputs Word where
  main := main
  elaborated := elaborated
  Spec i z _ := Spec i z
  ProverAssumptions i _ _ := i.x.Ok ∧ i.y.Ok
  ProverSpec i z _ := Spec i z
  soundness := by
    circuit_proof_start [main, Spec, xChannel]
    exact h_holds
  completeness := by
    circuit_proof_start [main, Spec, xChannel]
    obtain ⟨⟨e0, e1⟩, e2, e3⟩ := h_input
    subst e0 e1 e2 e3
    obtain ⟨h0, h1⟩ := h_assumptions
    rw [GPull.eval_word] at h_env
    have hz : (⟨FExpr.eval { env := env } (GPull.split ((GPull.wordU ⟨input_var_x_lo, input_var_x_hi⟩).lxor
          (GPull.wordU ⟨input_var_y_lo, input_var_y_hi⟩))).lo,
        FExpr.eval { env := env } (GPull.split ((GPull.wordU ⟨input_var_x_lo, input_var_x_hi⟩).lxor
          (GPull.wordU ⟨input_var_y_lo, input_var_y_hi⟩))).hi⟩ : Word (F p)) =
        GPull.splitV (GPull.wE env.toEnvironment ⟨input_var_x_lo, input_var_x_hi⟩ ^^^
          GPull.wE env.toEnvironment ⟨input_var_y_lo, input_var_y_hi⟩) := rfl
    rw [hz] at h_env
    rw [h_env]
    have hw : ∀ x y : Expression (F p),
        (⟨x.eval env.toEnvironment, y.eval env.toEnvironment⟩ : Word (F p)).Ok →
        GPull.wE env.toEnvironment ⟨x, y⟩ =
          (⟨x.eval env.toEnvironment, y.eval env.toEnvironment⟩ : Word (F p)).toU := by
      intro x y h; rw [← GPull.wU_eq h]; rfl
    rw [hw _ _ h0, hw _ _ h1]
    obtain ⟨k, u⟩ := GPull.splitV_ok (p := p) ((⟨input_var_x_lo.eval env.toEnvironment,
      input_var_x_hi.eval env.toEnvironment⟩ : Word (F p)).toU ^^^ (⟨input_var_y_lo.eval
      env.toEnvironment, input_var_y_hi.eval env.toEnvironment⟩ : Word (F p)).toU)
    have key : XOK (p := p) ⟨_, _, GPull.splitV (_ ^^^ _)⟩ := ⟨h0, h1, k, u⟩
    exact key

end XPull

/-! ## One round on limbs: eight G pulls -/

namespace NRound
open Run.Blake2b (WorkVector ROUND)

set_option maxRecDepth 4000

structure Inputs (F : Type) where
  v : Vector (Word F) 16
  s : Vector (Word F) 16
deriving ProvableStruct

@[reducible] def Output := ProvableVector Word 16

def main (i : Var Inputs (F p)) : Circuit (F p) (Var Output (F p)) := do
  let v := i.v
  let s := i.s
  let g0 ← GPullG.circuit ⟨s[0], s[1], v[0], v[4], v[8], v[12]⟩
  let g1 ← GPullG.circuit ⟨s[2], s[3], v[1], v[5], v[9], v[13]⟩
  let g2 ← GPullG.circuit ⟨s[4], s[5], v[2], v[6], v[10], v[14]⟩
  let g3 ← GPullG.circuit ⟨s[6], s[7], v[3], v[7], v[11], v[15]⟩
  let g4 ← GPullG.circuit ⟨s[8], s[9], g0.a, g1.b, g2.c, g3.d⟩
  let g5 ← GPullG.circuit ⟨s[10], s[11], g1.a, g2.b, g3.c, g0.d⟩
  let g6 ← GPullG.circuit ⟨s[12], s[13], g2.a, g3.b, g0.c, g1.d⟩
  let g7 ← GPullG.circuit ⟨s[14], s[15], g3.a, g0.b, g1.c, g2.d⟩
  return #v[g4.a, g5.a, g6.a, g7.a, g7.b, g4.b, g5.b, g6.b,
    g6.c, g7.c, g4.c, g5.c, g5.d, g6.d, g7.d, g4.d]

@[reducible] instance elaborated : ElaboratedCircuit (F p) Inputs Output main := by
  elaborate_circuit_with {
    localLength _ := 64
    output _ i0 := #v[(varFromOffset GPull.Outputs (i0 + 32)).a, (varFromOffset GPull.Outputs (i0 + 40)).a, (varFromOffset GPull.Outputs (i0 + 48)).a, (varFromOffset GPull.Outputs (i0 + 56)).a, (varFromOffset GPull.Outputs (i0 + 56)).b, (varFromOffset GPull.Outputs (i0 + 32)).b, (varFromOffset GPull.Outputs (i0 + 40)).b, (varFromOffset GPull.Outputs (i0 + 48)).b, (varFromOffset GPull.Outputs (i0 + 48)).c, (varFromOffset GPull.Outputs (i0 + 56)).c, (varFromOffset GPull.Outputs (i0 + 32)).c, (varFromOffset GPull.Outputs (i0 + 40)).c, (varFromOffset GPull.Outputs (i0 + 40)).d, (varFromOffset GPull.Outputs (i0 + 48)).d, (varFromOffset GPull.Outputs (i0 + 56)).d, (varFromOffset GPull.Outputs (i0 + 32)).d]
  }

/-- Sixteen limb words as FlashProve's work vector. -/
def wvW (v : Vector (Word (F p)) 16) : WorkVector :=
  ⟨v[0].toU, v[1].toU, v[2].toU, v[3].toU, v[4].toU, v[5].toU, v[6].toU, v[7].toU,
    v[8].toU, v[9].toU, v[10].toU, v[11].toU, v[12].toU, v[13].toU, v[14].toU, v[15].toU⟩

def AllOk (v : Vector (Word (F p)) 16) : Prop := ∀ j : Fin 16, v[j].Ok

def Spec (i : Inputs (F p)) (o : Output (F p)) : Prop :=
  AllOk i.v ∧ AllOk i.s ∧
  wvW o = ROUND i.s[0].toU i.s[1].toU i.s[2].toU i.s[3].toU i.s[4].toU i.s[5].toU i.s[6].toU
    i.s[7].toU i.s[8].toU i.s[9].toU i.s[10].toU i.s[11].toU i.s[12].toU i.s[13].toU i.s[14].toU
    i.s[15].toU (wvW i.v) ∧
  AllOk o

/-- The eight G guarantees, wired as in `main`, give `Spec` (via `Round.chain` on virtual
words). -/
theorem chain {v s : Vector (Word (F p)) 16} {g0 g1 g2 g3 g4 g5 g6 g7 : GPull.Outputs (F p)}
    (h0 : GOK (GPull.msg ⟨s[0], s[1], v[0], v[4], v[8], v[12]⟩ g0))
    (h1 : GOK (GPull.msg ⟨s[2], s[3], v[1], v[5], v[9], v[13]⟩ g1))
    (h2 : GOK (GPull.msg ⟨s[4], s[5], v[2], v[6], v[10], v[14]⟩ g2))
    (h3 : GOK (GPull.msg ⟨s[6], s[7], v[3], v[7], v[11], v[15]⟩ g3))
    (h4 : GOK (GPull.msg ⟨s[8], s[9], g0.a, g1.b, g2.c, g3.d⟩ g4))
    (h5 : GOK (GPull.msg ⟨s[10], s[11], g1.a, g2.b, g3.c, g0.d⟩ g5))
    (h6 : GOK (GPull.msg ⟨s[12], s[13], g2.a, g3.b, g0.c, g1.d⟩ g6))
    (h7 : GOK (GPull.msg ⟨s[14], s[15], g3.a, g0.b, g1.c, g2.d⟩ g7)) :
    Spec ⟨v, s⟩ #v[g4.a, g5.a, g6.a, g7.a, g7.b, g4.b, g5.b, g6.b,
      g6.c, g7.c, g4.c, g5.c, g5.d, g6.d, g7.d, g4.d] := by
  have hR := Round.chain (p := p) (v := v.map virt) (s := s.map virt)
    (g0 := ⟨virt g0.a, virt g0.b, virt g0.c, virt g0.d⟩)
    (g1 := ⟨virt g1.a, virt g1.b, virt g1.c, virt g1.d⟩)
    (g2 := ⟨virt g2.a, virt g2.b, virt g2.c, virt g2.d⟩)
    (g3 := ⟨virt g3.a, virt g3.b, virt g3.c, virt g3.d⟩)
    (g4 := ⟨virt g4.a, virt g4.b, virt g4.c, virt g4.d⟩)
    (g5 := ⟨virt g5.a, virt g5.b, virt g5.c, virt g5.d⟩)
    (g6 := ⟨virt g6.a, virt g6.b, virt g6.c, virt g6.d⟩)
    (g7 := ⟨virt g7.a, virt g7.b, virt g7.c, virt g7.d⟩)
    (fun j => by simp [virt, U64.fromUInt64_normalized])
    (fun j => by simp [virt, U64.fromUInt64_normalized])
    (fun _ => by simpa only [Vector.getElem_map, GPull.msg] using (gspec_virt h0).2)
    (fun _ => by simpa only [Vector.getElem_map, GPull.msg] using (gspec_virt h1).2)
    (fun _ => by simpa only [Vector.getElem_map, GPull.msg] using (gspec_virt h2).2)
    (fun _ => by simpa only [Vector.getElem_map, GPull.msg] using (gspec_virt h3).2)
    (fun _ => by simpa only [Vector.getElem_map, GPull.msg] using (gspec_virt h4).2)
    (fun _ => by simpa only [Vector.getElem_map, GPull.msg] using (gspec_virt h5).2)
    (fun _ => by simpa only [Vector.getElem_map, GPull.msg] using (gspec_virt h6).2)
    (fun _ => by simpa only [Vector.getElem_map, GPull.msg] using (gspec_virt h7).2)
  obtain ⟨hW, -⟩ := hR
  simp only [Round.wv, Vector.getElem_map, toU_virt, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ] at hW
  obtain ⟨⟨i0, i1, i2, i3, i4, i5⟩, ⟨a0, b0, c0, d0⟩, -⟩ := h0
  obtain ⟨⟨j0, j1, j2, j3, j4, j5⟩, ⟨a1, b1, c1, d1⟩, -⟩ := h1
  obtain ⟨⟨k0, k1, k2, k3, k4, k5⟩, ⟨a2, b2, c2, d2⟩, -⟩ := h2
  obtain ⟨⟨l0, l1, l2, l3, l4, l5⟩, ⟨a3, b3, c3, d3⟩, -⟩ := h3
  obtain ⟨⟨m0, m1, -⟩, ⟨a4, b4, c4, d4⟩, -⟩ := h4
  obtain ⟨⟨n0, n1, -⟩, ⟨a5, b5, c5, d5⟩, -⟩ := h5
  obtain ⟨⟨o0, o1, -⟩, ⟨a6, b6, c6, d6⟩, -⟩ := h6
  obtain ⟨⟨q0, q1, -⟩, ⟨a7, b7, c7, d7⟩, -⟩ := h7
  simp only [GPull.msg] at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · simp only [wvW, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ]
    exact hW
  · intro j
    fin_cases j <;> assumption

def circuit : GeneralFormalCircuit (F p) Inputs Output where
  main := main
  elaborated := elaborated
  Spec i o _ := Spec i o
  ProverAssumptions i _ _ := AllOk i.v ∧ AllOk i.s
  ProverSpec i o _ := Spec i o
  soundness := by
    circuit_proof_start [GPullG.circuit, GPull.Spec]
    obtain ⟨hiv, his⟩ := h_input
    have es : ∀ k (h : k < 16), ProvableStruct.eval env input_var_s[k] = input_s[k] :=
      fun k h => by rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, his]
    have ev : ∀ k (h : k < 16), ProvableStruct.eval env input_var_v[k] = input_v[k] :=
      fun k h => by rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, hiv]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h_holds
    simp only [es, ev] at h0 h1 h2 h3 h4 h5 h6 h7
    have hS := chain h0 h1 h2 h3 h4 h5 h6 h7
    rw [eval_vector]
    simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil, GPull.eval_wordE]
    exact hS
  completeness := by
    circuit_proof_start [GPullG.circuit, GPull.Spec, GPull.Assumptions]
    obtain ⟨hiv, his⟩ := h_input
    have es : ∀ k (h : k < 16), ProvableStruct.eval env.toEnvironment input_var_s[k] = input_s[k] :=
      fun k h => by rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, his]
    have ev : ∀ k (h : k < 16), ProvableStruct.eval env.toEnvironment input_var_v[k] = input_v[k] :=
      fun k h => by rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, hiv]
    obtain ⟨hv, hs⟩ := h_assumptions
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := h_env
    simp only [es, ev] at f0 f1 f2 f3 f4 f5 f6 f7 ⊢
    have g0 := f0 ⟨hs 0, hs 1, hv 0, hv 4, hv 8, hv 12⟩
    have g1 := f1 ⟨hs 2, hs 3, hv 1, hv 5, hv 9, hv 13⟩
    have g2 := f2 ⟨hs 4, hs 5, hv 2, hv 6, hv 10, hv 14⟩
    have g3 := f3 ⟨hs 6, hs 7, hv 3, hv 7, hv 11, hv 15⟩
    have g4 := f4 ⟨hs 8, hs 9, g0.2.1.1, g1.2.1.2.1, g2.2.1.2.2.1, g3.2.1.2.2.2⟩
    have g5 := f5 ⟨hs 10, hs 11, g1.2.1.1, g2.2.1.2.1, g3.2.1.2.2.1, g0.2.1.2.2.2⟩
    have g6 := f6 ⟨hs 12, hs 13, g2.2.1.1, g3.2.1.2.1, g0.2.1.2.2.1, g1.2.1.2.2.2⟩
    have g7 := f7 ⟨hs 14, hs 15, g3.2.1.1, g0.2.1.2.1, g1.2.1.2.2.1, g2.2.1.2.2.2⟩
    have hS := chain g0 g1 g2 g3 g4 g5 g6 g7
    rw [eval_vector]
    simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil, GPull.eval_wordE]
    exact ⟨⟨⟨hs 0, hs 1, hv 0, hv 4, hv 8, hv 12⟩, ⟨hs 2, hs 3, hv 1, hv 5, hv 9, hv 13⟩,
      ⟨hs 4, hs 5, hv 2, hv 6, hv 10, hv 14⟩, ⟨hs 6, hs 7, hv 3, hv 7, hv 11, hv 15⟩,
      ⟨hs 8, hs 9, g0.2.1.1, g1.2.1.2.1, g2.2.1.2.2.1, g3.2.1.2.2.2⟩,
      ⟨hs 10, hs 11, g1.2.1.1, g2.2.1.2.1, g3.2.1.2.2.1, g0.2.1.2.2.2⟩,
      ⟨hs 12, hs 13, g2.2.1.1, g3.2.1.2.1, g0.2.1.2.2.1, g1.2.1.2.2.2⟩,
      ⟨hs 14, hs 15, g3.2.1.1, g0.2.1.2.1, g1.2.1.2.2.1, g2.2.1.2.2.2⟩⟩, hS⟩

end NRound

/-! ## The `blake2b_f` channel -/

open Run.Blake2b (State ChainingValue MessageBlock IV compress)
open GPull (splitV)

/-- A `blake2b_f` message: chaining value, block, counters and flags in; chaining value out. -/
structure FMsg (F : Type) where
  h : Vector (Word F) 8
  m : Vector (Word F) 16
  t0 : Word F
  t1 : Word F
  f0 : Word F
  f1 : Word F
  out : Vector (Word F) 8
deriving ProvableStruct

def stateW (x : FMsg (F p)) : State :=
  ⟨⟨x.h[0].toU, x.h[1].toU, x.h[2].toU, x.h[3].toU, x.h[4].toU, x.h[5].toU, x.h[6].toU, x.h[7].toU⟩,
    x.t0.toU, x.t1.toU, x.f0.toU, x.f1.toU⟩

def blockW (x : FMsg (F p)) : MessageBlock :=
  ⟨x.m[0].toU, x.m[1].toU, x.m[2].toU, x.m[3].toU, x.m[4].toU, x.m[5].toU, x.m[6].toU, x.m[7].toU,
    x.m[8].toU, x.m[9].toU, x.m[10].toU, x.m[11].toU, x.m[12].toU, x.m[13].toU, x.m[14].toU,
    x.m[15].toU⟩

def cvW (o : Vector (Word (F p)) 8) : ChainingValue :=
  ⟨o[0].toU, o[1].toU, o[2].toU, o[3].toU, o[4].toU, o[5].toU, o[6].toU, o[7].toU⟩

/-- The `blake2b_f` guarantee: all limbs below `2^32`, and `out` is FlashProve's
`Run.Blake2b.compress` of the inputs. -/
def FOK (x : FMsg (F p)) : Prop :=
  (∀ j : Fin 8, x.h[j].Ok) ∧ NRound.AllOk x.m ∧ x.t0.Ok ∧ x.t1.Ok ∧ x.f0.Ok ∧ x.f1.Ok ∧
  (∀ j : Fin 8, x.out[j].Ok) ∧ cvW x.out = (compress (stateW x) (blockW x)).h

def fChannel : Channel (F p) FMsg where
  name := "blake2b_f"
  Guarantees x _ := FOK x

theorem iv_toU (c : UInt64) : (splitV (p := p) c).toU = c := (GPull.splitV_ok c).2

set_option maxHeartbeats 8000000 in
/-- The 32 sub-facts of a compression row (4 counter/flag XORs, 12 rounds, 16 feed-forward
XORs), as values, give `FOK`. -/
theorem fchain {h : Vector (Word (F p)) 8} {m : Vector (Word (F p)) 16}
    {t0 t1 f0 f1 v12 v13 v14 v15 x0 x1 x2 x3 x4 x5 x6 x7 o0 o1 o2 o3 o4 o5 o6 o7 : Word (F p)}
    {r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 : Vector (Word (F p)) 16}
    (q12 : XOK ⟨splitV IV.h4, t0, v12⟩) (q13 : XOK ⟨splitV IV.h5, t1, v13⟩)
    (q14 : XOK ⟨splitV IV.h6, f0, v14⟩) (q15 : XOK ⟨splitV IV.h7, f1, v15⟩)
    (R1 : NRound.Spec ⟨#v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], splitV IV.h0, splitV IV.h1, splitV IV.h2, splitV IV.h3, v12, v13, v14, v15], #v[m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7], m[8], m[9], m[10], m[11], m[12], m[13], m[14], m[15]]⟩ r1)
    (R2 : NRound.Spec ⟨r1, #v[m[14], m[10], m[4], m[8], m[9], m[15], m[13], m[6], m[1], m[12], m[0], m[2], m[11], m[7], m[5], m[3]]⟩ r2)
    (R3 : NRound.Spec ⟨r2, #v[m[11], m[8], m[12], m[0], m[5], m[2], m[15], m[13], m[10], m[14], m[3], m[6], m[7], m[1], m[9], m[4]]⟩ r3)
    (R4 : NRound.Spec ⟨r3, #v[m[7], m[9], m[3], m[1], m[13], m[12], m[11], m[14], m[2], m[6], m[5], m[10], m[4], m[0], m[15], m[8]]⟩ r4)
    (R5 : NRound.Spec ⟨r4, #v[m[9], m[0], m[5], m[7], m[2], m[4], m[10], m[15], m[14], m[1], m[11], m[12], m[6], m[8], m[3], m[13]]⟩ r5)
    (R6 : NRound.Spec ⟨r5, #v[m[2], m[12], m[6], m[10], m[0], m[11], m[8], m[3], m[4], m[13], m[7], m[5], m[15], m[14], m[1], m[9]]⟩ r6)
    (R7 : NRound.Spec ⟨r6, #v[m[12], m[5], m[1], m[15], m[14], m[13], m[4], m[10], m[0], m[7], m[6], m[3], m[9], m[2], m[8], m[11]]⟩ r7)
    (R8 : NRound.Spec ⟨r7, #v[m[13], m[11], m[7], m[14], m[12], m[1], m[3], m[9], m[5], m[0], m[15], m[4], m[8], m[6], m[2], m[10]]⟩ r8)
    (R9 : NRound.Spec ⟨r8, #v[m[6], m[15], m[14], m[9], m[11], m[3], m[0], m[8], m[12], m[2], m[13], m[7], m[1], m[4], m[10], m[5]]⟩ r9)
    (R10 : NRound.Spec ⟨r9, #v[m[10], m[2], m[8], m[4], m[7], m[6], m[1], m[5], m[15], m[11], m[9], m[14], m[3], m[12], m[13], m[0]]⟩ r10)
    (R11 : NRound.Spec ⟨r10, #v[m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7], m[8], m[9], m[10], m[11], m[12], m[13], m[14], m[15]]⟩ r11)
    (R12 : NRound.Spec ⟨r11, #v[m[14], m[10], m[4], m[8], m[9], m[15], m[13], m[6], m[1], m[12], m[0], m[2], m[11], m[7], m[5], m[3]]⟩ r12)
    (X0 : XOK ⟨h[0], r12[0], x0⟩) (O0 : XOK ⟨x0, r12[8], o0⟩)
    (X1 : XOK ⟨h[1], r12[1], x1⟩) (O1 : XOK ⟨x1, r12[9], o1⟩)
    (X2 : XOK ⟨h[2], r12[2], x2⟩) (O2 : XOK ⟨x2, r12[10], o2⟩)
    (X3 : XOK ⟨h[3], r12[3], x3⟩) (O3 : XOK ⟨x3, r12[11], o3⟩)
    (X4 : XOK ⟨h[4], r12[4], x4⟩) (O4 : XOK ⟨x4, r12[12], o4⟩)
    (X5 : XOK ⟨h[5], r12[5], x5⟩) (O5 : XOK ⟨x5, r12[13], o5⟩)
    (X6 : XOK ⟨h[6], r12[6], x6⟩) (O6 : XOK ⟨x6, r12[14], o6⟩)
    (X7 : XOK ⟨h[7], r12[7], x7⟩) (O7 : XOK ⟨x7, r12[15], o7⟩) :
    FOK ⟨h, m, t0, t1, f0, f1, #v[o0, o1, o2, o3, o4, o5, o6, o7]⟩ := by
  obtain ⟨hr0, hm1, E1, -⟩ := R1
  obtain ⟨-, -, E2, -⟩ := R2
  obtain ⟨-, -, E3, -⟩ := R3
  obtain ⟨-, -, E4, -⟩ := R4
  obtain ⟨-, -, E5, -⟩ := R5
  obtain ⟨-, -, E6, -⟩ := R6
  obtain ⟨-, -, E7, -⟩ := R7
  obtain ⟨-, -, E8, -⟩ := R8
  obtain ⟨-, -, E9, -⟩ := R9
  obtain ⟨-, -, E10, -⟩ := R10
  obtain ⟨-, -, E11, -⟩ := R11
  obtain ⟨-, -, E12, -⟩ := R12
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12
  obtain ⟨-, k0, -, u12⟩ := q12
  obtain ⟨-, k1, -, u13⟩ := q13
  obtain ⟨-, k2, -, u14⟩ := q14
  obtain ⟨-, k3, -, u15⟩ := q15
  obtain ⟨-, -, -, ex0⟩ := X0
  obtain ⟨-, -, n0, eo0⟩ := O0
  obtain ⟨-, -, -, ex1⟩ := X1
  obtain ⟨-, -, n1, eo1⟩ := O1
  obtain ⟨-, -, -, ex2⟩ := X2
  obtain ⟨-, -, n2, eo2⟩ := O2
  obtain ⟨-, -, -, ex3⟩ := X3
  obtain ⟨-, -, n3, eo3⟩ := O3
  obtain ⟨-, -, -, ex4⟩ := X4
  obtain ⟨-, -, n4, eo4⟩ := O4
  obtain ⟨-, -, -, ex5⟩ := X5
  obtain ⟨-, -, n5, eo5⟩ := O5
  obtain ⟨-, -, -, ex6⟩ := X6
  obtain ⟨-, -, n6, eo6⟩ := O6
  obtain ⟨-, -, -, ex7⟩ := X7
  obtain ⟨-, -, n7, eo7⟩ := O7
  have init : NRound.wvW (p := p) #v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], splitV IV.h0,
      splitV IV.h1, splitV IV.h2, splitV IV.h3, v12, v13, v14, v15] =
      ⟨h[0].toU, h[1].toU, h[2].toU, h[3].toU, h[4].toU, h[5].toU, h[6].toU, h[7].toU, IV.h0, IV.h1,
        IV.h2, IV.h3, IV.h4 ^^^ t0.toU, IV.h5 ^^^ t1.toU, IV.h6 ^^^ f0.toU, IV.h7 ^^^ f1.toU⟩ := by
    simp only [NRound.wvW, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, iv_toU, u12, u13, u14, u15]
  have hW := E12
  rw [E11, E10, E9, E8, E7, E6, E5, E4, E3, E2, E1, init] at hW
  refine ⟨?_, ?_, k0, k1, k2, k3, ?_, ?_⟩
  · intro j
    have := hr0 ⟨j.val, by omega⟩
    fin_cases j <;> simpa only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] using this
  · intro j
    have := hm1 j
    fin_cases j <;> simpa only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] using this
  · intro j
    fin_cases j <;> simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] <;> assumption
  have w0 : r12[0].toU = (NRound.wvW r12).v0 := rfl
  have w1 : r12[1].toU = (NRound.wvW r12).v1 := rfl
  have w2 : r12[2].toU = (NRound.wvW r12).v2 := rfl
  have w3 : r12[3].toU = (NRound.wvW r12).v3 := rfl
  have w4 : r12[4].toU = (NRound.wvW r12).v4 := rfl
  have w5 : r12[5].toU = (NRound.wvW r12).v5 := rfl
  have w6 : r12[6].toU = (NRound.wvW r12).v6 := rfl
  have w7 : r12[7].toU = (NRound.wvW r12).v7 := rfl
  have w8 : r12[8].toU = (NRound.wvW r12).v8 := rfl
  have w9 : r12[9].toU = (NRound.wvW r12).v9 := rfl
  have w10 : r12[10].toU = (NRound.wvW r12).v10 := rfl
  have w11 : r12[11].toU = (NRound.wvW r12).v11 := rfl
  have w12 : r12[12].toU = (NRound.wvW r12).v12 := rfl
  have w13 : r12[13].toU = (NRound.wvW r12).v13 := rfl
  have w14 : r12[14].toU = (NRound.wvW r12).v14 := rfl
  have w15 : r12[15].toU = (NRound.wvW r12).v15 := rfl
  simp only [cvW, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, eo0, eo1, eo2, eo3, eo4, eo5, eo6, eo7, ex0, ex1, ex2, ex3, ex4, ex5, ex6, ex7]
  rw [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, hW]
  rfl

/-! ## The `blake2b_f` chip -/

/-- A constant word as limb expressions. -/
def constW (c : UInt64) : Word (Expression (F p)) :=
  ⟨.const ((c &&& 0xFFFFFFFF).toNat : F p), .const ((c >>> 32).toNat : F p)⟩

/-- A compression row: the chaining value, block, counters and flags as limbs, and the
multiplicity. -/
structure FRow (F : Type) where
  h : Vector (Word F) 8
  m : Vector (Word F) 16
  t0 : Word F
  t1 : Word F
  f0 : Word F
  f1 : Word F
  mult : F
deriving ProvableStruct

set_option maxRecDepth 8000

omit p_large_enough p_32 in
theorem get_eval {n : ℕ} (env : Environment (F p)) {v : Vector (Word (Expression (F p))) n}
    {w : Vector (Word (F p)) n} (hv : Eval.eval env v = w) (k : Fin n) :
    Eval.eval env (v.get k) = w[k.val] := by
  show Eval.eval env v[k.val] = _
  rw [getElem_eval_vector, hv]

omit p_large_enough p_32 in
theorem get_peval {n : ℕ} (env : Environment (F p)) {v : Vector (Word (Expression (F p))) n}
    {w : Vector (Word (F p)) n} (hv : Eval.eval env v = w) (k : Fin n) :
    ProvableStruct.eval env (v.get k) = w[k.val] := by
  rw [← ProvableStruct.eval_eq_eval]; exact get_eval env hv k

/-! ## Four rounds as one sub-circuit -/

namespace NRounds4

structure Inputs (F : Type) where
  v : Vector (Word F) 16
  s1 : Vector (Word F) 16
  s2 : Vector (Word F) 16
  s3 : Vector (Word F) 16
  s4 : Vector (Word F) 16
deriving ProvableStruct

@[reducible] def Output := ProvableVector Word 16

def main (i : Var Inputs (F p)) : Circuit (F p) (Var Output (F p)) := do
  let r1 ← NRound.circuit ⟨i.v, i.s1⟩
  let r2 ← NRound.circuit ⟨r1, i.s2⟩
  let r3 ← NRound.circuit ⟨r2, i.s3⟩
  NRound.circuit ⟨r3, i.s4⟩

/-- The closed-form output of `NRound.circuit` placed at offset `i0`. -/
@[reducible] def roundOut (i0 : ℕ) : Var NRound.Output (F p) :=
  #v[(varFromOffset GPull.Outputs (i0 + 32)).a, (varFromOffset GPull.Outputs (i0 + 40)).a, (varFromOffset GPull.Outputs (i0 + 48)).a, (varFromOffset GPull.Outputs (i0 + 56)).a, (varFromOffset GPull.Outputs (i0 + 56)).b, (varFromOffset GPull.Outputs (i0 + 32)).b, (varFromOffset GPull.Outputs (i0 + 40)).b, (varFromOffset GPull.Outputs (i0 + 48)).b, (varFromOffset GPull.Outputs (i0 + 48)).c, (varFromOffset GPull.Outputs (i0 + 56)).c, (varFromOffset GPull.Outputs (i0 + 32)).c, (varFromOffset GPull.Outputs (i0 + 40)).c, (varFromOffset GPull.Outputs (i0 + 40)).d, (varFromOffset GPull.Outputs (i0 + 48)).d, (varFromOffset GPull.Outputs (i0 + 56)).d, (varFromOffset GPull.Outputs (i0 + 32)).d]

@[reducible] instance elaborated : ElaboratedCircuit (F p) Inputs Output main := by
  elaborate_circuit_with {
    localLength _ := 256
    output _ i0 := roundOut (i0 + 64 + 64 + 64)
  }

/-- Four rounds chained. -/
def Spec (i : Inputs (F p)) (o : Output (F p)) : Prop :=
  ∃ r1 r2 r3 : Vector (Word (F p)) 16, NRound.Spec ⟨i.v, i.s1⟩ r1 ∧ NRound.Spec ⟨r1, i.s2⟩ r2 ∧
    NRound.Spec ⟨r2, i.s3⟩ r3 ∧ NRound.Spec ⟨r3, i.s4⟩ o

def ProverAssumptions (i : Inputs (F p)) : Prop :=
  NRound.AllOk i.v ∧ NRound.AllOk i.s1 ∧ NRound.AllOk i.s2 ∧ NRound.AllOk i.s3 ∧ NRound.AllOk i.s4

def circuit : GeneralFormalCircuit (F p) Inputs Output where
  main := main
  elaborated := elaborated
  Spec i o _ := Spec i o
  ProverAssumptions i _ _ := ProverAssumptions i
  ProverSpec i o _ := Spec i o
  soundness := by
    circuit_proof_start [NRound.circuit, roundOut]
    obtain ⟨hv, h1, h2, h3, h4⟩ := h_input
    obtain ⟨H1, H2, H3, H4⟩ := h_holds
    exact ⟨_, _, _, H1, H2, H3, H4⟩
  completeness := by
    circuit_proof_start [NRound.circuit, ProverAssumptions, roundOut]
    obtain ⟨hv, h1, h2, h3, h4⟩ := h_input
    obtain ⟨a0, a1, a2, a3, a4⟩ := h_assumptions
    obtain ⟨F1, F2, F3, F4⟩ := h_env
    have G1 := F1 ⟨a0, a1⟩
    have G2 := F2 ⟨G1.2.2.2, a2⟩
    have G3 := F3 ⟨G2.2.2.2, a3⟩
    have G4 := F4 ⟨G3.2.2.2, a4⟩
    exact ⟨⟨⟨a0, a1⟩, ⟨G1.2.2.2, a2⟩, ⟨G2.2.2.2, a3⟩, ⟨G3.2.2.2, a4⟩⟩, _, _, _, G1, G2, G3, G4⟩

end NRounds4

/-! ## The feed-forward: sixteen XOR pulls -/

namespace FFinal

structure Inputs (F : Type) where
  h : Vector (Word F) 8
  r : Vector (Word F) 16
deriving ProvableStruct

@[reducible] def Output := ProvableVector Word 8

def main (i : Var Inputs (F p)) : Circuit (F p) (Var Output (F p)) := do
  let h := i.h
  let r := i.r
  let x0 ← XPull.circuit ⟨h.get 0, r.get 0⟩
  let o0 ← XPull.circuit ⟨x0, r.get 8⟩
  let x1 ← XPull.circuit ⟨h.get 1, r.get 1⟩
  let o1 ← XPull.circuit ⟨x1, r.get 9⟩
  let x2 ← XPull.circuit ⟨h.get 2, r.get 2⟩
  let o2 ← XPull.circuit ⟨x2, r.get 10⟩
  let x3 ← XPull.circuit ⟨h.get 3, r.get 3⟩
  let o3 ← XPull.circuit ⟨x3, r.get 11⟩
  let x4 ← XPull.circuit ⟨h.get 4, r.get 4⟩
  let o4 ← XPull.circuit ⟨x4, r.get 12⟩
  let x5 ← XPull.circuit ⟨h.get 5, r.get 5⟩
  let o5 ← XPull.circuit ⟨x5, r.get 13⟩
  let x6 ← XPull.circuit ⟨h.get 6, r.get 6⟩
  let o6 ← XPull.circuit ⟨x6, r.get 14⟩
  let x7 ← XPull.circuit ⟨h.get 7, r.get 7⟩
  let o7 ← XPull.circuit ⟨x7, r.get 15⟩
  return #v[o0, o1, o2, o3, o4, o5, o6, o7]

@[reducible] def ffOut (i0 : ℕ) : Var Output (F p) :=
  #v[varFromOffset Word (i0 + 2), varFromOffset Word (i0 + 6), varFromOffset Word (i0 + 10), varFromOffset Word (i0 + 14), varFromOffset Word (i0 + 18), varFromOffset Word (i0 + 22), varFromOffset Word (i0 + 26), varFromOffset Word (i0 + 30)]

@[reducible] instance elaborated : ElaboratedCircuit (F p) Inputs Output main := by
  elaborate_circuit_with {
    localLength _ := 32
    output _ i0 := ffOut i0
  }

/-- The sixteen feed-forward XOR facts, `o[j] = h[j] ^^^ r[j] ^^^ r[j+8]`. -/
def Spec (i : Inputs (F p)) (o : Output (F p)) : Prop :=
  ∃ x0 x1 x2 x3 x4 x5 x6 x7 : Word (F p),
    XOK ⟨i.h[0], i.r[0], x0⟩ ∧ XOK ⟨x0, i.r[8], o[0]⟩ ∧
    XOK ⟨i.h[1], i.r[1], x1⟩ ∧ XOK ⟨x1, i.r[9], o[1]⟩ ∧
    XOK ⟨i.h[2], i.r[2], x2⟩ ∧ XOK ⟨x2, i.r[10], o[2]⟩ ∧
    XOK ⟨i.h[3], i.r[3], x3⟩ ∧ XOK ⟨x3, i.r[11], o[3]⟩ ∧
    XOK ⟨i.h[4], i.r[4], x4⟩ ∧ XOK ⟨x4, i.r[12], o[4]⟩ ∧
    XOK ⟨i.h[5], i.r[5], x5⟩ ∧ XOK ⟨x5, i.r[13], o[5]⟩ ∧
    XOK ⟨i.h[6], i.r[6], x6⟩ ∧ XOK ⟨x6, i.r[14], o[6]⟩ ∧
    XOK ⟨i.h[7], i.r[7], x7⟩ ∧ XOK ⟨x7, i.r[15], o[7]⟩

def ProverAssumptions (i : Inputs (F p)) : Prop := (∀ j : Fin 8, i.h[j].Ok) ∧ NRound.AllOk i.r

def circuit : GeneralFormalCircuit (F p) Inputs Output where
  main := main
  elaborated := elaborated
  Spec i o _ := Spec i o
  ProverAssumptions i _ _ := ProverAssumptions i
  ProverSpec i o _ := Spec i o
  soundness := by
    circuit_proof_start [XPull.circuit, XPull.Spec, ffOut]
    obtain ⟨hh, hr⟩ := h_input
    have eh := get_peval env hh
    have er := get_peval env hr
    simp only [eh, er, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h_holds
    simp only [eval_vector, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, circuit_norm]
    simp only [Nat.add_assoc, Nat.reduceAdd] at h_holds ⊢
    obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7⟩ := h_holds
    exact ⟨_, _, _, _, _, _, _, _, a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7⟩
  completeness := by
    circuit_proof_start [XPull.circuit, XPull.Spec, ffOut, ProverAssumptions]
    obtain ⟨hh, hr⟩ := h_input
    have eh := get_peval env.toEnvironment hh
    have er := get_peval env.toEnvironment hr
    have hH : ∀ k (hk : k < 8), input_h[k].Ok := fun k hk => h_assumptions.1 ⟨k, hk⟩
    have hR : ∀ k (hk : k < 16), input_r[k].Ok := fun k hk => h_assumptions.2 ⟨k, hk⟩
    simp only [eh, er, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at h_env ⊢
    simp only [eval_vector, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, circuit_norm]
    simp only [Nat.add_assoc, Nat.reduceAdd] at h_env ⊢
    obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := h_env
    have X0 := f0 ⟨hH 0 (by omega), hR 0 (by omega)⟩
    have O0 := f1 ⟨X0.2.2.1, hR 8 (by omega)⟩
    have X1 := f2 ⟨hH 1 (by omega), hR 1 (by omega)⟩
    have O1 := f3 ⟨X1.2.2.1, hR 9 (by omega)⟩
    have X2 := f4 ⟨hH 2 (by omega), hR 2 (by omega)⟩
    have O2 := f5 ⟨X2.2.2.1, hR 10 (by omega)⟩
    have X3 := f6 ⟨hH 3 (by omega), hR 3 (by omega)⟩
    have O3 := f7 ⟨X3.2.2.1, hR 11 (by omega)⟩
    have X4 := f8 ⟨hH 4 (by omega), hR 4 (by omega)⟩
    have O4 := f9 ⟨X4.2.2.1, hR 12 (by omega)⟩
    have X5 := f10 ⟨hH 5 (by omega), hR 5 (by omega)⟩
    have O5 := f11 ⟨X5.2.2.1, hR 13 (by omega)⟩
    have X6 := f12 ⟨hH 6 (by omega), hR 6 (by omega)⟩
    have O6 := f13 ⟨X6.2.2.1, hR 14 (by omega)⟩
    have X7 := f14 ⟨hH 7 (by omega), hR 7 (by omega)⟩
    have O7 := f15 ⟨X7.2.2.1, hR 15 (by omega)⟩
    exact ⟨⟨⟨hH 0 (by omega), hR 0 (by omega)⟩, ⟨X0.2.2.1, hR 8 (by omega)⟩, ⟨hH 1 (by omega), hR 1 (by omega)⟩, ⟨X1.2.2.1, hR 9 (by omega)⟩, ⟨hH 2 (by omega), hR 2 (by omega)⟩, ⟨X2.2.2.1, hR 10 (by omega)⟩, ⟨hH 3 (by omega), hR 3 (by omega)⟩, ⟨X3.2.2.1, hR 11 (by omega)⟩, ⟨hH 4 (by omega), hR 4 (by omega)⟩, ⟨X4.2.2.1, hR 12 (by omega)⟩, ⟨hH 5 (by omega), hR 5 (by omega)⟩, ⟨X5.2.2.1, hR 13 (by omega)⟩, ⟨hH 6 (by omega), hR 6 (by omega)⟩, ⟨X6.2.2.1, hR 14 (by omega)⟩, ⟨hH 7 (by omega), hR 7 (by omega)⟩, ⟨X7.2.2.1, hR 15 (by omega)⟩⟩, _, _, _, _, _, _, _, _, X0, O0, X1, O1, X2, O2, X3, O3, X4, O4, X5, O5, X6, O6, X7, O7⟩

end FFinal

/-! ## The compression row, split into six sub-circuits -/

set_option maxHeartbeats 4000000 in
/-- The compression row: 4 counter/flag XOR pulls, three 4-round blocks, the feed-forward, and the
push. Same cells and order as the flat 32-call version (865 columns). -/
def fRowMain (r : Var FRow (F p)) : Circuit (F p) Unit := do
  let h := r.h
  let m := r.m
  let v12 ← XPull.circuit ⟨constW IV.h4, r.t0⟩
  let v13 ← XPull.circuit ⟨constW IV.h5, r.t1⟩
  let v14 ← XPull.circuit ⟨constW IV.h6, r.f0⟩
  let v15 ← XPull.circuit ⟨constW IV.h7, r.f1⟩
  let b1 ← NRounds4.circuit ⟨#v[h.get 0, h.get 1, h.get 2, h.get 3, h.get 4, h.get 5, h.get 6, h.get 7, constW IV.h0, constW IV.h1, constW IV.h2, constW IV.h3, v12, v13, v14, v15], #v[m.get 0, m.get 1, m.get 2, m.get 3, m.get 4, m.get 5, m.get 6, m.get 7, m.get 8, m.get 9, m.get 10, m.get 11, m.get 12, m.get 13, m.get 14, m.get 15], #v[m.get 14, m.get 10, m.get 4, m.get 8, m.get 9, m.get 15, m.get 13, m.get 6, m.get 1, m.get 12, m.get 0, m.get 2, m.get 11, m.get 7, m.get 5, m.get 3], #v[m.get 11, m.get 8, m.get 12, m.get 0, m.get 5, m.get 2, m.get 15, m.get 13, m.get 10, m.get 14, m.get 3, m.get 6, m.get 7, m.get 1, m.get 9, m.get 4], #v[m.get 7, m.get 9, m.get 3, m.get 1, m.get 13, m.get 12, m.get 11, m.get 14, m.get 2, m.get 6, m.get 5, m.get 10, m.get 4, m.get 0, m.get 15, m.get 8]⟩
  let b2 ← NRounds4.circuit ⟨b1, #v[m.get 9, m.get 0, m.get 5, m.get 7, m.get 2, m.get 4, m.get 10, m.get 15, m.get 14, m.get 1, m.get 11, m.get 12, m.get 6, m.get 8, m.get 3, m.get 13], #v[m.get 2, m.get 12, m.get 6, m.get 10, m.get 0, m.get 11, m.get 8, m.get 3, m.get 4, m.get 13, m.get 7, m.get 5, m.get 15, m.get 14, m.get 1, m.get 9], #v[m.get 12, m.get 5, m.get 1, m.get 15, m.get 14, m.get 13, m.get 4, m.get 10, m.get 0, m.get 7, m.get 6, m.get 3, m.get 9, m.get 2, m.get 8, m.get 11], #v[m.get 13, m.get 11, m.get 7, m.get 14, m.get 12, m.get 1, m.get 3, m.get 9, m.get 5, m.get 0, m.get 15, m.get 4, m.get 8, m.get 6, m.get 2, m.get 10]⟩
  let b3 ← NRounds4.circuit ⟨b2, #v[m.get 6, m.get 15, m.get 14, m.get 9, m.get 11, m.get 3, m.get 0, m.get 8, m.get 12, m.get 2, m.get 13, m.get 7, m.get 1, m.get 4, m.get 10, m.get 5], #v[m.get 10, m.get 2, m.get 8, m.get 4, m.get 7, m.get 6, m.get 1, m.get 5, m.get 15, m.get 11, m.get 9, m.get 14, m.get 3, m.get 12, m.get 13, m.get 0], #v[m.get 0, m.get 1, m.get 2, m.get 3, m.get 4, m.get 5, m.get 6, m.get 7, m.get 8, m.get 9, m.get 10, m.get 11, m.get 12, m.get 13, m.get 14, m.get 15], #v[m.get 14, m.get 10, m.get 4, m.get 8, m.get 9, m.get 15, m.get 13, m.get 6, m.get 1, m.get 12, m.get 0, m.get 2, m.get 11, m.get 7, m.get 5, m.get 3]⟩
  let o ← FFinal.circuit ⟨h, b3⟩
  fChannel.emit r.mult ⟨h, m, r.t0, r.t1, r.f0, r.f1, o⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
instance fRowElaborated : ElaboratedCircuit (F p) FRow unit fRowMain := by
  elaborate_circuit

set_option maxHeartbeats 8000000 in
/-- `fchain` at the level of the split row: init XORs, three 4-round blocks, feed-forward. -/
theorem fchain4 {h : Vector (Word (F p)) 8} {m : Vector (Word (F p)) 16}
    {t0 t1 f0 f1 v12 v13 v14 v15 : Word (F p)} {b1 b2 b3 : Vector (Word (F p)) 16}
    {o : Vector (Word (F p)) 8}
    (q12 : XOK ⟨splitV IV.h4, t0, v12⟩) (q13 : XOK ⟨splitV IV.h5, t1, v13⟩)
    (q14 : XOK ⟨splitV IV.h6, f0, v14⟩) (q15 : XOK ⟨splitV IV.h7, f1, v15⟩)
    (B1 : NRounds4.Spec ⟨#v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], splitV IV.h0, splitV IV.h1, splitV IV.h2, splitV IV.h3, v12, v13, v14, v15], #v[m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7], m[8], m[9], m[10], m[11], m[12], m[13], m[14], m[15]], #v[m[14], m[10], m[4], m[8], m[9], m[15], m[13], m[6], m[1], m[12], m[0], m[2], m[11], m[7], m[5], m[3]], #v[m[11], m[8], m[12], m[0], m[5], m[2], m[15], m[13], m[10], m[14], m[3], m[6], m[7], m[1], m[9], m[4]], #v[m[7], m[9], m[3], m[1], m[13], m[12], m[11], m[14], m[2], m[6], m[5], m[10], m[4], m[0], m[15], m[8]]⟩ b1)
    (B2 : NRounds4.Spec ⟨b1, #v[m[9], m[0], m[5], m[7], m[2], m[4], m[10], m[15], m[14], m[1], m[11], m[12], m[6], m[8], m[3], m[13]], #v[m[2], m[12], m[6], m[10], m[0], m[11], m[8], m[3], m[4], m[13], m[7], m[5], m[15], m[14], m[1], m[9]], #v[m[12], m[5], m[1], m[15], m[14], m[13], m[4], m[10], m[0], m[7], m[6], m[3], m[9], m[2], m[8], m[11]], #v[m[13], m[11], m[7], m[14], m[12], m[1], m[3], m[9], m[5], m[0], m[15], m[4], m[8], m[6], m[2], m[10]]⟩ b2)
    (B3 : NRounds4.Spec ⟨b2, #v[m[6], m[15], m[14], m[9], m[11], m[3], m[0], m[8], m[12], m[2], m[13], m[7], m[1], m[4], m[10], m[5]], #v[m[10], m[2], m[8], m[4], m[7], m[6], m[1], m[5], m[15], m[11], m[9], m[14], m[3], m[12], m[13], m[0]], #v[m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7], m[8], m[9], m[10], m[11], m[12], m[13], m[14], m[15]], #v[m[14], m[10], m[4], m[8], m[9], m[15], m[13], m[6], m[1], m[12], m[0], m[2], m[11], m[7], m[5], m[3]]⟩ b3)
    (FF : FFinal.Spec ⟨h, b3⟩ o) :
    FOK ⟨h, m, t0, t1, f0, f1, o⟩ := by
  obtain ⟨r1, r2, r3, R1, R2, R3, R4⟩ := B1
  obtain ⟨r5, r6, r7, R5, R6, R7, R8⟩ := B2
  obtain ⟨r9, r10, r11, R9, R10, R11, R12⟩ := B3
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, X0, O0, X1, O1, X2, O2, X3, O3, X4, O4, X5, O5, X6, O6,
    X7, O7⟩ := FF
  have key := fchain q12 q13 q14 q15 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11 R12
    X0 O0 X1 O1 X2 O2 X3 O3 X4 O4 X5 O5 X6 O6 X7 O7
  have ho : o = #v[o[0], o[1], o[2], o[3], o[4], o[5], o[6], o[7]] := by
    rcases o with ⟨⟨l⟩, hl⟩
    match l, hl with
    | [_, _, _, _, _, _, _, _], _ => rfl
  rw [ho]
  exact key

omit p_large_enough p_32 in
theorem eval_constW (env : Environment (F p)) (c : UInt64) :
    Eval.eval env (constW (p := p) c) = splitV (p := p) c := by
  rw [GPull.eval_wordE (p := p)]; rfl

omit p_large_enough p_32 in
theorem peval_constW (env : Environment (F p)) (c : UInt64) :
    ProvableStruct.eval env (constW (p := p) c) = splitV (p := p) c := by
  rw [← ProvableStruct.eval_eq_eval, eval_constW]

omit p_large_enough p_32 in
theorem eval_varW (env : Environment (F p)) (i j : ℕ) :
    Eval.eval env ({ lo := var ⟨i⟩, hi := var ⟨j⟩ } : Word (Expression (F p))) =
      ⟨env.get i, env.get j⟩ := by
  rw [GPull.eval_wordE (p := p)]; rfl

omit p_large_enough p_32 in
theorem allOk_lit {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Word (F p)}
    (h0 : a0.Ok) (h1 : a1.Ok) (h2 : a2.Ok) (h3 : a3.Ok) (h4 : a4.Ok) (h5 : a5.Ok) (h6 : a6.Ok) (h7 : a7.Ok) (h8 : a8.Ok) (h9 : a9.Ok) (h10 : a10.Ok) (h11 : a11.Ok) (h12 : a12.Ok) (h13 : a13.Ok) (h14 : a14.Ok) (h15 : a15.Ok) :
    NRound.AllOk #v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] := by
  intro j
  fin_cases j <;> assumption

def FRow.Ok (r : FRow (F p)) : Prop :=
  (∀ j : Fin 8, r.h[j].Ok) ∧ NRound.AllOk r.m ∧ r.t0.Ok ∧ r.t1.Ok ∧ r.f0.Ok ∧ r.f1.Ok

set_option maxHeartbeats 8000000 in
theorem fRow_soundness : GeneralFormalCircuit.Soundness (Input := FRow) (Output := unit) (F p)
    fRowMain (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [fRowMain, XPull.circuit, XPull.Spec, NRounds4.circuit, FFinal.circuit, fChannel]
  obtain ⟨hh, hm, -⟩ := h_input
  have eh := get_eval env hh
  have em := get_eval env hm
  simp only [eval_vector, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil, eh, em,
    eval_constW, peval_constW, eval_varW, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
    at h_holds ⊢
  obtain ⟨q12, q13, q14, q15, B1, B2, B3, FF⟩ := h_holds
  intro _
  exact fchain4 q12 q13 q14 q15 B1 B2 B3 FF

set_option maxHeartbeats 8000000 in
theorem fRow_completeness : GeneralFormalCircuit.Completeness (Input := FRow) (Output := unit) (F p)
    fRowMain (fun r _ _ => FRow.Ok r) (fun _ _ _ => True) := by
  circuit_proof_start [fRowMain, XPull.circuit, XPull.Spec, NRounds4.circuit,
    NRounds4.ProverAssumptions, FFinal.circuit, FFinal.ProverAssumptions, fChannel, FRow.Ok]
  have hE := h_env
  obtain ⟨hh, hm, _⟩ := h_input
  have eh := get_eval env.toEnvironment hh
  have em := get_eval env.toEnvironment hm
  simp only [eval_vector, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil, eh, em,
    eval_constW, peval_constW, eval_varW, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
    at hE ⊢
  obtain ⟨hH, hM, k0, k1, k2, k3⟩ := h_assumptions
  have oH : ∀ k (hk : k < 8), input_h[k].Ok := fun k hk => hH ⟨k, hk⟩
  have oM : ∀ k (hk : k < 16), input_m[k].Ok := fun k hk => hM ⟨k, hk⟩
  have ok_iv : ∀ c : UInt64, (splitV (p := p) c).Ok := fun c => (GPull.splitV_ok c).1
  obtain ⟨f12, f13, f14, f15, F1, F2, F3, -⟩ := hE
  have q12 := f12 ⟨ok_iv _, k0⟩
  have q13 := f13 ⟨ok_iv _, k1⟩
  have q14 := f14 ⟨ok_iv _, k2⟩
  have q15 := f15 ⟨ok_iv _, k3⟩
  have A1 : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨allOk_lit (hH 0) (hH 1) (hH 2) (hH 3) (hH 4) (hH 5) (hH 6) (hH 7) (ok_iv IV.h0) (ok_iv IV.h1) (ok_iv IV.h2) (ok_iv IV.h3) q12.2.2.1 q13.2.2.1 q14.2.2.1 q15.2.2.1,
      allOk_lit (hM 0) (hM 1) (hM 2) (hM 3) (hM 4) (hM 5) (hM 6) (hM 7) (hM 8) (hM 9) (hM 10) (hM 11) (hM 12) (hM 13) (hM 14) (hM 15), allOk_lit (hM 14) (hM 10) (hM 4) (hM 8) (hM 9) (hM 15) (hM 13) (hM 6) (hM 1) (hM 12) (hM 0) (hM 2) (hM 11) (hM 7) (hM 5) (hM 3), allOk_lit (hM 11) (hM 8) (hM 12) (hM 0) (hM 5) (hM 2) (hM 15) (hM 13) (hM 10) (hM 14) (hM 3) (hM 6) (hM 7) (hM 1) (hM 9) (hM 4), allOk_lit (hM 7) (hM 9) (hM 3) (hM 1) (hM 13) (hM 12) (hM 11) (hM 14) (hM 2) (hM 6) (hM 5) (hM 10) (hM 4) (hM 0) (hM 15) (hM 8)⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, ok1⟩ := F1 A1
  have A2 : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨ok1,
      allOk_lit (hM 9) (hM 0) (hM 5) (hM 7) (hM 2) (hM 4) (hM 10) (hM 15) (hM 14) (hM 1) (hM 11) (hM 12) (hM 6) (hM 8) (hM 3) (hM 13), allOk_lit (hM 2) (hM 12) (hM 6) (hM 10) (hM 0) (hM 11) (hM 8) (hM 3) (hM 4) (hM 13) (hM 7) (hM 5) (hM 15) (hM 14) (hM 1) (hM 9), allOk_lit (hM 12) (hM 5) (hM 1) (hM 15) (hM 14) (hM 13) (hM 4) (hM 10) (hM 0) (hM 7) (hM 6) (hM 3) (hM 9) (hM 2) (hM 8) (hM 11), allOk_lit (hM 13) (hM 11) (hM 7) (hM 14) (hM 12) (hM 1) (hM 3) (hM 9) (hM 5) (hM 0) (hM 15) (hM 4) (hM 8) (hM 6) (hM 2) (hM 10)⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, ok2⟩ := F2 A2
  have A3 : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨ok2,
      allOk_lit (hM 6) (hM 15) (hM 14) (hM 9) (hM 11) (hM 3) (hM 0) (hM 8) (hM 12) (hM 2) (hM 13) (hM 7) (hM 1) (hM 4) (hM 10) (hM 5), allOk_lit (hM 10) (hM 2) (hM 8) (hM 4) (hM 7) (hM 6) (hM 1) (hM 5) (hM 15) (hM 11) (hM 9) (hM 14) (hM 3) (hM 12) (hM 13) (hM 0), allOk_lit (hM 0) (hM 1) (hM 2) (hM 3) (hM 4) (hM 5) (hM 6) (hM 7) (hM 8) (hM 9) (hM 10) (hM 11) (hM 12) (hM 13) (hM 14) (hM 15), allOk_lit (hM 14) (hM 10) (hM 4) (hM 8) (hM 9) (hM 15) (hM 13) (hM 6) (hM 1) (hM 12) (hM 0) (hM 2) (hM 11) (hM 7) (hM 5) (hM 3)⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, ok3⟩ := F3 A3
  exact ⟨⟨ok_iv _, k0⟩, ⟨ok_iv _, k1⟩, ⟨ok_iv _, k2⟩, ⟨ok_iv _, k3⟩, A1, A2, A3, hH, ok3⟩

/-- The `blake2b_f` chip's circuit: every push (multiplicity `≠ 0`) carries a message that
satisfies `FOK`; an honest prover with `Ok` limbs satisfies the constraints. -/
def fRow : GeneralFormalCircuit (F p) FRow unit where
  name := "blake2b_f"
  main := fRowMain
  elaborated := fRowElaborated
  ProverAssumptions r _ _ := FRow.Ok r
  Spec _ _ _ := True
  channelsWithRequirements := [fChannel.toRaw]
  soundness := fRow_soundness
  completeness := fRow_completeness

/-- A message limb as a witness cell of the row. -/
def limbCell (x : Expression (F p)) : Cell (F p) := .witness (.expr x)

/-- A message word as two witness cells. -/
def wCells (w : Word (Expression (F p))) : Word (Cell (F p)) := ⟨limbCell w.lo, limbCell w.hi⟩

/-- A row's input cells, from the `blake2b_f` message it answers. -/
def fRowInputOf (msg : Var FMsg (F p)) : FRow (Cell (F p)) :=
  ⟨msg.h.map wCells, msg.m.map wCells, wCells msg.t0, wCells msg.t1, wCells msg.f0, wCells msg.f1,
    .multiplicity⟩

/-- The `blake2b_f` chip: one row per distinct compression fact pulled from `blake2b_f`; its
multiplicity counts the pulls. -/
def fComponent : Component (F p) where
  circuit := fRow
  generation := .demand {
    trigger := .pull
    channel := fChannel
    input msg := pure (fRowInputOf msg)
  }

end FlashVerify.Narrow
