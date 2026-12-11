import FlashVerify.Lane.Prox.K12ChunkFold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option Elab.async false

/-! Physical pending history. The saved whole-part state stays separate from
the epsilon, sum and gamma cells. Gamma writes use a plan-constant slot; no
witness selector or future whole-fold trace is supplied. -/
namespace FlashVerify.Lane.Prox.K12ChunkFoldHistory

open FlashVerify.Contract
open FlashVerify.E3 (Ext)
open FlashVerify.Lane.Head.RoundChannel

structure Cells (C : TypeMap) (n : Nat) (F : Type) where
  fold : K12ChunkFold.Cells C F
  sum : Ext F
  eps : Ext F
  gamma : Vector (Ext F) n
deriving ProvableStruct

structure Input (C : TypeMap) (n : Nat) (d : Fmt.DeclaredRound) (F : Type) where
  x : Cells C n F
  hint : RIn (msgWords d) d.entry (sealedOf d) F
deriving ProvableStruct

def foldInput {C : TypeMap} {n : Nat} {d : Fmt.DeclaredRound} {F : Type}
    (a : Input C n d F) : K12ChunkFold.Input C d F := ⟨a.x.fold, a.hint⟩

section Rows
variable (C : TypeMap) [ProvableType C] (n lab : Nat) (d : Fmt.DeclaredRound)
  (k : Fmt.Kind) (hd : 0 < d.entry.drawE)

def startMain (off : Nat) (hm : off + 3 ≤ msgWords d)
    (a : Var (Input C n d) (F P)) : Circuit (F P) (Var (Cells C n) (F P)) := do
  let folded ← K12ChunkFold.start C lab d k hd off hm (foldInput a)
  let sum ← K12ChunkFold.decodeE (K12ChunkFold.msgE a.hint.msg off hm)
  return ⟨folded, sum, a.hint.drawn.elems[0], Vector.replicate n ⟨0, 0, 0⟩⟩

instance startElaborated (off : Nat) (hm : off + 3 ≤ msgWords d) :
    ElaboratedCircuit (F P) (Input C n d) (Cells C n) (startMain C n lab d k hd off hm) := by
  elaborate_circuit

def start (off : Nat) (hm : off + 3 ≤ msgWords d) :
    GeneralFormalCircuit (F P) (Input C n d) (Cells C n) where
  main := startMain C n lab d k hd off hm
  Spec a o data :=
    (K12ChunkFold.start C lab d k hd off hm).Spec (foldInput a) o.fold data ∧
    K12ChunkFold.DecodeE (K12ChunkFold.msgE a.hint.msg off hm) o.sum ∧
    o.eps = a.hint.drawn.elems[0] ∧ o.gamma = Vector.replicate n ⟨0, 0, 0⟩
  ProverAssumptions a data hint :=
    (K12ChunkFold.start C lab d k hd off hm).ProverAssumptions (foldInput a) data hint
  soundness := by
    circuit_proof_start [startMain, foldInput]
    obtain ⟨hx, hr, hrho, hmsg, hn, hnext, he, hz⟩ := h_input
    have h0 := K12ChunkFold.eval_word_at env _ _ hmsg off (by omega)
    have h1 := K12ChunkFold.eval_word_at env _ _ hmsg (off + 1) (by omega)
    have h2 := K12ChunkFold.eval_word_at env _ _ hmsg (off + 2) (by omega)
    have hg := K12Base.eval_ext_at env _ _ he.1 0 hd
    obtain ⟨hfold, hsum⟩ := h_holds
    refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inr trivial, Or.inr trivial⟩
    · simpa only [K12ChunkFold.start, circuit_norm, hx.1.1] using hfold trivial
    · simpa only [K12ChunkFold.decodeE, K12ChunkFold.msgE, circuit_norm,
        ← hmsg, eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval] using hsum trivial
    · exact hg
    · simp only [eval_vector, Vector.map_replicate, circuit_norm]
  completeness := by
    circuit_proof_start [startMain, foldInput]
    obtain ⟨hx, hr, hrho, hmsg, hn, hnext, he, hz⟩ := h_input
    have h0 := K12ChunkFold.eval_word_at env.toEnvironment _ _ hmsg off (by omega)
    have h1 := K12ChunkFold.eval_word_at env.toEnvironment _ _ hmsg (off + 1) (by omega)
    have h2 := K12ChunkFold.eval_word_at env.toEnvironment _ _ hmsg (off + 2) (by omega)
    refine ⟨h_assumptions, ?_⟩
    simpa only [K12ChunkFold.decodeE, K12ChunkFold.msgE, circuit_norm,
      ← hmsg, eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval] using h_assumptions.2

def roundMain (slot : Fin n) (off0 off2 : Nat)
    (hm0 : off0 + 3 ≤ msgWords d) (hm2 : off2 + 3 ≤ msgWords d)
    (a : Var (Input C n d) (F P)) : Circuit (F P) (Var (Cells C n) (F P)) := do
  let folded ← K12ChunkFold.round C lab d k hd off0 off2 hm0 hm2 (foldInput a)
  return ⟨folded, a.x.sum, a.x.eps, a.x.gamma.set slot.val a.hint.drawn.elems[0]⟩

instance roundElaborated (slot : Fin n) (off0 off2 : Nat)
    (hm0 : off0 + 3 ≤ msgWords d) (hm2 : off2 + 3 ≤ msgWords d) :
    ElaboratedCircuit (F P) (Input C n d) (Cells C n)
      (roundMain C n lab d k hd slot off0 off2 hm0 hm2) := by
  elaborate_circuit

def round (slot : Fin n) (off0 off2 : Nat)
    (hm0 : off0 + 3 ≤ msgWords d) (hm2 : off2 + 3 ≤ msgWords d) :
    GeneralFormalCircuit (F P) (Input C n d) (Cells C n) where
  main := roundMain C n lab d k hd slot off0 off2 hm0 hm2
  Spec a o data :=
    (K12ChunkFold.round C lab d k hd off0 off2 hm0 hm2).Spec (foldInput a) o.fold data ∧
    o.sum = a.x.sum ∧ o.eps = a.x.eps ∧
      o.gamma = a.x.gamma.set slot.val a.hint.drawn.elems[0]
  ProverAssumptions a data hint :=
    (K12ChunkFold.round C lab d k hd off0 off2 hm0 hm2).ProverAssumptions (foldInput a) data hint
  soundness := by
    circuit_proof_start [roundMain, foldInput]
    obtain ⟨hx, hr, hrho, hmsg, hn, hnext, he, hz⟩ := h_input
    have hg := K12Base.eval_ext_at env _ _ he.1 0 hd
    refine ⟨⟨?_, ?_⟩, Or.inr trivial⟩
    · simpa only [K12ChunkFold.round, circuit_norm, hx.1.1] using h_holds trivial
    · have hgamma := hx.2.2.2
      rw [eval_vector] at hgamma
      have hg' : eval env input_var_hint_drawn_elems[0] = input_hint_drawn_elems[0] := by
        simpa only [ProvableStruct.eval_eq_eval] using hg
      simp only [eval_vector, Vector.map_set, hgamma, hg']
  completeness := by
    circuit_proof_start [roundMain, foldInput]
    exact h_assumptions

end Rows

end FlashVerify.Lane.Prox.K12ChunkFoldHistory
