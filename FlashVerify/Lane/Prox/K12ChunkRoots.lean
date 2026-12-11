import FlashVerify.Lane.Prox.K12ChunkRead
import FlashVerify.Narrow.Vertex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option Elab.async false

/-! Root decoding for the carried own-root slots. The four words are the
authenticated message's root words. Every byte is checked by DWord; there is
no independent root digest or assumed word-to-root binding. -/
namespace FlashVerify.Lane.Prox.K12ChunkRoots

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Bytes
open FlashVerify.Narrow.NVertex (dBytes)

abbrev Words := ProvableVector Word 4

def main (w : Var Words (F P)) : Circuit (F P) (Var Digest32 (F P)) := do
  let a ← DWord.circuit w[0]
  let b ← DWord.circuit w[1]
  let c ← DWord.circuit w[2]
  let d ← DWord.circuit w[3]
  return dBytes a b c d

instance elaborated : ElaboratedCircuit (F P) Words Digest32 main := by
  elaborate_circuit

def Spec (w : Words (F P)) (o : Digest32 (F P)) : Prop :=
  ∃ (a b c d : U64 (F P)), DWord.Spec w[0] a ∧ DWord.Spec w[1] b ∧
    DWord.Spec w[2] c ∧ DWord.Spec w[3] d ∧ o = dBytes a b c d

def circuit : GeneralFormalCircuit (F P) Words Digest32 where
  main := main
  Spec w o _ := Spec w o
  ProverAssumptions w _ _ := ∀ j : Fin 4, w[j].Ok
  soundness := by
    circuit_proof_start [main, DWord.circuit]
    obtain ⟨ha, hb, hc, hd⟩ := h_holds
    have h0 := congrArg (fun w : Words (F P) => w[0]) h_input
    have h1 := congrArg (fun w : Words (F P) => w[1]) h_input
    have h2 := congrArg (fun w : Words (F P) => w[2]) h_input
    have h3 := congrArg (fun w : Words (F P) => w[3]) h_input
    simp only [eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval] at h0 h1 h2 h3
    refine ⟨eval env (varFromOffset U64 i₀ : Var U64 (F P)),
      eval env (varFromOffset U64 (i₀ + 8) : Var U64 (F P)),
      eval env (varFromOffset U64 (i₀ + 8 + 8) : Var U64 (F P)),
      eval env (varFromOffset U64 (i₀ + 8 + 8 + 8) : Var U64 (F P)), ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [← h0] using ha
    · simpa only [← h1] using hb
    · simpa only [← h2] using hc
    · simpa only [← h3] using hd
    · exact FlashVerify.Narrow.NVertex.map_dBytes env _ _ _ _
  completeness := by
    circuit_proof_start [main, DWord.circuit]
    have h0 := congrArg (fun w : Words (F P) => w[0]) h_input
    have h1 := congrArg (fun w : Words (F P) => w[1]) h_input
    have h2 := congrArg (fun w : Words (F P) => w[2]) h_input
    have h3 := congrArg (fun w : Words (F P) => w[3]) h_input
    simp only [eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval] at h0 h1 h2 h3
    exact ⟨h0.symm ▸ h_assumptions 0, h1.symm ▸ h_assumptions 1,
      h2.symm ▸ h_assumptions 2, h3.symm ▸ h_assumptions 3⟩

theorem digest (w : Words (F P)) (o : Digest32 (F P)) (hs : Spec w o) :
    IsDigest o ∧ digestOf o = FlashVerify.Transcript.Call.wordsBA (w.toList.map wordOf) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := hs
  have normA := ha.1
  have normB := hb.1
  have normC := hc.1
  have normD := hd.1
  constructor
  · obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := normA
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := normB
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := normC
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := normD
    intro j
    fin_cases j <;> assumption
  · have hw (j : Nat) (hj : j < 4) (v : U64 (F P)) (hv : DWord.Spec w[j] v) :
        wordOf w[j] = FlashVerify.G.toU v := by
      rw [wordOf, ← hv.2]
      exact (FlashVerify.Narrow.packV_ok hv.1).2
    have hlist : w.toList = [w[0], w[1], w[2], w[3]] := by
      apply List.ext_getElem
      · simp
      · intro j hj hj'
        have hj4 : j < 4 := by simpa using hj
        interval_cases j <;> rfl
    rw [hlist]
    simp only [List.map_cons, List.map_nil]
    rw [hw 0 (by omega) a ha, hw 1 (by omega) b hb,
      hw 2 (by omega) c hc, hw 3 (by omega) d hd]
    have hu (v : U64 (F P)) (hn : v.Normalized) :
        Fmt.u64 (FlashVerify.G.toU v) =
          ⟨#[u8 v.x0, u8 v.x1, u8 v.x2, u8 v.x3, u8 v.x4, u8 v.x5, u8 v.x6, u8 v.x7]⟩ :=
      congrArg ByteArray.mk (long8_toU hn)
    apply ByteArray.ext
    simp [digestOf, toBA, dBytes, FlashVerify.Transcript.Call.wordsBA,
      hu a normA, hu b normB, hu c normC, hu d normD, ByteArray.data_append]

end FlashVerify.Lane.Prox.K12ChunkRoots
