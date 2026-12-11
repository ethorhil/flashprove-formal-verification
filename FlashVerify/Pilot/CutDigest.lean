import FlashVerify.Pilot.CutHash
import FlashVerify.Compose.StateBytes
import FlashVerify.Narrow.Vertex
import FlashVerify.Transcript.Draws
import FlashVerify.Contract.Blob

/-!
# The cut digest as 32 byte cells (step 4 groundwork G2)

A chunk's public `digIn`/`digOut` are 32 byte cells, `stateHash` of the cut cells' canonical bytes.
`CutDigest.circuit M`: `CutHash` over the cells of `M`, then each of the four digest words as eight
range-checked bytes (`DWord`). The same gadget the K3 chunk row runs twice inline, here for any cell
type of at least two cells. A many-row chunk's entry and exit circuits are this gadget
(`ChunkVm.Std`).
-/

namespace FlashVerify.Pilot.CutDigest

open FlashVerify.Contract (Digest32 digestOf stateHash StateRel CutHashI stateHashI)
open FlashVerify.Narrow
open FlashVerify.Draw (P P_eq)

/-- The cell relation whose canonical bytes the digest hashes (only its cell type matters). -/
def rel (M : TypeMap) [ProvableType M] : StateRel Unit := ⟨M, fun _ => ()⟩

/-- Two `Ok` digest words read as bytes: the canonical bytes of the cells behind the four words. -/
theorem dig_of {M : TypeMap} [ProvableType M] (D : Vector (Word (F P)) 4) (y : M (F P))
    (c0 c1 c2 c3 : U64 (F P))
    (hs : CutHash.Spec (ProvableType.toElements y) D) (h0 : DWord.Spec D[0] c0)
    (h1 : DWord.Spec D[1] c1) (h2 : DWord.Spec D[2] c2) (h3 : DWord.Spec D[3] c3) :
    digestOf (NVertex.dBytes c0 c1 c2 c3) =
      stateHash (Contract.Ledger.stateBytesCanon (rel M) y) := by
  have t : ∀ (w : Word (F P)) (c : U64 (F P)), DWord.Spec w c → G.toU c = w.toU :=
    fun w c h => by rw [← (packV_ok h.1).2, h.2]
  unfold Contract.digestOf NVertex.dBytes
  rw [← Bytes.bytes32_toBA h0.1 h1.1 h2.1 h3.1 0 0 0 0, Leaf.bytes32_eq]
  simp only [t _ _ h0, t _ _ h1, t _ _ h2, t _ _ h3]
  rw [show [D[0].toU, D[1].toU, D[2].toU, D[3].toU] = D.toList.map Word.toU by
    rw [Log.Absorb.toList4]; rfl, hs.2]
  unfold Contract.Ledger.stateBytesCanon Log.cellBytes
  rw [List.map_map]
  rfl

variable (M : TypeMap) [ProvableType M] [NeZero (ProvableType.size M)] (h2 : 2 ≤ ProvableType.size M)
  (hL : 8 * (ProvableType.size M + 2) < 2 ^ 64)

def main (x : Var M (F P)) : Circuit (F P) (Var Digest32 (F P)) := do
  let dg ← CutHash.circuit (ProvableType.size M) h2 hL (ProvableType.toElements x)
  let a0 ← DWord.circuit dg[0]
  let a1 ← DWord.circuit dg[1]
  let a2 ← DWord.circuit dg[2]
  let a3 ← DWord.circuit dg[3]
  return NVertex.dBytes a0 a1 a2 a3

instance elaborated : ElaboratedCircuit (F P) M Digest32 (main M h2 hL) := by
  elaborate_circuit

/-- The digest's spec: `stateHash` of the cells' canonical bytes. -/
def Spec (x : M (F P)) (d : Digest32 (F P)) : Prop :=
  digestOf d = stateHash (Contract.Ledger.stateBytesCanon (rel M) x)

theorem soundness : GeneralFormalCircuit.Soundness (F P) (main M h2 hL) (fun _ _ => True)
    (fun x d _ => Spec M x d) := by
  circuit_proof_start [main]
  obtain ⟨hc, h0, h1, h2', h3⟩ := h_holds
  refine ⟨?_, by simp [CutHash.circuit, DWord.circuit]⟩
  rw [NVertex.map_dBytes]
  have hs := hc trivial
  rw [← ProvableType.toElements_eval, h_input] at hs
  have g0 := h0 trivial
  have g1 := h1 trivial
  have g2 := h2' trivial
  have g3 := h3 trivial
  simp only [circuit_norm, DWord.circuit] at g0 g1 g2 g3
  obtain ⟨D, hD⟩ : ∃ D : Vector (Word (F P)) 4,
      (eval env ((CutHash.circuit (ProvableType.size M) h2 hL).output (ProvableType.toElements input_var) i₀) :
        Vector (Word (F P)) 4) = D := ⟨_, rfl⟩
  have eD : ∀ k (hk : k < 4), ProvableStruct.eval env
      ((CutHash.circuit (ProvableType.size M) h2 hL).output (ProvableType.toElements input_var) i₀)[k] = D[k] :=
    fun k hk => by rw [← hD, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  rw [hD] at hs
  have hl : (CutHash.circuit (ProvableType.size M) h2 hL).localLength (ProvableType.toElements input_var) =
      ProvableType.size M * 9 + (2 + (2 + (2 + (2 + (Transcript.Call.nf (ProvableType.size M + 2 - 4) + 1) *
        (8 * 2))))) := by
    simp only [CutHash.circuit, circuit_norm]
  rw [eD 0 (by decide), hl] at g0
  rw [eD 1 (by decide), hl] at g1
  rw [eD 2 (by decide), hl] at g2
  rw [eD 3 (by decide), hl] at g3
  exact dig_of D input _ _ _ _ hs g0 g1 g2 g3

theorem completeness : GeneralFormalCircuit.Completeness (F P) (main M h2 hL) (fun _ _ _ => True)
    (fun x d _ => Spec M x d) := by
  circuit_proof_start [main]
  obtain ⟨hc, h0, h1, h2', h3⟩ := h_env
  have hcs : CutHash.Spec (Vector.map (Expression.eval env.toEnvironment) (ProvableType.toElements input_var))
      (eval env.toEnvironment
        ((CutHash.circuit (ProvableType.size M) h2 hL).output (ProvableType.toElements input_var) i₀)) :=
    (hc trivial).2
  obtain ⟨D, hD⟩ : ∃ D : Vector (Word (F P)) 4,
      (eval env.toEnvironment
        ((CutHash.circuit (ProvableType.size M) h2 hL).output (ProvableType.toElements input_var) i₀) :
        Vector (Word (F P)) 4) = D := ⟨_, rfl⟩
  have eD : ∀ k (hk : k < 4), ProvableStruct.eval env.toEnvironment
      ((CutHash.circuit (ProvableType.size M) h2 hL).output (ProvableType.toElements input_var) i₀)[k] = D[k] :=
    fun k hk => by rw [← hD, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  rw [hD, ← ProvableType.toElements_eval, h_input] at hcs
  have ok : ∀ k (hk : k < 4), (ProvableStruct.eval env.toEnvironment
      ((CutHash.circuit (ProvableType.size M) h2 hL).output (ProvableType.toElements input_var) i₀)[k]).Ok :=
    fun k hk => by rw [eD k hk]; exact hcs.1 ⟨k, hk⟩
  have g0 := (h0 (ok 0 (by decide))).2
  have g1 := (h1 (ok 1 (by decide))).2
  have g2 := (h2' (ok 2 (by decide))).2
  have g3 := (h3 (ok 3 (by decide))).2
  simp only [circuit_norm, DWord.circuit] at g0 g1 g2 g3
  have hl : (CutHash.circuit (ProvableType.size M) h2 hL).localLength (ProvableType.toElements input_var) =
      ProvableType.size M * 9 + (2 + (2 + (2 + (2 + (Transcript.Call.nf (ProvableType.size M + 2 - 4) + 1) *
        (8 * 2))))) := by
    simp only [CutHash.circuit, circuit_norm]
  rw [eD 0 (by decide), hl] at g0
  rw [eD 1 (by decide), hl] at g1
  rw [eD 2 (by decide), hl] at g2
  rw [eD 3 (by decide), hl] at g3
  refine ⟨⟨trivial, ok 0 (by decide), ok 1 (by decide), ok 2 (by decide), ok 3 (by decide)⟩, ?_⟩
  rw [NVertex.map_dBytes]
  exact dig_of D input _ _ _ _ hcs g0 g1 g2 g3

/-- **The cut digest** as a general circuit: sound for any cells (the spec is `stateHash` of their
canonical bytes); an honest prover gets the same spec. -/
def circuit : GeneralFormalCircuit (F P) M Digest32 where
  main := main M h2 hL
  elaborated := elaborated M h2 hL
  Spec x d _ := Spec M x d
  ProverSpec x d _ := Spec M x d
  soundness := soundness M h2 hL
  completeness := completeness M h2 hL

/-! ## The interface: a cut-digest gadget for a hash `H` (PLAN decision 12)

Lanes use cut digests and blob handles only through `Gadget H M`: a circuit whose spec is that the 32
output cells spell `H.hash` of the cells' canonical bytes (`BlobFor.handle`). Today's instance is
`blake2b` (BLAKE2b, `stateHashI`); step 5 may add a Poseidon2 one without touching the lanes. -/

omit [NeZero (ProvableType.size M)] in
/-- At the statement's hash, a handle is the cut digest. -/
theorem handle_stateHashI (x : M (F P)) :
    (Contract.Ledger.BlobFor.ofProvable M).handle stateHashI x =
      stateHash (Contract.Ledger.stateBytesCanon (rel M) x) := rfl

end FlashVerify.Pilot.CutDigest

namespace FlashVerify.Pilot.CutDigest

open FlashVerify.Contract (Digest32 digestOf stateHash CutHashI stateHashI)
open FlashVerify.Draw (P)

/-- **A cut-digest (or blob-handle) gadget for the hash `H`** on the cells of `M`. -/
structure Gadget (H : CutHashI) (M : TypeMap) [ProvableType M] where
  circuit : GeneralFormalCircuit (F P) M Digest32
  assume : ∀ x data, circuit.Assumptions x data
  sound : ∀ x d data, circuit.Spec x d data →
    digestOf d = (Contract.Ledger.BlobFor.ofProvable M).handle H x

/-- **The BLAKE2b instance** (today's statement hash). -/
def blake2b (M : TypeMap) [ProvableType M] [NeZero (ProvableType.size M)] (h2 : 2 ≤ ProvableType.size M)
    (hL : 8 * (ProvableType.size M + 2) < 2 ^ 64) : Gadget stateHashI M where
  circuit := circuit M h2 hL
  assume _ _ := trivial
  sound x d _ h := by rw [handle_stateHashI]; exact h

end FlashVerify.Pilot.CutDigest
