import FlashVerify.Lane.Batch.K13Cost
import FlashVerify.Pilot.CutDigest

/-!
# Values-only K13 cut and hash reader

`base` replaces the full touched-state serializer by a fixed-width field
payload and a deterministic, plan-specialized recipe. The recipe is not
assumed injective: equality of payloads gives equality of its result.
`Rel` requires that result to be the actual touched part. This is a partial
state relation, not a claim that every state has a short recipe.

The payload is exactly the input of the supplied `CutDigest.Gadget H`.
No `Ser`, number lengths, tensor vectors or independent shape flags enter
the payload unless the caller explicitly puts them there. The residual log
and existing pile log keep their current meaning and width. `checked_read`
uses the actual hash circuit's spec, not a free hash-equality witness.

Still required to instantiate this for K13: a concrete replay recipe from
the already carried delta/claim handles, with its producer law. A host Lean
function `rebuild` is not an in-circuit implementation of that recipe.
-/

set_option autoImplicit false
set_option Elab.async false

namespace FlashVerify.Lane.Batch.K13ValueCore

open FlashVerify.Contract FlashVerify.Serial FlashVerify.Pilot

abbrev Values (n : Nat) := fields n

def payload (n : Nat) : Ledger.BlobFor (Values n (F P)) :=
  Ledger.BlobFor.ofProvable (Values n)

theorem payload_cells (n : Nat) (v : Values n (F P)) :
    (payload n).cells v = v.toList := rfl

theorem payload_bytes (n : Nat) (v : Values n (F P)) :
    ((payload n).bytes v).size = 8 * n := by
  rw [Ledger.BlobFor.bytes_size, payload_cells, Vector.length_toList]

section Base
variable {S A R : Type} [Ser R] (pt : Parting S A R)
    (H : CutHashI) (hH : H.InStatement) (n : Nat) (rebuild : Values n (F P) → A)

def base : StateRelR S where
  Cells := K13Core.BaseCore
  Rel x s := (allInLog R).rel.Rel x.2 (pt.other s) ∧
    ∃ v : Values n (F P), pt.get s = rebuild v ∧
      K13Core.handle x.1 = (payload n).handle H v
  unique x s t hs ht := by
    obtain ⟨hs, v, hv, hh⟩ := hs
    obtain ⟨ht, w, hw, hh'⟩ := ht
    rcases (payload n).eq_or_collision H (hh.symm.trans hh') with he | hc
    · rcases (allInLog R).rel.unique x.2 _ _ hs ht with hr | hc
      · exact Or.inl (pt.inj s t (hv.trans ((congrArg rebuild he).trans hw.symm)) hr)
      · exact Or.inr hc
    · exact Or.inr (hH hc)

theorem read {x : (base pt H hH n rebuild).Cells (F P)} {s : S}
    (hs : (base pt H hH n rebuild).Rel x s) (v : Values n (F P))
    (hh : K13Core.handle x.1 = (payload n).handle H v) :
    rebuild v = pt.get s ∨ HashCollision := by
  obtain ⟨_, w, hw, hh'⟩ := hs
  rcases (payload n).eq_or_collision H (hh.symm.trans hh') with he | hc
  · exact Or.inl ((congrArg rebuild he).trans hw.symm)
  · exact Or.inr (hH hc)

/-- The reader uses exactly the values hashed by the chosen gadget.
Its decoder cannot be a separate prover-supplied state. -/
theorem checked_read (G : CutDigest.Gadget H (Values n))
    {x : (base pt H hH n rebuild).Cells (F P)} {s : S}
    (hs : (base pt H hH n rebuild).Rel x s) {v : Values n (F P)}
    {d : Digest32 (F P)} {data : ProverData (F P)} (hc : G.circuit.Spec v d data)
    (hd : K13Core.handle x.1 = digestOf d) :
    rebuild v = pt.get s ∨ HashCollision :=
  read pt H hH n rebuild hs v (hd.trans (G.sound v d data hc))

theorem transport {x : (base pt H hH n rebuild).Cells (F P)} {s t : S}
    (hs : (base pt H hH n rebuild).Rel x s) (hf : pt.other t = pt.other s)
    (v : Values n (F P)) (hv : pt.get t = rebuild v) (d : K13Core.Handle (F P))
    (hd : K13Core.handle d = (payload n).handle H v) :
    (base pt H hH n rebuild).Rel (d, x.2) t := by
  refine ⟨?_, v, hv, hd⟩
  change (allInLog R).rel.Rel x.2 (pt.other t)
  rw [hf]
  exact hs.1

theorem checked_transport (G : CutDigest.Gadget H (Values n))
    {x : (base pt H hH n rebuild).Cells (F P)} {s t : S}
    (hs : (base pt H hH n rebuild).Rel x s) (hf : pt.other t = pt.other s)
    {v : Values n (F P)} (hv : pt.get t = rebuild v)
    {d : Digest32 (F P)} {data : ProverData (F P)} (hc : G.circuit.Spec v d data)
    (out : K13Core.Handle (F P)) (hd : K13Core.handle out = digestOf d) :
    (base pt H hH n rebuild).Rel (out, x.2) t :=
  transport pt H hH n rebuild hs hf v hv out (hd.trans (G.sound v d data hc))

theorem base_size : ProvableType.size (base pt H hH n rebuild).Cells = 28 := rfl

end Base

def proof (H : CutHashI) (hH : H.InStatement) (n : Nat)
    (rebuild : Values n (F P) → K13Seq.ProofPart)
    (lay : OnBytes.Model.WsLay) (shape : OnBytes.Params.LinShape) :
    StateRelR VerifiableInference.Desc.First.S :=
  K13Core.recipes K13Pile.firstLens (base K13Seq.proofParting H hH n rebuild)
    K13Pile.recipeC (K13Pile.interpRow lay shape)

def key {β : Type} [Ser β] (H : CutHashI) (hH : H.InStatement) (n : Nat)
    (rebuild : Values n (F P) → K13Seq.KeyPart)
    (lay : OnBytes.Model.WsLay) (shape : OnBytes.Params.LinShape) :
    StateRelR (VerifiableInference.Desc.Key.ChainState β) :=
  K13Core.recipes K13Core.keyLens (base K13Seq.keyParting H hH n rebuild)
    K13Pile.recipeC (K13Pile.interpRow lay shape)

theorem proof_size (H : CutHashI) (hH : H.InStatement) (n : Nat)
    (rebuild : Values n (F P) → K13Seq.ProofPart)
    (lay : OnBytes.Model.WsLay) (shape : OnBytes.Params.LinShape) :
    ProvableType.size (proof H hH n rebuild lay shape).Cells = 49 := rfl

theorem key_size {β : Type} [Ser β] (H : CutHashI) (hH : H.InStatement) (n : Nat)
    (rebuild : Values n (F P) → K13Seq.KeyPart)
    (lay : OnBytes.Model.WsLay) (shape : OnBytes.Params.LinShape) :
    ProvableType.size (key (β := β) H hH n rebuild lay shape).Cells = 49 := rfl

/-- Actual hash gadget for this fixed-width stream, through CutHashI. -/
def hash (n : Nat) [NeZero n] (h2 : 2 ≤ n) (hlen : 8 * (n + 2) < 2 ^ 64) :
    CutDigest.Gadget stateHashI (Values n) :=
  CutDigest.blake2b (Values n) h2 hlen

theorem hash_calls (n : Nat) (h2 : 2 ≤ n) :
    Transcript.Call.nf (n + 2 - 4) + 1 = K13Cost.compressions n := by
  unfold Transcript.Call.nf K13Cost.compressions
  have he : n + 2 - 4 + 4 = n + 2 := by omega
  rw [he]
  omega

theorem within_budget {n cap : Nat} (h : n + 2 ≤ 16 * cap) :
    K13Cost.compressions n ≤ cap := by
  unfold K13Cost.compressions
  omega


end FlashVerify.Lane.Batch.K13ValueCore
