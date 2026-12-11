import FlashVerify.Lane.Batch.K9Step
import FlashVerify.Lane.Batch.K9AddRows

/-!
# K9-C: semantic splice preparation for Lookup's door chunk

Lookup's `K8Claims.BatchRows` has exactly the fields supplied by
`K9AddRows.batchRows_fields`. At integration the constructor is
`⟨K9AddRows.Adds, K9AddRows.adds_sound, K9AddRows.adds_complete⟩`.
No Lookup file or abstract replacement for its interface is introduced here.

These lemmas compose the existing *semantic* Adds relation and upstream blocks. They do not
turn its guards or `words` field into constraints, and do not establish chunk soundness.
In particular `consume_of_rows` must retain K8's actual equation generation, `middle` after
runs, SelfOK, coefficient effects and RkOK. The K9 batching draw must be fed by RoundFactD with
the same carried rho. This file creates no cut between that draw and the door.

See ../out/REPORT.md for the validation status and the remaining circuit obligations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9Chunk

open FlashVerify.Contract (P blockStep)
open VerifiableInference.Desc (Claim)

/-- The prefix/K8/suffix splice, including an empty prefix or suffix. This is the semantic
composition that `K8Claims.addList_at_base` requests of its BatchRows instance. -/
theorem addList_splice_rows (b : Nat) (logged k8 : List Claim)
    (f p q g : OnBytes.Model.Fork)
    (hp : K9AddRows.Adds f (logged.take b) p) (hk : K9AddRows.Adds p k8 q)
    (hs : K9AddRows.Adds q (logged.drop b) g) :
    VerifiableInference.Desc.K9.addList f (K9One.splice b k8 logged) = .ok g :=
  K9AddRows.adds_sound (K9AddRows.adds_append (K9AddRows.adds_append hp hk) hs)

/-- The actual roundless adds decision at the full part. The successful claim-generation
premise includes the record effects of the claim runs; no commutation is assumed. -/
theorem adds_decide_of_rows (p : VerifiableInference.Desc.K9.Where) (piece : Nat)
    (what : String) (claims : K9Seq.Part → Except String (List Claim × K9Seq.Part))
    (s t : K9Seq.Part) (cs : List Claim) (g : OnBytes.Model.Fork)
    (hh : s.L.handed = true) (hc : claims s = .ok (cs, t))
    (ha : K9AddRows.Adds t.F cs g) :
    (VerifiableInference.Desc.K9.adds (Cl := Claim) K9Seq.partLens p piece what claims).decide
      s [] [] = .ok { t with F := g } := by
  have hg := K9AddRows.adds_sound ha
  simp only [VerifiableInference.Desc.K9.adds, VerifiableInference.Desc.K9.Lens.part,
    K9Seq.partLens, VerifiableInference.Desc.K9.there, VerifiableInference.Desc.K9.need,
    bind, Except.bind, hh, hc, hg, pure, Except.pure, ↓reduceIte]

/-- Draw and rows compose into upstream's batching block, on the exact full part. The draw
projection `hR` binds momentsOk/ledgerEmpty; its construction is still a K9-C obligation. -/
theorem batch_blockStep_of_rows (p : VerifiableInference.Desc.K9.Where) (ft : Nat)
    (s : K9Seq.Part) (i : K9Batch.DrawIn (F P)) (o : K9Batch.DrawCells (F P))
    (hR : K9Batch.Rel i.st s) (hS : K9Batch.Spec p.rows i o)
    (claims : K9Seq.Part → Except String (List Claim × K9Seq.Part))
    (t : K9Seq.Part) (cs : List Claim) (g : OnBytes.Model.Fork)
    (hc : claims (K9Batch.drawPart p.rows (K9Batch.eOf i.chi) s) = .ok (cs, t))
    (ha : K9AddRows.Adds t.F cs g) :
    blockStep ft (VerifiableInference.Desc.K9.batch K9Seq.partLens p claims) s
      ([K9Batch.viewOf i.chi], []) = some { t with F := g } := by
  apply (K9Batch.batch_step K9Seq.partLens p ft rfl hR hS claims).2
  exact adds_decide_of_rows p p.piece "the segment's" claims
    (K9Batch.drawPart p.rows (K9Batch.eOf i.chi) s) t cs g rfl hc ha

end FlashVerify.Lane.Batch.K9Chunk

