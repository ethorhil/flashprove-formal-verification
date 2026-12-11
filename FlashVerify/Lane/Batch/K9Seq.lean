import FlashVerify.Lane.Batch.K9Batch
import FlashVerify.Lane.Batch.K9One
import Johnson.Desc.First.Batch.Place

/-!
# K9-C: executable component sequences

These are components, not separately cut chunks. The draw, claim runs, additions and door belong
to Lookup's chunk C. The shut and clear belong to the suffix of K10's chunk D (contract 16.2).
No `Cuts`, cut hash, or standalone K9 `ChunkSpecR` is introduced here.

The door's part is upstream's entire `K9.Part`, including its statement `d`, not just the draw's
16 scalar cells. `K9Batch.Rel` describes only a projection of this part. It cannot supply the
uniqueness law of a `StateRelR Part`: the enclosing chunk must also carry the ledger arrays,
link context and statement. In particular, the two test flags in `K9Batch.Rel` must be tied to
the actual context and empty ledger, not supplied as independent witness flags.

The validation status and remaining component obligations are recorded in ../out/REPORT.md
from the repo root. The full-state relation for shut is in K9ShutState.lean.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9Seq

open FlashVerify.Contract (SeqSpec blockStep)
open VerifiableInference.Desc (Block Claim Link roundlessBlock namesOk orderOk)
open VerifiableInference.Desc.First (S)

abbrev Part := VerifiableInference.Desc.K9.Part

/-- Identity lens at the full upstream K9 part. No unproved lens laws are needed. -/
def partLens : VerifiableInference.Desc.K9.Lens Part :=
  ⟨some, fun _ s => s⟩

/-- Component positions use the named upstream block executables, at empty round/column input.
The enclosing arm determines where these positions occur; this definition places no cuts. -/
def roundlessSeq {T : Type} (ft : Nat) (bs : List (Block T Claim)) : SeqSpec where
  σ := T
  ω := fun _ => Unit
  step k s _ := (bs[k]?).bind fun b => blockStep ft b s ([], [])
  len := bs.length
  inh _ := ⟨()⟩

/-- The roundless door position, on the whole part that the upstream decision changes. -/
def doorSeq (ft : Nat) (p : VerifiableInference.Desc.K9.Where) : SeqSpec :=
  roundlessSeq ft [VerifiableInference.Desc.K9.oneEquation partLens p]

/-- A roundless `adds` position, used within the batching block, never as a new cut. -/
def addsSeq (ft : Nat) (p : VerifiableInference.Desc.K9.Where) (piece : Nat) (what : String)
    (claims : Part → Except String (List Claim × Part)) : SeqSpec :=
  roundlessSeq ft [VerifiableInference.Desc.K9.adds partLens p piece what claims]

/-- The actual frame block at the end of `Link.blocksInOrder`. -/
def clearedBlock (L : Link S Claim) : Block S Claim :=
  roundlessBlock (L.name ++ ": cleared") L.chain (some L.number)
    (L.hear.length + L.close.length + 3) L.clear

/-- The post-K10 suffix. `L.clear` is retained verbatim, including counts and pending-row effects.
This sequence must be spliced after the closing; it does not assert that a closing has run. -/
def shutClearSeq (ft : Nat) (p : VerifiableInference.Desc.K9.Where) (piece : Nat)
    (L : Link S Claim) : SeqSpec :=
  roundlessSeq ft [VerifiableInference.Desc.K9.shut p piece, clearedBlock L]

theorem door_step (ft : Nat) (p : VerifiableInference.Desc.K9.Where) (s : Part) :
    (doorSeq ft p).step 0 s () = (K9One.oneDecide partLens s).toOption := by
  change blockStep ft (VerifiableInference.Desc.K9.oneEquation partLens p) s ([], []) = _
  exact K9One.oneEquation_blockStep partLens p ft s

/-- An explicit successful `OneOk` supplies the executable door transition. The equation,
asRow and addRowP clauses inside `OneOk` still require their circuits in K9-C. -/
theorem door_step_of_oneOk (ft : Nat) (p : VerifiableInference.Desc.K9.Where) (s : Part)
    (x : VerifiableInference.Desc.K9.Equation × OnBytes.Model.Fork)
    (d' : VerifiableInference.Desc.K9.St Unit) (h : K9One.OneOk s x d') :
    (doorSeq ft p).step 0 s () = some { s with owed := none, F := x.2, d := d' } := by
  have hd := (K9One.oneEquation_ok_iff partLens p s
    { s with owed := none, F := x.2, d := d' } [] []).2 ⟨s, x, d', rfl, h, rfl⟩
  rw [K9One.oneEquation_decide] at hd
  rw [door_step, hd]
  rfl

/-- Upstream's shut is just the context update, with the live statement and fork preserved by
`S.putLink`. Its open-link test is explicit here. -/
theorem shut_blockStep (ft : Nat) (p : VerifiableInference.Desc.K9.Where) (piece : Nat)
    (s : S) (L : OnBytes.Model.LinkCtx) (hL : s.link? = some L) :
    blockStep ft (VerifiableInference.Desc.K9.shut (Cl := Claim) p piece) s ([], []) =
      some (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) := by
  change blockStep ft
    (roundlessBlock (Cl := Claim) "K9: the segment is shut" p.chain (some p.link) piece
      (fun t => do
        let C ← VerifiableInference.Desc.K9.there "K9.in-a-segment" t.link?
        pure (t.putLink (VerifiableInference.Desc.K9.closed C C.check.frame)))) s ([], []) = _
  rw [FlashVerify.Compose.blockStep_roundless]
  simp only [VerifiableInference.Desc.K9.there, hL, bind, Except.bind, pure, Except.pure,
    Except.toOption]

theorem clear_blockStep (ft : Nat) (L : Link S Claim) (s : S) :
    blockStep ft (clearedBlock L) s ([], []) = (L.clear s).toOption :=
  FlashVerify.Compose.blockStep_roundless ft _ _ _ _ L.clear s

/-- The missing `intake_link` premise follows from the actual upstream plan test. -/
theorem namesOk_nodup {all order : List (Nat × String)} (h : namesOk all order = true) :
    order.Nodup := by
  have hp : (∀ r ∈ all, all.count r = 1 ∧ order.count r = 1) ∧
      (∀ r ∈ order, r ∈ all) := by
    simpa only [namesOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      List.contains_iff_mem] using h
  apply List.nodup_iff_count_eq_one.mpr
  intro r hr
  exact (hp.1 r (hp.2 r hr)).2

theorem orderOk_nodup {T Cl : Type} {bs : List (Block T Cl)} {order : List (Nat × String)}
    (h : orderOk bs order = true) : order.Nodup :=
  namesOk_nodup h

end FlashVerify.Lane.Batch.K9Seq

