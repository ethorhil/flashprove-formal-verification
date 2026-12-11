import FlashVerify.Lane.Layers.K4Claims
import FlashVerify.Lane.Batch.Claims

/-!
# Step 4.6 K4-3 (glue): K4's claim and after sites as CL-1 facts

K4's 12 instances are `blockAtC p` (`K4Claims.lean`). Here each of its sites is turned into the
fact Batch's ledger (`FlashVerify/Lane/Batch/Claims.lean`, CL-1) takes:

* `k4_front_runFact`, `k4_back_runFact`: a "front" / "back" run at order position `m.run` gives
  `ClaimAppend.RunFact` (the run part of the fact; `m.base` is free, both runs ignore the count).
* `k4_front_fact`, `k4_back_fact`: with the message's items decoding to the run's claims
  (`decClaims m.k m.items = some (ys, [])`), the full `ClaimAppend.Fact`, through Batch's
  `ClaimAppend.Fact.ofDec` (canonicity, `items` and `k` all come from decoding). For the per-run ledger (`InvR`, flag `logged`) use
  `(k4_front_fact …).factB b` (Batch's `ClaimAppend.Fact.factB`); K4's runs are logged.
* `k4_after_fact`: a "free-slot" run at position `k` gives `AfterFact` (only the order counter).

Canonicity is Batch's (CL-1 decision 2, `Fact.ofDec` / `decClaims_dec`), not re-proved here.
K4's claims are bare forms (`claimOf a = { form := a }`, `claims_are_forms`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Layers.K4

open OnBytes OnBytes.Model OnBytes.Model.Layer
open VerifiableInference.Desc (Block Claim)
open VerifiableInference.Desc.First (S)
open OnBytes.Desc.First.K4 (Par part? setPart frontOf blockAtC claimOf formsBack freeSlotOk)
open FlashVerify.Lane.Batch (ClaimAppend AfterFact decClaims)

variable {each : ℕ × String → List Claim → S → Except String Unit} {bs : List (Block S Claim)}
  {order : List (ℕ × String)}

/-- **Claim site "front", run part.** Block `i` is `blockAtC p` and the order's run `m.run` is
`(i, "front")`; the record is in a layers' link with part `q`, heard `o`, `frontOf` gives forms
`fs` and fork `F`; the test passes. Any `m.base`. -/
theorem k4_front_runFact {p : Par} {i : ℕ} {m : ClaimAppend} {t : S} {q : K4Part} {o : Own}
    {fs : Array Aff} {F : Fork}
    (hb : bs[i]? = some (blockAtC p)) (ho : order[m.run]? = some (i, "front"))
    (hq : part? t = some q) (hown : q.1.own = some o) (hf : frontOf p o q.1.F = some (fs, F))
    (he : each (i, "front") (fs.toList.map claimOf) (setPart t ({ q.1 with F := F }, q.2)) = .ok ()) :
    m.RunFact each bs order t (fs.toList.map claimOf) (setPart t ({ q.1 with F := F }, q.2)) := by
  refine ⟨(i, "front"), ho, frontRun p, ?_, (front_ok p _ _ _ _).2 ⟨q, o, fs, F, hq, hown, hf, rfl, rfl⟩, he⟩
  show ((bs[i]?).bind fun b => b.claims.lookup "front") = some (frontRun p)
  rw [hb]
  exact front_lookup p

/-- **Claim site "back", run part.** -/
theorem k4_back_runFact {p : Par} {i : ℕ} {m : ClaimAppend} {t : S} {q : K4Part} {o : Own}
    {fs : Array Aff} {F : Fork}
    (hb : bs[i]? = some (blockAtC p)) (ho : order[m.run]? = some (i, "back"))
    (hq : part? t = some q) (hown : q.1.own = some o) (hf : formsBack o q.1.F = some (fs, F))
    (he : each (i, "back") (fs.toList.map claimOf) (setPart t ({ q.1 with F := F }, q.2)) = .ok ()) :
    m.RunFact each bs order t (fs.toList.map claimOf) (setPart t ({ q.1 with F := F }, q.2)) := by
  refine ⟨(i, "back"), ho, backRun, ?_, (back_ok _ _ _ _).2 ⟨q, o, fs, F, hq, hown, hf, rfl, rfl⟩, he⟩
  show ((bs[i]?).bind fun b => b.claims.lookup "back") = some backRun
  rw [hb]
  exact back_lookup p

/-- **Claim site "front"** (12 sites): Batch's `ClaimAppend.Fact`. -/
theorem k4_front_fact {p : Par} {i : ℕ} {m : ClaimAppend} {t : S} {q : K4Part} {o : Own}
    {fs : Array Aff} {F : Fork}
    (hb : bs[i]? = some (blockAtC p)) (ho : order[m.run]? = some (i, "front"))
    (hq : part? t = some q) (hown : q.1.own = some o) (hf : frontOf p o q.1.F = some (fs, F))
    (he : each (i, "front") (fs.toList.map claimOf) (setPart t ({ q.1 with F := F }, q.2)) = .ok ())
    (hd : decClaims m.k m.items = some (fs.toList.map claimOf, [])) :
    m.Fact each bs order t (fs.toList.map claimOf) (setPart t ({ q.1 with F := F }, q.2)) :=
  ClaimAppend.Fact.ofDec (k4_front_runFact hb ho hq hown hf he) hd

/-- **Claim site "back"** (12 sites): Batch's `ClaimAppend.Fact`. -/
theorem k4_back_fact {p : Par} {i : ℕ} {m : ClaimAppend} {t : S} {q : K4Part} {o : Own}
    {fs : Array Aff} {F : Fork}
    (hb : bs[i]? = some (blockAtC p)) (ho : order[m.run]? = some (i, "back"))
    (hq : part? t = some q) (hown : q.1.own = some o) (hf : formsBack o q.1.F = some (fs, F))
    (he : each (i, "back") (fs.toList.map claimOf) (setPart t ({ q.1 with F := F }, q.2)) = .ok ())
    (hd : decClaims m.k m.items = some (fs.toList.map claimOf, [])) :
    m.Fact each bs order t (fs.toList.map claimOf) (setPart t ({ q.1 with F := F }, q.2)) :=
  ClaimAppend.Fact.ofDec (k4_back_runFact hb ho hq hown hf he) hd

/-- **After site "free-slot"** (12 sites): Batch's `AfterFact`, only the order counter `k`. -/
theorem k4_after_fact {p : Par} {i k : ℕ} {t : S} {q : K4Part} {o : Own}
    (hb : bs[i]? = some (blockAtC p)) (ho : order[k]? = some (i, "free-slot"))
    (hq : part? t = some q) (hown : q.1.own = some o)
    (hf : freeSlotOk p.hp.used o.wo.sFv q.1.F = true) :
    AfterFact bs order k t (setPart t q) := by
  refine ⟨(i, "free-slot"), ho, freeSlotRun p, ?_, (freeSlot_ok p _ _).2 ⟨q, o, hq, hown, hf, rfl⟩⟩
  show ((bs[i]?).bind fun b => b.after.lookup "free-slot") = some (freeSlotRun p)
  rw [hb]
  exact freeSlot_lookup p

end FlashVerify.Lane.Layers.K4
