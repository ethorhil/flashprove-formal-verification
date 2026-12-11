import FlashVerify.Serial.FirstRelHBlock
import FlashVerify.Lane.Lookup.K3Lloc

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, K3 record chunk: the erasure-congruence obligation for K3's `put` (ruling 242)

Ruling 242: K3's exit record form is `firstRelH` (`Serial/WholeRelH.lean`), written through
`Serial/FirstRelHBlock.lean`'s transport lemmas. Those lemmas leave one obligation per writer, the
**erasure-congruence obligation** (UNOWNED until ruling 242 gave K3's instance to this lane): the writer's
effect on `firstCore ∘ eraseForms` must be fixed by the old erased core (and the written values), and it
must keep the rest.

K3's writer is the decide's `(seatCalls claim).put s g G = (s.putFork G).hearLook g` (upstream
`Desc/First/Look/K3Seat.lean:52`). It reads and writes only `s.here` (the engine's fork `F`, the look
fields `fo`/`g`/`lookHeard`) and, when it refuses, `s.failed` (`S.mark`). `eraseForms` changes only
`st`, `check` and the stored forms inside `here` (`L`, `fr`, `row`), never `F`, `fo`, `g`, `lookHeard`,
`opened` or `failed`. So the obligation is PROVED here, not bound:

* `k3put_rest`: the put keeps `firstRest` (book, roots, out, req);
* **`k3put_erase`**: the put commutes with `eraseForms`;
* `k3put_core`: the put's core depends only on the core;
* `k3PutCore s0 c g G` (the core-level put, `s0` any state, unused beyond its type) and
  **`k3put_erased_core`**: `firstCore (eraseForms (put s g G)) = k3PutCore s0 (firstCore (eraseForms s)) g G`
  — K3's analogue of `PutRecErasedCore`, as a theorem;
* **`firstRelH_k3put`**: the record chunk's write: from the old record's `firstRelH` cells, new handle
  cells holding the handle of `k3PutCore` of the old erased core, and `Inv` of the new record, the cells
  `(c', x.2)` represent `put s g G`.

**Scope.** Relation layer only (`StateRelR S ErasedEq`); no Kind takes `firstRelH` before ruling 218's
step (2). `Inv` of the new record is left to the caller (it is `firstRelH`'s parameter, `RowsValid`
parked by ruling 215). Nothing consumes `firstRelH_k3put` yet: its consumer is the K3 record chunk
(`docs/lane-notes/K3-rowA-sizing.md` §8), whose Lean waits on the `claimRelD` re-base composite.

**First caller (ruling 216): none yet — PROVED, NOT WIRED.** The first caller will be the K3 record
chunk's soundness (`docs/lane-notes/K3-rowA-sizing.md` §8), citing `firstRelH_k3put` for its record
write; not written (waits on the `claimRelD` re-base composite and the `cs` split, rulings 242/247).
-/

namespace FlashVerify.Lane.Lookup.K3Rec

open FlashVerify.Pilot
open FlashVerify.Contract
open FlashVerify.Serial
open VerifiableInference.Desc.First (S Here)
open OnBytes.Model (Aff Fork)

/-- K3's record write: the decide's `seatCalls.put`, unfolded. -/
def k3put (s : S) (g : OnBytes.Model.Forest.Heard) (G : Fork) : S := (s.putFork G).hearLook g

theorem seat_put {Cl : Type} (claim : Aff → Cl) (s : S) (g : OnBytes.Model.Forest.Heard) (G : Fork) :
    (VerifiableInference.Desc.K3.seatCalls claim).put s g G = k3put s g G := rfl

/-- **The put keeps the rest.** -/
theorem k3put_rest (s : S) (g : OnBytes.Model.Forest.Heard) (G : Fork) :
    firstRest (k3put s g G) = firstRest s := by
  obtain ⟨st, book, roots, ro, fl, ck, out, here, req⟩ := s
  cases fl <;> cases here <;> simp only [k3put, S.putFork] <;> (try split_ifs) <;>
    simp only [S.hearLook, S.mark] <;> (try split_ifs) <;>
    rfl

/-- **The put commutes with erasure** (K3's erasure-congruence obligation, proved). -/
theorem k3put_erase (s : S) (g : OnBytes.Model.Forest.Heard) (G : Fork) :
    eraseForms (k3put s g G) = k3put (eraseForms s) g G := by
  obtain ⟨st, book, roots, ro, fl, ck, out, here, req⟩ := s
  cases fl <;> cases here <;> simp only [k3put, S.putFork, eraseForms, eraseHere] <;> (try split_ifs) <;>
    simp only [S.hearLook, S.mark] <;> (try split_ifs) <;> rfl

/-- The state with its core replaced by `c` (rest from `s0`). -/
def withCore (s0 : S) (c : FirstCore) : S :=
  { s0 with st := c.1, rowsOwed := c.2.1, failed := c.2.2.1, check := c.2.2.2.1, here := c.2.2.2.2 }

theorem withCore_self (s : S) : withCore s (firstCore s) = s := rfl

theorem firstCore_withCore (s0 : S) (c : FirstCore) : firstCore (withCore s0 c) = c := rfl

/-- **The put's core depends only on the core.** -/
theorem k3put_core (s s' : S) (h : firstCore s = firstCore s') (g : OnBytes.Model.Forest.Heard) (G : Fork) :
    firstCore (k3put s g G) = firstCore (k3put s' g G) := by
  obtain ⟨st, book, roots, ro, fl, ck, out, here, req⟩ := s
  obtain ⟨st', book', roots', ro', fl', ck', out', here', req'⟩ := s'
  simp only [firstCore, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  cases fl <;> cases here <;> simp only [k3put, S.putFork] <;> (try split_ifs) <;>
    simp only [S.hearLook, S.mark] <;> (try split_ifs) <;>
    rfl

/-- **K3's put at the core level** (`s0` supplies only the rest, which the core does not read). -/
def k3PutCore (s0 : S) (c : FirstCore) (g : OnBytes.Model.Forest.Heard) (G : Fork) : FirstCore :=
  firstCore (k3put (withCore s0 c) g G)

/-- **K3's instance of the erasure-congruence obligation** (the analogue of `PutRecErasedCore`, as a
theorem): the erased core after the put is `k3PutCore` of the erased core before. -/
theorem k3put_erased_core (s0 s : S) (g : OnBytes.Model.Forest.Heard) (G : Fork) :
    firstCore (eraseForms (k3put s g G)) = k3PutCore s0 (firstCore (eraseForms s)) g G := by
  rw [k3put_erase, k3PutCore]
  exact k3put_core (eraseForms s) (withCore s0 (firstCore (eraseForms s)))
    (firstCore_withCore s0 _).symm g G

section Block

variable {Inv : S → Prop} {H : CutHashI} {hH : H.InStatement} {k : ℕ} {Wc : Type}
  {cs : WitSplit FirstCore k Wc} {cb : Wc → ByteArray} {hcb : Function.Injective cb}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray}

/-- **The K3 record chunk's write on `firstRelH`**: the old record's cells, new handle cells holding the
handle of `k3PutCore` of the old erased core, and `Inv` of the new record give the new record's cells
(the log part copied). -/
theorem firstRelH_k3put (s0 : S) {x : ProvablePair HC RestCut (F P)} {s : S}
    (h : (firstRelH Inv H hH cs cb hcb HC absH).Rel x s) (g : OnBytes.Model.Forest.Heard) (G : Fork)
    (c' : HC (F P)) (hc : absH c' = cs.handleC H cb (k3PutCore s0 (firstCore (eraseForms s)) g G))
    (hI : Inv (k3put s g G)) :
    (firstRelH Inv H hH cs cb hcb HC absH).Rel (c', x.2) (k3put s g G) :=
  firstRelH_frame h (k3put_rest s g G) c' (by rw [k3put_erased_core s0]; exact hc) hI

end Block

end FlashVerify.Lane.Lookup.K3Rec
