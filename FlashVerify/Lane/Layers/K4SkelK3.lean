import Johnson.Desc.First.K4.Returns.RunShape
import Johnson.Top.H.K3RunsLaw
import Johnson.Top.H.Keep.K3Block
import Johnson.Desc.First.Look.K03States
import Johnson.Desc.ProofFile.Lot.K3
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3 objects / guests keep `PlanEnv` (frame lemmas for CL-1e's shared `Inv`)

K4-front's skeleton law (`K4Skel.k4front_skelLawP`) needs `Inv := PlanEnv p.P`, which reads only the
owner `s.own?` (its `v.y`, `v.sc`). Batch's fold threads ONE `Inv` through every run of the stretch,
so the K3 objects and guests runs must keep it too.

* `own?_putFork`: `putFork` never changes `own?` (it writes only the ledger `F` of the part).
* `objectsRun_planEnv`: a successful objects run at any seat whose `mark` is `putFork` (both K3
  seats, `seatOf_mark`) keeps `PlanEnv P`.
* `guestsRun_planEnv`: a successful guests run returns the state unchanged, so keeps `PlanEnv P`.

Only definitions (`putFork`, `own?`, `seatCalls`/`seatDigits`, `objectsRun`, `guestsRun`) are
unfolded; no `Honest` lemma, no `RunLaw.follows`. The lane's `K3Claims.objectsR` / `guestsR`
(`Lane/Lookup/K3Claims.lean`) have the same bodies as upstream's `objectsRun` / `guestsRun []`.
-/

namespace FlashVerify.Lane.Layers.K4SkelK3
open OnBytes OnBytes.Model
open OnBytes.Model.Layer (Pub)
open VerifiableInference.Desc.First (S)
open OnBytes.Desc.First.K4.Rt (PlanEnv)
open VerifiableInference.OnPublicFiles (objectsRun guestsRun seatOf)

/-- `putFork` writes only the part's ledger: the owner is untouched. -/
theorem own?_putFork (s : S) (F : Fork) : (s.putFork F).own? = s.own? := by
  unfold S.putFork
  split
  · rename_i a h
    simp only [S.own?, h]
  · rename_i a h
    simp only [S.own?, h]
  · rename_i a h
    split
    · simp only [S.own?, h]
    · rfl
  · rfl

theorem planEnv_putFork {P : Pub} {s : S} (F : Fork) (h : PlanEnv P s) :
    PlanEnv P (s.putFork F) := by
  intro o ho
  rw [own?_putFork] at ho
  exact h o ho

/-- Both K3 seats mark by setting the ledger (any claim maker). -/
theorem seatOf_mark {Cl : Type} (claim : Aff → Cl) (d : Bool) (s : S) (G : Fork) :
    (seatOf claim d).mark s G = s.putFork G := by
  cases d <;> rfl

/-- A successful objects run, at a seat whose mark is `putFork`, keeps `PlanEnv`. -/
theorem objectsRun_planEnv_of_mark {Cl : Type} {seat : VerifiableInference.Desc.K3.Seat S Cl}
    (hm : ∀ s G, seat.mark s G = s.putFork G) {P : Pub} {n : Nat} {s s' : S} {cs : List Cl}
    (h : objectsRun seat n s = .ok (cs, s')) (hI : PlanEnv P s) : PlanEnv P s' := by
  unfold objectsRun at h
  cases hF : seat.fork s with
  | none => simp [hF, VerifiableInference.Desc.named, bind, Except.bind] at h
  | some F =>
    cases hg : seat.heard s with
    | none => simp [hF, hg, VerifiableInference.Desc.named, bind, Except.bind] at h
    | some g =>
      simp only [hF, hg, VerifiableInference.Desc.named, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rw [hm]
      exact planEnv_putFork _ hI

/-- **Objects keeps `PlanEnv`**, at either K3 seat (calls `false`, digits `true`). -/
theorem objectsRun_planEnv {Cl : Type} (claim : Aff → Cl) (d : Bool) {P : Pub} {n : Nat}
    {s s' : S} {cs : List Cl} (h : objectsRun (seatOf claim d) n s = .ok (cs, s'))
    (hI : PlanEnv P s) : PlanEnv P s' :=
  objectsRun_planEnv_of_mark (seatOf_mark claim d) h hI

/-- The instance at K3's claim maker `K3Lot.ofForm`. -/
theorem objectsRun_ofForm_planEnv (d : Bool) {P : Pub} {n : Nat} {s s' : S}
    {cs : List VerifiableInference.Desc.Claim}
    (h : objectsRun (seatOf K3Lot.ofForm d) n s = .ok (cs, s')) (hI : PlanEnv P s) :
    PlanEnv P s' :=
  objectsRun_planEnv K3Lot.ofForm d h hI

/-- A successful guests run returns the state it was given. -/
theorem guestsRun_same {Cl : Type} (guests : List (VerifiableInference.Desc.First.Look.Guest S Cl))
    {n : Nat} {s s' : S} {cs : List Cl} (h : guestsRun guests n s = .ok (cs, s')) : s' = s := by
  unfold guestsRun at h
  cases ho : (guests.mapM fun (g : VerifiableInference.Desc.First.Look.Guest S Cl) => g.form s) with
  | none => simp [ho, VerifiableInference.Desc.named] at h
  | some l =>
    simp only [ho, Option.map_some, VerifiableInference.Desc.named, Except.ok.injEq,
      Prod.mk.injEq] at h
    exact h.2.symm

/-- **Guests keeps `PlanEnv`** (any guest list, in particular the empty one of `theOwn`). -/
theorem guestsRun_planEnv {Cl : Type} (guests : List (VerifiableInference.Desc.First.Look.Guest S Cl))
    {P : Pub} {n : Nat} {s s' : S} {cs : List Cl} (h : guestsRun guests n s = .ok (cs, s'))
    (hI : PlanEnv P s) : PlanEnv P s' := by
  rw [guestsRun_same guests h]
  exact hI

end FlashVerify.Lane.Layers.K4SkelK3
