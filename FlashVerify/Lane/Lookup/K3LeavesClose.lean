import FlashVerify.Lane.Batch.Claims
import FlashVerify.Lane.Lookup.K3Open
import Johnson.Top.H.EqPort.EqBits

/-!
# Lane Lookup, card K3-4b: the leaves' sumcheck is closed in the tail claims

`K3Open.openV_eq` leaves the leaves' sumcheck open (no row). In the proof file the row is made in
the tail claims, `eqCounts` (Johnson/Desc/First/TailClaims/Equations.lean:170):
`eqPscRow g.leaves oneE`, emitted as ONE claim with a run on BZ row 0, factor
`eps · leavesA` (`leavesA` set in `toHeard`, K3LookupGeneral.lean:299).

Exported (Batch's tail-claims rows cite these):
* `leavesClaim tl g`: that claim.
* **`eqCounts_leaves`**: a yes of `eqCounts` pushes `leavesClaim tl g` first (then the two bit
  claims), and its guard says the leaves' Psc was still open (`rowMade = false`, as `openV` left
  it) and is closed now (the masking slots hidden by `hideRun`).
* `LeavesFact`: CL-1's `ClaimAppend.Fact` for the tail-claims run, plus "claim `i` of its list is
  `leavesClaim tl g`".
* **`leavesFact_items`**: the message's items carry that claim's cells at offset
  `encClaims (ys.take i)`, so the ledger holds the leaves claim.
* `LeavesFactB`, `LeavesFact.factB`, `leavesFactB_items`: the same on CL-1's per-run
  `ClaimAppend.FactB true` (K3-8).
* **`leaves_row_closes`**: the value of `leavesClaim` (form + run) in any later world is
  upstream's `claimLeaves`: the leaves row equation that closes K3's open sumcheck
  (from upstream `Fo.Tp.bits9_claim`, first entry).
-/

set_option autoImplicit false

namespace FlashVerify.Lane.Lookup.K3LeavesClose

open OnBytes OnBytes.Model OnBytes.Model.Forest
open VerifiableInference.Desc (Claim Block)
open VerifiableInference.Desc.First.TailClaims
open FlashVerify.Lane.Batch

/-- **The leaves claim** the tail claims lay: the closed row of `g.leaves` (summand `1`, nothing
kept) plus the run on BZ row 0 with factor `eps · leavesA`. -/
def leavesClaim (tl : HTailF2) (g : Heard) : Claim :=
  { form := g.leaves.rowForm oneE {},
    runs := #[Fo.bzRun tl 0 (mulE g.leaves.eps g.leavesA)
      (eqTab (g.zb0.extract 5 (5 + tl.f9.kT + tl.f9.cK)))] }

/-- **The tail claims close the leaves.** A yes of `eqCounts` at `front`: the heard record's
leaves Psc was open (not `rowMade`, started), the ledger hides its walk (`hideRun`), and the
list grows by `leavesClaim tl g` and then the two bit claims. -/
theorem eqCounts_leaves {front : ℕ} (tl tl' : HTailF2) (F G : Fork) (c c' : Array Claim)
    (h : EqM.at (eqCounts tl) front F c = .ok ((tl', G), c')) :
    ∃ (g : Heard) (F1 : Fork) (c2 c3 : Claim),
      tl.heard = some g ∧ g.leaves.rowMade = false ∧ g.leaves.started = true ∧
      F.hideRun g.leaves.first (Array.replicate g.leaves.walk.1.length zeroE)
        (subE zeroE oneE) = some F1 ∧
      c' = ((c.push (leavesClaim tl g)).push c2).push c3 ∧
      tl' = { tl with bitFactor9 := mulE g.leaves.eps g.leavesA } := by
  obtain ⟨g, F1, hg, hguard, hF1, hc, _, htl⟩ := Fo.Eq.eqCounts_cut tl tl' F G c c' h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
  exact ⟨g, F1, _, _, hg, hguard.1.1.1, hguard.1.1.2, hF1, hc, htl⟩

variable {S : Type}

/-- **CL-1's fact at the leaves site**: the tail-claims run's `ClaimAppend.Fact`, and claim `i`
of its list `ys` is the leaves claim. -/
def LeavesFact (each : ℕ × String → List Claim → S → Except String Unit)
    (bs : List (Block S Claim)) (order : List (ℕ × String)) (m : ClaimAppend) (s : S)
    (ys : List Claim) (s' : S) (tl : HTailF2) (g : Heard) (i : ℕ) : Prop :=
  m.Fact each bs order s ys s' ∧ ys[i]? = some (leavesClaim tl g)

/-- **The ledger holds the leaves claim**: the message's items are the earlier claims' cells,
then `encClaim (leavesClaim tl g)`, then the rest. -/
theorem leavesFact_items {each : ℕ × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (ℕ × String)} {m : ClaimAppend} {s : S}
    {ys : List Claim} {s' : S} {tl : HTailF2} {g : Heard} {i : ℕ}
    (h : LeavesFact each bs order m s ys s' tl g i) :
    m.items = encClaims (ys.take i) ++ encClaim (leavesClaim tl g) ++
      encClaims (ys.drop (i + 1)) ∧ canonCl (leavesClaim tl g) := by
  obtain ⟨⟨_, hc, hi, _⟩, hy⟩ := h
  obtain ⟨hlt, hyi⟩ := List.getElem?_eq_some_iff.1 hy
  have hsplit : ys = ys.take i ++ leavesClaim tl g :: ys.drop (i + 1) := by
    rw [← hyi, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  refine ⟨?_, hc _ (List.mem_of_getElem? hy)⟩
  rw [hi]
  conv_lhs => rw [hsplit]
  rw [encClaims_append]
  simp [encClaims, List.append_assoc]

/-- **The same on CL-1's per-run form** (`ClaimAppend.FactB`, the tail-claims run logged). -/
def LeavesFactB (each : ℕ × String → List Claim → S → Except String Unit)
    (bs : List (Block S Claim)) (order : List (ℕ × String)) (m : ClaimAppend) (s : S)
    (ys : List Claim) (s' : S) (tl : HTailF2) (g : Heard) (i : ℕ) : Prop :=
  m.FactB true each bs order s ys s' ∧ ys[i]? = some (leavesClaim tl g)

theorem LeavesFact.factB {each : ℕ × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (ℕ × String)} {m : ClaimAppend} {s : S}
    {ys : List Claim} {s' : S} {tl : HTailF2} {g : Heard} {i : ℕ}
    (h : LeavesFact each bs order m s ys s' tl g i) : LeavesFactB each bs order m s ys s' tl g i :=
  ⟨h.1.factB true, h.2⟩

/-- `leavesFact_items` from the per-run fact. -/
theorem leavesFactB_items {each : ℕ × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (ℕ × String)} {m : ClaimAppend} {s : S}
    {ys : List Claim} {s' : S} {tl : HTailF2} {g : Heard} {i : ℕ}
    (h : LeavesFactB each bs order m s ys s' tl g i) :
    m.items = encClaims (ys.take i) ++ encClaim (leavesClaim tl g) ++
      encClaims (ys.drop (i + 1)) ∧ canonCl (leavesClaim tl g) := by
  obtain ⟨⟨hR, hk, hb⟩, hy⟩ := h
  obtain ⟨hc, hi⟩ := hb rfl
  exact leavesFact_items ⟨⟨hR, hc, hi, hk⟩, hy⟩

section
open Fo Fo.Tp OnBytes.K.Kc TwV OnBytes.PscRun OnBytes.PscTie Cb.Fo.PlaneClaims Cb.Fo
variable {K : Type} [CommRing K] (ρ : Reading K)

/-- **The leaves row equation that closes K3's open sumcheck.** Where `eqCounts`'s guard holds
for `g.leaves` (as `eqCounts_leaves` gives: still open, `hideRun` to `F1`), and the record holds
the end values (`HeardIs`, at `F0` before `F`): in every later world `H` where the BZ runs read
the planes and pins (bits9's three premises), the leaves claim's value (form + run) is upstream's `claimLeaves`. So the claim
`leavesClaim tl g = 0` is the leaves row `claimLeaves … = 0` that `openV` left open. -/
theorem leaves_row_closes (tl : HTailF2) (g : Heard) (lm jLK : ℕ) (rsK : Rounds K)
    (F0 F F1 : Fork) (c : Tape) (hs : tl.f9 = g.shape)
    (hg : (!g.leaves.rowMade && g.leaves.started && !g.leaves.vars.isEmpty &&
      g.leaves.r.size == g.leaves.vars.size) = true)
    (hF1 : F.hideRun g.leaves.first (Array.replicate g.leaves.walk.1.length zeroE)
      (subE zeroE oneE) = some F1)
    (hI : HeardIs ρ g F0 (endsOf g.shape lm jLK rsK)) (h0 : Later F0 F)
    (hok : FoNums.ok g.shape = true) (hF : Sized F) :
    Later F F1 ∧ ∀ H, Later F1 H → ∀ (ν : Fo.Pl → K) (entry : ℕ → ℕ → ℕ → K) (bit0 bit1 pin : ℕ → K),
      planesK g.shape lm (endsOf g.shape lm jLK rsK).zb0 bit0 =
        runK (H.worldOf ρ (fun j => ν (.mask j)) entry) tl 0
          (fun i => (eqTabK (exL (endsOf g.shape lm jLK rsK).zb0 5
            (5 + g.shape.kT + g.shape.cK))).getD i 0) →
      planesK g.shape lm (endsOf g.shape lm jLK rsK).zb1 bit1 =
        runK (H.worldOf ρ (fun j => ν (.mask j)) entry) tl 1
          (fun i => (eqTabK (exL (endsOf g.shape lm jLK rsK).zb1 5
            (5 + g.shape.kT + g.shape.cK))).getD i 0) →
      Pin.countK g.shape lm pin = -((2 ^ g.shape.v - g.shape.padding : ℕ) : K) +
        runK (H.worldOf ρ (fun j => ν (.mask j)) entry) tl 2 (fun i => (rdL ρ (Fo.pinW tl)).getD i 0) →
      (leavesClaim tl g).form.value ρ (H.worldOf ρ (fun j => ν (.mask j)) entry) +
          Run2.value ρ (H.worldOf ρ (fun j => ν (.mask j)) entry)
            ((leavesClaim tl g).runs[0]'(by simp [leavesClaim])) =
        claimLeaves g.shape lm jLK rsK ν bit0 := by
  have hp := Fo.Tp.pscRow_of g.leaves oneE {} F F1 c hg hF1
  obtain ⟨_, hL, _, _, hall⟩ := Fo.Tp.bits9_claim ρ tl g lm jLK rsK F0 F F1 c c _ _ hs hp hI h0 hok hF
  refine ⟨hL, fun H hH ν entry bit0 bit1 pin hb0 hb1 hpn => ?_⟩
  exact (List.cons.inj (hall H hH ν entry bit0 bit1 pin hb0 hb1 hpn)).1
end

end FlashVerify.Lane.Lookup.K3LeavesClose
