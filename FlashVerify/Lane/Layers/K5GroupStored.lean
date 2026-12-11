import FlashVerify.Lane.Layers.K5GroupIff
import FlashVerify.Lane.Layers.K5Stored

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the live route's tie to K5's decision, at the stored plan (D7 cited, not bound)

Premise table row **D7** (`docs/lane-notes/layers-hypotheses.md`): the K5 group route's tie to K5's
decision (`K5GroupIff.decide_of_hrun`) needs `p.own = K5.ownC` (K5's own rounds are the stored
ones). Until 15 Nov the route's top theorems bound it as a hypothesis. Here it is closed at the
stored public files and **cited**:

* **`K5.own_stored`**: at the stored public value `W` (`publicOfO` at `storedPublicFiles`), every
  plan `W.A[g]` gives `(parAt W l before A).own = ownC`, for every `l` and `before`. From
  `planOk_stored'` (`A.own = ownW`); `parAt` copies `own`, and `ownW` and `ownC` are the same term
  (`AttK7Owners.armAW.2.1`).
* **`decide_iff_hrun`**, **`group_decide`**, **`blockStep_of_hrun`** (moved here from `K5GroupIff`,
  same full names): stated at K5's record of the stored block, `K5.parAt W l before A` with
  `hA : W.A[g]? = some A`, which is the record `k5AtN W l g before` runs (upstream `SeatN.lean:51`).
  They take `hW` and `hA` and cite `own_stored`.

What stays open: **which** block the verifier runs (`g`, `l`, `before`, and that the block is
`k5AtN W l g before`) is D8's block tie. It is an **instantiation obligation**, owner Layers (lead
ruling 90, 15 Nov), NOT class (b) and not owed by 4.7 (CORRECTED: this docstring said "class (b),
owed by 4.7" when D7 was gated). `(g, l = 2g+1, before)` are fixed by the stored plan, the same for
every pub (upstream `Ground` is computed from the public files alone); the instance sets them to the
plan's values and cites a placement theorem (candidate closer: upstream `IM.k5_of`, not yet cited).
See `layers-hypotheses.md`, "D8 provenance". `W` is fixed by the stored public files (an
instantiation obligation on a public value). `hA` names the stored plan of group `g`; it is not a
property of prover data.
-/

namespace FlashVerify.Lane.Layers.K5

/-- **D7 at the stored files: K5's own rounds are `ownC`.** At the stored public value `W`, the record
`parAt W l before A` of any stored plan `A = W.A[g]` has the stored own rounds `ownC`.

**What it rules out (non-vacuity, test 2).** If it were false, some group `g < 12` of the stored
files would run K5 with own rounds other than `ownC`: a different round script, so a different
round count (here 162), slot count (1072), message sizes or draws. The K5 group chunk's plan
`planG n0` is built from `script ownC` alone, so for that group the chunk's run would not be K5's
`hear`, and `decide_of_hrun` could not tie the chunk to K5's decision. The statement is about the
stored `W` (pinned by `hW`) and every plan in it, not about a run; `W.A` is non-empty (12 plans,
`planOk_stored'`), so the universal is not vacuous. -/
theorem own_stored {W : OnBytes.Model.Verify.Public}
    (hW : VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction
        VerifierAndGoals.storedPublicFiles.pol VerifierAndGoals.storedPublicFiles.KL
        (some VerifierAndGoals.storedPublicFiles.lay) = .ok W)
    {g : ℕ} {A} (hA : W.A[g]? = some A) (l : ℕ) (before : List (ℕ × ℕ)) :
    (parAt W l before A).own = ownC := by
  obtain ⟨W', hW', h12, hall⟩ := planOk_stored'
  obtain rfl : W = W' := Except.ok.inj (hW.symm.trans hW')
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.1 hA
  obtain ⟨A', hA', ho, -⟩ := hall g (h12 ▸ hlt)
  rw [hA] at hA'
  cases hA'
  exact ho

end FlashVerify.Lane.Layers.K5

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE)
open OnBytes.Model (Aff Fork)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev writesOf)
open FlashVerify.Pilot.K3Tie (W applyW)
open FlashVerify.Transcript.Call (wordsBA)
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S AttOwn)
open FlashVerify.Lane.Layers.HA (chalsOf)
open FlashVerify.Lane.Layers.K5 (SeatOk laid)

attribute [local irreducible] planG

/-- **K5's decision at the seat, through the small-step hear, at the stored block**: `decide seatSO`
on K5's record of the stored plan `W.A[g]` says yes on `rs` exactly when `hrun` returns on them, and
then it lays exactly the state read off `hrun`'s log. D7 is `K5.own_stored`. -/
theorem decide_iff_hrun {Wp : OnBytes.Model.Verify.Public}
    (hW : VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction
        VerifierAndGoals.storedPublicFiles.pol VerifierAndGoals.storedPublicFiles.KL
        (some VerifierAndGoals.storedPublicFiles.lay) = .ok Wp)
    {g : ℕ} {A} (hA : Wp.A[g]? = some A) (l : ℕ) (before : List (ℕ × ℕ))
    {s : S} {a : AttOwn} (hs : SeatOk s a)
    (n0 : ℕ) (hn0 : a.F.next = n0) (hfree : MaskedSum.FreeIn a.F n0 (n0 + 1072))
    (hv : a.F.vp.size = a.F.ns) (hm : a.F.mf.size = a.F.ns) (h0 : HS) (hev : h0.ev = [])
    (rs : List Fmt.RoundView) (s' : S) :
    decide seatSO (K5.parAt Wp l before A) s rs = .ok s' ↔ ∃ h', hrun (planG n0) h0 rs = some h' ∧
      s' = laid s a (heardOf5 n0 (chalsOf h'.ev))
        (applyW { a.F with next := n0 + 1072 } (writesOf h'.ev ++ skelG n0)) := by
  have hp := K5.own_stored hW hA l before
  constructor
  · intro hd
    obtain ⟨-, a', H, G, ha', -, -, -, hh, rfl⟩ := (K5.decide_iff (K5.parAt Wp l before A) s s' rs).1 hd
    rw [hs.here] at ha'
    cases ha'
    rw [hp] at hh
    obtain ⟨h', hr, rfl, rfl, -⟩ := hrun_of_hear a.F n0 hn0 hfree hv hm h0 hev rs H G 0 hh
    exact ⟨h', hr, rfl⟩
  · rintro ⟨h', hr, rfl⟩
    exact decide_of_hrun (K5.parAt Wp l before A) hp hs n0 hn0 hfree hv hm h0 h' hev rs hr

/-- **A group run gives K5's yes, at the stored block.** A 162-round run of `Q5G` from an empty log:
on the views of its chain run, `decide seatSO` on K5's record of the stored plan `W.A[g]` says yes and
lays the record and ledger read off the run's log. D7 is `K5.own_stored`. -/
theorem group_decide (lab r0 wk n0 : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j) (σ σ' : GS)
    (hev : σ.h.ev = []) (H : (Q5G lab r0 wk n0).runFrom ws 0 162 σ = some σ')
    {Wp : OnBytes.Model.Verify.Public}
    (hW : VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction
        VerifierAndGoals.storedPublicFiles.pol VerifierAndGoals.storedPublicFiles.KL
        (some VerifierAndGoals.storedPublicFiles.lay) = .ok Wp)
    {g : ℕ} {A} (hA : Wp.A[g]? = some A) (l : ℕ) (before : List (ℕ × ℕ))
    {s : S} {a : AttOwn} (hs : SeatOk s a)
    (hn0 : a.F.next = n0) (hfree : MaskedSum.FreeIn a.F n0 (n0 + 1072))
    (hv : a.F.vp.size = a.F.ns) (hm : a.F.mf.size = a.F.ns) :
    ∃ rs, crun lab r0 wk n0 ws 0 162 σ.rho = some (σ'.rho, rs) ∧
      decide seatSO (K5.parAt Wp l before A) s rs = .ok (laid s a (heardOf5 n0 (chalsOf σ'.h.ev))
        (applyW { a.F with next := n0 + 1072 } (writesOf σ'.h.ev ++ skelG n0))) := by
  obtain ⟨rs, hc, hr⟩ := crun_of_runFrom lab r0 wk n0 ws 162 0 σ σ' rfl H
  rw [List.drop_zero] at hr
  exact ⟨rs, hc, decide_of_hrun (K5.parAt Wp l before A) (K5.own_stored hW hA l before) hs n0 hn0 hfree hv hm σ.h σ'.h
    hev rs hr⟩

open VerifiableInference.Desc (roundsFit) in
/-- **K5's block step lays the run's state exactly when the rounds fit, at the stored block.** At the
live seat with room, an `hrun` from an empty log on `rs`: K5's arm position (`Contract.blockStep`)
for K5's record of the stored plan `W.A[g]`, on `(rs, [])`, lays the record and ledger read off the
log exactly when upstream's `roundsFit (rounds p) rs` holds (`K5HearOk.blockStep_iff`). D7 is
`K5.own_stored`. -/
theorem blockStep_of_hrun {Cl : Type} (ft : ℕ)
    (claims : List (String × (ℕ → S → Except String (List Cl × S))))
    {Wp : OnBytes.Model.Verify.Public}
    (hW : VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction
        VerifierAndGoals.storedPublicFiles.pol VerifierAndGoals.storedPublicFiles.KL
        (some VerifierAndGoals.storedPublicFiles.lay) = .ok Wp)
    {g : ℕ} {A} (hA : Wp.A[g]? = some A) (l : ℕ) (before : List (ℕ × ℕ))
    {s : S} {a : AttOwn} (hs : SeatOk s a) (n0 : ℕ) (hn0 : a.F.next = n0)
    (hfree : MaskedSum.FreeIn a.F n0 (n0 + 1072)) (hv : a.F.vp.size = a.F.ns)
    (hm : a.F.mf.size = a.F.ns) (h0 h' : HS) (hev : h0.ev = []) (rs : List Fmt.RoundView)
    (H : hrun (planG n0) h0 rs = some h') :
    FlashVerify.Contract.blockStep ft (attentionKind seatSO claims (K5.parAt Wp l before A)) s
        (rs, []) =
        some (laid s a (heardOf5 n0 (chalsOf h'.ev))
          (applyW { a.F with next := n0 + 1072 } (writesOf h'.ev ++ skelG n0))) ↔
      roundsFit (rounds (K5.parAt Wp l before A)) rs = true := by
  rw [K5.blockStep_iff]
  have hd := decide_of_hrun (K5.parAt Wp l before A) (K5.own_stored hW hA l before) hs n0 hn0 hfree hv hm h0 h' hev
    (rs.map VerifiableInference.Desc.noDigest) (by rw [hrun_noDigest]; exact H)
  simp only [hd, and_true]

end FlashVerify.Lane.Layers.K5G
