import FlashVerify.Lane.Layers.K5GroupStep
import FlashVerify.Lane.Layers.K5PlanStored
import FlashVerify.Lane.Head.RoundChannel.Facts

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5 `ViewTie`, part 1: the stored K5 block's rounds, exposed (P3 follow-up)

**Layer: the stored public files.** `ViewTie lab r0 wk n0 b` (`K5GroupStep`) reads the stored chain-1
block `b` only through `b.rounds`. `seated_stored` hides them (`k5AtN_rounds` is used inside its
proof). This file states them at the stored files, with the seat's step, on ONE existential instance:

* **`rounds_stored`**: at the stored files (`F`, `Z`, `W`, `c` pinned by the same three returns as
  `seated_stored`), for every `g < 12`, link `2g+1`'s `hear[2]` block `b` has `SeatStep n0 b` for
  every `n0`, and `b.rounds = rounds (K5.parAt W (2g+1) (beforeOf Z g) a)` for the stored plan
  `a = W.A[g]`, whose own rounds are `K5.ownW` (the same for all twelve groups, `planOk_stored'`).

Since upstream `rounds p` reads only `p.own` and `p.work`, `b.rounds` is a function of `ownW` and the
stored work value `(Params.settingOf W.P.frame).workOf .field .request` (configuration, R4.9) alone:
the same 162 declared rounds at every group. It is NOT about any run.

**What it rules out.** If false, the rounds the verifier reads at K5's block of some group would not
be K5's declared rounds at the stored plan, so no per-round tie to `Q5G`'s codes could be stated
about the block the verifier runs.

**Not done here** (the rest of `ViewTie`): the per-round tie of the 162 declared rounds to `planG`'s
codes and the induction `crun` = `readRounds`; see the lane notes / report.
-/

namespace FlashVerify.Lane.Layers.K5G

open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (writesOf)
open FlashVerify.Pilot.K3Tie (applyW)
open VerifiableInference.Desc (Block Chain Link roundsFit)
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S AttOwn)
open FlashVerify.Lane.Layers.HA (chalsOf)
open FlashVerify.Lane.Layers.K5 (SeatOk laid)
open VerifierAndGoals (storedPublicFiles)
open FlashVerify.Contract

/-- **The stored K5 blocks: the seat's step and their declared rounds** (stored files). -/
theorem rounds_stored :
    ∃ (F : VerifiableInference.Desc.FileDescription ProofFile.Inst) (Z : ProofFile.Pub)
      (W : OnBytes.Model.Verify.Public)
      (c : Chain S ProofFile.Cl)
      (A : ProofFile.SharedSeat) (B : ProofFile.SecondSeat),
      ProofFile.onlineDescription OnBytes.secondHashFunction storedPublicFiles.pol
          storedPublicFiles.lay storedPublicFiles.KL = .ok F ∧
      F = ProofFile.fileDescBy OnBytes.secondHashFunction ProofFile.pureRoad.links Z A B
          (fun s => s) (ProofFile.startS Z) c ∧
      VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction storedPublicFiles.pol
          storedPublicFiles.KL (some storedPublicFiles.lay) = .ok W ∧
      ∀ g < 12, ∃ (Lk : Link S ProofFile.Cl) (b : Block S ProofFile.Cl) (a : OnBytes.Attention.Plan),
        c.links[2 * g + 1]? = some Lk ∧ Lk.hear[2]? = some b ∧ (∀ n0, SeatStep n0 b) ∧
        W.A[g]? = some a ∧ a.own = K5.ownW ∧
        b.rounds = rounds (K5.parAt W (2 * g + 1) (K5.beforeOf Z g) a) := by
  obtain ⟨F, Z, W, c, A, B, hF, hc, hW, hseat⟩ := K5.seat_stored
  obtain ⟨W', hW', -, hall⟩ := K5.planOk_stored'
  have hWW : W' = W := by
    rw [hW] at hW'
    injection hW' with h
    exact h.symm
  subst hWW
  refine ⟨F, Z, W', c, A, B, hF, hc, hW, fun g hg => ?_⟩
  obtain ⟨Lk, b, b', a, e1, e2, hat, hla, ea⟩ := hseat g hg
  obtain ⟨a', ea', hown, -⟩ := hall g hg
  obtain rfl : a' = a := Option.some.inj (ea'.symm.trans ea)
  refine ⟨Lk, b, a', e1, e2, ?_, ea, hown, ?_⟩
  · intro n0 s aw hs hn0 hfree hv hm ft h0 h' hev rs H
    unfold laidG
    rw [blockStep_seated hla hat ea ft [] s _ rs [],
      blockStep_of_hrun (Cl := ProofFile.Cl) ft [] hW ea (2 * g + 1) (K5.beforeOf Z g) hs n0 hn0
        hfree hv hm h0 h' hev rs H, IM.alone_rounds hla,
      show (IM.k5Dress Z ("A" ++ toString g) b').rounds = b'.rounds from rfl, k5AtN_rounds hat ea]
    exact ⟨fun h => h.1, fun h => ⟨h, laid_guards hs⟩⟩
  · rw [IM.alone_rounds hla,
      show (IM.k5Dress Z ("A" ++ toString g) b').rounds = b'.rounds from rfl, k5AtN_rounds hat ea]

/-! ## The parts of `ViewTie` that hold for any K5 rounds (no run, no per-round table) -/

/-- K5's declared rounds store and open nothing (`rounds` builds each with the defaults). -/
theorem rounds_plain (p : Par) : ∀ d ∈ rounds p, d.stored = [] ∧ d.opens = [] := by
  intro d hd
  unfold rounds at hd
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd
  exact ⟨rfl, rfl⟩

/-- **`ViewTie`'s `opensOK` conjunct at K5's rounds**: with no leaves, every read passes, since the
rounds owe no slot (`Arm.slotPlan_plain`). -/
theorem opensOK_rounds (X : Arm.BCtx) (roots : List ByteArray) (p : Par) (drs : List Fmt.Drawn)
    (ws : List (List Fmt.ItemValue × ℕ)) : Arm.opensOK X roots (rounds p) drs ws [] = true := by
  unfold Arm.opensOK
  rw [Arm.slotPlan_plain X roots (rounds p) drs ws (rounds_plain p)]
  rfl

/-- At the stored own rounds every declared round draws at least as many elements as it marks never
0 (`decide` over the 162 entries). -/
theorem rounds_counted (p : Par) (h : p.own = K5.ownW) :
    ∀ d ∈ rounds p, FlashVerify.Lane.Head.RoundChannel.DrawsCounted d := by
  have hall : ∀ e ∈ entriesOf 0 (script K5.ownW), e.drawNZ ≤ e.drawE := by decide +kernel
  intro d hd
  unfold rounds at hd
  rw [h] at hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  unfold FlashVerify.Lane.Head.RoundChannel.DrawsCounted
  split <;> exact hall e he

/-- **`ViewTie`'s `roundsFit` conjunct is free**: views read by `readRounds` at the stored K5 rounds fit
them (Head's `fitsOfRead` + `rounds_counted`). -/
theorem roundsFit_of_read (p : Par) (h : p.own = K5.ownW) {lab : ℕ} {c c' : ChainCarry}
    {ws : List (List Fmt.ItemValue × ℕ)} {rs : List Fmt.RoundView}
    (hr : FlashVerify.Lane.Head.RoundChannel.readRounds lab c (rounds p) ws = some (rs, c')) :
    roundsFit (rounds p) rs = true :=
  FlashVerify.Lane.Head.RoundChannel.fitsOfRead lab c c' (rounds p) ws rs hr (rounds_counted p h)

end FlashVerify.Lane.Layers.K5G
