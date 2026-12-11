import FlashVerify.Lane.Batch.K13Core
import FlashVerify.Lane.Head.RoundChannel.Reader

/-!
# K13's compact arm cut and RC-1 round-reader binding

The chain carry joins the touched blob, so it is authenticated by the same
handle as the statement/book/roots. The cut remains 49 cells. The pile is
still a recipe log, not a dense tensor blob.

RC-1's actual ReadChain gives the rounds and their replay from that decoded
carry. K13's rounds open no columns; their readiness therefore follows
without a forest-reader hypothesis. The concrete PairRow must still create
this chain from its reader circuits and wire the arithmetic consumer cells.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13ArmRead

open FlashVerify.Contract FlashVerify.Serial FlashVerify.Pilot
open VerifiableInference.Desc
open FlashVerify.Lane.Head.RoundChannel

def carrySer : Ser ChainCarry := Ser.ofEquiv
  (fun c => (c.rho, c.round, c.roots, c.work))
  (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩) (fun _ => rfl)

local instance : Ser ChainCarry := carrySer

def armBlob : Ledger.BlobFor (K13Seq.ProofPart × ChainCarry) :=
  K13Core.blob (K13Seq.ProofPart × ChainCarry)

def rel (lay : OnBytes.Model.WsLay) (shape : OnBytes.Params.LinShape) :
    StateRelR (First.S × ChainCarry) :=
  K13Core.recipes K13Seq.proofArmPileLens (K13Core.base K13Seq.proofArmParting)
    K13Pile.recipeC (K13Pile.interpRow lay shape)

theorem cells_size (lay : OnBytes.Model.WsLay) (shape : OnBytes.Params.LinShape) :
    ProvableType.size (rel lay shape).Cells = 49 := rfl

theorem part {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {x : (rel lay shape).Cells (F P)} {s : First.S × ChainCarry}
    (hr : (rel lay shape).Rel x s) {p : K13Seq.ProofPart × ChainCarry}
    (hp : K13Core.handle x.1.1 = armBlob.handle stateHashI p) :
    p = (K13Seq.proofPart s.1, s.2) ∨ HashCollision :=
  K13Core.read K13Seq.proofArmParting hr.1 hp

/-- The fresh touched handle also authenticates the updated transcript
carry. The residual frame and pile log are copied only when their contents
are unchanged. -/
theorem transport {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {x : (rel lay shape).Cells (F P)} {s t : First.S × ChainCarry}
    (hr : (rel lay shape).Rel x s) (hf : K13Seq.proofRest t.1 = K13Seq.proofRest s.1)
    (hnew : K13Core.Handle (F P))
    (hh : K13Core.handle hnew = armBlob.handle stateHashI (K13Seq.proofPart t.1, t.2)) :
    (rel lay shape).Rel ((hnew, x.1.2), x.2) t := by
  refine ⟨K13Core.transport K13Seq.proofArmParting hr.1 ?_ hnew hh, ?_⟩
  · exact congrArg (fun q => K13Pile.withPile q []) hf
  · have hp : t.1.out.pending = s.1.out.pending := by
      have h := congrArg (fun q : First.S => q.out.pending) hf
      exact h
    obtain ⟨qs, hq, hp', hw⟩ := hr.2
    exact ⟨qs, hq, hp.trans hp', hw⟩

theorem counted (p : K13.Where) : ∀ d ∈ K13.battRounds p, DrawsCounted d := by
  intro d hd
  simp only [K13.battRounds, List.mem_cons, List.mem_replicate] at hd
  rcases hd with rfl | rfl | ⟨_, rfl⟩ <;> change 0 ≤ 1 <;> omega

theorem no_reads (p : K13.Where) :
    ∀ d ∈ K13.battRounds p, d.stored = [] ∧ d.opens = [] := by
  intro d hd
  simp only [K13.battRounds, List.mem_cons, List.mem_replicate] at hd
  rcases hd with rfl | rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem groups_empty (ft : Nat) : ∀ (ds : List Fmt.DeclaredRound) (rs : List Fmt.Drawn),
    (∀ d ∈ ds, d.stored = [] ∧ d.opens = []) → groupsOf ft ds rs = []
  | [], rs, _ => by cases rs <;> rfl
  | d :: ds, [], _ => rfl
  | d :: ds, r :: rs, h => by
    obtain ⟨hs, ho⟩ := h d (by simp)
    simp only [groupsOf, hs, ho, List.map_nil, List.nil_append]
    exact groups_empty ft ds rs (fun d hd => h d (by simp [hd]))

theorem ready (ft : Nat) (p : K13.Where) (rs : List Fmt.RoundView)
    (hf : Fits (K13.battRounds p) rs) : StepReady ft (K13.battRounds p) (rs, []) := by
  refine ⟨hf, ?_⟩
  unfold ColsMatch wantCols
  rw [groups_empty ft _ _ (no_reads p)]
  rfl

/-- Reader rows replay from the carry authenticated beside this statement.
Their sigma and PSC data are the very RoundsRep used by K13Batt. -/
theorem rounds {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {cut : (rel lay shape).Cells (F P)} {s : First.S × ChainCarry}
    (hr : (rel lay shape).Rel cut s) {p : K13Seq.ProofPart × ChainCarry}
    (hp : K13Core.handle cut.1.1 = armBlob.handle stateHashI p)
    (lab ft : Nat) (plan : K13.Where) (x x' : CarryC (F P))
    (ws : List (List Fmt.ItemValue × Nat)) (rs : List Fmt.RoundView)
    (hc : x.Holds p.2) (hread : ReadChain lab x (K13.battRounds plan) ws rs x') :
    (StepReady ft (K13.battRounds plan) (rs, []) ∧
      (∃ sigma heard, K13Batt.RoundsRep plan rs sigma heard) ∧
      ∃ c', readRounds lab s.2 (K13.battRounds plan) ws = some (rs, c') ∧ x'.Holds c') ∨
        HashCollision := by
  rcases part hr hp with he | hcol
  · subst p
    have hf := fitsOfChain lab (K13.battRounds plan) x x' ws rs s.2 hread hc (counted plan)
    obtain ⟨sigma, heard, hb⟩ := K13Batt.roundsRep_of_fit plan hf
    obtain ⟨c', hrun, hend, _, _⟩ := readsOfChain lab (K13.battRounds plan) x x' ws rs s.2 hread hc
    exact Or.inl ⟨ready ft plan rs hf, ⟨sigma, heard, hb⟩, c', hrun, hend⟩
  · exact Or.inr hcol

end FlashVerify.Lane.Batch.K13ArmRead
