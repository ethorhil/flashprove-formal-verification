import FlashVerify.Lane.Enc.K2ChunkGrid
import FlashVerify.Lane.Enc.K2ChunkCells

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! K2-Cg's carried invariant. Every column already in the log has a checked three-group
opening under the same record's roots. At chunk entry this is an earlier chunk's guarantee;
the rounds chunk starts with an empty log (`boundRel_empty`). A position row appends only what
its real leaf circuit checks. This strengthens the forward clause without assuming an honest
execution or trying to prove that unrelated VM cycles are reachable. -/

namespace FlashVerify.Lane.Enc.K2Chunk

open FlashVerify.Contract FlashVerify.Pilot FlashVerify.Pilot.ChunkVm
open FlashVerify.Lane.Enc.K2ChunkSeq FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkStep
open FlashVerify.Lane.Head.MerkleGrid

/-- A logged position has all three leaf bindings under the state's actual root cells. -/
def ColBound (p : LeafParams) (R : ProvableVector (fields 32) 3 (F P)) (c : List (F P)) : Prop :=
  ∃ v : Vector (F P) 319, v.toList = c ∧ ∃ own : p.Own (F P), p.gadget.Bound ⟨v, R, own⟩

/-- Forward invariant of the opened log; no new cut cells. -/
def LogBound {S : Type} (p : LeafParams) (V : S → ProvableVector (fields 32) 3 (F P)) : St S → Prop
  | .opened s _ acc => ∀ c ∈ acc, ColBound p (V s) c
  | _ => True

variable {S : Type} (p : LeafParams) (encS : S → ByteArray)
  (encO : S × List Fmt.RoundView → ByteArray) (fr : S → ByteArray)
  (V : S → ProvableVector (fields 32) 3 (F P))

/-- The cut relation carries prior leaf checks as well as the hashed log and roots handle. -/
def BoundRel (x : Cut (F P)) (s : St S) : Prop :=
  Rel stateHashI encS encO fr x s ∧ LogBound p V s

def boundRel (hS : Binds stateHashI encS) (hO : Binds stateHashI encO) : StateRelR (St S) where
  Cells := Cut
  Rel := BoundRel p encS encO fr V
  unique x s s' h h' := rel_unique stateHashI_inStatement hS hO x s s' h.1 h'.1

/-- The rounds chunk's empty log establishes the new invariant without an extra hypothesis. -/
theorem boundRel_empty (x : Cut (F P)) (s : S) (rs : List Fmt.RoundView)
    (h : Rel stateHashI encS encO fr x (.opened s rs [])) :
    BoundRel p encS encO fr V x (.opened s rs []) := ⟨h, by simp [LogBound]⟩

/-- The rounds chunk initializes the stronger relation: its forward segment at position zero
necessarily writes an empty log. This uses the sequence's step, not an honest-run lemma. -/
theorem rounds_chunkSpec_bound (hS : Binds stateHashI encS) (hO : Binds stateHashI encO)
    {Cl : Type} {ft : ℕ} {b : VerifiableInference.Desc.Block S Cl} {lay : List Slot} {m N L nP nO : ℕ}
    (cuts : Cuts (seq ft b lay m) N) (sb : StateBytes Cut L)
    (Start Finish : PubIn nP nO (F P) → Cut (F P) → Prop) (i : Fin N)
    (h0 : cuts.pos i.val = 0) (h1 : cuts.pos (i.val + 1) = 1) (hi : i.val ≠ 0)
    (c : ChunkPub nP nO (F P))
    (h : ChunkSpecR (rel stateHashI encS encO fr stateHashI_inStatement hS hO) cuts sb Start Finish i c) :
    ChunkSpecR (boundRel p encS encO fr V hS hO) cuts sb Start Finish i c := by
  refine ⟨fun he => (hi he).elim, fun x s hd hs => ?_⟩
  rcases h.2 x s hd hs.1 with ⟨y, s', hy, hs', hseg, hfin⟩ | hc
  · have hb : LogBound p V s' := by
      obtain ⟨ws, hw⟩ := hseg
      rw [h0, h1] at hw
      cases s with
      | pre s =>
        change some (St.opened s (ws 0).1 []) = some s' at hw
        rw [← Option.some.inj hw]
        simp [LogBound]
      | opened s rs acc =>
        change (none : Option (St S)) = some s' at hw
        cases hw
      | post s =>
        change (none : Option (St S)) = some s' at hw
        cases hw
    exact Or.inl ⟨y, s', hy, ⟨hs', hb⟩, hseg, hfin⟩
  · exact Or.inr hc

variable (hfr : ∀ s, fr s =
  (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) 3)).handle stateHashI (V s))

include hfr in
/-- The real position step extends the invariant, or gives a cut-hash collision. The roots tie
is obtained from `roots_of_rel` (`step_binds3_rel`'s underlying lemma). -/
theorem stepOK_bound {Cl : Type} {ft : ℕ} {b : VerifiableInference.Desc.Block S Cl}
    {lay : List Slot} {m N : ℕ} (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (n : ℕ)
    (hin : 1 ≤ cuts.pos i.val) (hout : cuts.pos i.val + n ≤ m + 1)
    (G : CutDigest.Gadget stateHashI (LogIn 319))
    (Gr : CutDigest.Gadget stateHashI (ProvableVector (fields 32) 3)) :
    ∀ a o d, (step 319 3 p.Own G Gr p.gadget).Spec a o d →
      StepOK cuts i (BoundRel p encS encO fr V) 1 n a.k.val a.x o := by
  intro a o d h hk1 hkn st hs
  obtain ⟨t2, t21, t10⟩ := two_ne
  cases st with
  | pre s => exact absurd (hs.1.1.symm.trans h.1) (Ne.symm t10)
  | post s => exact absurd (hs.1.1.symm.trans h.1) t21
  | opened s rs acc =>
    obtain ⟨hR, hB⟩ := roots_of_rel 319 3 p.Own G Gr p.gadget encS encO fr V hfr
      a o d h s rs acc hs.1
    rcases hR with hR | hc
    · refine Or.inl ⟨.opened s rs (acc ++ [a.h.c.toList]), ?_, ?_⟩
      · refine ⟨⟨h.2.2.1.trans h.1, by rw [h.2.2.2.1]; exact hs.1.2.1,
          ?_, by rw [h.2.2.2.2.2.1]; exact hs.1.2.2.2⟩, ?_⟩
        · rw [h.2.2.2.2.1]
          exact log_next 319 a.x.logH a.h.c acc hs.1.2.2.1 h.2.1
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact hs.2 c hc
          · obtain rfl := List.mem_singleton.mp hc
            refine ⟨a.h.c, rfl, a.h.lh, ?_⟩
            rw [← hR]
            exact hB
      · refine ⟨fun _ => ([], a.h.c.toList), ?_⟩
        rw [Nat.mul_one, Nat.mul_one,
          show cuts.pos i.val + a.k.val - (cuts.pos i.val + (a.k.val - 1)) = 1 by omega]
        show ((seq ft b lay m).step _ _ _).bind _ = _
        rw [step_mid ft b lay m (by omega) (by omega)]
        rfl
    · exact Or.inr hc

end FlashVerify.Lane.Enc.K2Chunk
