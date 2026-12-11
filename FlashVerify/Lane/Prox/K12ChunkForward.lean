import FlashVerify.Pilot.ChunkVmM

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The forward-only entry rule, without changing the shared chunk contract.
K12 supplies the forward clause. The global front supplies the start clause;
when a K12 kind is placed at a nonzero global cut, the latter is vacuous.
No decoder or hash-handle preimage is required by any theorem in this file. -/
namespace FlashVerify.Lane.Prox.K12ChunkForward

open FlashVerify.Contract FlashVerify.Compose FlashVerify.Pilot

section
variable {nP nO : Nat} {Q : SeqSpec} (R : StateRelR Q.σ) {N L : Nat}
  (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
  (Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)

/-- Exactly the second clause of ChunkSpecR, retaining its collision case. -/
def Forward (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ (x : R.Cells (F P)) (s : Q.σ),
    digestOf c.digIn = stateHash (sb.enc x) → R.Rel x s →
      (∃ (y : R.Cells (F P)) (t : Q.σ),
        digestOf c.digOut = stateHash (sb.enc y) ∧ R.Rel y t ∧
        Q.Segment (cuts.pos i.val) (cuts.pos (i.val + 1)) s t ∧
        (i.val + 1 = N → Finish c.pub y)) ∨ HashCollision

theorem of_chunkSpec (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (c : ChunkPub nP nO (F P)) (h : ChunkSpecR R cuts sb Start Finish i c) :
    Forward R cuts sb Finish i c := h.2

/-- Only 4.7's global placement supplies hi. It is not an entry preimage. -/
theorem chunkSpec_iff (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (hi : i.val ≠ 0) (c : ChunkPub nP nO (F P)) :
    ChunkSpecR R cuts sb Start Finish i c ↔ Forward R cuts sb Finish i c := by
  exact ⟨fun h => h.2, fun h => ⟨fun hz => (hi hz).elim, h⟩⟩

end

/-- The existing cut-hash entry gadget works at a non-first global cut
without the standard helper's unnecessarily strong preimage premise. -/
theorem entryOK {nP nO : Nat} {Q : SeqSpec} (R : StateRelR Q.σ)
    {N L : Nat} (sb : StateBytes R.Cells L)
    (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (i : Fin N) (hi : i.val ≠ 0) {H : CutHashI}
    (G : CutDigest.Gadget H R.Cells)
    (hsb : ∀ y, sb.enc y = Ledger.stateBytesCanon (CutDigest.rel R.Cells) y)
    (hH : H.hash = stateHash) :
    ∀ a o d, (ChunkVm.Std.entry R G).Spec a o d →
      ChunkVm.EntryOK R sb Start i R.Rel
        (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x :=
  ChunkVm.Std.entryOK R G sb hsb hH Start i (fun hz => (hi hz).elim)

end FlashVerify.Lane.Prox.K12ChunkForward
