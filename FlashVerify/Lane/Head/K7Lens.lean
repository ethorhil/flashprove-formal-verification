import FlashVerify.Lane.Head.K7Tie
import FlashVerify.Contract.LaneBnd

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K7 at its real entry cut: the lens, `ReadsTie`, and K7's chunk soundness about the true state

Analysis: `docs/lanes/head/K7-premises.md` ("At the real cut").

The whole run `Q` (block level, 4.4/4.7's `Join.blockQ`; its state is not fixed yet) holds the first
chain's record. K7's lens into it is **stated as a structure hypothesis** `Lens7`: a contract
`Join.Lens Q (q7 lab r V)` whose `get` is K7's lens `k7Get` on the record `recOf q` and a chain value
`rhoOf q` (field `hget`). Everything else is proved from it:

* **`tie_lens`**: every whole state's K7 part stands for its record (`Tie`).
* **`readsTie_lift`**: a state behind K7's frame-lifted entry cut (`liftB ℓ fh W bin7`, the cut the
  whole run's chunk before K7 hands across) reads K7's inner cells as its record: K7's duty
  `ReadsTie` in lens form. **`readsTie_of_lens`**: the same duty for any cut relation
  `R : StateRelR S E` whose states come from lens states.
* **`copies_of_wraps`**: the wrapper chunk around K7's ensemble (`JoinB.WrapsStmt`, the wrapper's
  circuit check) copies the frame handle and K7's inner chunk meets its `ChunkSpecR` (K7's circuit).
* **`k7_sound_lens`** (the root): K7's wrapped chunk at whole positions `p … p'` (local `0 … 1`),
  entered from the lifted entry cut, gives, about the **true** record `s = recOf q`: `s.out.reply =
  none` (`hempty`), the real block `Reply.blockAt link V` steps `s` to `s' = writeReply s h` on the
  round view of the chunk's words, `s'.out.reply = some (eOf (lastOut pub, 0, 0))`; and a whole state
  `q'` behind the lifted exit cut, a whole-run segment `q → q'`, frame kept, whose record has the
  same reply. Or a `Blake2bCollision`.

**Edited by front44 (15 Nov 2026), not by Head:** `front44/chain-carry` weakens `Join.Lens.get_put`
to segment-reachable `t` and adds `∨ Blake2bCollision` to `CopiesHandle`/`WrapsStmt`, so the change
that forces these four edits carries them (Lead 3): `copies_of_wraps` passes the collision through,
`k7_sound_lens`'s exit disjunct widens `HashCollision` → `Blake2bCollision` (approved, forced), and
the two `get_put` rewrites take the segment `hseg'`.

No honest-run or completeness lemma is used; nothing here cites `AtMgA`/`reply_kept_but`.
-/

namespace FlashVerify.Lane.Head.K7Lens

open VerifiableInference.Desc
open VerifiableInference.Desc.Kinds
open VerifiableInference.Desc.First (S)
open FlashVerify.Contract
open FlashVerify.Contract.Join (Lens liftB Wrap CopiesHandle DigPred)
open FlashVerify.Contract.JoinB (WrapsStmt)
open Air.Flat
open FlashVerify.Pilot.K7Chunk (K7P q7 K7Cells R7 cuts7 sb7 absP elemOf)
open FlashVerify.Lane.Head.K7Tie (Tie k7Get tie_get tie_step ReadsTie readsTie_of_get viewW)
open FlashVerify.Lane.Head.K7Chunk (Finish lastOut)

/-- **K7's lens into the whole run** (structure hypothesis; 4.4 provides it when `Q` is fixed): a
contract lens onto K7's local sequence whose `get` is `k7Get` on the record and the chain value. -/
structure Lens7 (Q : SeqSpec) (lab r V : ℕ) where
  ℓ : Lens Q (q7 lab r V)
  /-- the first chain's record inside the whole state -/
  recOf : Q.σ → S
  /-- the chain value inside the whole state -/
  rhoOf : Q.σ → ByteArray
  hget : ∀ q, ℓ.get q = k7Get (recOf q) (rhoOf q)

/-- K7's local entry (and exit) cut: the inner digest is the hash of K7 cells standing for the part. -/
def bin7 (nP nO lab r V : ℕ) : DigPred nP nO (q7 lab r V) :=
  fun _ d t => ∃ x : K7Cells (F P), digestOf d = stateHash (sb7.enc x) ∧ R7.toR.Rel x t

/-- `hempty` from `Tie`: K7's one-step segment asks no reply (the circuit's `rp = 0`). -/
theorem hempty_tie {lab r V : ℕ} {p p' : K7P} {s : S} (ht : Tie p s)
    (hseg : (q7 lab r V).Segment 0 1 p p') : s.out.reply = none := by
  obtain ⟨wf, h⟩ := hseg
  have h' : ((q7 lab r V).step 0 p (wf 0)).bind ((q7 lab r V).runFrom wf 1 0) = some p' := h
  simp only [q7, if_true] at h'
  split at h'
  · split at h'
    · rename_i hc
      exact ht.2.symm.trans hc.2.1
    · simp at h'
  · simp at h'

section Lens

variable {Q : SeqSpec} {lab r V : ℕ} (K : Lens7 Q lab r V)

/-- Every whole state's K7 part stands for its record. -/
theorem tie_lens (q : Q.σ) : Tie (K.ℓ.get q) (K.recOf q) := by
  rw [K.hget]; exact tie_get _ _

/-- **`ReadsTie` at the lifted entry cut**: a whole state behind K7's frame-lifted cut has inner
cells `x` (hashed into the inner digest) with `Tie (absP x)` its record. -/
theorem readsTie_lift {nP nO : ℕ} (fh : K.ℓ.Fr → ByteArray) (W : Wrap) {pub : PubIn nP nO (F P)}
    {d : Digest32 (F P)} {q : Q.σ} (h : liftB K.ℓ fh W (bin7 nP nO lab r V) pub d q) :
    ∃ (di : Digest32 (F P)) (x : K7Cells (F P)), W d di (fh (K.ℓ.frame q)) ∧
      digestOf di = stateHash (sb7.enc x) ∧ Tie (absP x) (K.recOf q) := by
  obtain ⟨di, hW, x, hd, hx⟩ := h
  have hx' : K.ℓ.get q = absP x := hx
  exact ⟨di, x, hW, hd, hx' ▸ tie_lens K q⟩

/-- **`ReadsTie` for a cut relation on `S`** whose states come from lens states with K7's cells as
the lens part. -/
theorem readsTie_of_lens {E : S → S → Prop} (R : StateRelR S E) (absK : R.Cells (F P) → K7P)
    (h : ∀ x s, R.Rel x s → ∃ q, K.recOf q = s ∧ K.ℓ.get q = absK x) : ReadsTie R absK := by
  refine readsTie_of_get R absK fun x s hx => ?_
  obtain ⟨q, rfl, hq⟩ := h x s hx
  exact ⟨K.rhoOf q, hq.symm.trans (K.hget q)⟩

end Lens

section Root

variable (lab r nb V : ℕ) (hV : 1 ≤ V) (hbound : V ≤ 2 ^ nb) (hp : 2 ^ (nb + 1) < P)
  (nP nO : ℕ) (hnO : 0 < nO) (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48)

/-- **The wrapper copies the handle and K7's inner chunk is sound**: from the wrapper's statement
around K7's ensemble (built at any balance `b`) and K7's `ensemble_soundness`. -/
theorem copies_of_wraps (b : Balance (F P)) (W : Wrap) (c : ChunkPub nP nO (F P))
    (hw : WrapsStmt W
      (K7Chunk.ensemble lab r nb V hV hbound hp nP nO hnO hlab hr b).ensemble c) :
    CopiesHandle W (ChunkSpecR R7.toR (cuts7 lab r V) sb7 (fun _ _ => True) (Finish nP nO hnO)
      (0 : Fin 1)) c := by
  intro di h hW
  rcases hw di h hW with ⟨dO, hW', bal, hts, hst⟩ | hc
  · refine Or.inl ⟨dO, hW', ?_⟩
    rw [K7Chunk.ensemble_indep lab r nb V hV hbound hp nP nO hnO hlab hr b bal] at hst
    exact K7Chunk.ensemble_soundness lab r nb V hV hbound hp nP nO hnO hlab hr bal _ hts trivial hst
  · exact Or.inr hc

variable {Q : SeqSpec} (K : Lens7 Q lab r V)

/-- **K7's chunk soundness at its real entry cut, about the true record.** -/
theorem k7_sound_lens (fh : K.ℓ.Fr → ByteArray) (W : Wrap) {p p' : ℕ} (hlo : K.ℓ.lo ≤ p)
    (hpp : p ≤ p') (hhi : p' ≤ K.ℓ.hi) (hl0 : K.ℓ.lpos p = 0) (hl1 : K.ℓ.lpos p' = 1)
    (b : Balance (F P)) (c : ChunkPub nP nO (F P))
    (hw : WrapsStmt W
      (K7Chunk.ensemble lab r nb V hV hbound hp nP nO hnO hlab hr b).ensemble c)
    {q : Q.σ} (hq : liftB K.ℓ fh W (bin7 nP nO lab r V) c.pub c.digIn q) (ft link : ℕ) :
    (∃ (ws : List UInt64) (q' : Q.σ),
      (K.recOf q).out.reply = none ∧ ws.length = 3 ∧
      Contract.blockStep ft (Reply.blockAt link V) (K.recOf q) ([viewW ws], []) =
        some (Pilot.K7.writeReply (K.recOf q) (elemOf ws)) ∧
      (Pilot.K7.writeReply (K.recOf q) (elemOf ws)).out.reply =
        some (Pilot.K7.eOf ⟨lastOut nP nO hnO c.pub, 0, 0⟩) ∧
      liftB K.ℓ fh W (bin7 nP nO lab r V) c.pub c.digOut q' ∧ Q.Segment p p' q q' ∧
      K.ℓ.frame q' = K.ℓ.frame q ∧
      (K.recOf q').out.reply = some (Pilot.K7.eOf ⟨lastOut nP nO hnO c.pub, 0, 0⟩)) ∨
    Blake2bCollision := by
  obtain ⟨di, hW, x, hd, hx⟩ := hq
  rcases copies_of_wraps lab r nb V hV hbound hp nP nO hnO hlab hr b W c hw di _ hW with
    ⟨dO, hW', hspec⟩ | hcol
  swap
  · exact Or.inr hcol
  rcases K7Chunk.reply_bound (lab := lab) (r := r) (V := V) (nP := nP) (nO := nO) (hnO := hnO)
      hspec x (K.ℓ.get q) hd hx with ⟨x', t', hd', hx', hseg, hrep⟩ | hc
  · have ht := tie_lens K q
    obtain ⟨ws, hlen, hstep, hrw, -⟩ := tie_step ht hseg ft link
    have hel : some (elemOf ws) = some (Pilot.K7.eOf ⟨lastOut nP nO hnO c.pub, 0, 0⟩) :=
      hrw.symm.trans hrep
    have hseg' : (q7 lab r V).Segment (K.ℓ.lpos p) (K.ℓ.lpos p') (K.ℓ.get q) t' := by
      rw [hl0, hl1]; exact hseg
    refine Or.inl ⟨ws, K.ℓ.put q t', hempty_tie ht hseg, hlen, hstep, hel, ⟨dO, ?_, x', hd', ?_⟩,
      K.ℓ.law p p' q t' hlo hpp hhi hseg', K.ℓ.frame_put q t', ?_⟩
    · rw [K.ℓ.frame_put]; exact hW'
    · show K.ℓ.get (K.ℓ.put q t') = absP x'
      rw [K.ℓ.get_put _ _ _ _ hseg']; exact hx'
    · rw [← (tie_lens K (K.ℓ.put q t')).2, K.ℓ.get_put _ _ _ _ hseg']; exact hrep
  · exact Or.inr (HashCollision.toBlake2b hc)

end Root

end FlashVerify.Lane.Head.K7Lens
