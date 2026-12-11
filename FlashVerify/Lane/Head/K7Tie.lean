import FlashVerify.Lane.Head.K7Chunk
import Johnson.Top.H0.Tw.K2C.HeadUnheard
import FlashVerify.Serial.Erase

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K7's tie to `First.S`: `hhead`, `hclosed`, `hempty` discharged from the cut's value law

Analysis: `docs/lanes/head/K7-premises.md`. The real block is upstream's «H:1»
(`Johnson/Desc/ProofFile/Lots/H1.lean`): the head front `K2.headFrontQ tl`, then
`Reply.blockAt l V` (our `K7.k7_step`).

* `entS`, `Tie`: the lens of K7's part `K7P` against `First.S` (entered and unopened; the reply).
* **`tie_step`**: `Tie p s` and K7's one-step segment `p → p'` give the real block's step at `s` to
  `writeReply s h`, with `p'.reply = some h` and `Tie p' (writeReply s h)`. `k7_step`'s premises
  `hhead`, `hclosed`, `hempty` come from `Tie` and the segment (whose step asks `ent` and no reply;
  the K7 step circuit asserts `ent = 1`, `rp = 0`).
* **`front_ent`**, **`front_reply`**: the producer side at the front half: behind an accept of
  `headFrontQ tl` the record is entered and unopened (upstream `K2.front_unheard`), and the reply is
  the one in front.
* **`reply_out`**: with `K7Chunk.reply_bound`, the record's `out.reply` is the public last output
  token. **`finAsked_reply`**: the reply conjunct of the end test `S.finAsked`, given the reply
  carried to the end and the instance's asked reply equal to that token (premises, see the notes).
-/

namespace FlashVerify.Lane.Head.K7Tie

open VerifiableInference.Desc
open VerifiableInference.Desc.First (S HeadOwn)
open VerifiableInference.Desc.Kinds
open FlashVerify.Contract (roundViewOf SeqSpec StateRelR HashCollision P)
open Air.Flat
open FlashVerify.Pilot.K7Chunk (K7P q7 elemOf)

/-- Entered in the head's link, and not yet opened. -/
def entS (s : S) : Bool :=
  match s.here with
  | .head a => !a.opened
  | _ => false

theorem entS_iff (s : S) : entS s = true ↔ ∃ a : HeadOwn, s.here = .head a ∧ a.opened = false := by
  unfold entS
  split <;> simp_all

/-- **K7's lens against `First.S`**: the entered flag and the reply. (`rho` is the chain value,
carried by the chain, not by `S`.) -/
def Tie (p : K7P) (s : S) : Prop := p.ent = entS s ∧ p.reply = s.out.reply

/-- The round view of the `REPLY` round from its message words. -/
def viewW (ws : List UInt64) : Fmt.RoundView :=
  roundViewOf [.e (ws.getD 0 0, ws.getD 1 0, ws.getD 2 0)] ⟨[], [], [], none⟩

/-- `k7_step` on the view of any three words whose element is a token. -/
theorem k7_stepW (ft link V : ℕ) (s : S) (head : HeadOwn) (hhead : s.here = .head head)
    (hclosed : head.opened = false) (hempty : s.out.reply = none) (ws : List UInt64)
    (ht : OnBytes.Desc.Reply.isToken V (elemOf ws) = true) :
    Contract.blockStep ft (Reply.blockAt link V) s ([viewW ws], []) =
      some (Pilot.K7.writeReply s (elemOf ws)) := by
  rw [Compose.blockStep_eq_some, Block.step_ok]
  refine ⟨rfl, rfl, ?_, rfl⟩
  show (Reply.blockAt link V).decide s [noDigest (viewW ws)] [] = _
  unfold elemOf at ht
  simp only [List.getD_eq_getElem?_getD] at ht
  simp [Reply.blockAt, Reply.entered, Reply.kind, hhead, hclosed, Reply.decideE, Reply.seatAt,
    hempty, viewW, roundViewOf, noDigest, OnBytes.Desc.Reply.readReply, ht,
    Pilot.K7.writeReply, elemOf]

/-- **The tie**: at a record `s` that `p` stands for, K7's one-step segment `p → p'` is the real
block's step at `s` on the view of the segment's words, and `p'` stands for the record behind. -/
theorem tie_step {lab r V : ℕ} {p p' : K7P} {s : S} (ht : Tie p s)
    (hseg : (q7 lab r V).Segment 0 1 p p') (ft link : ℕ) :
    ∃ ws : List UInt64, ws.length = 3 ∧
      Contract.blockStep ft (Reply.blockAt link V) s ([viewW ws], []) =
        some (Pilot.K7.writeReply s (elemOf ws)) ∧
      p'.reply = some (elemOf ws) ∧ Tie p' (Pilot.K7.writeReply s (elemOf ws)) := by
  obtain ⟨wf, h⟩ := hseg
  have h' : ((q7 lab r V).step 0 p (wf 0)).bind ((q7 lab r V).runFrom wf 1 0) = some p' := h
  simp only [q7, if_true] at h'
  split at h'
  · rename_i c _ _
    split at h'
    · rename_i hc
      obtain ⟨he, hr, hl, htok⟩ := hc
      simp only [Option.bind_some, SeqSpec.runFrom, Option.some.injEq] at h'
      subst h'
      obtain ⟨a, ha, hao⟩ := (entS_iff s).mp (ht.1 ▸ he)
      have hempty : s.out.reply = none := ht.2 ▸ hr
      refine ⟨(wf 0).1, hl, k7_stepW ft link V s a ha hao hempty _ htok, rfl, ?_, rfl⟩
      show true = entS s
      rw [← he, ht.1]
    · simp at h'
  · simp at h'

/-- **The front half makes the entered flag** (upstream `K2.front_unheard`). -/
theorem front_ent {tl : OnBytes.Model.HTailF2} {s s₁ : S} (h : First.K2.headFrontQ tl s = .ok s₁) :
    entS s₁ = true := by
  obtain ⟨a, h1, h2, -, -⟩ := First.K2.front_unheard h
  exact (entS_iff s₁).mpr ⟨a, h1, h2⟩

/-- **The front half keeps the reply.** -/
theorem front_reply {tl : OnBytes.Model.HTailF2} {s s₁ : S} (h : First.K2.headFrontQ tl s = .ok s₁) :
    s₁.out.reply = s.out.reply := by
  unfold First.K2.headFrontQ at h
  split at h
  · cases h
  · rename_i hb
    split at h
    · cases h
    · cases hx : _root_.Tw.K2.firstFront s.st s.check.frame with
      | error e => rw [hx] at h; cases h
      | ok x =>
        rw [hx] at h
        cases he : s.enterHead? tl with
        | error e => rw [he] at h; cases h
        | ok s₂ =>
          rw [he] at h
          have hat : s.atBetween = true := by simpa using hb
          have e1 : s₂ = s.enterHead tl := by
            unfold S.enterHead? S.unmarked at he
            split at he
            · exact (Except.ok.inj he).symm
            · cases he
          have e2 : s₂.out = s.out := by
            rw [e1]; unfold S.enterHead; rw [if_pos hat]
          have h' : (match s₂.here with
            | .head a => Except.ok { s₂ with st := x.st, here := .head { a with fr := x.f } }
            | _ => Except.error "B3: the record has not entered the head's link") = .ok s₁ := h
          split at h'
          · obtain rfl := Except.ok.inj h'
            exact congrArg (·.reply) e2
          · cases h'

/-- **The reply in the record** behind K7: `reply_bound`'s reply, through the tie. -/
theorem reply_out {p' : K7P} {s' : S} {h : OnBytes.E} (ht : Tie p' s') (hr : p'.reply = some h) :
    s'.out.reply = some h := ht.2 ▸ hr

/-- **The reply conjunct of `S.finAsked`**, given the reply carried to the chain's end `e₁` and the
instance's asked reply equal to it. -/
theorem finAsked_reply {e₁ : S} {h asked : OnBytes.E} (hc : e₁.out.reply = some h) (ha : asked = h) :
    (e₁.out.reply == some asked) = true := by
  rw [hc, ha]; exact beq_self_eq_true _

/-! ## The reply is carried by the cut record (`hempty`, class (a)) -/

open FlashVerify.Serial (ErasedEq eraseForms eraseHere)

/-- **A cut relation pins the reply**: two states behind the same cells have the same reply, or a
`HashCollision`, for any law `E` that keeps the reply. -/
theorem cut_reply {E : S → S → Prop} (R : StateRelR S E)
    (hE : ∀ s s', E s s' → s.out.reply = s'.out.reply) (x : R.Cells (F P)) {s s' : S}
    (h : R.Rel x s) (h' : R.Rel x s') : s.out.reply = s'.out.reply ∨ HashCollision :=
  (R.unique x s s' h h').imp_left (hE s s')

/-- The first chain's law `ErasedEq` keeps the reply (`eraseForms` keeps `out`). -/
theorem erasedEq_reply {s s' : S} (h : ErasedEq s s') : s.out.reply = s'.out.reply := by
  have h' : eraseForms s = eraseForms s' := h
  have h2 := congrArg (fun t : S => t.out.reply) h'
  exact h2

theorem entS_eraseForms (s : S) : entS (eraseForms s) = entS s := by
  unfold entS eraseForms
  cases hs : s.here <;> simp [eraseHere]

/-- The first chain's law `ErasedEq` keeps the entered flag. -/
theorem erasedEq_entS {s s' : S} (h : ErasedEq s s') : entS s = entS s' := by
  have h' : eraseForms s = eraseForms s' := h
  rw [← entS_eraseForms s, ← entS_eraseForms s', h']

/-- `Tie` is a property of the record: it moves along any law keeping the flag and the reply. -/
theorem tie_congr {p : K7P} {s s' : S} (ht : Tie p s) (he : entS s = entS s')
    (hr : s.out.reply = s'.out.reply) : Tie p s' :=
  ⟨ht.1.trans he, ht.2.trans hr⟩

theorem tie_erased {p : K7P} {s s' : S} (ht : Tie p s) (h : ErasedEq s s') : Tie p s' :=
  tie_congr ht (erasedEq_entS h) (erasedEq_reply h)

/-- **K7's lens**: the part of the state K7 reads, beside the chain value. -/
def k7Get (s : S) (rho : ByteArray) : K7P := ⟨entS s, s.out.reply, rho⟩

theorem tie_get (s : S) (rho : ByteArray) : Tie (k7Get s rho) s := ⟨rfl, rfl⟩

/-- **K7's duty at its entry cut**: the cut relation reads K7's cells as the state's part. -/
def ReadsTie {E : S → S → Prop} (R : StateRelR S E) (absK : R.Cells (F P) → K7P) : Prop :=
  ∀ x s, R.Rel x s → Tie (absK x) s

/-- A cut relation whose K7 cells read the lens `k7Get` meets the duty. -/
theorem readsTie_of_get {E : S → S → Prop} (R : StateRelR S E) (absK : R.Cells (F P) → K7P)
    (h : ∀ x s, R.Rel x s → ∃ rho, absK x = k7Get s rho) : ReadsTie R absK := by
  intro x s hx
  obtain ⟨rho, he⟩ := h x s hx
  rw [he]; exact tie_get s rho

/-- **`hempty` from the cut**: at a state `s` behind K7's entry cells, K7's one-step segment (whose
step asks no reply: the circuit's `rp = 0`) makes `s`'s reply empty. -/
theorem hempty_of_cut {E : S → S → Prop} {R : StateRelR S E} {absK : R.Cells (F P) → K7P}
    (hR : ReadsTie R absK) {x : R.Cells (F P)} {s : S} (hx : R.Rel x s) {lab r V : ℕ} {p' : K7P}
    (hseg : (q7 lab r V).Segment 0 1 (absK x) p') : s.out.reply = none := by
  obtain ⟨wf, h⟩ := hseg
  have h' : ((q7 lab r V).step 0 (absK x) (wf 0)).bind ((q7 lab r V).runFrom wf 1 0) = some p' := h
  simp only [q7, if_true] at h'
  split at h'
  · split at h'
    · rename_i hc
      exact ((hR x s hx).2).symm.trans hc.2.1
    · simp at h'
  · simp at h'

/-- **The tie from the cut**: `tie_step` with `Tie` read off K7's entry cut relation. -/
theorem tie_step_of_cut {E : S → S → Prop} {R : StateRelR S E} {absK : R.Cells (F P) → K7P}
    (hR : ReadsTie R absK) {x : R.Cells (F P)} {s : S} (hx : R.Rel x s) {lab r V : ℕ} {p' : K7P}
    (hseg : (q7 lab r V).Segment 0 1 (absK x) p') (ft link : ℕ) :
    ∃ ws : List UInt64, ws.length = 3 ∧
      Contract.blockStep ft (Reply.blockAt link V) s ([viewW ws], []) =
        some (Pilot.K7.writeReply s (elemOf ws)) ∧
      p'.reply = some (elemOf ws) ∧ Tie p' (Pilot.K7.writeReply s (elemOf ws)) :=
  tie_step (hR x s hx) hseg ft link

/-! `ent` is constant along `q7`: the `hpres` input of 4.4's `Join.Lens.ofDerived`
(`lane/front44`, `Contract/LensDerived.lean`) with `dl = K7P.ent`. Draft by 4.4 (14 Nov), checked
on this branch. -/

/-- **`q7` never changes `ent`.** Its step refuses off position 0, and at position 0 it refuses
unless `p.ent = true`, writing `true` again. -/
theorem q7_runFrom_ent {lab r V : ℕ} (ws : ∀ j, (q7 lab r V).ω j) :
    ∀ (n j : ℕ) (t t' : K7P), (q7 lab r V).runFrom ws j n t = some t' → t'.ent = t.ent
  | 0, _, t, t', h => by
    have ht : t = t' := Option.some_inj.mp h
    rw [ht]
  | n + 1, j, t, t', h => by
    simp only [SeqSpec.runFrom] at h
    by_cases hj : j = 0
    · subst hj
      simp only [q7, if_true] at h
      split at h
      · split at h
        · rename_i hc
          simp only [Option.bind_some] at h
          rw [q7_runFrom_ent ws n 1 _ t' h]
          exact hc.1.symm
        · simp at h
      · simp at h
    · simp only [q7, if_neg hj] at h
      simp at h

/-- The segment form: the shape the weakened `Join.Lens.get_put` asks for. -/
theorem q7_segment_ent {lab r V : ℕ} {j j' : ℕ} {t t' : K7P}
    (h : (q7 lab r V).Segment j j' t t') : t'.ent = t.ent := by
  obtain ⟨ws, hws⟩ := h
  exact q7_runFrom_ent ws _ _ _ _ hws

end FlashVerify.Lane.Head.K7Tie
