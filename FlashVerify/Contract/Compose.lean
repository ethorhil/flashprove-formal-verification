import FlashVerify.Contract.Statement
import FlashVerify.Contract.State

/-!
# Step 4.1 contract, part 9: composing digest-joined chunks (docs/contract.md section 13.4 item 4)

Form B (`Statement.lean`, the owner's Q7 decision of 7 Nov 2026): the layout is `N` chunk ensembles,
chunk `i` carrying the sequence from cut `i` to cut `i + 1`, its public cells the shared `pub` and
the two cut digests. This file proves, once and generically, that all chunks accepting with matching
digests gives the whole run **or an explicit collision** of the cut hash:

* `SeqSpec.Segment k₁ k₂ x x'` and its two laws, `segment_refl` and `segment_trans`
  (`runFrom_add` splits a run), with `runs_iff`: the whole run is the segment `0 … len`.
* `StateBytes Cells L`: the one premise of the composition — an injective encoding of the carried
  cells into bytes (`L` of them; the length is kept as a fact but no longer enters the statement).
  Its concrete form is `Ledger.stateBytesCanon`, inhabited by `FlashVerify.Compose.StateBytes`.
* `eq_or_collision`: equal cut hashes give equal cells or a `HashCollision`.
* **Side logs** (docs/contract.md section 14): `logDigest`, a chain of cut hashes over a log's
  blocks, `logDigest_inj_or_collision` (equal lengths and digests give equal logs or a collision),
  and the relational state relation `StateRelR S E` (cells *represent* an upstream state; two
  states behind one cell state are equal up to `E`, `Eq` by default, or a collision is found;
  contract.md section 18), with `StateRel.toR` (the functional case), `StateRelR.weaken` and
  `StateRelR.ofLogs` (core by abstraction, each log by digest, length and open tail). The
  composition theorems take any `E` and never use `unique`.
* `Cuts Q N`: the cut positions (`0 = pos 0 ≤ … ≤ pos N = len`).
* `ChunkSpecR` (forward form, 8 Nov 2026; `ChunkSpec`, functional, the old form): what chunk `i`'s
  own soundness theorem proves about its public cells: every state behind its input digest leads,
  by a segment, to a state behind its output digest (or a collision); chunk `0` also gives a start
  state, chunk `N - 1` the finish test.
* `prefix_of_chunksR` (the induction over the cuts), `runs_of_chunksR`, and
  **`mainB_of_chunksR`**: per-chunk CLean soundness for every chunk, plus the arm lemma "a whole
  run from a start state to a finishing state gives `SoundSpec`", give `MainStatementB`;
  `mainB_of_chunks` is the functional instance (`StateRel.toR`).

Nothing here mentions a layout, a table or the stored files; the final theorem instantiates it by
`exact` (docs/lean-pitfalls.md: never normalise a term holding `storedPublicFiles`). The
`compress`-level form of the collision is not done (see the note at the end).
-/

namespace FlashVerify.Contract

open Air.Flat

variable {nP nO : ℕ}

/-! ## 1. Segments of a carried sequence -/

namespace SeqSpec

variable (Q : SeqSpec)

/-- **A segment:** from `x` at position `k₁`, some witnesses carry the sequence to `x'` at `k₂`.
`Completes k x xEnd` is `Segment k Q.len x xEnd`; `Runs` is `Segment 0 Q.len`. -/
def Segment (k₁ k₂ : ℕ) (x x' : Q.σ) : Prop :=
  ∃ ws : ∀ j, Q.ω j, Q.runFrom ws k₁ (k₂ - k₁) x = some x'

theorem segment_refl (k : ℕ) (x : Q.σ) : Q.Segment k k x x :=
  ⟨fun j => Classical.choice (Q.inh j), by rw [Nat.sub_self]; rfl⟩

theorem runs_iff (x xEnd : Q.σ) : Q.Runs x xEnd ↔ Q.Segment 0 Q.len x xEnd := Iff.rfl

theorem completes_iff (k : ℕ) (x xEnd : Q.σ) : Q.Completes k x xEnd ↔ Q.Segment k Q.len x xEnd :=
  Iff.rfl

/-- A run of `n + m` steps is a run of `n` steps and then one of `m`. -/
theorem runFrom_add (ws : ∀ j, Q.ω j) :
    ∀ (k n m : ℕ) (x : Q.σ),
      runFrom Q ws k (n + m) x = (runFrom Q ws k n x).bind (runFrom Q ws (k + n) m)
  | k, 0, m, x => by rw [Nat.zero_add]; rfl
  | k, n + 1, m, x => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    show (Q.step k x (ws k)).bind (runFrom Q ws (k + 1) (n + m)) =
      ((Q.step k x (ws k)).bind (runFrom Q ws (k + 1) n)).bind (runFrom Q ws (k + (n + 1)) m)
    cases Q.step k x (ws k) with
    | none => rfl
    | some y =>
      show runFrom Q ws (k + 1) (n + m) y =
        (runFrom Q ws (k + 1) n y).bind (runFrom Q ws (k + (n + 1)) m)
      rw [runFrom_add ws (k + 1) n m y, show k + 1 + n = k + (n + 1) by omega]

/-- **Segments compose.** The witnesses of the first segment are used below `k₂`, those of the
second from `k₂` on. -/
theorem segment_trans {k₁ k₂ k₃ : ℕ} (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) {x x' x'' : Q.σ}
    (h₁ : Q.Segment k₁ k₂ x x') (h₂ : Q.Segment k₂ k₃ x' x'') : Q.Segment k₁ k₃ x x'' := by
  obtain ⟨ws₁, h₁⟩ := h₁
  obtain ⟨ws₂, h₂⟩ := h₂
  refine ⟨fun j => if j < k₂ then ws₁ j else ws₂ j, ?_⟩
  rw [show k₃ - k₁ = (k₂ - k₁) + (k₃ - k₂) by omega, runFrom_add]
  rw [runFrom_congr Q _ ws₁ k₁ (k₂ - k₁) x
    (fun j _ h2 => if_pos (by omega))]
  rw [h₁]
  show runFrom Q _ (k₁ + (k₂ - k₁)) (k₃ - k₂) x' = some x''
  rw [show k₁ + (k₂ - k₁) = k₂ by omega]
  rw [runFrom_congr Q _ ws₂ k₂ (k₃ - k₂) x'
    (fun j h1 _ => if_neg (by omega))]
  exact h₂

end SeqSpec

/-! ## 2. The one premise: the carried cells as bytes -/

/-- **The byte form of the carried cells** at a cut: injective, `L` bytes (the length is a fact the
layout proves with the encoding — `FlashVerify.Compose.stateBytesFor` — but the statement does not
use it since the any-length `HashCollision`). -/
structure StateBytes (Cells : TypeMap) (L : ℕ) where
  enc : Cells (F P) → ByteArray
  size : ∀ x, (enc x).size = L
  inj : Function.Injective enc

/-- **The glue.** Two carried cell states with one cut hash are equal, or they are an explicit
collision of `stateHash`. -/
theorem eq_or_collision {Cells : TypeMap} {L : ℕ} (sb : StateBytes Cells L)
    {a b : Cells (F P)} (h : stateHash (sb.enc a) = stateHash (sb.enc b)) :
    a = b ∨ HashCollision := by
  by_cases he : sb.enc a = sb.enc b
  · exact Or.inl (sb.inj he)
  · exact Or.inr ⟨sb.enc a, sb.enc b, he, h⟩

/-! ## 3. Side logs: the chain digest and its one law -/

/-- The log's first digest. -/
def logIV : ByteArray := Fmt.zeroBytes 32

/-- One block absorbed: the cut hash of the previous digest followed by the block's bytes. -/
def logStep (prev blk : ByteArray) : ByteArray := stateHash (prev ++ blk)

/-- **The digest of a log**, oldest block first. -/
def logDigest (l : List ByteArray) : ByteArray := l.foldl logStep logIV

theorem size_stateHash (b : ByteArray) : (stateHash b).size = 32 := by
  unfold stateHash
  rw [Fmt.size_H]
  rfl

theorem size_logIV : logIV.size = 32 := rfl

theorem size_foldl_logStep : ∀ (l : List ByteArray) (acc : ByteArray), acc.size = 32 →
    (l.foldl logStep acc).size = 32
  | [], _, h => h
  | _ :: l, acc, _ => size_foldl_logStep l _ (size_stateHash _)

theorem size_logDigest (l : List ByteArray) : (logDigest l).size = 32 :=
  size_foldl_logStep l logIV size_logIV

/-- Two byte strings with equal-length heads are equal when their concatenations are. -/
theorem append_cancel {a b x y : ByteArray} (hl : a.size = b.size) (h : a ++ x = b ++ y) :
    a = b ∧ x = y := by
  have hd := congrArg (fun z => z.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at hd
  have hl' : a.data.toList.length = b.data.toList.length := by
    simp only [Array.length_toList]; exact hl
  obtain ⟨h1, h2⟩ := List.append_inj hd hl'
  exact ⟨ByteArray.ext (Array.ext' h1), ByteArray.ext (Array.ext' h2)⟩

theorem foldl_logStep_inj_or_collision :
    ∀ (l₁ l₂ : List ByteArray) (acc₁ acc₂ : ByteArray), acc₁.size = 32 → acc₂.size = 32 →
      l₁.length = l₂.length → l₁.foldl logStep acc₁ = l₂.foldl logStep acc₂ →
      (acc₁ = acc₂ ∧ l₁ = l₂) ∨ HashCollision
  | [], [], _, _, _, _, _, h => Or.inl ⟨h, rfl⟩
  | [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | b₁ :: l₁, b₂ :: l₂, acc₁, acc₂, h1, h2, hl, h => by
    rcases foldl_logStep_inj_or_collision l₁ l₂ (logStep acc₁ b₁) (logStep acc₂ b₂)
      (size_stateHash _) (size_stateHash _) (by simpa using hl) h with ⟨hs, hr⟩ | hc
    · by_cases he : acc₁ ++ b₁ = acc₂ ++ b₂
      · obtain ⟨ha, hb⟩ := append_cancel (h1.trans h2.symm) he
        exact Or.inl ⟨ha, by rw [hb, hr]⟩
      · exact Or.inr ⟨acc₁ ++ b₁, acc₂ ++ b₂, he, hs⟩
    · exact Or.inr hc

/-- **The log law.** Two logs of one length with one digest are equal, or a collision is found.
(The length is compared, not hashed: without it the walk could end at the empty log against a
non-empty one, a preimage of `logIV`, not a collision.) -/
theorem logDigest_inj_or_collision {l₁ l₂ : List ByteArray} (hl : l₁.length = l₂.length)
    (h : logDigest l₁ = logDigest l₂) : l₁ = l₂ ∨ HashCollision := by
  rcases foldl_logStep_inj_or_collision l₁ l₂ logIV logIV size_logIV size_logIV hl h with
    ⟨_, hr⟩ | hc
  · exact Or.inl hr
  · exact Or.inr hc

/-! ## 4. The relational state relation -/

/-- **Cells that represent an upstream state** (docs/contract.md sections 14.1 and 18). `Rel x s`:
the cells `x` stand for the state `s`. The one law an instance carries: two states behind one
cell state are equal **up to `E`**, or a collision is found. `E` is `Eq` by default; the first
chain uses an equivalence that compares stored forms by their view (contract.md section 18,
`SEquiv`), since a form's raw entries are never materialized in cells. The composition
(`prefix_of_chunksR`, `runs_of_chunksR`, `mainB_of_chunksR`) never uses `unique`: a chunk's
forward spec hands the next chunk the very state it ends in, so the law is an instance-level
sanity fact, and any `E` is sound for the theorem. The functional `StateRel` is the case
`s = abs x` (`StateRel.toR`); a state with side logs is `StateRelR.ofLogs`. -/
structure StateRelR (S : Type) (E : S → S → Prop := Eq) where
  Cells : TypeMap
  [inst : ProvableType Cells]
  Rel : Cells (F P) → S → Prop
  unique : ∀ x s s', Rel x s → Rel x s' → E s s' ∨ HashCollision

attribute [instance] StateRelR.inst

/-- A relation whose law holds on the nose holds up to any reflexive `E`. -/
def StateRelR.weaken {S : Type} (R : StateRelR S) (E : S → S → Prop) (hE : ∀ s, E s s) :
    StateRelR S E where
  Cells := R.Cells
  Rel := R.Rel
  unique x s s' h h' := by
    rcases R.unique x s s' h h' with he | hc
    · exact Or.inl (he ▸ hE s)
    · exact Or.inr hc

/-- The functional case. -/
def StateRel.toR {S : Type} (R : StateRel S) : StateRelR S where
  Cells := R.Cells
  Rel := fun x s => s = R.abs x
  unique := fun _ _ _ h h' => Or.inl (h.trans h'.symm)

/-- What a cell state says about its `m` logs: each log's digest, its number of closed blocks and
its open tail (the cells not yet absorbed). -/
structure LogView (m : ℕ) where
  dig : Fin m → ByteArray
  cnt : Fin m → ℕ
  tail : Fin m → List (F P)

/-- An upstream state split into a core and `m` logs (closed blocks as bytes, open tail), with the
split one to one. -/
structure LogSplit (S C : Type) (m : ℕ) where
  core : S → C
  closed : S → Fin m → List ByteArray
  tail : S → Fin m → List (F P)
  inj : ∀ s s', core s = core s' → closed s = closed s' → tail s = tail s' → s = s'

/-- **Cells with side logs represent a state** when the core cells abstract to its core and every
log's digest, length and open tail agree. -/
def logRel {Cells : TypeMap} {S C : Type} {m : ℕ} (abs : Cells (F P) → C)
    (view : Cells (F P) → LogView m) (sp : LogSplit S C m) (x : Cells (F P)) (s : S) : Prop :=
  sp.core s = abs x ∧ ∀ j,
    (view x).dig j = logDigest (sp.closed s j) ∧ (sp.closed s j).length = (view x).cnt j ∧
    sp.tail s j = (view x).tail j

theorem logRel_unique {Cells : TypeMap} {S C : Type} {m : ℕ} (abs : Cells (F P) → C)
    (view : Cells (F P) → LogView m) (sp : LogSplit S C m) (x : Cells (F P)) (s s' : S)
    (h : logRel abs view sp x s) (h' : logRel abs view sp x s') : s = s' ∨ HashCollision := by
  by_cases hc : HashCollision
  · exact Or.inr hc
  · left
    refine sp.inj s s' (h.1.trans h'.1.symm) (funext fun j => ?_) (funext fun j => ?_)
    · rcases logDigest_inj_or_collision ((h.2 j).2.1.trans (h'.2 j).2.1.symm)
        ((h.2 j).1.symm.trans (h'.2 j).1) with he | hcol
      · exact he
      · exact absurd hcol hc
    · exact (h.2 j).2.2.trans (h'.2 j).2.2.symm

/-- The side-log state relation. -/
def StateRelR.ofLogs (Cells : TypeMap) [ProvableType Cells] {S C : Type} {m : ℕ}
    (abs : Cells (F P) → C) (view : Cells (F P) → LogView m) (sp : LogSplit S C m) :
    StateRelR S where
  Cells := Cells
  Rel := logRel abs view sp
  unique := logRel_unique abs view sp

/-! ## 5. Cuts and what one chunk proves -/

/-- **The cut positions** of `N` chunks of the sequence `Q`: chunk `i` runs from `pos i` to
`pos (i + 1)`; `pos 0 = 0`, `pos N = Q.len`, non-decreasing. (Values above `N` are unused.) -/
structure Cuts (Q : SeqSpec) (N : ℕ) where
  pos : ℕ → ℕ
  zero : pos 0 = 0
  last : pos N = Q.len
  mono : ∀ i, i < N → pos i ≤ pos (i + 1)

variable {Q : SeqSpec}

/-- **What chunk `i` proves about its public cells** (its CLean soundness spec), **forward form**
(lead's decision, 8 Nov 2026, docs/contract.md section 14.9): for **every** carried cells `x` behind
`digIn` and upstream state `s` they represent, there are cells `x'` behind `digOut` representing a
state `s'` with the sequence running from `s` at cut `i` to `s'` at cut `i + 1`, and the last chunk's
`x'` passes the finish test — or a collision; chunk `0` also gives start cells behind `digIn`
passing `Start` and a state they represent — or a collision. A chunk never has to exhibit a state
behind its input digest (with a side log that would be a digest preimage, i.e. re-reading the whole
log); a chunk that reads a log takes it as witness and may end in the collision case. -/
def ChunkSpecR {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ} (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (c : ChunkPub nP nO (F P)) : Prop :=
  (i.val = 0 → (∃ (x : R.Cells (F P)) (s : Q.σ),
      digestOf c.digIn = stateHash (sb.enc x) ∧ Start c.pub x ∧ R.Rel x s) ∨ HashCollision) ∧
  ∀ (x : R.Cells (F P)) (s : Q.σ), digestOf c.digIn = stateHash (sb.enc x) → R.Rel x s →
    (∃ (x' : R.Cells (F P)) (s' : Q.σ), digestOf c.digOut = stateHash (sb.enc x') ∧ R.Rel x' s' ∧
      Q.Segment (cuts.pos i.val) (cuts.pos (i.val + 1)) s s' ∧ (i.val + 1 = N → Finish c.pub x')) ∨
      HashCollision

/-- The functional form: the states are the abstractions of the cells. -/
def ChunkSpec (R : StateRel Q.σ) {N L : ℕ} (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (c : ChunkPub nP nO (F P)) : Prop :=
  ∃ x x' : R.Cells (F P),
    digestOf c.digIn = stateHash (sb.enc x) ∧
    digestOf c.digOut = stateHash (sb.enc x') ∧
    Q.Segment (cuts.pos i.val) (cuts.pos (i.val + 1)) (R.abs x) (R.abs x') ∧
    (i.val = 0 → Start c.pub x) ∧
    (i.val + 1 = N → Finish c.pub x')

theorem ChunkSpec.toR {R : StateRel Q.σ} {N L : ℕ} {cuts : Cuts Q N} {sb : StateBytes R.Cells L}
    {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    {c : ChunkPub nP nO (F P)} (h : ChunkSpec R cuts sb Start Finish i c) :
    ChunkSpecR R.toR cuts sb Start Finish i c := by
  obtain ⟨x, x', h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun hi => Or.inl ⟨x, R.abs x, h1, h4 hi, rfl⟩, fun y s hy hs => ?_⟩
  rcases eq_or_collision sb (h1.symm.trans hy) with rfl | hc
  · change s = R.abs x at hs
    subst hs
    exact Or.inl ⟨x', R.abs x', h2, rfl, h3, h5⟩
  · exact Or.inr hc

/-! ## 6. The induction over the cuts -/

/-- **The prefix lemma.** If every chunk's spec holds at the shared digests, then for every cut
`n ≤ N`: there are start cells behind `digs 0` passing `Start`, cells behind `digs n`, states they
represent, a segment `0 … pos n` between the states, and at `n = N` the finish test — or a
collision. -/
theorem prefix_of_chunksR {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ} (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (hN : 0 < N)
    (pub : PubIn nP nO (F P)) (digs : Fin (N + 1) → Digest32 (F P))
    (h : ∀ i : Fin N, ChunkSpecR R cuts sb Start Finish i ⟨pub, digs i.castSucc, digs i.succ⟩) :
    ∀ (n : ℕ) (hn : n ≤ N),
      (∃ (x x' : R.Cells (F P)) (s s' : Q.σ), Start pub x ∧ R.Rel x s ∧
        digestOf (digs ⟨n, by omega⟩) = stateHash (sb.enc x') ∧ R.Rel x' s' ∧
        Q.Segment 0 (cuts.pos n) s s' ∧ (n = N → Finish pub x')) ∨
      HashCollision
  | 0, _ => by
    rcases (h ⟨0, hN⟩).1 rfl with ⟨x, s, hIn, hStart, hRel⟩ | hc
    · left
      refine ⟨x, x, s, s, hStart, hRel, hIn, hRel, ?_, fun h0 => absurd h0 (by omega)⟩
      rw [cuts.zero]
      exact Q.segment_refl 0 _
    · exact Or.inr hc
  | n + 1, hn => by
    rcases prefix_of_chunksR R cuts sb Start Finish hN pub digs h n (by omega) with
      ⟨x, x', s, s', hStart, hRel, hd, hRel', hseg, _⟩ | hc
    · rcases (h ⟨n, by omega⟩).2 x' s' hd hRel' with ⟨y', t', hyOut, hyRel', hyseg, hyFin⟩ | hc
      · left
        exact ⟨x, y', s, t', hStart, hRel, hyOut, hyRel',
          Q.segment_trans (Nat.zero_le _) (cuts.mono n (by omega)) hseg hyseg, fun hNn => hyFin hNn⟩
      · exact Or.inr hc
    · exact Or.inr hc

/-- **The whole run from the chunks**, or a collision. -/
theorem runs_of_chunksR {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ} (cuts : Cuts Q N)
    (sb : StateBytes R.Cells L)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (hN : 0 < N)
    (pub : PubIn nP nO (F P)) (digs : Fin (N + 1) → Digest32 (F P))
    (h : ∀ i : Fin N, ChunkSpecR R cuts sb Start Finish i ⟨pub, digs i.castSucc, digs i.succ⟩) :
    (∃ (x xEnd : R.Cells (F P)) (s sEnd : Q.σ), Start pub x ∧ Finish pub xEnd ∧
      R.Rel x s ∧ R.Rel xEnd sEnd ∧ Q.Runs s sEnd) ∨
      HashCollision := by
  rcases prefix_of_chunksR R cuts sb Start Finish hN pub digs h N le_rfl with
    ⟨x, xEnd, s, sEnd, hStart, hRel, _, hRel', hseg, hFin⟩ | hc
  · left
    refine ⟨x, xEnd, s, sEnd, hStart, hFin rfl, hRel, hRel', ?_⟩
    rw [Q.runs_iff, ← cuts.last]
    exact hseg
  · exact Or.inr hc

/-! ## 7. The composition theorem -/

/-- **THE COMPOSITION THEOREM.** Given: cuts; the byte form of the carried cells; for every chunk
and every balance check, CLean soundness of chunk `i`'s ensemble for `ChunkSpecR i` (the per-chunk
theorems of 4.3–4.7, through the sequence device of `Chunking.lean`); and the arm lemma (4.7/4.8):
a whole run from a state represented by cells passing `Start` to one represented by cells passing
`Finish` makes the executable verifier accept. Then `MainStatementB` holds for the family. -/
theorem mainB_of_chunksR {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ} (hN : 0 < N)
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (hsound : ∀ (i : Fin N) (balance : Balance (F P)),
      (ens i).Soundness balance (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i))
    (harm : ∀ (pub : PubIn nP nO (F P)) (x xEnd : R.Cells (F P)) (s sEnd : Q.σ),
      Start pub x → Finish pub xEnd → R.Rel x s → R.Rel xEnd sEnd → Q.Runs s sEnd →
      SoundSpec nP nO pub) :
    MainStatementB nP nO ens := by
  intro balance pub digs heights hchain
  have h : ∀ i : Fin N, ChunkSpecR R cuts sb Start Finish i ⟨pub, digs i.castSucc, digs i.succ⟩ :=
    fun i => hsound i balance _ _ trivial (hchain i)
  rcases runs_of_chunksR R cuts sb Start Finish hN pub digs h with
    ⟨x, xEnd, s, sEnd, hS, hF, hR, hR', hRuns⟩ | hc
  · exact Or.inl (harm pub x xEnd s sEnd hS hF hR hR' hRuns)
  · exact Or.inr hc.toBlake2b

/-- **The functional instance**: a `StateRel` (cells abstract to the state) and the functional
`ChunkSpec`. -/
theorem mainB_of_chunks (R : StateRel Q.σ) {N L : ℕ} (hN : 0 < N)
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (hsound : ∀ (i : Fin N) (balance : Balance (F P)),
      (ens i).Soundness balance (fun _ _ => True) (ChunkSpec R cuts sb Start Finish i))
    (harm : ∀ (pub : PubIn nP nO (F P)) (x xEnd : R.Cells (F P)),
      Start pub x → Finish pub xEnd → Q.Runs (R.abs x) (R.abs xEnd) → SoundSpec nP nO pub) :
    MainStatementB nP nO ens :=
  mainB_of_chunksR R.toR hN ens cuts sb Start Finish
    (fun i balance pubC heights ha hst => (hsound i balance pubC heights ha hst).toR)
    (fun pub x xEnd s sEnd hS hF hR hR' hRuns => by
      change s = R.abs x at hR
      change sEnd = R.abs xEnd at hR'
      subst hR hR'
      exact harm pub x xEnd hS hF hRuns)

/-! ## 8. The collision at the BLAKE2b level; not done: at the `compress` level

The composition finds a `HashCollision` (two byte strings with one `stateHash`); `MainStatementB`
states the weaker `Blake2bCollision` (PLAN.md decision 13), reached by `HashCollision.toBlake2b`.
Below: a `Blake2bCollision` is a collision of one BLAKE2b function proper, `Fmt.blake2b` at one
digest length, salt and personalization, on two different messages (the label is a common prefix). -/

/-- A `Blake2bCollision` is a collision of `Fmt.blake2b` at fixed parameters. -/
theorem Blake2bCollision.blake2b (h : Blake2bCollision) :
    ∃ (dlen : ℕ) (salt pers m₁ m₂ : ByteArray),
      m₁ ≠ m₂ ∧ Fmt.blake2b dlen salt pers m₁ = Fmt.blake2b dlen salt pers m₂ := by
  obtain ⟨n, t, i, st, a, b, hne, he⟩ := h
  exact ⟨Fmt.dlen n, (Fmt.fit 32 st).extract 0 16, (Fmt.fit 32 st).extract 16 32,
    Fmt.label n t i ++ a, Fmt.label n t i ++ b, fun h => hne (append_cancel rfl h).2, he⟩

/-! `HashCollision` is two byte strings with one `stateHash`. `Blake2b.FormatChain.formatHash_chain`
writes `stateHash` as a chain of `compress` calls over the message's 128-byte blocks, truncated to
32 bytes. To turn the collision into one `compress` call with different inputs and one output one
must (a) show that different messages give different block sequences, with the length counter in
the last call separating unequal lengths (`MessageBlock.ofBytesPlain` injective per block), (b) walk
the two chains to the first differing call with equal outputs, and (c) handle the truncation of
the last state to 32 bytes (the collision found is then of `truncate ∘ compress`, not of
`compress`). About 150 lines of `ByteArray` and chain reasoning; left open, since the statement is
already of the same BLAKE2b FlashProve relies on. -/

end FlashVerify.Contract
