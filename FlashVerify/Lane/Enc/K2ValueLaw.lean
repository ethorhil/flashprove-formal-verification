import FlashVerify.Lane.Enc.K2ChunkCells
import FlashVerify.Serial.ValueLawRel
import FlashVerify.Compose.Laws
import Johnson.Top.H0.Tw.K2C.Closed
import Johnson.Top.H0.Tw.K2C.Laws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2 on the value law r2 (card K2-VL)

Contract 18 r2 (`docs/lane-notes/value-law-r2.md` §0): E is `ErasedEq`, and the first chain's
cross-chunk relation carries `InvF` (whose first part is `OrderAll`) and `∃ hist` with the tie.

**A. E := `ErasedEq`.** `relErased` is K2's chunk relation `K2ChunkCells.rel` restated at
`StErased` (`ErasedEq` on the record, the rest equal; the same relation as
`K2BatchSwap.relE … ErasedEq ErasedEq.refl`, written here without that import, whose
`Lane.Batch.MaskCarry` closure does not build in 16 GB); its `Rel` is K2's, unchanged
(`relErased_rel`). `unique` gives `=` (or a collision), which implies `StErased`.

**B. Inside a K2 block the record is the block-entry state.** `recOf` reads the record of a block
state. The rounds step (`k = 0`) and every position step (`1 ≤ k ≤ m`) keep it (`step_rec`), so any
run from the block entry `.pre s` that stops before the close has record `s` (`rec_of_entry`), and
any property of the entry state (`InvF`, `OrderAll`, the tie for a fixed hist) holds of the record at
every K2 cut before the close (`inv_of_entry`). At a cut, the cells fix the block state up to a
collision (`rec_unique`, from `rel_unique`).

**C. The close.** The close is upstream's `blockStep` of `codeSwitchKind p`, whose new state is
`decideWith sendByL8 p`'s output. K2's part (proved, `decide_keeps_frames`): every form outside the
Statement (paths 3–16: the walk frame, a link's live frame, the head's and the finish's frame, the
finish's open row) is unchanged; at a link the new walk frame is built from the old one by
`firstFront`/`firstBehind`, which never touch `rows` (`firstFront_rows`, `firstBehind_rows`). The
Statement's forms (paths 1–2) are the switch's: new rows `swRows = carried :: samples ++ gens`
(the carried row's form is `switchLift old.c …`, not a copy), appended by `switchBehind`. Their
order is Enc-SW's duty `SwitchStOrder` (a lemma about upstream definitions, owner Enc-SW; Prox's
`K12Shape.swRows_order`/`storeOrder_withRows` are the tools). Given it, `OrderAll` carries over
the close (`decide_orderAll`, `close_orderAll`, `closeStep_orderAll`) and over a whole block
(`block_orderAll`), through `ValueLaw.orderAll_mono`.
-/

namespace FlashVerify.Lane.Enc.K2ValueLaw

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Serial
open FlashVerify.Serial.ValueLaw (OrderAll orderAll_mono)
open FlashVerify.Lane.Enc.K2ChunkSeq (St seq stepAt block_of_runs)
open VerifiableInference.Desc (Block)
open VerifiableInference.Desc.First (S)

/-! ## A. E := `ErasedEq` -/

/-- `ErasedEq` lifted to K2's block states: same constructor, `ErasedEq` on the record, the rest
equal (`K2BatchSwap.StE ErasedEq`). -/
def StErased : St S → St S → Prop
  | .pre s, .pre s' => ErasedEq s s'
  | .opened s rs acc, .opened s' rs' acc' => ErasedEq s s' ∧ rs = rs' ∧ acc = acc'
  | .post s, .post s' => ErasedEq s s'
  | _, _ => False

theorem StErased.refl : ∀ t : St S, StErased t t
  | .pre s => ErasedEq.refl s
  | .opened s _ _ => ⟨ErasedEq.refl s, rfl, rfl⟩
  | .post s => ErasedEq.refl s

section Erased

variable (H : CutHashI) (encS : S → ByteArray) (encO : S × List Fmt.RoundView → ByteArray)
  (fr : S → ByteArray)

/-- **K2's chunk relation at the value law's E** (contract 18 r2: `E := ErasedEq`). -/
def relErased (hH : H.InStatement) (hS : Binds H encS) (hO : Binds H encO) :
    StateRelR (St S) StErased :=
  (K2ChunkCells.rel H encS encO fr hH hS hO).weaken StErased StErased.refl

/-- `relErased`'s relation is K2's, unchanged. -/
theorem relErased_rel (hH : H.InStatement) (hS : Binds H encS) (hO : Binds H encO) :
    (relErased H encS encO fr hH hS hO).Rel = K2ChunkCells.Rel H encS encO fr := rfl

end Erased

/-! ## B. The record inside a block -/

/-- The record of a block state. -/
def recOf {σ : Type} : St σ → σ
  | .pre s => s
  | .opened s _ _ => s
  | .post s => s

/-- `StErased` gives `ErasedEq` on the records. -/
theorem stErased_rec : ∀ {t t' : St S}, StErased t t' → ErasedEq (recOf t) (recOf t')
  | .pre _, .pre _, h => h
  | .opened _ _ _, .opened _ _ _, h => h.1
  | .post _, .post _, h => h
  | .pre _, .opened _ _ _, h => False.elim h
  | .pre _, .post _, h => False.elim h
  | .opened _ _ _, .pre _, h => False.elim h
  | .opened _ _ _, .post _, h => False.elim h
  | .post _, .pre _, h => False.elim h
  | .post _, .opened _ _ _, h => False.elim h

section Block

variable {Cl : Type} (ft : ℕ) (b : Block S Cl) (lay : List K2ChunkSeq.Slot) (m : ℕ)

/-- **The rounds step and every position step keep the record.** -/
theorem step_rec {k : ℕ} (hk : k ≤ m) {st st' : St S} {w : List Fmt.RoundView × List (F P)}
    (h : (seq ft b lay m).step k st w = some st') : recOf st' = recOf st := by
  change stepAt ft b lay m k st w = some st' at h
  unfold stepAt at h
  by_cases h0 : k = 0
  · rw [if_pos h0] at h
    cases st with
    | pre s => simp only [Option.some.injEq] at h; subst h; rfl
    | opened _ _ _ => simp at h
    | post _ => simp at h
  · rw [if_neg h0, if_pos hk] at h
    cases st with
    | pre _ => simp at h
    | opened s rs acc => simp only [Option.some.injEq] at h; subst h; rfl
    | post _ => simp at h

/-- **A run that stops before the close keeps the record.** -/
theorem runFrom_rec (ws : ∀ j, (seq ft b lay m).ω j) :
    ∀ (n k : ℕ) (st st' : St S), k + n ≤ m + 1 →
      (seq ft b lay m).runFrom ws k n st = some st' → recOf st' = recOf st
  | 0, _, st, st', _, h => by
    have h' : some st = some st' := h
    rw [Option.some.inj h']
  | n + 1, k, st, st', hkn, h => by
    change ((seq ft b lay m).step k st (ws k)).bind ((seq ft b lay m).runFrom ws (k + 1) n) =
      some st' at h
    cases hs : (seq ft b lay m).step k st (ws k) with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs, Option.bind_some] at h
      rw [runFrom_rec ws n (k + 1) st₁ st' (by omega) h, step_rec ft b lay m (by omega) hs]

/-- **Every K2 cut before the close holds the block-entry state.** -/
theorem rec_of_entry (ws : ∀ j, (seq ft b lay m).ω j) {n : ℕ} (hn : n ≤ m + 1) {s : S}
    {st : St S} (h : (seq ft b lay m).runFrom ws 0 n (.pre s) = some st) : recOf st = s :=
  runFrom_rec ft b lay m ws n 0 _ _ (by omega) h

/-- **`InvF`, `OrderAll` or the tie at the block entry hold at every K2 cut before the close.** -/
theorem inv_of_entry (Inv : S → Prop) (ws : ∀ j, (seq ft b lay m).ω j) {n : ℕ} (hn : n ≤ m + 1)
    {s : S} {st : St S} (h : (seq ft b lay m).runFrom ws 0 n (.pre s) = some st) (hI : Inv s) :
    Inv (recOf st) := by
  rw [rec_of_entry ft b lay m ws hn h]; exact hI

end Block

section Unique

variable {H : CutHashI} {encS : S → ByteArray} {encO : S × List Fmt.RoundView → ByteArray}
  {fr : S → ByteArray}

/-- **At a cut the cells fix the record** (exact hash binding), up to a collision. -/
theorem rec_unique (hH : H.InStatement) (hS : Binds H encS) (hO : Binds H encO)
    (x : K2ChunkCells.Cut (F P)) {t t' : St S} (h : K2ChunkCells.Rel H encS encO fr x t)
    (h' : K2ChunkCells.Rel H encS encO fr x t') : recOf t = recOf t' ∨ HashCollision := by
  rcases K2ChunkCells.rel_unique hH hS hO x t t' h h' with e | c
  · exact Or.inl (by rw [e])
  · exact Or.inr c

end Unique

/-! ## C. The close -/

section Close

open _root_.Tw.K2 (Front SwOut firstFront firstBehind sendByL8)
open VerifiableInference.Desc.First.K2 (P2 decideWith codeSwitchKind decideWith_yes link_inv
  head_inv finish_inv)

/-- `firstFront` keeps the frame's rows. -/
theorem firstFront_rows {S0 f : _} {x : Front}
    (h : firstFront S0 f = .ok x) : x.f.rows = f.rows := by
  unfold firstFront at h
  try dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

/-- `firstBehind` keeps the frame's rows. -/
theorem firstBehind_rows {S0 S1 f sw pl : _} {x : Front} {mine : Array Nat}
    (h : firstBehind S0 x sw pl = .ok (S1, f, mine)) : f.rows = x.f.rows := by
  unfold firstBehind at h
  try dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

/-- The positions of the Statement's forms (paths 1–2). -/
def InSt : FPos → Prop
  | .sample _ _ _ => True
  | .open _ _ _ => True
  | _ => False

theorem formAt_inSt (s : S) {q : FPos} (hq : InSt q) : formAt s q = stFormAt s.st q := by
  cases q <;> first | rfl | exact False.elim hq

/-- **K2's part of the close**: the switch keeps every form outside the Statement. -/
theorem decide_keeps_frames {snd : _root_.Tw.K2.SendFn} {p : P2} {s s' : S}
    {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (h : decideWith snd p s rs gs = .ok s') (q : FPos) (hq : ¬ InSt q) :
    formAt s' q = formAt s q := by
  rcases (decideWith_yes h).stands with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩
  · obtain ⟨_, _, x, w, roots, S', f, mine, -, k⟩ := link_inv hp h
    have hr : f.rows = s.check.frame.rows :=
      (firstBehind_rows k.hBehind).trans (firstFront_rows k.hFront)
    rw [k.hOut]
    cases q with
    | sample _ _ _ => exact (hq trivial).elim
    | «open» _ _ _ => exact (hq trivial).elim
    | rowsC cp => cases cp <;> simp [formAt, frameAt, k.hHere, Johnson.Desc.First.Walk.firstKept, hr]
    | rowsKept cp _ =>
      cases cp <;> simp [formAt, frameAt, k.hHere, Johnson.Desc.First.Walk.firstKept, hr]
    | finRowC => simp [formAt, k.hHere]
    | finRowKept _ => simp [formAt, k.hHere]
  · obtain ⟨_, _, a, G, w, roots, -, k⟩ := head_inv hp h
    rw [k.hOut]
    cases q with
    | sample _ _ _ => exact (hq trivial).elim
    | «open» _ _ _ => exact (hq trivial).elim
    | rowsC cp => cases cp <;> simp [formAt, frameAt, k.hHere]
    | rowsKept cp _ => cases cp <;> simp [formAt, frameAt, k.hHere]
    | finRowC => simp [formAt, k.hHere]
    | finRowKept _ => simp [formAt, k.hHere]
  · obtain ⟨_, _, a, G, w, roots, -, k⟩ := finish_inv hp h
    rw [k.hOut]
    cases q with
    | sample _ _ _ => exact (hq trivial).elim
    | «open» _ _ _ => exact (hq trivial).elim
    | rowsC cp => cases cp <;> simp [formAt, frameAt, k.hHere]
    | rowsKept cp _ => cases cp <;> simp [formAt, frameAt, k.hHere]
    | finRowC => simp [formAt, k.hHere]
    | finRowKept _ => simp [formAt, k.hHere]

/-- **Enc-SW's switch duty** (owner Enc-SW; a lemma about upstream definitions, no circuit class):
the switch's new Statement has its forms in order when the old state's forms are. The new rows are
`Own.swRows … = carried :: samples ++ gens` (carried form `switchLift old.c …`), appended by
`switchBehind`; Prox's `K12Shape.swRows_order` and `storeOrder_withRows` are the tools. -/
def SwitchStOrder (snd : _root_.Tw.K2.SendFn) (p : P2) : Prop :=
  ∀ (s s' : S) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))),
    decideWith snd p s rs gs = .ok s' → OrderAll s →
      ∀ q c, stFormAt s'.st q = some c → OnBytes.Slice.ProxRun.OrderForm c

/-- **`OrderAll` over the switch's decide**: K2's frames by `decide_keeps_frames`, the Statement by
`SwitchStOrder`. -/
theorem decide_orderAll {snd : _root_.Tw.K2.SendFn} {p : P2} (hsw : SwitchStOrder snd p)
    {s s' : S} {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (h : decideWith snd p s rs gs = .ok s') (ho : OrderAll s) : OrderAll s' :=
  orderAll_mono (fun q c hc => by
    by_cases hq : InSt q
    · exact Or.inr (hsw s s' rs gs h ho q c (by rw [← formAt_inSt s' hq]; exact hc))
    · exact Or.inl ⟨q, by rw [← decide_keeps_frames h q hq]; exact hc⟩) ho

variable {Cl : Type}

/-- **`OrderAll` over K2's close** (upstream's `blockStep` of the switch kind). -/
theorem close_orderAll {p : P2} (hsw : SwitchStOrder sendByL8 p) {ft : ℕ} {s s' : S}
    {w : _}
    (h : blockStep ft (codeSwitchKind (Cl := Cl) p) s w = some s') (ho : OrderAll s) :
    OrderAll s' :=
  decide_orderAll hsw (VerifiableInference.Desc.Block.step_ok.1
    (FlashVerify.Compose.blockStep_eq_some.1 h)).2.2.1 ho

/-- **`OrderAll` over the close chunk's step** (`k = m + 1`), from the record it reads. -/
theorem closeStep_orderAll {p : P2} (hsw : SwitchStOrder sendByL8 p) {ft : ℕ}
    {lay : List K2ChunkSeq.Slot} {m : ℕ} {st : St S} {s' : S}
    {w : List Fmt.RoundView × List (F P)}
    (h : (seq ft (codeSwitchKind (Cl := Cl) p) lay m).step (m + 1) st w = some (.post s'))
    (ho : OrderAll (recOf st)) : OrderAll s' := by
  cases st with
  | opened s rs acc =>
    obtain ⟨-, h⟩ := K2ChunkSeq.step_close_words ft _ lay m rfl h
    obtain ⟨s'', hb, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact close_orderAll hsw hb ho
  | pre s =>
    change stepAt ft (codeSwitchKind (Cl := Cl) p) lay m (m + 1) (.pre s) w = _ at h
    simp [stepAt] at h
  | post s =>
    change stepAt ft (codeSwitchKind (Cl := Cl) p) lay m (m + 1) (.post s) w = _ at h
    simp [stepAt] at h

/-- **`OrderAll` over a whole K2 block.** -/
theorem block_orderAll {p : P2} (hsw : SwitchStOrder sendByL8 p) {ft : ℕ}
    {lay : List K2ChunkSeq.Slot} {m : ℕ} {s s' : S}
    (h : (seq ft (codeSwitchKind (Cl := Cl) p) lay m).Runs (.pre s) (.post s'))
    (ho : OrderAll s) : OrderAll s' := by
  obtain ⟨_, _, _, _, hb⟩ := block_of_runs ft _ lay m h
  exact close_orderAll hsw hb ho

end Close

end FlashVerify.Lane.Enc.K2ValueLaw

