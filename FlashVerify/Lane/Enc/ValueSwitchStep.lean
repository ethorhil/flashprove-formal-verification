import Johnson.Top.H0.Tw.K2C.Kind
import Johnson.Top.H0.Tw.K2.RowsMadeAgree
import FlashVerify.Serial.ValueLaw

/-!
# Enc-SW: the K2 switch's effect on the stored forms (`switchEffect_of_decide`)

From a yes of the K2 block (`First.K2.decideWith Tw.K2.sendByL8 p s rs gs = .ok s'`, three arms),
the (a) premises of `ValueSwitch.formTie_switch`. All facts are read off the block's own text:

- **§1 Statement relations.** `GKeep` (a group's rows stay, or the group is new and empty), `SKeep`
  (no sample position gains a form), `Plain` (both, at every group).
- **§2 The ground's writers.** `newGroupP`, `recvP`, `admitP` with `formMade` rows (no forms),
  `joinP`, `closeLedgerP` are `Plain`; `addRowsP` appends to its group only.
- **§3 The new rows.** `swRows = carried :: oldSamples ++ gens.flatten`; each generator block is
  `switchGenerators W old x _` of fixed length `genLen W old`; one block per draw.
- **§4 The block.** `Core S S' g old dr`: the switch's statement effect; the three arms
  (`decide_link`, `decide_head`, `decide_fin`) with what they do to the frame copies and the mark.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Enc.ValueSwitchStep

open OnBytes
open VerifiableInference.Desc

theorem bind_ok {A B : Type} {v : Except String A} {k : A → Except String B} {b : B}
    (h : v >>= k = .ok b) : ∃ a, v = .ok a ∧ k a = .ok b := by
  cases v with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## 1. Statement relations -/

/-- Group `g`'s open rows. -/
def grpRows (S : Statement) (g : Nat) : Option (Array Row) := (S.groups[g]?).map (·.rows)

/-- Oracle `o`'s sample rows. -/
def smpRows (S : Statement) (o : Nat) : Option (Array Row) := (S.oracles[o]?).map (·.sampleRows)

/-- Form `m` of row `r` (as `Erase.rowFormAt`). -/
def rowForm (rs : Array Row) (r m : Nat) : Option Form :=
  (rs[r]?.bind fun x => x.forms[m]?).map (·.c)

def smpForm (S : Statement) (o r m : Nat) : Option Form :=
  (smpRows S o).bind fun rs => rowForm rs r m

/-- Group `g`'s rows stay, or the group is new with no rows. -/
def GKeep (S S' : Statement) (g : Nat) : Prop :=
  grpRows S' g = grpRows S g ∨ (grpRows S g = none ∧ grpRows S' g = some #[])

/-- No sample position gains a form. -/
def SKeep (S S' : Statement) : Prop :=
  ∀ o r m c, smpForm S' o r m = some c → smpForm S o r m = some c

def Plain (S S' : Statement) : Prop := (∀ g, GKeep S S' g) ∧ SKeep S S'

theorem gkeep_refl (S : Statement) (g : Nat) : GKeep S S g := Or.inl rfl

theorem gkeep_trans {A B C : Statement} {g : Nat} (h1 : GKeep A B g) (h2 : GKeep B C g) :
    GKeep A C g := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inr ⟨h1.symm.trans h2a, h2b⟩
  · exact Or.inr ⟨h1a, h2.trans h1b⟩
  · rw [h1b] at h2a; cases h2a

theorem gkeep_getD {A B : Statement} {g : Nat} (h : GKeep A B g) :
    (grpRows B g).getD #[] = (grpRows A g).getD #[] := by
  rcases h with h | ⟨ha, hb⟩
  · rw [h]
  · rw [ha, hb]; rfl

theorem skeep_refl (S : Statement) : SKeep S S := fun _ _ _ _ h => h

theorem skeep_trans {A B C : Statement} (h1 : SKeep A B) (h2 : SKeep B C) : SKeep A C :=
  fun o r m c h => h1 o r m c (h2 o r m c h)

theorem skeep_of_eq {A B : Statement} (h : ∀ o, smpRows B o = smpRows A o) : SKeep A B := by
  intro o r m c hc
  unfold smpForm at hc ⊢
  rw [h] at hc
  exact hc

theorem plain_refl (S : Statement) : Plain S S := ⟨fun g => gkeep_refl S g, skeep_refl S⟩

theorem plain_trans {A B C : Statement} (h1 : Plain A B) (h2 : Plain B C) : Plain A C :=
  ⟨fun g => gkeep_trans (h1.1 g) (h2.1 g), skeep_trans h1.2 h2.2⟩

theorem plain_of_eq {A B : Statement} (hg : ∀ g, grpRows B g = grpRows A g)
    (ho : ∀ o, smpRows B o = smpRows A o) : Plain A B :=
  ⟨fun g => Or.inl (hg g), skeep_of_eq ho⟩

theorem map_modify {α β : Type} (xs : Array α) (i j : Nat) (f : α → α) (p : α → β)
    (hp : ∀ a, p (f a) = p a) : ((xs.modify i f)[j]?).map p = (xs[j]?).map p := by
  rw [Array.getElem?_modify]
  split
  · cases xs[j]? <;> simp [hp]
  · rfl

/-! ## 2. The ground's writers -/

theorem plain_withGroup (S : Statement) (c m : Nat) : Plain S (Ground.withGroup S c m) := by
  refine ⟨fun g => ?_, skeep_of_eq fun o => rfl⟩
  unfold GKeep grpRows Ground.withGroup
  by_cases hg : g = S.groups.size
  · subst hg
    right
    simp [Array.getElem?_push]
  · left
    simp [Array.getElem?_push, hg]

theorem plain_stSent (S : Statement) (sent : Array OracleNotice) :
    Plain S (OnBytes.Slice.stSent S sent) := by
  refine ⟨fun g => Or.inl rfl, fun o r m c h => ?_⟩
  unfold smpForm smpRows at h ⊢
  simp only [OnBytes.Slice.stSent] at h
  by_cases ho : o < S.oracles.size
  · rw [Array.getElem?_append_left ho] at h
    exact h
  · rw [Array.getElem?_append_right (by omega)] at h
    cases hs : sent[o - S.oracles.size]? <;> simp [hs, rowForm] at h

theorem plain_admitted (S : Statement) (o : Nat) (sh : OracleShape) (places : List PadPlace)
    (rows : Array Row) (hr : ∀ r ∈ rows, r.forms = #[]) :
    Plain S (OnBytes.Slice.admitted S o sh places rows) := by
  refine ⟨fun g => Or.inl rfl, fun o' r m c h => ?_⟩
  unfold smpForm smpRows at h ⊢
  simp only [OnBytes.Slice.admitted, Array.getElem?_modify] at h
  split at h
  · rename_i ho
    subst ho
    cases hx : S.oracles[o]? with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Option.map_some, Option.bind_some, rowForm] at h
      cases hrr : rows[r]? with
      | none => simp [hrr] at h
      | some row =>
        have h0 := hr row (Array.mem_of_getElem? hrr)
        simp [hrr, h0] at h
  · exact h

theorem plain_withMessageInGroup (S : Statement) (g o : Nat) (kept : Bool) (G : Group) :
    Plain S (OnBytes.Slice.withMessageInGroup S g o kept G) :=
  plain_of_eq (fun g' => map_modify _ _ _ _ _ fun _ => rfl)
    (fun o' => map_modify _ _ _ _ _ fun _ => rfl)

theorem plain_closeLedgers (S : Statement) (o : Nat) :
    Plain S (OnBytes.Slice.closeLedgers S [o]) := by
  simp only [OnBytes.Slice.closeLedgers, List.foldl_cons, List.foldl_nil]
  exact plain_of_eq (fun g' => rfl) (fun o' => map_modify _ _ _ _ _ fun _ => rfl)

section Ground
variable {L : Type}

theorem newGroupP_plain {d d' : _root_.Desc.Plain.DState L} {c m g : Nat}
    (h : Ground.newGroupP d c m = some (g, d')) :
    Plain d.st d'.st ∧ g = d.st.groups.size := by
  unfold Ground.newGroupP at h
  split at h
  · cases h; exact ⟨plain_withGroup _ _ _, rfl⟩
  · cases h

theorem recvP_plain {ft : Nat} {d d' : _root_.Desc.Plain.DState L} {sent : Array OracleNotice}
    {ids : Array Nat} (h : Ground.recvP ft d sent = some (ids, d')) : Plain d.st d'.st := by
  unfold Ground.recvP at h
  split at h
  · obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact plain_stSent _ _
  · cases h

theorem admitP_plain {d d' : _root_.Desc.Plain.DState L} {o : Nat} {rows : Array Row}
    (hr : ∀ r ∈ rows, r.forms = #[]) (h : Ground.admitP d o rows = some d') :
    Plain d.st d'.st := by
  unfold Ground.admitP at h
  split at h
  · obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pl, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact plain_admitted _ _ _ _ _ hr
  · cases h

theorem joinP_plain {d d' : _root_.Desc.Plain.DState L} {g o : Nat} {kept : Bool}
    (h : Ground.joinP d g o kept = some d') : Plain d.st d'.st := by
  unfold Ground.joinP at h
  split at h
  · obtain ⟨G, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact plain_withMessageInGroup _ _ _ _ _
  · cases h

theorem closeLedgerP_plain {d d' : _root_.Desc.Plain.DState L} {o : Nat}
    (h : Ground.closeLedgerP d o = some d') : Plain d.st d'.st := by
  unfold Ground.closeLedgerP at h
  split at h
  · cases h; exact plain_closeLedgers _ _
  · cases h

/-- What adding rows to `g` does: `g`'s rows grow by them, nothing else moves. -/
def Appended (S S' : Statement) (g : Nat) (rows : List Row) : Prop :=
  grpRows S' g = (grpRows S g).map (· ++ rows.toArray) ∧
    (∀ g', g' ≠ g → grpRows S' g' = grpRows S g') ∧ ∀ o, smpRows S' o = smpRows S o

theorem appended_withRow (S : Statement) (g : Nat) (row : Row) :
    Appended S (OnBytes.Slice.withRow S g row) g [row] := by
  refine ⟨?_, fun g' hg => ?_, fun o => rfl⟩
  · unfold grpRows OnBytes.Slice.withRow
    rw [Array.getElem?_modify, if_pos rfl]
    cases S.groups[g]? <;> simp
  · unfold grpRows OnBytes.Slice.withRow
    rw [Array.getElem?_modify, if_neg (Ne.symm hg)]

theorem addRowsFrom_appended (g : Nat) :
    ∀ (rows : List Row) (d d' : _root_.Desc.Plain.DState L),
      Ground.addRowsFrom g rows d = some d' → Appended d.st d'.st g rows
  | [], d, d', h => by
    simp only [Ground.addRowsFrom, Option.some.injEq] at h
    subst h
    refine ⟨?_, fun _ _ => rfl, fun _ => rfl⟩
    cases grpRows d.st g <;> simp
  | row :: l, d, d', h => by
    simp only [Ground.addRowsFrom] at h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    have h1 : Appended d.st e.st g [row] := by
      unfold Ground.addRowP at he
      split at he
      · cases he; exact appended_withRow _ _ _
      · cases he
    have h2 := addRowsFrom_appended g l e d' h
    refine ⟨?_, fun g' hg => (h2.2.1 g' hg).trans (h1.2.1 g' hg),
      fun o => (h2.2.2 o).trans (h1.2.2 o)⟩
    rw [h2.1, h1.1]
    cases grpRows d.st g <;> simp

theorem addRowsG_appended {S S' : Statement} {g : Nat} {rows : List Row}
    (h : Tw.K2.addRowsG S g rows = .ok S') :
    (grpRows S g).isSome ∧ Appended S S' g rows := by
  unfold Tw.K2.addRowsG at h
  split at h
  · rename_i d hd
    cases h
    unfold Ground.addRowsP at hd
    split at hd
    · rename_i hok
      refine ⟨?_, addRowsFrom_appended g rows _ _ hd⟩
      cases hg : S.groups[g]? with
      | none =>
        simp only [Ground.ok, Ground.rowsL, Tw.K2.dOf, hg, Option.isSome_none,
          List.all_cons, Bool.false_and] at hok
        cases hok
      | some G => simp [grpRows, hg]
    · cases hd
  · cases h

theorem joinG_plain {S S' : Statement} {g o : Nat} {kept : Bool}
    (h : Tw.K2.joinG S g o kept = .ok S') : Plain S S' := by
  unfold Tw.K2.joinG at h
  split at h
  · rename_i d hd
    cases h
    exact joinP_plain hd
  · cases h

theorem closeLedgerG_plain {S S' : Statement} {o : Nat}
    (h : Tw.K2.closeLedgerG S o = .ok S') : Plain S S' := by
  unfold Tw.K2.closeLedgerG at h
  split at h
  · rename_i d hd
    cases h
    exact closeLedgerP_plain hd
  · cases h

theorem newGroupG_plain {S S' : Statement} {c m g : Nat}
    (h : Tw.K2.newGroupG S c m = .ok (S', g)) : Plain S S' ∧ S.groups[g]? = none := by
  unfold Tw.K2.newGroupG at h
  split at h
  · rename_i g' d hd
    cases h
    obtain ⟨hp, hg⟩ := newGroupP_plain hd
    refine ⟨hp, ?_⟩
    subst hg
    exact Array.getElem?_eq_none (Nat.le_refl _)
  · cases h

end Ground

/-! ### The sending: its rows carry no forms -/

theorem foldl_forms {α : Type} (l : List α) (f : Row → α → Row)
    (hf : ∀ r a, (f r a).forms = r.forms) (r : Row) : (l.foldl f r).forms = r.forms := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; rw [ih, hf]

theorem formMade_forms {codes : Codes} {s : OracleShape} {o : Nat} {seed : SampleSeed} {i : Nat}
    {row : Row} (h : Own.formMade codes s o seed i = some row) : row.forms = #[] := by
  unfold Own.formMade at h
  obtain ⟨places, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have h0 : ∀ (r : Row) (x : Nat) (part : Part) (v : Tensor), (r.add x part v).forms = r.forms :=
    fun _ _ _ _ => rfl
  split <;> (try rw [h0]) <;> split <;> (try rw [h0]) <;>
    (refine foldl_forms _ _ ?_ _; intros; rfl)

theorem rowsFor_forms (codes : Codes) (s : OracleShape) (o : Nat) (seeds : List SampleSeed) :
    ∀ (is : List Nat) (ys ys' : List E) (acc rows : Array Row),
      (∀ r ∈ acc, r.forms = #[]) →
      _root_.Desc.Plain.rowsFor codes s o seeds is ys acc = some (rows, ys') →
      ∀ r ∈ rows, r.forms = #[]
  | [], _, _, _, _, ha, h => by cases h; exact ha
  | _ :: _, [], _, _, _, _, h => by cases h
  | i :: is, y :: ys, ys', acc, rows, ha, h => by
    unfold _root_.Desc.Plain.rowsFor at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i row hrow
        apply rowsFor_forms codes s o seeds is ys ys' _ rows _ h
        intro r hr
        rcases Array.mem_push.mp hr with hr | rfl
        · exact ha r hr
        · have h1 := formMade_forms hrow
          exact h1

theorem sampleLoop_plain (p : _root_.Desc.Plain.GPar) (codes : Codes) (seeds : List SampleSeed) :
    ∀ (l : List (Nat × OracleShape)) (ys : List E) (d d' : _root_.Desc.Plain.DState Unit)
      (left : List E),
      _root_.Desc.Plain.sampleLoop _root_.Desc.Plain.groundG p codes seeds l ys d = some (d', left) →
      Plain d.st d'.st
  | [], ys, d, d', left, h => by
    simp only [_root_.Desc.Plain.sampleLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact plain_refl _
  | (o, s) :: l, ys, d, d', left, h => by
    simp only [_root_.Desc.Plain.sampleLoop] at h
    split at h
    · cases h
    · rename_i rows ys' hrows
      split at h
      · cases h
      · rename_i d₁ ha
        have hr := rowsFor_forms codes s o seeds _ _ _ _ _ (fun r hr => by simp at hr) hrows
        exact plain_trans (admitP_plain hr ha) (sampleLoop_plain p codes seeds l ys' d₁ d' left h)

theorem sendP_plain {p : _root_.Desc.Plain.GPar} {own : Bool}
    {d : _root_.Desc.Plain.DState Unit} {sent : Array OracleNotice} {r₁ r₂ : Fmt.RoundView}
    {res : Array Nat × List E × List E × Nat × _root_.Desc.Plain.DState Unit}
    (h : _root_.Desc.Plain.sendP _root_.Desc.Plain.groundG p own d sent r₁ r₂ = some res) :
    Plain d.st res.2.2.2.2.st := by
  unfold _root_.Desc.Plain.sendP at h
  obtain ⟨pair, hrecv, h⟩ := Option.bind_eq_some_iff.mp h
  rcases pair with ⟨ids, d1⟩
  dsimp only at h
  obtain ⟨shapes, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨seeds, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨answers, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨pair, hloop, h⟩ := Option.bind_eq_some_iff.mp h
    rcases pair with ⟨d2, left⟩
    dsimp only at h
    split at h
    · cases h
      exact plain_trans (recvP_plain hrecv) (sampleLoop_plain _ _ _ _ _ _ _ _ hloop)
    · cases h
  · cases h

theorem sendByL8_plain {P : Tw.K2.Par9} {S : Statement} {B : TreeBook} {roots : Nat}
    {settled : Bool} {notices : Array OracleNotice} {rS rL : Fmt.RoundView} {y : Tw.K2.Sent}
    (h : Tw.K2.sendByL8 P S B roots settled notices rS rL = .ok y) : Plain S y.st := by
  unfold Tw.K2.sendByL8 at h
  generalize (if settled then none else some 1 : Option Nat) = owed at h
  split at h
  · rename_i ids took d hsend
    cases h
    unfold First.Send.sendOpen at hsend
    split at hsend
    · obtain ⟨res, hp, he⟩ := Option.map_eq_some_iff.mp hsend
      cases he
      exact sendP_plain hp
    · cases hsend
  · cases h

theorem foldlM_plain {α : Type} (step : Statement → α → Except String Statement)
    (hs : ∀ S a S', step S a = .ok S' → Plain S S') :
    ∀ (l : List α) (S S' : Statement), l.foldlM step S = .ok S' → Plain S S'
  | [], S, S', h => by cases h; exact plain_refl _
  | a :: l, S, S', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨S1, h1, h⟩ := bind_ok h
    exact plain_trans (hs _ _ _ h1) (foldlM_plain step hs l S1 S' h)

/-! ## 3. The new rows -/

/-- A generator block's length: the main row, the kept members' rows, the masks' rows. -/
def genLen (W : SwitchFrame) (old : SingleRows) : Nat := 1 + (W.kept.map (·.rows)).sum + old.masks

theorem inner_len {α : Type} (l : List α) (F : List Row × Nat → α → Row) (s : List Row × Nat) :
    (l.foldl (fun s a => (F s a :: s.1, s.2 + 1)) s).1.length = s.1.length + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons]; rw [ih]; simp; omega

theorem outer_len (ks : List KeptPlace) (G : List Row × Nat → KeptPlace → Nat → Row)
    (s : List Row × Nat) :
    (ks.foldl (fun s k => (List.range k.rows).foldl (fun s b => (G s k b :: s.1, s.2 + 1)) s)
      s).1.length = s.1.length + (ks.map (·.rows)).sum := by
  induction ks generalizing s with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons]
    rw [ih, inner_len]
    simp
    omega

theorem switchGenerators_length (W : SwitchFrame) (old : SingleRows) (x : Nat) (sym : Nat → E) :
    (switchGenerators W old x sym).length = genLen W old := by
  unfold switchGenerators genLen
  simp only [List.length_cons, List.length_append, List.length_reverse, List.length_map,
    List.length_range]
  rw [outer_len]
  simp
  omega

theorem mapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r →
      r.length = l.length ∧ ∀ (i : Nat) b, r[i]? = some b → ∃ a, l[i]? = some a ∧ f a = some b
  | [], r, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr', h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨hl, hi⟩ := mapM_some f l r' hr'
    refine ⟨by simp [hl], fun i c hc => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      exact ⟨a, rfl, hb⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact hi i c hc

/-- **The switch's rows** (`Own.swRows`): the carried row, the old samples, one generator block per
draw, each block `switchGenerators W old x _` at its draw `x`, of length `genLen W old`. -/
theorem swRows_parts {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : Nat}
    {anew : Array Nat} {pos : Positions} {y : Array E} {rows : List Row}
    (h : Own.swRows S old T g anew pos y = some rows) :
    ∃ (W : SwitchFrame) (carried : Row) (samples : List Row) (gens : List (List Row)),
      Own.swCarried W old = some carried ∧ rows = carried :: samples ++ gens.flatten ∧
      gens.length = pos.draws.size ∧ (∀ b ∈ gens, b.length = genLen W old) ∧
      ∀ (i : Nat) b, gens[i]? = some b →
        ∃ x sym, pos.draws[i]? = some x ∧ b = switchGenerators W old x sym := by
  unfold Own.swRows at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨W, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨carried, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨samples, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gens, hg, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨hl, hi⟩ := mapM_some _ _ _ hg
  refine ⟨W, carried, samples, gens, hc, rfl, by simp [hl], ?_, ?_⟩
  · intro b hb
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨x, _, hx⟩ := hi i b hi'
    obtain ⟨j, _, hx⟩ := Option.bind_eq_some_iff.mp hx
    cases hx
    exact switchGenerators_length _ _ _ _
  · intro i b hb
    obtain ⟨x, hx, hf⟩ := hi i b hb
    obtain ⟨j, _, hf⟩ := Option.bind_eq_some_iff.mp hf
    cases hf
    exact ⟨x, _, by simpa using hx, rfl⟩

/-! ## 4. The block -/

/-- **The switch's effect on the statement**: group `g` gains `carried :: samples ++ gens.flatten`
(`carried` from the old rows `old`, one block per draw of `pos`, `pos` from the round's draws `dr`);
every other group keeps its rows or is new and empty; no sample position gains a form. -/
def Core (S S' : Statement) (g : Nat) (old : SingleRows) (dr : Fmt.Drawn) : Prop :=
  ∃ (W : SwitchFrame) (pos : Positions) (carried : Row) (samples : List Row)
    (gens : List (List Row)),
    Own.swCarried W old = some carried ∧
    grpRows S' g = some ((grpRows S g).getD #[] ++ (carried :: samples ++ gens.flatten).toArray) ∧
    (∀ g', g' ≠ g → GKeep S S' g') ∧ SKeep S S' ∧
    gens.length = pos.draws.size ∧ (∀ b ∈ gens, b.length = genLen W old) ∧
    (∀ (i : Nat) b, gens[i]? = some b →
      ∃ x sym, pos.draws[i]? = some x ∧ b = switchGenerators W old x sym) ∧
    ∃ L, pos = Positions.ofDraws L dr.poss

theorem core_left {S0 S S' : Statement} {g : Nat} {old : SingleRows} {dr : Fmt.Drawn}
    (hp : Plain S0 S) (h : Core S S' g old dr) : Core S0 S' g old dr := by
  obtain ⟨W, pos, c, sm, gens, hc, hr, hk, hs, h1, h2, h3, h4⟩ := h
  exact ⟨W, pos, c, sm, gens, hc, by rw [hr, gkeep_getD (hp.1 g)],
    fun g' hg => gkeep_trans (hp.1 g') (hk g' hg), skeep_trans hp.2 hs, h1, h2, h3, h4⟩

theorem core_right {S S1 S2 : Statement} {g : Nat} {old : SingleRows} {dr : Fmt.Drawn}
    (h : Core S S1 g old dr) (hp : Plain S1 S2) : Core S S2 g old dr := by
  obtain ⟨W, pos, c, sm, gens, hc, hr, hk, hs, h1, h2, h3, h4⟩ := h
  refine ⟨W, pos, c, sm, gens, hc, ?_, fun g' hg => gkeep_trans (hk g' hg) (hp.1 g'),
    skeep_trans hs hp.2, h1, h2, h3, h4⟩
  rcases hp.1 g with he | ⟨hn, _⟩
  · rw [he, hr]
  · rw [hr] at hn; cases hn

theorem bind_ok_eq {A B : Type} (a : A) (k : A → Except String B) :
    ((.ok a : Except String A) >>= k) = k a := rfl

theorem locPositions_eq {i : Tw.K2.SwIn} {L : Nat} {pos : Positions}
    (h : Tw.K2.locPositions i L = .ok pos) : pos = Positions.ofDraws L i.drawn.poss := by
  unfold Tw.K2.locPositions at h
  repeat (split at h; · cases h)
  cases h
  rfl

theorem switchBehind_core {i : Tw.K2.SwIn} {out : Tw.K2.SwOut}
    (h : Tw.K2.switchBehind i = .ok out) : Core i.st out.st i.grp i.old i.drawn := by
  unfold Tw.K2.switchBehind at h
  cases hcode : i.st.codes.base[i.old.code]? with
  | none => simp only [hcode] at h; cases h
  | some code =>
    simp only [hcode, pure, Except.pure, bind_ok_eq] at h
    obtain ⟨pos, hpos, h⟩ := bind_ok h
    obtain ⟨opened, _, h⟩ := bind_ok h
    rcases opened with ⟨book, left, symbols⟩
    dsimp only at h
    split at h
    · obtain ⟨S1, h1, h⟩ := bind_ok h
      obtain ⟨S2, h2, h⟩ := bind_ok h
      have hp2 : Plain i.st S2 := plain_trans (closeLedgerG_plain h1) (joinG_plain h2)
      obtain ⟨S3, h3, h⟩ := bind_ok h
      rw [← Array.foldlM_toList] at h3
      have hp : Plain i.st S3 := plain_trans hp2
        (foldlM_plain _ (fun S p S' hj => joinG_plain hj) _ _ _ h3)
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hcan
          have hcan : Tw.K2.rowsCan S3 i.old i.T
              (i.ids.extract 1 (1 + i.T.kept.size)) pos symbols = true := by
            simpa only [Bool.not_eq_true, Bool.not_eq_false'] using hcan
          obtain ⟨rows, hsw⟩ := Option.isSome_iff_exists.mp
            (Tw.K2.rowsCan_someOwn (g := i.ids.getD 0 noId) hcan)
          rw [hsw] at h
          simp only [Option.getD_some] at h
          obtain ⟨S4, h4, he⟩ := bind_ok h
          cases he
          obtain ⟨W, carried, samples, gens, hc, hrw, hl, hb, hi⟩ := swRows_parts hsw
          obtain ⟨hsome, happ⟩ := addRowsG_appended h4
          obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hsome
          have hg := gkeep_getD (hp.1 i.grp)
          rw [hR] at hg
          refine ⟨W, pos, carried, samples, gens, hc, ?_, fun g' hg' => gkeep_trans (hp.1 g')
            (Or.inl (happ.2.1 g' hg')), skeep_trans hp.2 (skeep_of_eq happ.2.2), hl, hb, hi,
            code.logN, locPositions_eq hpos⟩
          rw [happ.1, hR, ← hrw, ← hg]
          rfl
    · obtain ⟨S2, h2, h⟩ := bind_ok h
      have hp2 : Plain i.st S2 := joinG_plain h2
      obtain ⟨S3, h3, h⟩ := bind_ok h
      rw [← Array.foldlM_toList] at h3
      have hp : Plain i.st S3 := plain_trans hp2
        (foldlM_plain _ (fun S p S' hj => joinG_plain hj) _ _ _ h3)
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hcan
          have hcan : Tw.K2.rowsCan S3 i.old i.T
              (i.ids.extract 1 (1 + i.T.kept.size)) pos symbols = true := by
            simpa only [Bool.not_eq_true, Bool.not_eq_false'] using hcan
          obtain ⟨rows, hsw⟩ := Option.isSome_iff_exists.mp
            (Tw.K2.rowsCan_someOwn (g := i.ids.getD 0 noId) hcan)
          rw [hsw] at h
          simp only [Option.getD_some] at h
          obtain ⟨S4, h4, he⟩ := bind_ok h
          cases he
          obtain ⟨W, carried, samples, gens, hc, hrw, hl, hb, hi⟩ := swRows_parts hsw
          obtain ⟨hsome, happ⟩ := addRowsG_appended h4
          obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hsome
          have hg := gkeep_getD (hp.1 i.grp)
          rw [hR] at hg
          refine ⟨W, pos, carried, samples, gens, hc, ?_, fun g' hg' => gkeep_trans (hp.1 g')
            (Or.inl (happ.2.1 g' hg')), skeep_trans hp.2 (skeep_of_eq happ.2.2), hl, hb, hi,
            code.logN, locPositions_eq hpos⟩
          rw [happ.1, hR, ← hrw, ← hg]
          rfl

theorem switchE_core {P : Tw.K2.Par9} {s : Tw.K2.S9} {x : Tw.K2.Front} {rS rL : Fmt.RoundView}
    {cols : List Tw.K2.Col} {w : Tw.K2.SwOut} {roots : Nat}
    (h : Tw.K2.switchE Tw.K2.switchBehind P Tw.K2.sendByL8 s x rS rL cols = .ok (w, roots)) :
    Core x.st w.st x.f.group x.f.rows rL.drawn := by
  unfold Tw.K2.switchE at h
  dsimp only at h
  split at h <;> (try simp only [pure, Except.pure, bind_ok_eq] at h) <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨sent, hsend, h⟩ := bind_ok h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨sw, hsw, he⟩ := bind_ok h
  cases he
  exact core_left (sendByL8_plain hsend) (switchBehind_core hsw)

theorem firstFront_facts {S : Statement} {f : ReqFrame} {x : Tw.K2.Front}
    (h : Tw.K2.firstFront S f = .ok x) :
    Plain S x.st ∧ S.groups[x.f.group]? = none ∧ x.f.rows = f.rows ∧ x.f.link = f.link := by
  unfold Tw.K2.firstFront at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · rename_i hg
          cases h
          obtain ⟨hp, hn⟩ := newGroupG_plain hg
          exact ⟨hp, hn, rfl, rfl⟩
      · cases h
      · cases h

theorem firstBehind_facts {S : Statement} {x : Tw.K2.Front} {sw : Switched} {plain : List E}
    {S' : Statement} {f : ReqFrame} {mine : Array Nat}
    (h : Tw.K2.firstBehind S x sw plain = .ok (S', f, mine)) :
    Plain S S' ∧ f.rows = x.f.rows ∧ f.link = x.f.link := by
  unfold Tw.K2.firstBehind at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hj
          cases h
          exact ⟨foldlM_plain _ (fun S y S' h => joinG_plain h) _ _ _ hj, rfl, rfl⟩

theorem link_core {P : Tw.K2.Par9} {s : Tw.K2.S9C} {rs : List Fmt.RoundView}
    {cols : List Tw.K2.Col} {out : Tw.K2.S9C × List Tw.K2.Col}
    (h : Tw.K2.chainFirstEW Tw.K2.switchBehind P Tw.K2.sendByL8 s rs cols = .ok out) :
    ∃ g rS rL, rs = [rS, rL] ∧ s.st.groups[g]? = none ∧
      Core s.st out.1.st g s.check.frame.rows rL.drawn ∧
      out.1.check.frame.rows = s.check.frame.rows ∧ out.1.check.frame.link = s.check.frame.link := by
  unfold Tw.K2.chainFirstEW at h
  split at h
  · cases h
  · obtain ⟨pair, hf, he⟩ := bind_ok h
    cases he
    unfold Tw.K2.firstEW at hf
    split at hf
    · rename_i rS rL
      obtain ⟨x, hx, hf⟩ := bind_ok hf
      split at hf <;> try contradiction
      simp only [pure, Except.pure, bind_ok_eq] at hf
      obtain ⟨pair, hsw, hf⟩ := bind_ok hf
      rcases pair with ⟨w, roots⟩
      dsimp only at hf
      obtain ⟨triple, hbehind, he⟩ := bind_ok hf
      rcases triple with ⟨S', f', ids⟩
      dsimp only at he
      cases he
      obtain ⟨hp0, hn, hr0, hl0⟩ := firstFront_facts hx
      obtain ⟨hp1, hr1, hl1⟩ := firstBehind_facts hbehind
      exact ⟨x.f.group, rS, rL, rfl, hn, core_right (core_left hp0 (hr0 ▸ switchE_core hsw)) hp1,
        hr1.trans hr0, hl1.trans hl0⟩
    · cases hf

theorem switchAlone_core {P : Tw.K2.Par9} {s : Tw.K2.S9S} {x : Tw.K2.Front}
    {rs : List Fmt.RoundView} {cols : List Tw.K2.Col}
    {out : Switched × Tw.K2.S9S × List Tw.K2.Col}
    (h : Tw.K2.switchAloneEW Tw.K2.switchBehind P Tw.K2.sendByL8 s x rs cols = .ok out) :
    ∃ rS rL, rs = [rS, rL] ∧ Core x.st out.2.1.st x.f.group x.f.rows rL.drawn := by
  unfold Tw.K2.switchAloneEW at h
  split at h
  · rename_i rS rL
    obtain ⟨pair, hsw, he⟩ := bind_ok h
    rcases pair with ⟨w, roots⟩
    cases he
    exact ⟨rS, rL, rfl, switchE_core hsw⟩
  · cases h

/-- **The link arm.** -/
theorem decide_link {p : First.K2.P2} {s s' : First.S} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} (hplace : p.stands = .link) (ha : s.here = .between)
    (h : First.K2.decideWith Tw.K2.sendByL8 p s rs gs = .ok s') :
    ∃ g rS rL, rs = [rS, rL] ∧ s.st.groups[g]? = none ∧
      Core s.st s'.st g s.check.frame.rows rL.drawn ∧ s'.here = s.here ∧
      s'.check.frame.rows = s.check.frame.rows ∧ s'.check.frame.link = s.check.frame.link := by
  unfold First.K2.decideWith at h
  dsimp only at h
  split at h <;> try contradiction
  rw [hplace, ha] at h
  obtain ⟨out, hsw, h⟩ := bind_ok h
  iterate 2 obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  obtain ⟨g, rS, rL, hrs, hn, hc, hr, hl⟩ := link_core hsw
  exact ⟨g, rS, rL, hrs, hn, hc, ha.symm, hr, hl⟩

/-- **The head arm.** -/
theorem decide_head {p : First.K2.P2} {s s' : First.S} {a : First.HeadOwn}
    {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (hplace : p.stands = .head) (ha : s.here = .head a)
    (h : First.K2.decideWith Tw.K2.sendByL8 p s rs gs = .ok s') :
    ∃ rS rL, rs = [rS, rL] ∧ Core s.st s'.st a.fr.group a.fr.rows rL.drawn ∧
      s'.check = s.check ∧ ∃ k i, s'.here = .head { a with kept := k, ids := i } := by
  unfold First.K2.decideWith at h
  dsimp only at h
  split at h <;> try contradiction
  rw [hplace, ha] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨out, hsw, h⟩ := bind_ok h
  obtain ⟨_, _, he⟩ := bind_ok h
  cases he
  unfold Tw.K2.headSwitchEW at hsw
  split at hsw
  · cases hsw
  · obtain ⟨rS, rL, hrs, hc⟩ := switchAlone_core hsw
    exact ⟨rS, rL, hrs, hc, rfl, _, _, rfl⟩

/-- **The finish arm.** -/
theorem decide_fin {p : First.K2.P2} {s s' : First.S} {a : First.FinOwn}
    {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (hplace : p.stands = .finish) (ha : s.here = .fin a)
    (h : First.K2.decideWith Tw.K2.sendByL8 p s rs gs = .ok s') :
    ∃ rS rL, rs = [rS, rL] ∧ Core s.st s'.st a.fr.group a.fr.rows rL.drawn ∧
      s'.check = s.check ∧ ∃ sw, s'.here = .fin { a with sw := sw } := by
  unfold First.K2.decideWith at h
  dsimp only at h
  split at h <;> try contradiction
  rw [hplace, ha] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨G, _, h⟩ := bind_ok h
  obtain ⟨out, hsw, h⟩ := bind_ok h
  obtain ⟨_, _, he⟩ := bind_ok h
  cases he
  obtain ⟨rS, rL, hrs, hc⟩ := switchAlone_core hsw
  exact ⟨rS, rL, hrs, hc, rfl, _, rfl⟩

/-! ## 5. The (a) premises of `formTie_switch` -/

section Forms
open FlashVerify.Serial FlashVerify.Serial.ValueLaw
open VerifiableInference.Desc.First (S)

theorem formAt_sample (s : S) (o r m : Nat) :
    formAt s (.sample o r m) = smpForm s.st o r m := by
  show ((s.st.oracles[o]?).bind fun x => rowFormAt x.sampleRows r m) = _
  unfold smpForm smpRows
  cases s.st.oracles[o]? <;> rfl

theorem formAt_open (s : S) (g r m : Nat) :
    formAt s (.open g r m) = (grpRows s.st g).bind fun rs => rowForm rs r m := by
  show ((s.st.groups[g]?).bind fun x => rowFormAt x.rows r m) = _
  unfold grpRows
  cases s.st.groups[g]? <;> rfl

theorem formAt_rowsC (s : S) (cp : Copy) :
    formAt s (.rowsC cp) = ((frameAt s cp).map (·.rows)).map (·.c) := by
  show (frameAt s cp).map (·.rows.c) = _
  cases frameAt s cp <;> rfl

theorem formAt_rowsKept (s : S) (cp : Copy) (k : Nat) :
    formAt s (.rowsKept cp k) =
      (((frameAt s cp).map (·.rows)).bind fun r => r.kept[k]?).map (·.c) := by
  show (((frameAt s cp).bind fun f => f.rows.kept[k]?).map (·.c)) = _
  cases frameAt s cp <;> rfl

/-- The finish's open row, if the mark is at the finish. -/
def finRow (s : S) : Option GroupRow :=
  match s.here with
  | .fin a => some a.row
  | _ => none

theorem formAt_finRowC (s : S) : formAt s .finRowC = (finRow s).map (·.c) := by
  unfold finRow
  rcases s with ⟨st, book, roots, ro, fl, ch, out, here, req⟩
  cases here <;> rfl

theorem formAt_finRowKept (s : S) (k : Nat) :
    formAt s (.finRowKept k) = (finRow s).bind fun r => r.kept[k]?.map (·.c) := by
  unfold finRow
  rcases s with ⟨st, book, roots, ro, fl, ch, out, here, req⟩
  cases here <;> rfl

theorem slotOf_rowsC (s : S) (cp : Copy) :
    slotOf (eraseForms s) (.rowsC cp) = ((frameAt s cp).map (·.link)).elim .blank .closingC := by
  simp only [slotOf, frameAt_eraseForms]
  cases frameAt s cp <;> rfl

theorem slotOf_rowsKept (s : S) (cp : Copy) (k : Nat) :
    slotOf (eraseForms s) (.rowsKept cp k) =
      ((frameAt s cp).map (·.link)).elim .blank (fun n => .closingKept n k) := by
  simp only [slotOf, frameAt_eraseForms]
  cases frameAt s cp <;> rfl

/-- **`hother` from the statement relations and unchanged frame copies.** -/
theorem hother_of {s s' : S} {g : Nat}
    (hk : ∀ g', g' ≠ g → GKeep s.st s'.st g') (hs : SKeep s.st s'.st)
    (hrw : ∀ cp, (frameAt s' cp).map (·.rows) = (frameAt s cp).map (·.rows))
    (hln : ∀ cp, (frameAt s' cp).map (·.link) = (frameAt s cp).map (·.link))
    (hfin : finRow s' = finRow s) :
    ∀ p c, formAt s' p = some c → (∀ r m, p ≠ .open g r m) →
      ∃ q, formAt s q = some c ∧ slotOf (eraseForms s) q = slotOf (eraseForms s') p := by
  intro p c hc hp
  refine ⟨p, ?_, ?_⟩
  · cases p with
    | sample o r m =>
      rw [formAt_sample] at hc ⊢
      exact hs o r m c hc
    | «open» g' r m =>
      have hg : g' ≠ g := fun he => hp r m (by rw [he])
      rw [formAt_open] at hc ⊢
      rcases hk g' hg with he | ⟨_, he⟩
      · rw [he] at hc; exact hc
      · rw [he] at hc; simp [rowForm] at hc
    | rowsC cp =>
      rw [formAt_rowsC] at hc ⊢
      rw [← hrw]; exact hc
    | rowsKept cp k =>
      rw [formAt_rowsKept] at hc ⊢
      rw [← hrw]; exact hc
    | finRowC =>
      rw [formAt_finRowC] at hc ⊢
      rw [← hfin]; exact hc
    | finRowKept k =>
      rw [formAt_finRowKept] at hc ⊢
      rw [← hfin]; exact hc
  · cases p with
    | sample o r m => rfl
    | «open» g' r m => rfl
    | rowsC cp => rw [slotOf_rowsC, slotOf_rowsC, hln]
    | rowsKept cp k => rw [slotOf_rowsKept, slotOf_rowsKept, hln]
    | finRowC => rfl
    | finRowKept k => rfl

/-- **The (a) premises of `ValueSwitch.formTie_switch`**, read off one K2 block. The fields `hf`,
`hcar`, `hother`, `hdraws` have `formTie_switch`'s types. `hrowsApp` is `hrows` with the group's
rows in front of the switch prepended (`hrows` follows when those are empty: `SwitchEffect.hrows`;
the link arm gives that, `harm`). `hblk` gives the block length `genLen W f.rows` (the caller
equates it with `SP.nGen pl g`). `hgen`, `hpos`: what each block and `pos` are. -/
structure SwitchEffect (s s' : S) (rs : List Fmt.RoundView) where
  g : Nat
  cp : Copy
  f : ReqFrame
  W : SwitchFrame
  pos : Positions
  carried : Row
  samples : List Row
  gens : List (List Row)
  hf : frameAt s cp = some f
  hcar : Own.swCarried W f.rows = some carried
  hrowsApp : (s'.st.groups[g]?).map (·.rows) =
    some (((s.st.groups[g]?).map (·.rows)).getD #[] ++ (carried :: samples ++ gens.flatten).toArray)
  hother : ∀ p c, formAt s' p = some c → (∀ r m, p ≠ .open g r m) →
    ∃ q, formAt s q = some c ∧ slotOf (eraseForms s) q = slotOf (eraseForms s') p
  hdraws : gens.length = pos.draws.size
  hblk : ∀ b ∈ gens, b.length = genLen W f.rows
  hgen : ∀ (i : Nat) b, gens[i]? = some b →
    ∃ x sym, pos.draws[i]? = some x ∧ b = switchGenerators W f.rows x sym
  hpos : ∃ rS rL L, rs = [rS, rL] ∧ pos = Positions.ofDraws L rL.drawn.poss
  harm : (cp = .walk ∧ s.st.groups[g]? = none) ∨ ((cp = .headFr ∨ cp = .finFr) ∧ g = f.group)

/-- `formTie_switch`'s `hrows`, when group `g` had no rows in front of the switch. -/
theorem SwitchEffect.hrows {s s' : S} {rs : List Fmt.RoundView} (E : SwitchEffect s s' rs)
    (h0 : ((s.st.groups[E.g]?).map (·.rows)).getD #[] = #[]) :
    (s'.st.groups[E.g]?).map (·.rows) = some (E.carried :: E.samples ++ E.gens.flatten).toArray := by
  rw [E.hrowsApp, h0, Array.empty_append]

/-- In the link arm (`cp = .walk`) the group is new: `hrows` holds outright. -/
theorem SwitchEffect.hrows_walk {s s' : S} {rs : List Fmt.RoundView} (E : SwitchEffect s s' rs)
    (hw : E.cp = .walk) :
    (s'.st.groups[E.g]?).map (·.rows) = some (E.carried :: E.samples ++ E.gens.flatten).toArray := by
  apply E.hrows
  rcases E.harm with ⟨_, hn⟩ | ⟨hc, _⟩
  · rw [hn]; rfl
  · rcases hc with hc | hc <;> rw [hw] at hc <;> cases hc

theorem decide_arm {p : First.K2.P2} {s s' : S} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (h : First.K2.decideWith Tw.K2.sendByL8 p s rs gs = .ok s') :
    (p.stands = .link ∧ s.here = .between) ∨ (p.stands = .head ∧ ∃ a, s.here = .head a) ∨
      (p.stands = .finish ∧ ∃ a, s.here = .fin a) := by
  unfold First.K2.decideWith at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i h1 h2
      exact Or.inl ⟨h1, h2⟩
    · rename_i a h1 h2
      exact Or.inr (Or.inl ⟨h1, a, h2⟩)
    · rename_i a h1 h2
      exact Or.inr (Or.inr ⟨h1, a, h2⟩)
    · cases h

/-- **`switchEffect_of_decide`**: a yes of the K2 block gives the (a) premises of
`formTie_switch`, in each of its three arms. -/
theorem switchEffect_of_decide {p : First.K2.P2} {s s' : S} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (h : First.K2.decideWith Tw.K2.sendByL8 p s rs gs = .ok s') :
    Nonempty (SwitchEffect s s' rs) := by
  rcases decide_arm h with ⟨hst, hh⟩ | ⟨hst, a, hh⟩ | ⟨hst, a, hh⟩
  · obtain ⟨g, rS, rL, hrs, hn, ⟨W, pos, c, sm, gens, hc, hr, hk, hs, h1, h2, h3, L, hL⟩,
      hhere, hrw, hln⟩ := decide_link hst hh h
    have hfr : ∀ cp, (frameAt s' cp).map (·.rows) = (frameAt s cp).map (·.rows) := by
      intro cp
      cases cp <;> simp only [frameAt, hhere, Option.map_some, hrw]
    have hfl : ∀ cp, (frameAt s' cp).map (·.link) = (frameAt s cp).map (·.link) := by
      intro cp
      cases cp <;> simp only [frameAt, hhere, Option.map_some, hln]
    have hfin : finRow s' = finRow s := by unfold finRow; rw [hhere]
    exact ⟨⟨g, .walk, s.check.frame, W, pos, c, sm, gens, rfl, hc, hr,
      hother_of hk hs hfr hfl hfin, h1, h2, h3, ⟨rS, rL, L, hrs, hL⟩, Or.inl ⟨rfl, hn⟩⟩⟩
  · obtain ⟨rS, rL, hrs, ⟨W, pos, c, sm, gens, hc, hr, hk, hs, h1, h2, h3, L, hL⟩, hck, k, i,
      hhere⟩ := decide_head hst hh h
    have hfr : ∀ cp, (frameAt s' cp).map (·.rows) = (frameAt s cp).map (·.rows) := by
      intro cp
      cases cp <;> simp only [frameAt, hhere, hh, hck]
    have hfl : ∀ cp, (frameAt s' cp).map (·.link) = (frameAt s cp).map (·.link) := by
      intro cp
      cases cp <;> simp only [frameAt, hhere, hh, hck]
    have hfin : finRow s' = finRow s := by unfold finRow; rw [hhere, hh]
    exact ⟨⟨a.fr.group, .headFr, a.fr, W, pos, c, sm, gens, by simp only [frameAt, hh], hc, hr,
      hother_of hk hs hfr hfl hfin, h1, h2, h3, ⟨rS, rL, L, hrs, hL⟩, Or.inr ⟨Or.inl rfl, rfl⟩⟩⟩
  · obtain ⟨rS, rL, hrs, ⟨W, pos, c, sm, gens, hc, hr, hk, hs, h1, h2, h3, L, hL⟩, hck, sw,
      hhere⟩ := decide_fin hst hh h
    have hfr : ∀ cp, (frameAt s' cp).map (·.rows) = (frameAt s cp).map (·.rows) := by
      intro cp
      cases cp <;> simp only [frameAt, hhere, hh, hck]
    have hfl : ∀ cp, (frameAt s' cp).map (·.link) = (frameAt s cp).map (·.link) := by
      intro cp
      cases cp <;> simp only [frameAt, hhere, hh, hck]
    have hfin : finRow s' = finRow s := by unfold finRow; rw [hhere, hh]
    exact ⟨⟨a.fr.group, .finFr, a.fr, W, pos, c, sm, gens, by simp only [frameAt, hh], hc, hr,
      hother_of hk hs hfr hfl hfin, h1, h2, h3, ⟨rS, rL, L, hrs, hL⟩, Or.inr ⟨Or.inr rfl, rfl⟩⟩⟩

end Forms

end FlashVerify.Lane.Enc.ValueSwitchStep
