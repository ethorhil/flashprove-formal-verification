import Johnson.Desc.First.Att.K5AttentionKind
import FlashVerify.Pilot.K3Tie

/-!
# Step 4.6 K5-2: K5's driver `hear` against its declared rounds, and its sums through `whole_eq`

Upstream (`Johnson/Desc/First/Att/K5AttentionKind.lean:25-27`) says that `rounds` (folded over
`script`) and `hear` (typed beside it, stage for stage) are not shown to agree. This file shows it.

* `Fits r e`: a round view has the entry's number of sent scalars (`24 * |vals| = msg`) and drawn
  elements (`|drawn| = drawE`).
* `Cons l m`: the driver piece `m`, from any state `(F, rs, lead)`, whenever it succeeds, eats exactly
  a prefix of `rs` that `Fits` the entries `entriesOf lead l` round for round, and leaves the lead
  `leadAfter lead l`. Built generically: `cons_pure`, `cons_bind` (append of stage lists), `cons_map`,
  `cons_listMapM` (a `flatMap` of stage lists, by induction), `cons_arrayMapM`; the four primitives
  `cons_take`, `cons_sum`, `cons_close`, `cons_batch`; `entriesOf_append` (by induction).
* `cons_drive`: a generic driver over any stage list (start forms chosen freely) consumes exactly
  `entriesOf` of that list (induction on the list).
* **`hear_cons`**: `Cons (script x) (hear x)`, for every `x` (composition, no round unrolled).
* **`decide_fits`**: when K5's `decide` accepts, the round views are, one for one, the `rounds p`
  entries (`AllFit`); with `hear_rest`, `hear` takes no round outside that layout.

Upstream's header is stale here: `Johnson/Desc/First/Att/K5Shape.lean` already proves `hear_walk` and
`hear_rounds` (hear agrees with script wherever it returns) and `decide_lays`. This file is an
independent proof of the same agreement; what it adds is the generic composition (`Cons`,
`cons_bind`, `cons_listMapM`), `cons_drive` (any stage list, any start forms), and `decide_fits`
in one statement on `decide`. Per-sum ties to `K3Tie.whole_eq` and the `batched` form: not here.
-/

namespace FlashVerify.Lane.Layers.K5

open OnBytes (E zeroE oneE)
open OnBytes.Model (Aff Fork)
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.Part.MaskedSum (Var Ends Call)

/-! ## 1. Fits, lead, entries -/

/-- A round view has as many sent scalars and drawn elements as the entry declares. -/
def Fits (r : Fmt.RoundView) (e : Fmt.Entry) : Prop :=
  24 * r.vals.length = e.msg ∧ r.drawn.elems.length = e.drawE

/-- Round views and entries, one for one, each `Fits`. -/
inductive AllFit : List Fmt.RoundView → List Fmt.Entry → Prop
  | nil : AllFit [] []
  | cons {r : Fmt.RoundView} {e : Fmt.Entry} {rs : List Fmt.RoundView} {es : List Fmt.Entry} :
      Fits r e → AllFit rs es → AllFit (r :: rs) (e :: es)

theorem AllFit.append : ∀ {a b : List Fmt.RoundView} {c d : List Fmt.Entry},
    AllFit a c → AllFit b d → AllFit (a ++ b) (c ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons f h1, h2 => .cons f (AllFit.append h1 h2)

theorem AllFit.split : ∀ {rs : List Fmt.RoundView} {c d : List Fmt.Entry},
    AllFit rs (c ++ d) → ∃ p1 p2, rs = p1 ++ p2 ∧ AllFit p1 c ∧ AllFit p2 d
  | rs, [], d, h => ⟨[], rs, rfl, .nil, h⟩
  | _ :: _, e :: c, d, .cons f h => by
    obtain ⟨p1, p2, rfl, h1, h2⟩ := AllFit.split (c := c) h
    exact ⟨_ :: p1, p2, rfl, .cons f h1, h2⟩

theorem AllFit.imp_map (g : Fmt.Entry → Fmt.Entry) (hg : ∀ r e, Fits r e → Fits r (g e)) :
    ∀ {rs : List Fmt.RoundView} {es : List Fmt.Entry}, AllFit rs es → AllFit rs (es.map g)
  | _, _, .nil => .nil
  | _, _, .cons f h => .cons (hg _ _ f) (AllFit.imp_map g hg h)

/-- The lead after the stages: the scalars waiting behind the last non-scalar stage. -/
def leadAfter : Nat → List Stage → Nat
  | lead, [] => lead
  | lead, .scalars n :: l => leadAfter (lead + n) l
  | _, .sum _ _ :: l => leadAfter 0 l
  | _, .batch _ :: l => leadAfter 0 l
  | _, .point _ :: l => leadAfter 0 l

theorem entriesOf_append : ∀ (lead : Nat) (l1 l2 : List Stage),
    entriesOf lead (l1 ++ l2) = entriesOf lead l1 ++ entriesOf (leadAfter lead l1) l2
  | _, [], _ => rfl
  | lead, .scalars n :: l1, l2 => by
    simp only [List.cons_append, entriesOf, leadAfter, entriesOf_append (lead + n) l1 l2]
  | lead, .sum vs e :: l1, l2 => by
    simp only [List.cons_append, entriesOf, leadAfter, entriesOf_append 0 l1 l2, List.append_assoc]
  | lead, .batch r :: l1, l2 => by
    simp only [List.cons_append, entriesOf, leadAfter, entriesOf_append 0 l1 l2, List.cons_append]
  | lead, .point n :: l1, l2 => by
    simp only [List.cons_append, entriesOf, leadAfter, entriesOf_append 0 l1 l2, List.cons_append]

/-! ## 2. Consumption, and how it composes -/

/-- **The driver piece `m` eats exactly the rounds of `entriesOf lead l`.** -/
def Cons {α : Type} (l : List Stage) (m : M α) : Prop :=
  ∀ (F : Fork) (rs : List Fmt.RoundView) (lead : Nat) (a : α) (G : Fork) (rs' : List Fmt.RoundView)
    (lead' : Nat), m (F, rs, lead) = some (a, G, rs', lead') →
    lead' = leadAfter lead l ∧ ∃ pre, rs = pre ++ rs' ∧ AllFit pre (entriesOf lead l)

theorem bind_eq_some {α β : Type} {m : M α} {f : α → M β} {s : Fork × List Fmt.RoundView × Nat}
    {r : β × Fork × List Fmt.RoundView × Nat} :
    (m >>= f) s = some r ↔ ∃ a s', m s = some (a, s') ∧ f a s' = some r := by
  show StateT.bind m f s = some r ↔ _
  unfold StateT.bind
  cases h : m s with
  | none => simp
  | some p =>
    obtain ⟨a, s'⟩ := p
    show f a s' = some r ↔ _
    constructor
    · intro e; exact ⟨a, s', rfl, e⟩
    · rintro ⟨a2, s2, e1, e2⟩
      cases e1
      exact e2

theorem cons_pure {α : Type} (a : α) : Cons [] (pure a : M α) := by
  intro F rs lead b G rs' lead' h
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl, rfl⟩ := h
  exact ⟨rfl, [], rfl, AllFit.nil⟩

theorem cons_bind {α β : Type} {l1 l2 : List Stage} {m : M α} {f : α → M β}
    (h1 : Cons l1 m) (h2 : ∀ a, Cons l2 (f a)) : Cons (l1 ++ l2) (m >>= f) := by
  intro F rs lead b G rs' lead' h
  obtain ⟨a, ⟨F1, rs1, lead1⟩, e1, e2⟩ := bind_eq_some.mp h
  obtain ⟨hl1, pre1, hr1, hf1⟩ := h1 _ _ _ _ _ _ _ e1
  obtain ⟨hl2, pre2, hr2, hf2⟩ := h2 a _ _ _ _ _ _ _ e2
  subst hl1
  refine ⟨?_, pre1 ++ pre2, by rw [hr1, hr2, List.append_assoc], ?_⟩
  · rw [hl2]
    clear * -
    induction l1 generalizing lead with
    | nil => rfl
    | cons s l ih => cases s <;> simp only [List.cons_append, leadAfter, ih]
  · rw [entriesOf_append]
    exact AllFit.append hf1 hf2

theorem cons_bind1 {α β : Type} {s : Stage} {l : List Stage} {m : M α} {f : α → M β}
    (h1 : Cons [s] m) (h2 : ∀ a, Cons l (f a)) : Cons (s :: l) (m >>= f) :=
  cons_bind h1 h2

theorem cons_map {α β : Type} {l : List Stage} {m : M α} (g : α → β) (h : Cons l m) :
    Cons l (g <$> m) := by
  have e : (g <$> m) = (m >>= fun a => pure (g a)) := by rw [map_eq_pure_bind]
  rw [e, ← List.append_nil l]
  exact cons_bind h (fun a => cons_pure _)

theorem cons_listMapM {α β : Type} (g : α → List Stage) (f : α → M β) (hf : ∀ a, Cons (g a) (f a)) :
    ∀ xs : List α, Cons (xs.flatMap g) (xs.mapM f)
  | [] => by simpa using cons_pure ([] : List β)
  | x :: xs => by
    rw [List.mapM_cons, List.flatMap_cons, ← List.append_nil (List.flatMap g xs)]
    exact cons_bind (hf x) fun _ => cons_bind (cons_listMapM g f hf xs) fun _ => cons_pure _

theorem cons_arrayMapM {α β : Type} (g : α → List Stage) (f : α → M β) (hf : ∀ a, Cons (g a) (f a))
    (xs : Array α) : Cons (xs.toList.flatMap g) (xs.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  exact cons_map _ (cons_listMapM g f hf xs.toList)

/-! ## 3. The four primitives -/

theorem scalars_length : ∀ {l : List Fmt.ItemValue} {s : List E}, MaskedSum.scalars l = some s →
    s.length = l.length
  | [], s, h => by simp [MaskedSum.scalars] at h; subst h; rfl
  | .e x :: l, s, h => by
    simp only [MaskedSum.scalars, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    simp [scalars_length ht]
  | .f _ :: l, s, h => by simp [MaskedSum.scalars] at h
  | .word _ :: l, s, h => by simp [MaskedSum.scalars] at h
  | .root _ :: l, s, h => by simp [MaskedSum.scalars] at h
  | .answer _ :: l, s, h => by simp [MaskedSum.scalars] at h

theorem cons_take (n : Nat) : Cons [.scalars n] (take n) := by
  intro F rs lead a G rs' lead' h
  cases rs with
  | nil => simp [take] at h
  | cons r rest =>
    simp only [take, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, rfl⟩ := h
    exact ⟨rfl, [], rfl, AllFit.nil⟩

theorem roundOf_fits {n k : Nat} {r : Fmt.RoundView} {x : List E × List E}
    (h : MaskedSum.roundOf n k r = some x) (name : String) (z : Nat) :
    Fits r (MaskedSum.entry name n k z) := by
  unfold MaskedSum.roundOf at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, h⟩ := h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    exact ⟨by simp [MaskedSum.entry, ← scalars_length hs, c.1], c.2⟩
  · simp at h

theorem varRounds_fits : ∀ (vs : List Var) (rs : List Fmt.RoundView) l rest,
    MaskedSum.varRounds vs rs = some (l, rest) →
    ∃ pre, rs = pre ++ rest ∧
      AllFit pre (vs.map fun v => MaskedSum.entry "PSC round" (v.d - 1) 1 0)
  | [], rs, l, rest, h => by
    simp only [MaskedSum.varRounds, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by simp [h.2], AllFit.nil⟩
  | _ :: _, [], _, _, h => by simp [MaskedSum.varRounds] at h
  | v :: vs, r :: rs, l, rest, h => by
    simp only [MaskedSum.varRounds] at h
    split at h
    · rename_i s g l' rest' h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨pre, e, hf⟩ := varRounds_fits vs rs l' rest' h2
      exact ⟨r :: pre, by rw [e]; rfl, AllFit.cons (roundOf_fits h1 _ _) hf⟩
    · simp at h

theorem readAll_fits (k : Call) (e : Ends) (he : k.ends = some e) (rs : List Fmt.RoundView)
    (R : MaskedSum.Read) (h : MaskedSum.readAll k rs = some R) :
    AllFit rs (MaskedSum.entries k) := by
  unfold MaskedSum.readAll at h
  match rs, h with
  | [], h => simp at h
  | r :: rest, h =>
    simp only at h
    split at h
    · rename_i h3; rw [he] at h3; cases h3
    · rename_i x1 x2 l rv _ h1 h2 h3
      rw [he] at h3; cases h3
      obtain ⟨vals, hv, -⟩ := Option.map_eq_some_iff.mp h
      have f1 : Fits r (MaskedSum.entry "PSC epsilon" (k.lead + 1) 1 0) := by
        unfold MaskedSum.firstRound at h1
        obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h1
        exact roundOf_fits hy _ _
      have hall : k.all = k.vs ++ [.point zeroE (e.dY + 1)] := by simp [Call.all, he]
      rw [hall] at h2
      obtain ⟨pre, epre, hf⟩ := varRounds_fits _ _ _ _ h2
      rw [List.map_append, List.map_singleton] at hf
      obtain ⟨p1, p2, rfl, hf1, hf2⟩ := AllFit.split hf
      subst epre
      have fY := hf2
      cases fY with
      | cons fy fnil =>
        cases fnil
        have fv := roundOf_fits hv "PSC values" 0
        have fy' : Fits _ (MaskedSum.entry "PSC Y" e.dY 1 1) :=
          ⟨by simpa [MaskedSum.entry, Var.d] using fy.1, by simpa [MaskedSum.entry] using fy.2⟩
        have := AllFit.cons f1 (AllFit.append hf1 (AllFit.cons fy' (AllFit.cons fv AllFit.nil)))
        simpa [MaskedSum.entries, he, List.append_assoc] using this
    · simp at h

theorem cons_sum (C : Aff) (st : Stage) : Cons [st] (sum C st) := by
  intro F rs lead a G rs' lead' h
  unfold sum at h
  cases st with
  | sum vs e =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨h1, G1⟩, hh, ⟨f2, G2⟩, -, h⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, rfl⟩ := h
    refine ⟨rfl, rs.take (vs.length + 3), (List.take_append_drop _ _).symm, ?_⟩
    unfold MaskedSum.hear at hh
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hh
    obtain ⟨_, -, _, -, R, hR, -⟩ := hh
    simpa [entriesOf] using readAll_fits _ e rfl _ R hR
  | scalars _ => simp at h
  | batch _ => simp at h
  | point _ => simp at h

theorem close_spec {n : Nat} {F : Fork} {rs : List Fmt.RoundView} {lead : Nat} {a : List E} {G : Fork}
    {rs' : List Fmt.RoundView} {lead' : Nat} (h : close n (F, rs, lead) = some (a, G, rs', lead')) :
    ∃ r, rs = r :: rs' ∧ lead' = 0 ∧ G = F ∧ r.vals.length = lead ∧ r.drawn.elems.length = n ∧
      a = r.drawn.elems.map E.ofTriple := by
  unfold close at h
  match rs, h with
  | [], h => simp at h
  | r :: rest, h =>
    simp only at h
    split at h
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨r, rfl, rfl, rfl, c.1, c.2, rfl⟩
    · simp at h

theorem cons_close (n : Nat) : Cons [.point n] (close n) := by
  intro F rs lead a G rs' lead' h
  obtain ⟨r, rfl, rfl, -, h1, h2, -⟩ := close_spec h
  exact ⟨rfl, [r], rfl, AllFit.cons ⟨by simp [MaskedSum.entry, h1], h2⟩ AllFit.nil⟩

theorem cons_batch (rows : Nat) : Cons [.batch rows] (batch rows) := by
  intro F rs lead a G rs' lead' h
  unfold batch at h
  obtain ⟨xs, ⟨F1, rs1, l1⟩, e1, e2⟩ := bind_eq_some.mp h
  obtain ⟨r, rfl, rfl, -, h1, h2, -⟩ := close_spec e1
  have : rs1 = rs' ∧ (0 : Nat) = lead' := by
    split at e2
    · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e2
      exact ⟨e2.2.2.1, e2.2.2.2⟩
    · simp [failure, StateT.failure] at e2
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨rfl, [r], rfl, AllFit.cons ⟨by simp [h1], h2⟩ AllFit.nil⟩

/-! ## 4. A generic driver, and `hear` -/

/-- What a stage hands on in the generic driver. -/
inductive Out where
  | first (n : Nat)
  | heard (h : MaskedSum.Heard)
  | elems (l : List E)
  | powers (a : Array E)

/-- One stage, with the start form of a sum chosen from what was heard before. -/
def step (start : List Out → Aff) (done : List Out) : Stage → M Out
  | .scalars n => Out.first <$> take n
  | st@(.sum _ _) => Out.heard <$> sum (start done) st
  | .batch rows => Out.powers <$> batch rows
  | .point n => Out.elems <$> close n

/-- **A generic driver over any stage list.** -/
def drive (start : List Out → Aff) : List Out → List Stage → M (List Out)
  | done, [] => pure done
  | done, st :: l => step start done st >>= fun o => drive start (done ++ [o]) l

theorem cons_step (start : List Out → Aff) (done : List Out) (st : Stage) :
    Cons [st] (step start done st) := by
  cases st with
  | scalars n => exact cons_map _ (cons_take n)
  | sum vs e => exact cons_map _ (cons_sum _ _)
  | batch r => exact cons_map _ (cons_batch r)
  | point n => exact cons_map _ (cons_close n)

/-- **Any generic driver consumes exactly `entriesOf` of its stage list** (induction on the list). -/
theorem cons_drive (start : List Out → Aff) :
    ∀ (l : List Stage) (done : List Out), Cons l (drive start done l)
  | [], done => cons_pure done
  | st :: l, done => cons_bind1 (cons_step start done st) fun o => cons_drive start l (done ++ [o])

theorem flatMap_const_range (n : Nat) (s : Stage) :
    (List.range n).flatMap (fun _ => [s]) = List.replicate n s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; rfl

/-- **K5's `hear` consumes exactly the rounds that `script`/`entriesOf` lay out**, for every plan. -/
theorem hear_cons (x : OnBytes.Params.AttentionRounds) : Cons (script x) (hear x) := by
  unfold hear script
  dsimp only
  have hrem := cons_arrayMapM (fun _ => [Stage.scalars 3]) (fun _ => take 3) (fun _ => cons_take 3)
    (Array.range x.planeMessages)
  rw [Array.toList_range, flatMap_const_range] at hrem
  have hsc := cons_arrayMapM (fun u : Nat × Nat => [Stage.scalars 7, products u.1 u.2])
    (fun u => do let seven ← take 7; let s ← sum (.slot (seven + 6)) (products u.1 u.2); pure (seven, s))
    (fun u => cons_bind1 (cons_take 7) fun _ => cons_bind1 (cons_sum _ _) fun _ => cons_pure _)
    x.score.toArray
  rw [List.toList_toArray] at hsc
  rw [List.append_assoc]
  refine cons_bind hrem fun _ => cons_bind hsc fun _ => ?_
  repeat' first
    | exact cons_pure _
    | refine cons_bind1 (cons_take _) fun _ => ?_
    | refine cons_bind1 (cons_sum _ _) fun _ => ?_
    | refine cons_bind1 (cons_batch _) fun _ => ?_
    | refine cons_bind1 (cons_close _) fun _ => ?_

/-- `hear`'s rest is the rounds behind the layout, and those it ate fit the layout. -/
theorem hear_rest (x : OnBytes.Params.AttentionRounds) {F : Fork} {rs : List Fmt.RoundView}
    {h : Heard} {G : Fork} {rest : List Fmt.RoundView} {lead' : Nat}
    (e : hear x (F, rs, 0) = some (h, G, rest, lead')) :
    ∃ pre, rs = pre ++ rest ∧ AllFit pre (entriesOf 0 (script x)) :=
  (hear_cons x F rs 0 h G rest lead' e).2

theorem fits_rounds (p : Par) (rs : List Fmt.RoundView) (h : AllFit rs (entriesOf 0 (script p.own))) :
    AllFit rs ((rounds p).map (·.entry)) := by
  unfold rounds
  rw [List.map_map]
  refine AllFit.imp_map _ (fun r e hf => ?_) h
  simp only [Function.comp]
  split
  · exact hf
  · exact hf

/-- **When K5's `decide` accepts, the round views are one for one the declared `rounds p`** (as many
sent scalars and drawn elements each). -/
theorem decide_fits {S : Type} (seat : Seat S) (p : Par) (s s' : S) (rs : List Fmt.RoundView)
    (h : VerifiableInference.Desc.First.Att.P.decide seat p s rs = .ok s') :
    AllFit rs ((rounds p).map (·.entry)) := by
  have key : ∃ F hd G l, hear p.own (F, rs, 0) = some (hd, G, [], l) := by
    unfold VerifiableInference.Desc.First.Att.P.decide at h
    cases ho : (seat.owed s).isNone <;>
      simp [ho, VerifiableInference.Desc.need, bind, Except.bind] at h
    cases hl : seat.ledger s with
    | none => simp [hl, VerifiableInference.Desc.named, bind, Except.bind] at h
    | some F =>
      cases hh : hear p.own (F, rs, 0) with
      | none => simp [hl, hh, VerifiableInference.Desc.named, bind, Except.bind] at h
      | some q =>
        obtain ⟨hd, G, rest, l⟩ := q
        cases hr : rest.isEmpty
        · have hne : rest ≠ [] := by simpa using hr
          simp only [hl, hh, VerifiableInference.Desc.named] at h
          rw [if_neg hne] at h
          simp at h
        · exact ⟨F, hd, G, l, by rw [hh, List.isEmpty_iff.mp hr]⟩
  obtain ⟨F, hd, G, l, hh⟩ := key
  obtain ⟨pre, e, hf⟩ := hear_rest p.own hh
  rw [List.append_nil] at e
  subst e
  exact fits_rounds p _ hf

end FlashVerify.Lane.Layers.K5
