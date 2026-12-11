import FlashVerify.Lane.Layers.K4Rounds
import FlashVerify.Lane.Layers.K4Claims
import Johnson.Desc.First.K4.AtSHears
import Johnson.Desc.First.K4.BlockLaws
import OnBytes.Desc.First.P1.FlSpec

/-!
# Step 4.6 K4-2: K4's `decide` and frame

K4's block (`Johnson/Desc/First/K4/Block.lean`) decides by `hearAt`: six tests (nothing owed in
front; the rounds fit K4's table; the strict reading `plainStretchWith rowsTabled`; the lookup's
return is there; HEAR returns; the stretch is used up), then it lays the ledger, what HEAR returned,
and "nothing owed". Upstream's `hearAt_ok` (`BlockLaws.lean`) is one direction; here it is an iff.

Generic seat (`K4.Seat`, a bare record of getters and setters):

* `hearAt_iff`, `decide_seat_iff`: `decide = .ok s'` iff the three tests hold, the lookup's
  return `fo` is there, `hearFl … = some (o, F, [])`, and `s' = setOwed (setOwn (setFork s F) o)
  none`.
* `Keeps L f`, `decide_keeps`: `decide` keeps every reading that K4's three setters keep.
* `Lawful L`, `decide_reads`: under the seat's get/set laws, behind `decide`: the three tests held,
  the ledger and what was heard are HEAR's, nothing is owed, lookup and tokens as in front.
* `freeSlot_seat_ok`: on a bare seat `freeSlot` returns the seat's own state.

The live seat (`seatOwn` on `Part`, lifted to the first chain's `First.S` by `blockAtS`/`blockAtC`):

* `seatOwn_lawful`: `Lawful seatOwn` (by `rfl`).
* `decide_iff` (at `blockAtS`), `decideC_iff` (at `blockAtC`): `decide = .ok s'` iff nothing waits
  (`s.noneWaits`), the table and strict-reading tests hold, the chain is in a layers' link `a`
  whose `fo` is `some fo`, `hearFl {p.P with tokv := s.tokv} … fo a.F (paired rs …) = some
  (o, G, [])`, and `s' = laidS s a o G` (link with `F := G`, `own := some o`; `rowsOwed := none`).
* `decide_frame`, `decideC_frame`: behind `decide` every field of `S` but `here` and `rowsOwed` is
  as in front, and in the link only `F` and `own` turn.
* `blockAtS_after`, `blockAtC_after`: the one after run is K4Claims' `freeSlotRun`, whose iff is
  K4Claims' `freeSlot_ok` (`t' = setPart t q`). `freeSlot_frame`: at the live seat free-slot does
  NOT return `t` itself: `setPart` writes back the debt as `part?` read it, so
  `t' = { t with rowsOwed := if t.noneWaits then none else t.rowsOwed }`.

Also here: `levelRounds`'s challenge vector (`levelR_at`, `levelRounds_r`, `levelRounds_lt`) and
the row and start of a sumcheck (`pscRow_out`, `pscBegin_out`).
-/

namespace FlashVerify.Lane.Layers.K4

open OnBytes (E)
open OnBytes.Model OnBytes.Model.Layer
open OnBytes.K.Kc
open OnBytes.Desc.First.K4 (Seat Par hearAt freeSlot block runOf seatOwn part? setPart blockAtS
  blockAtC)
open OnBytes.Desc.First.P1 (bind_some pure_some must_some levelR levelR_cons levelRounds_spec
  pscRow_spec pscBegin_spec)
open VerifiableInference.Desc (named)

/-! ## 1. `decide` and its frame at a generic seat -/

section Generic

variable {S : Type} (L : Seat S)

/-- **K4's `hearAt`, both directions**: all three tests, the lookup's return, HEAR's return using
up the tape, and the state laid. -/
theorem hearAt_iff {p : Par} {s s' : S} {rs : List Fmt.RoundView} :
    hearAt L p s rs = .ok s' ↔
      (L.owed s).isNone = true ∧
      OnBytes.Desc.First.K4.fitsAll (OnBytes.Desc.First.K4.rounds p.P p.hp p.g)
        (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
      OnBytes.Desc.First.Kit.plainStretchWith OnBytes.Desc.First.K4.rowsTabled
        (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
      ∃ fo o F, L.look s = some fo ∧
        OnBytes.Desc.First.K4.hearFl { p.P with tokv := L.tokv s } p.hp p.g fo (L.fork s)
          (paired rs (OnBytes.Desc.First.K4.entries p.P p.hp p.g)) = some (o, F, []) ∧
        s' = L.setOwed (L.setOwn (L.setFork s F) o) none := by
  refine ⟨OnBytes.Desc.First.K4.hearAt_ok L, ?_⟩
  rintro ⟨h1, h2, h3, fo, o, F, h4, h5, rfl⟩
  unfold hearAt
  simp [OnBytes.Desc.First.K4.test, VerifiableInference.Desc.need, named, h1, h2, h3, h4, h5,
    bind, Except.bind, pure, Except.pure]

/-- **The block's `decide`, both directions** (any seat). -/
theorem decide_seat_iff {p : Par} {s s' : S} {rs : List Fmt.RoundView}
    {cols : List (List (Nat × List UInt64))} :
    (block L p).decide s rs cols = .ok s' ↔
      (L.owed s).isNone = true ∧
      OnBytes.Desc.First.K4.fitsAll (OnBytes.Desc.First.K4.rounds p.P p.hp p.g)
        (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
      OnBytes.Desc.First.Kit.plainStretchWith OnBytes.Desc.First.K4.rowsTabled
        (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
      ∃ fo o F, L.look s = some fo ∧
        OnBytes.Desc.First.K4.hearFl { p.P with tokv := L.tokv s } p.hp p.g fo (L.fork s)
          (paired rs (OnBytes.Desc.First.K4.entries p.P p.hp p.g)) = some (o, F, []) ∧
        s' = L.setOwed (L.setOwn (L.setFork s F) o) none :=
  hearAt_iff L

/-- A reading of the state that none of K4's setters moves. -/
def Keeps {α : Type} (f : S → α) : Prop :=
  (∀ s F, f (L.setFork s F) = f s) ∧ (∀ s o, f (L.setOwn s o) = f s) ∧
    (∀ s n, f (L.setOwed s n) = f s)

/-- **`decide` keeps every reading that K4's setters keep.** -/
theorem decide_keeps {α : Type} {f : S → α} (hf : Keeps L f) {p : Par} {s s' : S}
    {rs : List Fmt.RoundView} {cols : List (List (Nat × List UInt64))}
    (h : (block L p).decide s rs cols = .ok s') : f s' = f s := by
  obtain ⟨_, _, _, _, o, F, _, _, rfl⟩ := OnBytes.Desc.First.K4.decide_ok L h
  rw [hf.2.2, hf.2.1, hf.1]

/-- The get/set laws of the seat that `decide_reads` uses. -/
structure Lawful : Prop where
  fork_setFork : ∀ s F, L.fork (L.setFork s F) = F
  fork_setOwn : ∀ s o, L.fork (L.setOwn s o) = L.fork s
  fork_setOwed : ∀ s n, L.fork (L.setOwed s n) = L.fork s
  own_setOwn : ∀ s o, L.own (L.setOwn s o) = some o
  own_setOwed : ∀ s n, L.own (L.setOwed s n) = L.own s
  owed_setOwed : ∀ s n, L.owed (L.setOwed s n) = n
  look_keeps : Keeps L L.look
  tokv_keeps : Keeps L L.tokv

/-- **What `decide` leaves behind**, under a lawful seat: its three tests held (nothing owed, the
table, the strict reading), the lookup's return was there and HEAR used the tape up; behind it the
ledger and what was heard are HEAR's, nothing is owed, and the lookup and tokens are untouched.
(One direction; the iff is `decide_seat_iff`, and at the live seat `decide_iff`.) -/
theorem decide_reads (hL : Lawful L) {p : Par} {s s' : S} {rs : List Fmt.RoundView}
    {cols : List (List (Nat × List UInt64))} (h : (block L p).decide s rs cols = .ok s') :
    (L.owed s).isNone = true ∧
    OnBytes.Desc.First.K4.fitsAll (OnBytes.Desc.First.K4.rounds p.P p.hp p.g)
      (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
    OnBytes.Desc.First.Kit.plainStretchWith OnBytes.Desc.First.K4.rowsTabled
      (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
    ∃ fo o F, L.look s = some fo ∧
      OnBytes.Desc.First.K4.hearFl { p.P with tokv := L.tokv s } p.hp p.g fo (L.fork s)
        (OnBytes.K.Kc.paired rs (OnBytes.Desc.First.K4.entries p.P p.hp p.g)) =
        some (o, F, []) ∧
      L.fork s' = F ∧ L.own s' = some o ∧ L.owed s' = none ∧ L.look s' = L.look s ∧
      L.tokv s' = L.tokv s := by
  obtain ⟨h1, h2, h3, fo, o, F, h4, h5, hs⟩ := OnBytes.Desc.First.K4.decide_ok L h
  refine ⟨h1, h2, h3, fo, o, F, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, hL.fork_setOwed, hL.fork_setOwn, hL.fork_setFork]
  · rw [hs, hL.own_setOwed, hL.own_setOwn]
  · rw [hs, hL.owed_setOwed]
  · exact decide_keeps L hL.look_keeps h
  · exact decide_keeps L hL.tokv_keeps h

/-- **`free-slot` on a bare seat writes nothing**: it returns the seat's state itself, just where
what was heard is there and the free-slot test holds at the ledger. (At the live seat the lift
writes the debt back: see `freeSlot_frame`.) -/
theorem freeSlot_seat_ok (hp : HPlan2) (s s' : S) :
    freeSlot L hp s = .ok s' ↔
      ∃ o, L.own s = some o ∧ OnBytes.Desc.First.K4.freeSlotOk hp.used o.wo.sFv (L.fork s) = true ∧
        s' = s := by
  unfold freeSlot
  cases h1 : L.own s with
  | none => simp [VerifiableInference.Desc.named, bind, Except.bind]
  | some o =>
    cases h2 : OnBytes.Desc.First.K4.freeSlotOk hp.used o.wo.sFv (L.fork s) with
    | false =>
      simp [VerifiableInference.Desc.named, OnBytes.Desc.First.K4.test,
        VerifiableInference.Desc.need, h2, bind, Except.bind]
    | true =>
      simp [VerifiableInference.Desc.named, OnBytes.Desc.First.K4.test,
        VerifiableInference.Desc.need, h2, bind, Except.bind, pure, Except.pure]
      constructor
      · exact fun h => h.symm
      · exact fun h => h.symm

/-- K4's one run behind the batching is `free-slot`. -/
theorem block_after (p : Par) : (block L p).after = [("free-slot", freeSlot L p.hp)] := rfl

end Generic

/-! ## 1b. The live seat: `blockAtS`/`blockAtC` on the first chain's `S` -/

section Live

open VerifiableInference.Desc.First (S LayOwn)

/-- **The live seat is lawful**: every get/set law holds by `rfl`. -/
theorem seatOwn_lawful : Lawful seatOwn where
  fork_setFork _ _ := rfl
  fork_setOwn _ _ := rfl
  fork_setOwed _ _ := rfl
  own_setOwn _ _ := rfl
  own_setOwed _ _ := rfl
  owed_setOwed _ _ := rfl
  look_keeps := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  tokv_keeps := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The debt as `part?` reads it is none just where nothing waits. -/
theorem owed_isNone_iff (s : S) :
    (if s.noneWaits then none else s.rowsOwed).isNone = true ↔ s.noneWaits = true := by
  rcases s with ⟨st, book, roots, ro, fl, ck, out, here, req⟩
  cases ro with
  | none => simp [S.noneWaits]
  | some r => by_cases h : r = 0 <;> simp [S.noneWaits, h]

/-- The state `decide` leaves at the live seat: the link with the ledger `G` and what was heard
`o` laid, and nothing owed. -/
def laidS (s : S) (a : LayOwn) (o : Own) (G : Fork) : S :=
  { s with here := .lay { a with F := G, own := some o }, rowsOwed := none }

/-- **K4's decision at the live seat** (`blockAtS p` on `First.S`), both directions. -/
theorem decide_iff (p : Par) (s s' : S) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64))) :
    (blockAtS p).decide s rs cols = .ok s' ↔
      s.noneWaits = true ∧
      OnBytes.Desc.First.K4.fitsAll (OnBytes.Desc.First.K4.rounds p.P p.hp p.g)
        (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
      OnBytes.Desc.First.Kit.plainStretchWith OnBytes.Desc.First.K4.rowsTabled
        (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
      ∃ (a : LayOwn) (fo : OnBytes.Model.Forest.Heard) (o : Own) (G : Fork),
        s.here = .lay a ∧ a.fo = some fo ∧
        OnBytes.Desc.First.K4.hearFl { p.P with tokv := s.tokv } p.hp p.g fo a.F
          (paired rs (OnBytes.Desc.First.K4.entries p.P p.hp p.g)) = some (o, G, []) ∧
        s' = laidS s a o G := by
  constructor
  · intro h
    obtain ⟨a, fo, o, G, ha, h1, h4, h2, h3, h5, rfl⟩ := OnBytes.Desc.First.K4.blockAtS_hears h
    exact ⟨(owed_isNone_iff s).1 h1, h2, h3, a, fo, o, G, ha, h4, h5, rfl⟩
  · rintro ⟨h1, h2, h3, a, fo, o, G, ha, h4, h5, rfl⟩
    have hq : part? s = some (a, (if s.noneWaits then none else s.rowsOwed), s.tokv) := by
      simp [part?, ha]
    have hd : (block seatOwn p).decide (a, (if s.noneWaits then none else s.rowsOwed), s.tokv)
        rs cols = .ok (seatOwn.setOwed (seatOwn.setOwn (seatOwn.setFork
          (a, (if s.noneWaits then none else s.rowsOwed), s.tokv) G) o) none) :=
      (decide_seat_iff seatOwn).2 ⟨(owed_isNone_iff s).2 h1, h2, h3, fo, o, G, h4, h5, rfl⟩
    show ((named "the part is not there" (part? s)).bind fun q =>
      ((block seatOwn p).decide q rs cols).map (setPart s)) = .ok _
    rw [hq]
    simp only [named, Except.bind]
    rw [hd]
    rfl

/-- **The same at `blockAtC p`** (its `decide` is `blockAtS p`'s). -/
theorem decideC_iff (p : Par) (s s' : S) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64))) :
    (blockAtC p).decide s rs cols = .ok s' ↔
      s.noneWaits = true ∧
      OnBytes.Desc.First.K4.fitsAll (OnBytes.Desc.First.K4.rounds p.P p.hp p.g)
        (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
      OnBytes.Desc.First.Kit.plainStretchWith OnBytes.Desc.First.K4.rowsTabled
        (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
      ∃ (a : LayOwn) (fo : OnBytes.Model.Forest.Heard) (o : Own) (G : Fork),
        s.here = .lay a ∧ a.fo = some fo ∧
        OnBytes.Desc.First.K4.hearFl { p.P with tokv := s.tokv } p.hp p.g fo a.F
          (paired rs (OnBytes.Desc.First.K4.entries p.P p.hp p.g)) = some (o, G, []) ∧
        s' = laidS s a o G := by
  rw [OnBytes.Desc.First.K4.blockAtC_decide]
  exact decide_iff p s s' rs cols

/-- **Frame of `decide` at the live seat**: every field of `S` but `here` and `rowsOwed` is as in
front (so the tokens too); nothing is owed behind; in the link only `F` and `own` turn. -/
theorem decide_frame {p : Par} {s s' : S} {rs : List Fmt.RoundView}
    {cols : List (List (Nat × List UInt64))} (h : (blockAtS p).decide s rs cols = .ok s') :
    s'.st = s.st ∧ s'.book = s.book ∧ s'.roots = s.roots ∧ s'.failed = s.failed ∧
      s'.check = s.check ∧ s'.out = s.out ∧ s'.req = s.req ∧ s'.tokv = s.tokv ∧
      s'.rowsOwed = none ∧
      ∃ (a : LayOwn) (o : Own) (G : Fork), s.here = .lay a ∧
        s'.here = .lay { a with F := G, own := some o } := by
  obtain ⟨-, -, -, a, -, o, G, ha, -, -, rfl⟩ := (decide_iff p s s' rs cols).1 h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, a, o, G, ha, rfl⟩

/-- The same at `blockAtC p`. -/
theorem decideC_frame {p : Par} {s s' : S} {rs : List Fmt.RoundView}
    {cols : List (List (Nat × List UInt64))} (h : (blockAtC p).decide s rs cols = .ok s') :
    s'.st = s.st ∧ s'.book = s.book ∧ s'.roots = s.roots ∧ s'.failed = s.failed ∧
      s'.check = s.check ∧ s'.out = s.out ∧ s'.req = s.req ∧ s'.tokv = s.tokv ∧
      s'.rowsOwed = none ∧
      ∃ (a : LayOwn) (o : Own) (G : Fork), s.here = .lay a ∧
        s'.here = .lay { a with F := G, own := some o } :=
  decide_frame (p := p) (cols := cols) h

/-- At the live seat, K4's one after run is K4Claims' `freeSlotRun`. -/
theorem blockAtS_after (p : Par) : (blockAtS p).after = [("free-slot", freeSlotRun p)] := rfl

/-- The same at `blockAtC p` (`atClaims` keeps the after runs). -/
theorem blockAtC_after (p : Par) : (blockAtC p).after = [("free-slot", freeSlotRun p)] := rfl

/-- **Frame of free-slot at the live seat.** It does not return `t` itself: the lift lays back the
debt as `part?` read it (`setPart`), so the state behind is `t` with `rowsOwed` normalised
(`some 0` becomes `none`); everything else, the link included, is as in front. Its iff is
K4Claims' `freeSlot_ok`. -/
theorem freeSlot_frame (p : Par) {t t' : S} (h : freeSlotRun p t = .ok t') :
    t' = { t with rowsOwed := if t.noneWaits then none else t.rowsOwed } := by
  obtain ⟨q, o, hq, -, -, rfl⟩ := (freeSlot_ok p t t').1 h
  rcases t with ⟨st, book, roots, ro, fl, ck, out, here, req⟩
  cases here with
  | lay a =>
    simp only [part?, Option.some.injEq] at hq
    subst hq
    rfl
  | between => simp [part?] at hq
  | att _ => simp [part?] at hq
  | head _ => simp [part?] at hq
  | fin _ => simp [part?] at hq
  | mem _ => simp [part?] at hq

end Live

/-! ## 2. `levelRounds`'s challenge vector -/

theorem levelR_size (mu : ℕ) : ∀ (order : List ℕ) (xs : List E) (r : Array E),
    (levelR mu order xs r).size = r.size
  | [], _, r => by simp [levelR]
  | _ :: _, [], r => by simp [levelR]
  | v :: order, x :: xs, r => by
    rw [levelR_cons, levelR_size mu order xs]
    simp

/-- Positions no later round writes keep their value. -/
theorem levelR_other (mu : ℕ) : ∀ (order : List ℕ) (xs : List E) (r : Array E) (i : ℕ),
    (∀ v ∈ order, mu - 1 - v ≠ i) → (levelR mu order xs r)[i]? = r[i]?
  | [], _, r, i, _ => by simp [levelR]
  | _ :: _, [], r, i, _ => by simp [levelR]
  | v :: order, x :: xs, r, i, h => by
    rw [levelR_cons, levelR_other mu order xs _ i (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    have := h v List.mem_cons_self
    simp [this]

/-- **The challenge of round k sits at position `mu − 1 − order[k]`**, where the order has no
repeats and stays below `mu`, and the vector has `mu` places. -/
theorem levelR_at (mu : ℕ) : ∀ (order : List ℕ) (xs : List E) (r : Array E),
    order.Nodup → (∀ v ∈ order, v < mu) → r.size = mu → xs.length = order.length →
    ∀ k (hk : k < order.length) (hx : k < xs.length),
      (levelR mu order xs r)[mu - 1 - order[k]]? = some xs[k]
  | [], _, _, _, _, _, _, k, hk, _ => by simp at hk
  | _ :: _, [], _, _, _, _, hl, _, _, _ => by simp at hl
  | v :: order, x :: xs, r, hn, hv, hr, hl, k, hk, hx => by
    rw [levelR_cons]
    have hn' := List.nodup_cons.mp hn
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [levelR_other mu order xs _ _ ?_]
      · have : mu - 1 - v < r.size := by have := hv v List.mem_cons_self; omega
        simp [this]
      · intro w hw he
        have hw' := hv w (List.mem_cons_of_mem _ hw)
        have hv' := hv v List.mem_cons_self
        have : w = v := by omega
        exact hn'.1 (this ▸ hw)
    | succ k =>
      exact levelR_at mu order xs _ hn'.2 (fun w hw => hv w (List.mem_cons_of_mem _ hw))
        (by simp [hr]) (by simpa using hl) k (by simpa using hk) (by simpa using hx)

/-- Every variable a successful `levelRounds` visits is below `mu` (the text's `must`). -/
theorem levelRounds_lt (mu : ℕ) (rho : Array E) : ∀ (order : List ℕ) (r r' : Array E)
    (p q : Psc) (F G : Fork) (t u : Tape),
    Fl.levelRounds mu rho order r p F t = some ((r', q), G, u) → ∀ v ∈ order, v < mu
  | [], _, _, _, _, _, _, _, _, _ => by simp
  | v :: order, r, r', p, q, F, G, t, u, h => by
    unfold Fl.levelRounds at h
    obtain ⟨_, G0, u0, h0, h⟩ := bind_some.mp h
    obtain ⟨hb, rfl, rfl⟩ := must_some.mp h0
    obtain ⟨⟨x, p1⟩, G1, u1, _, h⟩ := bind_some.mp h
    have hv : v < mu := by simp at hb; exact hb.1
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hv
    · exact levelRounds_lt mu rho order _ r' p1 q G1 G u1 u h w hw

/-- **`levelRounds`'s challenge vector.** Behind a successful run over an order with no repeats,
from a vector of `mu` places: the rounds `ms` (weights `levelWs`, claim `runP`), and the challenge
of round k at position `mu − 1 − order[k]`. -/
theorem levelRounds_r {mu : ℕ} {rho : Array E} {order : List ℕ} {r r' : Array E} {p q : Psc}
    {F G : Fork} {t u : Tape} (h : Fl.levelRounds mu rho order r p F t = some ((r', q), G, u))
    (hn : order.Nodup) (hr : r.size = mu) :
    ∃ ms : List OnBytes.Desc.First.P1.Rnd,
      ms.map (·.1) = OnBytes.Desc.First.P1.levelWs mu rho order ∧
      q = OnBytes.Desc.First.P1.runP p ms ∧ r'.size = mu ∧
      ∀ k (hk : k < order.length) (hm : k < ms.length),
        r'[mu - 1 - order[k]]? = some ms[k].2.2 := by
  obtain ⟨ms, a1, _, _, a4, a5, _⟩ := levelRounds_spec h
  have hl : ms.length = order.length := by
    have := congrArg List.length a1
    simpa [OnBytes.Desc.First.P1.levelWs] using this
  refine ⟨ms, a1, a4, by rw [a5, levelR_size, hr], fun k hk hm => ?_⟩
  rw [a5]
  have := levelR_at mu order (ms.map (·.2.2)) r hn (levelRounds_lt mu rho order r r' p q F G t u h)
    hr (by simp [hl]) k hk (by simpa using hm)
  simpa using this

/-! ## 3. A sumcheck's beginning and its row -/

/-- **`pscRow`**: the row is `rowForm`, the tape is untouched, only `rowMade` changes. -/
theorem pscRow_out {p q : Psc} {S0 : E} {kept f : Aff} {F G : Fork} {t u : Tape}
    (h : Fl.pscRow p S0 kept F t = some ((f, q), G, u)) :
    f = p.rowForm S0 kept ∧ q = { p with rowMade := true } ∧ u = t ∧
      p.started = true ∧ p.r.size = p.vars.size := by
  obtain ⟨hf, hu, _⟩ := pscRow_spec h
  unfold Fl.pscRow at h
  obtain ⟨_, G1, u1, h1, k1⟩ := bind_some.mp h
  obtain ⟨hb, rfl, rfl⟩ := must_some.mp h1
  obtain ⟨_, G2, u2, _, k2⟩ := bind_some.mp k1
  obtain ⟨he, _, _⟩ := pure_some.mp k2
  injection he with _ e2
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
  exact ⟨hf, e2.symm, hu, hb.1.1.2, hb.2⟩

/-- **`pscBegin`**: the starting claim is `mu + eps·T` for the public part `T` of the form; the
start form is recorded. K4Rounds' `pscAfter` folds from this `claim`. -/
theorem pscBegin_out {C : Aff} {F G : Fork} {t u : Tape} {p : Psc}
    (h : Fl.pscBegin C F t = some (p, G, u)) :
    ∃ T mu eps, F.publicPart C = some T ∧ p.claim = OnBytes.addE mu (OnBytes.mulE eps T) ∧
      p.start = C ∧ p.started = true ∧ p.r = #[] ∧ p.vars = #[] := by
  obtain ⟨T, mu, eps, hT, rfl, _⟩ := pscBegin_spec h
  exact ⟨T, mu, eps, hT, rfl, rfl, rfl, rfl, rfl⟩

end FlashVerify.Lane.Layers.K4
