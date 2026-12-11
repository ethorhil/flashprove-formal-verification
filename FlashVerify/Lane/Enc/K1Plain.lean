import FlashVerify.Lane.Enc.SendCircuit
import Johnson.Desc.K1.Law.SendP5
import Johnson.Desc.K1.AtS
import Johnson.Desc.Key.One
import Johnson.Desc.K14.Blocks
import Johnson.Desc.Link.LinkDesc

/-!
# K1-2: variant A, the plain send (`K1.sendOwn` and its four seats)

Spec ⇒ decide. The send gadget's spec at `own := true` (`Send.Spec groundG P.gp true …`) gives a
yes of K1's `decideSend` (`decide_of_spec`), hence of `sendOwn`'s `decide` (`sendOwn_of_spec`), and
of each seat that lays it:

* W's `sendAtS` (K1/AtS.lean:69; proof place (1,none,4)) — `sendAtS_of_spec`;
* key `sendingSeat` (Key/One.lean:101; (1,none,1/2/14)) — `sendingSeat_of_spec`;
* K14 `sendAt` (K14/Blocks.lean:151; o_u / o_omega at (2,none,2/5)) — `sendAt_of_spec`;
* K15 `sendK1` ("send o_0, o_1", Link/LinkDesc.lean:119; (1,none,2)) — `sendK1_of_spec`.

Hypotheses beyond the spec: the plan tests (`planOkOwn`, `lengthsOk`), the record's codes are the
plan's, no rows owed, and each seat's own carried-record test (`a.msg == P.sent`, `behind`).

Circuit ⇒ decide (K1-1e): `decide_of_circuit` / `sendOwn_of_circuit` start from `Send.circuit`'s
constraints (`Send.Holds`) on cells that read the views (`Send.Tie`), at the plan (`Send.PlanSend`),
through `Send.spec_of_holds`.
-/

namespace FlashVerify.Lane.Enc.K1Plain
open OnBytes Desc.Plain
open VerifiableInference.Desc (Block)
open VerifiableInference.Desc.K1 (planOkOwn decideSend sendOwn Owing cutTo)
open FlashVerify.Lane.Enc.Send (Spec spec_iff)

variable {L : Type}

/-- At `own := true` the second round holds exactly the place's answers, so `cutTo` changes nothing. -/
theorem cutTo_eq (P : VerifiableInference.Desc.K1.Par) (d d' : DState L) (r₁ r₂ : Fmt.RoundView) (ids : Array Nat)
    (sd an : List E) (need : Nat) (hneed : need = P.answers)
    (hs : Spec groundG P.gp true d P.sent r₁ r₂ (ids, sd, an, need, d')) : cutTo P r₂ = r₂ := by
  obtain ⟨s⟩ := (⟨hs⟩ : Nonempty _)
  have hc := s.counts
  have ho := s.out_eq
  simp only [Send.Counts.ok, Send.countsOf, Bool.and_eq_true, beq_iff_eq, Bool.not_true,
    Bool.false_or] at hc
  simp only [Prod.mk.injEq] at ho
  have hlen : r₂.vals.length = P.answers := by rw [← hneed, ho.2.2.2.1]; exact hc.2.1
  unfold cutTo
  rw [List.take_of_length_le (by omega)]

/-- **Spec ⇒ K1's decision.** The gadget's spec at `own := true` gives `decideSend = ok`, same
numbers and record. -/
theorem decide_of_spec (P : VerifiableInference.Desc.K1.Par) (d d' : DState L) (r₁ r₂ : Fmt.RoundView) (ids : Array Nat)
    (sd an : List E) (need : Nat) (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true)
    (hc : d.st.codes = P.codes)
    (hs : Spec groundG P.gp true d P.sent r₁ r₂ (ids, sd, an, need, d')) :
    decideSend P none d [r₁, r₂] = .ok (ids, d') := by
  obtain ⟨h1, -, -, h4⟩ := VerifiableInference.Desc.K1.decide_of_sendP P true d d' r₁ r₂ ids sd an
    need hB hl hc ((spec_iff _ _ _ _ _ _ _ _).1 ⟨hs⟩)
  rw [cutTo_eq P d d' r₁ r₂ ids sd an need h4 hs] at h1
  exact h1

variable {Cl : Type}

/-- **`sendOwn`'s decide**, from the spec. -/
theorem sendOwn_of_spec (P : VerifiableInference.Desc.K1.Par) (d d' : DState (Array Nat)) (r₁ r₂ : Fmt.RoundView)
    (ids : Array Nat) (sd an : List E) (need : Nat) (gs : List (List (Nat × List UInt64)))
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : d.st.codes = P.codes)
    (hs : Spec groundG P.gp true d P.sent r₁ r₂ (ids, sd, an, need, d')) :
    (sendOwn (Cl := Cl) P).decide { owed := none, held := d } [r₁, r₂] gs =
      .ok { owed := none, held := { d' with loc := ids } } := by
  simp only [sendOwn, decide_of_spec P d d' r₁ r₂ ids sd an need hB hl hc hs]
  rfl

/-- **W's sending at S** (proof (1,none,4)), from the spec. -/
theorem sendAtS_of_spec (P : VerifiableInference.Desc.K1.Par) (s : VerifiableInference.Desc.First.S) (a : VerifiableInference.Desc.First.MemOwn) (d' : DState (Array Nat))
    (r₁ r₂ : Fmt.RoundView) (ids : Array Nat) (sd an : List E) (need : Nat)
    (gs : List (List (Nat × List UInt64)))
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : s.st.codes = P.codes)
    (hhere : s.here = VerifiableInference.Desc.First.Here.mem a) (hmsg : (a.msg == P.sent) = true)
    (howed : VerifiableInference.Desc.K1.owedOf s = none)
    (hs : Spec groundG P.gp true (VerifiableInference.Desc.K1.stateOf s #[]) P.sent r₁ r₂
      (ids, sd, an, need, d')) :
    (VerifiableInference.Desc.K1.sendAtS (Cl := Cl) P).decide s [r₁, r₂] gs =
      .ok { VerifiableInference.Desc.K1.laid s { d' with loc := ids } with
        here := .mem { a with ids := ids } } := by
  have h := sendOwn_of_spec (Cl := Cl) P _ d' r₁ r₂ ids sd an need gs hB hl hc hs
  simp only [VerifiableInference.Desc.K1.sendAtS, hhere, hmsg, if_true, howed, h]
  rfl

/-- **The key seat of a sending** (key (1,none,1/2/14)), from the spec. -/
theorem sendingSeat_of_spec {β : Type} (name : String) (P : VerifiableInference.Desc.K1.Par)
    (s : VerifiableInference.Desc.Key.ChainState β) (d' : DState (Array Nat))
    (r₁ r₂ : Fmt.RoundView) (ids : Array Nat) (sd an : List E) (need : Nat)
    (gs : List (List (Nat × List UInt64)))
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : s.d.st.codes = P.codes)
    (howed : s.debt = none)
    (hs : Spec groundG P.gp true (VerifiableInference.Desc.Key.withLoc s.d #[]) P.sent r₁ r₂
      (ids, sd, an, need, d')) :
    (VerifiableInference.Desc.Key.sendingSeat (Cl := Cl) name P).decide s [r₁, r₂] gs =
      .ok { s with d := VerifiableInference.Desc.Key.withLoc { d' with loc := ids } (),
                   owed := none, sent := ids } := by
  have h := sendOwn_of_spec (Cl := Cl) P _ d' r₁ r₂ ids sd an need gs hB hl hc hs
  simp only [VerifiableInference.Desc.Key.sendingSeat, howed, h]
  rfl

/-- **K14's sending** (o_u / o_omega, (2,none,2/5)), from the spec. -/
theorem sendAt_of_spec (P14 : Desc.K14.P14) (n : String) (Q : VerifiableInference.Desc.K1.Par) (inFront : Option Fmt.Entry)
    (groups : List (List Nat)) (behind : Desc.K14.St → Array Nat → Option Desc.K14.St)
    (d : Desc.K14.St) (d' : DState (Array Nat)) (r₁ r₂ : Fmt.RoundView) (ids : Array Nat)
    (sd an : List E) (need : Nat) (gs : List (List (Nat × List UInt64))) (t : Desc.K14.St)
    (hB : planOkOwn Q = true) (hl : Q.codes.lengthsOk = true) (hc : d.st.codes = Q.codes)
    (hs : Spec groundG Q.gp true
      { st := d.st, book := d.book, roots := d.roots, opened := d.opened, loc := #[] } Q.sent r₁ r₂
      (ids, sd, an, need, d'))
    (hbehind : behind (⟨d'.st, d'.book, d'.roots, d'.opened, d.loc⟩ : Desc.K14.St) ids = some t) :
    (Desc.K14.sendAt P14 n Q inFront groups behind).decide d [r₁, r₂] gs = .ok t := by
  have h := sendOwn_of_spec (Cl := Unit) Q _ d' r₁ r₂ ids sd an need gs hB hl hc hs
  simp only [Desc.K14.sendAt, Block.inside, Except.bind, h, hbehind]
  rfl

/-- **K15's "send o_0, o_1"** (link (1,none,2)), from the spec. -/
theorem sendK1_of_spec (P : Desc.K15.P15) (d : Desc.K15.St) (d' : DState (Array Nat))
    (r₁ r₂ : Fmt.RoundView) (ids : Array Nat) (sd an : List E) (need : Nat)
    (gs : List (List (Nat × List UInt64))) (t : Desc.K15.St)
    (hB : planOkOwn (Desc.K15.parK1 P) = true) (hl : (Desc.K15.parK1 P).codes.lengthsOk = true)
    (hc : d.st.codes = (Desc.K15.parK1 P).codes)
    (hs : Spec groundG (Desc.K15.parK1 P).gp true
      { st := d.st, book := d.book, roots := d.roots, opened := d.opened, loc := #[] }
      (Desc.K15.parK1 P).sent r₁ r₂ (ids, sd, an, need, d'))
    (hbehind : Desc.K15.behind P.par (⟨d'.st, d'.book, d'.roots, d'.opened, d.loc⟩ : Desc.K15.St) ids = some t) :
    (Desc.K15.sendK1 P).decide d [r₁, r₂] gs = .ok t := by
  have h := sendOwn_of_spec (Cl := Unit) (Desc.K15.parK1 P) _ d' r₁ r₂ ids sd an need gs hB hl hc hs
  simp only [Desc.K15.sendK1, Block.inside, Except.bind, h, hbehind]
  rfl

/-! ## Circuit ⇒ decide (K1-1e) -/

/-- **Circuit ⇒ K1's decision.** `Send.circuit`'s constraints on cells that read the views, at the
plan, with `own := true`, give `decideSend = ok` with the laid numbers; the state after has the
`roots'` cell's value. -/
theorem decide_of_circuit (P : VerifiableInference.Desc.K1.Par) (Pl : Send.SendPlan)
    (hown : Pl.own = true) (x : Send.Cells Pl) (hcirc : Send.Holds Pl x) (d : DState L)
    (r₁ r₂ : Fmt.RoundView) (pl : Send.PlanSend Pl P.gp d P.sent) (ht : Send.Tie Pl x d r₁ r₂)
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : d.st.codes = P.codes) :
    ∃ d' : DState L, decideSend P none d [r₁, r₂] = .ok (pl.ids, d') ∧
      d'.roots = x.roots.r'.val := by
  obtain ⟨d', ⟨hs⟩, hr⟩ := Send.spec_of_holds Pl x hcirc P.gp d P.sent r₁ r₂ pl ht
  rw [hown] at hs
  exact ⟨d', decide_of_spec P d d' r₁ r₂ pl.ids _ _ _ hB hl hc hs, hr⟩

/-- **Circuit ⇒ `sendOwn`'s decide.** -/
theorem sendOwn_of_circuit (P : VerifiableInference.Desc.K1.Par) (Pl : Send.SendPlan)
    (hown : Pl.own = true) (x : Send.Cells Pl) (hcirc : Send.Holds Pl x) (d : DState (Array Nat))
    (r₁ r₂ : Fmt.RoundView) (pl : Send.PlanSend Pl P.gp d P.sent) (ht : Send.Tie Pl x d r₁ r₂)
    (gs : List (List (Nat × List UInt64)))
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : d.st.codes = P.codes) :
    ∃ d' : DState (Array Nat),
      (sendOwn (Cl := Cl) P).decide { owed := none, held := d } [r₁, r₂] gs =
        .ok { owed := none, held := { d' with loc := pl.ids } } ∧ d'.roots = x.roots.r'.val := by
  obtain ⟨d', ⟨hs⟩, hr⟩ := Send.spec_of_holds Pl x hcirc P.gp d P.sent r₁ r₂ pl ht
  rw [hown] at hs
  exact ⟨d', sendOwn_of_spec (Cl := Cl) P d d' r₁ r₂ pl.ids _ _ _ gs hB hl hc hs, hr⟩

end FlashVerify.Lane.Enc.K1Plain
