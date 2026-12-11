import FlashVerify.Lane.Layers.K5Erase
import FlashVerify.Contract.ArmCut
import FlashVerify.Serial.FirstRelHBlock

/-!
# Step 4.6 K5 group, ruling 291(4): `LawKeepK5`, chain 1's value law across K5's lay

**Layer: the STATE layer** (first chain's `S`, the value law of `Serial/ValueLaw.lean` and
`Serial/ClaimTie.lean`); no circuit, no cells beyond the copied ones. Owner: Layers (ruling 291(4)).

K5's exit converter e₁ (plan note `k5-converters-plan.md` §4) writes chain 1's cut at
`u = laid s a hd G` (`K5Seat.lean`). The hash half of `claimRelD` (`Contract/ArmCut.lean`) is the writer's
(`firstRelH_frame`, `Serial/FirstRelHBlock.lean`, with `K5Erase`'s `firstCore_eraseForms_laid` and
`firstRest_laid`). This file is the VALUE-LAW half: `InvF` and `∃ h, FormTie ∧ ClaimTie` at `u`.

* `formAt_laid`, `slotOf_laid`: at a state whose mark is `.att a`, `laid` moves no stored form and no slot
  (the link `a.L` is kept; `laid` writes only `rowsOwed`, `a.F`, `a.heard5`). PROVED for every parameter value.
* `orderAll_laid`, `formTie_laid`, `claimTie_laid_hist`: `OrderAll`, `FormTie` (with the SAME hist) and the
  hist-only parts of `ClaimTie` (`LinkAgree`, `StageAgree`, the open link's positions) cross `laid`. PROVED.
* Three NAMED preservation laws of the still-abstract parameters across exactly K5's write, each a
  hypothesis because the parameter is a variable here (an INSTANTIATION obligation of whoever fixes it):
  `ShapeKeepK5 ShapeOk`, `RowsKeepK5 RowsValid`, `ClaimKeepK5 I pl`. Each comes with a discharge criterion
  (`*_of_st`, `claimKeepK5_of_unchanged`) stating what an instance must satisfy for it to hold.
* `LawKeepK5`: the definition; `lawKeepK5`: it holds under the three laws.
* `claimRelD_laid`: the writer's form P5 needs: from `claimRelD … x s R`, the seat, and new core cells holding
  the handle of `u`'s erased core, `claimRelD … ((c', x.1.2), x.2) u R` (rest cells and witness handle copied).

No static parameter is bound to state and no honest-prover run is a premise: every hypothesis quantifies over
all seats `SeatOk s a` and all `hd`, `G`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Layers.K5

open OnBytes OnBytes.Model
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S AttOwn Here)
open FlashVerify.Pilot FlashVerify.Contract
open FlashVerify.Serial (eraseForms firstCore firstRest formAt frameAt FPos Copy)
open FlashVerify.Serial.ValueLaw
open FlashVerify.Serial.FirstSplit (firstRelHS CoreHCut coreAbsH cbF)
open FlashVerify.Contract.ArmCut (claimRelD)

/-! ## 1. `laid` moves no form and no slot -/

/-- **`laid` moves no stored form** (any parameter values). Non-vacuity: if false, some form of `s` would be
gone or moved at `u`, and `OrderAll`/`FormTie` at `u` would need a fresh argument per form. -/
theorem formAt_laid {s : S} {a : AttOwn} (ha : s.here = .att a) (hd : Heard) (G : Fork) (p : FPos) :
    formAt (laid s a hd G) p = formAt s p := by
  obtain ⟨st, book, roots, ro, fl, ck, out, here, req⟩ := s
  subst ha
  cases p with
  | rowsC cp => cases cp <;> rfl
  | rowsKept cp k => cases cp <;> rfl
  | _ => rfl

/-- **`laid` moves no slot** of the erased state (any parameter values). -/
theorem slotOf_laid {s : S} {a : AttOwn} (ha : s.here = .att a) (hd : Heard) (G : Fork) (p : FPos) :
    slotOf (eraseForms (laid s a hd G)) p = slotOf (eraseForms s) p := by
  obtain ⟨st, book, roots, ro, fl, ck, out, here, req⟩ := s
  subst ha
  cases p with
  | rowsC cp => cases cp <;> rfl
  | rowsKept cp k => cases cp <;> rfl
  | _ => rfl

/-! ## 2. The generic parts -/

/-- **`OrderAll` crosses `laid`.** -/
theorem orderAll_laid {s : S} {a : AttOwn} (ha : s.here = .att a) (hd : Heard) (G : Fork)
    (ho : OrderAll s) : OrderAll (laid s a hd G) := by
  intro p c hc
  rw [formAt_laid ha] at hc
  exact ho p c hc

section Law

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  (ShapeOk : S → FPos → OnBytes.Form → Prop) (RowsValid : S → Prop)
  (formVals : OnBytes.Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl)
  (I : ClaimIface Pl NL StageH ops)

/-- **`FormTie` crosses `laid` with the same hist** (`formTie_same`): no form and no slot moves. Non-vacuity:
`FormTie h s` is false whenever a stored form's values differ from its slot's under `h`; the lemma says K5
cannot create such a mismatch. -/
theorem formTie_laid {s : S} {a : AttOwn} (ha : s.here = .att a) (hd : Heard) (G : Fork)
    {h : Hist NL StageH} (ht : FormTie formVals Pt pl h s) : FormTie formVals Pt pl h (laid s a hd G) :=
  formTie_same formVals Pt pl (formAt_laid ha hd G) (fun p _ _ => slotOf_laid ha hd G p) ht

/-! ## 3. The three named preservation laws -/

/-- **`ShapeKeepK5`**: `ShapeOk` of every stored form crosses K5's write. A hypothesis because `ShapeOk` is a
parameter (`InvF`, `Serial/ValueLaw.lean`). Discharge: whoever fixes `ShapeOk` (planned as K12Shape's
`FormOk (widthAt (eraseForms s) p) (shape c)`); `shapeKeepK5_of_st` discharges it for any `ShapeOk` that
reads the state only through its statement. It may be false for an instance reading `rowsOwed`, the link's
ledger `F` or `heard5`, the three things `laid` writes. -/
def ShapeKeepK5 : Prop :=
  ∀ (s : S) (a : AttOwn) (hd : Heard) (G : Fork), SeatOk s a →
    ∀ p c, formAt s p = some c → ShapeOk s p c → ShapeOk (laid s a hd G) p c

/-- **`RowsKeepK5`**: `RowsValid` of the erased state crosses K5's write (`eraseForms (laid s a hd G)` is
`laid (eraseForms s) (eraseAtt a) hd G`, `eraseForms_laid`). A hypothesis because `RowsValid` is a parameter.
Discharge: whoever fixes `RowsValid` (register row "`RowsValid` (PARKED)", planned statement-wide);
`rowsKeepK5_of_st` discharges it for any `RowsValid` reading only the statement. It may be false for an
instance reading `rowsOwed`, which `laid` sets to `none`. -/
def RowsKeepK5 : Prop :=
  ∀ (s : S) (a : AttOwn) (hd : Heard) (G : Fork), SeatOk s a →
    RowsValid (eraseForms s) → RowsValid (eraseForms (laid s a hd G))

/-- **`ClaimKeepK5`**: the two state-reading parts of `ClaimTie` cross K5's write: the claim equation with
`I.pendingDoor` and `I.ahead` (for the same claim `T`, coins, pend and hist), and `I.OtherOk`. A hypothesis
because `I` (`ClaimIface`) is a parameter. Discharge: whoever fixes `I`; `claimKeepK5_of_unchanged` discharges
it when `pendingDoor`/`ahead` are unchanged by `laid` and `OtherOk` is kept. It may be FALSE if `I.ahead`
or `I.pendingDoor` reads K5's hearing (`heard5`) or ledger (`F`): then K5 moves the claim, the witness `T`
must move with it, and e₁ would have to re-hash the witness handle instead of copying it (a different
`LawKeepK5`, with a moved witness). -/
structure ClaimKeepK5 : Prop where
  tie : ∀ (s : S) (a : AttOwn) (hd : Heard) (G : Fork), SeatOk s a →
    ∀ (d : I.DeclC) (pend : I.Pend) (T : ops.V) (h : Hist NL StageH),
      ops.add T (I.pendingDoor pl d pend s) = ops.add (I.claimRun pl d h) (I.ahead pl d s h) →
      ops.add T (I.pendingDoor pl d pend (laid s a hd G)) =
        ops.add (I.claimRun pl d h) (I.ahead pl d (laid s a hd G) h)
  otherOk : ∀ (s : S) (a : AttOwn) (hd : Heard) (G : Fork), SeatOk s a →
    ∀ d : I.DeclC, I.OtherOk d s → I.OtherOk d (laid s a hd G)

variable {ShapeOk RowsValid I pl}

/-- A `ShapeOk` that reads the state only through its statement satisfies `ShapeKeepK5` (`laid` keeps `st`). -/
theorem shapeKeepK5_of_st (hst : ∀ s s' : S, s.st = s'.st → ∀ p c, ShapeOk s p c → ShapeOk s' p c) :
    ShapeKeepK5 ShapeOk :=
  fun s a hd G _ p c _ h => hst s (laid s a hd G) rfl p c h

/-- A `RowsValid` that reads the state only through its statement satisfies `RowsKeepK5`. -/
theorem rowsKeepK5_of_st (hst : ∀ e e' : S, e.st = e'.st → RowsValid e → RowsValid e') :
    RowsKeepK5 RowsValid :=
  fun s a hd G _ h => hst (eraseForms s) (eraseForms (laid s a hd G)) rfl h

/-- `pendingDoor` and `ahead` unchanged by `laid`, and `OtherOk` kept, give `ClaimKeepK5`. -/
theorem claimKeepK5_of_unchanged
    (hp : ∀ (s : S) (a : AttOwn) (hd : Heard) (G : Fork), SeatOk s a →
      ∀ d pend, I.pendingDoor pl d pend (laid s a hd G) = I.pendingDoor pl d pend s)
    (ha : ∀ (s : S) (a : AttOwn) (hd : Heard) (G : Fork), SeatOk s a →
      ∀ d h, I.ahead pl d (laid s a hd G) h = I.ahead pl d s h)
    (ho : ∀ (s : S) (a : AttOwn) (hd : Heard) (G : Fork), SeatOk s a →
      ∀ d : I.DeclC, I.OtherOk d s → I.OtherOk d (laid s a hd G)) :
    ClaimKeepK5 pl I where
  tie s a hd G hs d pend T h e := by rw [hp s a hd G hs, ha s a hd G hs]; exact e
  otherOk := ho

/-- **`ClaimTie` crosses `laid`** under `ClaimKeepK5`, with the same witness and hist: its hist-only parts
(`LinkAgree`, `StageAgree`, the open link's positions/seeds) are copied, its state-reading parts are
`ClaimKeepK5`'s. -/
theorem claimTie_laid (hC : ClaimKeepK5 pl I) {s : S} {a : AttOwn} (hs : SeatOk s a) (hd : Heard)
    (G : Fork) {w : CutW I} {h : Hist NL StageH} (ht : ClaimTie I pl w h s) :
    ClaimTie I pl w h (laid s a hd G) := by
  obtain ⟨e, hl, hst, ho, hc⟩ := ht
  exact ⟨hC.tie s a hd G hs w.declC w.pend w.claim h e, hl, hst, hC.otherOk s a hd G hs w.declC ho, hc⟩

variable (ShapeOk RowsValid I pl)

/-! ## 4. `LawKeepK5` and the main theorem -/

/-- **`LawKeepK5`** (ruling 291(4)): at every K5 seat (`SeatOk s a`, `K5HearOk.lean`) and for every hearing
record `hd` and ledger `G`, chain 1's value law crosses K5's write `laid s a hd G`: `InvF` holds after if it
held before, and every witness `w` whose hist `h` ties the forms and the claim at `s` ties them at `u` with
the SAME `w` and `h` (so e₁ copies the witness handle). This is exactly the value-law half of `claimRelD` at
`u` (`claimRelD_laid`). -/
def LawKeepK5 : Prop :=
  ∀ (s : S) (a : AttOwn) (hd : Heard) (G : Fork), SeatOk s a →
    (InvF ShapeOk RowsValid s → InvF ShapeOk RowsValid (laid s a hd G)) ∧
    ∀ (w : CutW I) (h : Hist NL StageH), FormTie formVals Pt pl h s → ClaimTie I pl w h s →
      FormTie formVals Pt pl h (laid s a hd G) ∧ ClaimTie I pl w h (laid s a hd G)

/-- **`lawKeepK5`**: `LawKeepK5` from the three named laws. `OrderAll`, `FormTie` and the hist-only parts of
`ClaimTie` are proved for every parameter value; only `ShapeKeepK5`, `RowsKeepK5`, `ClaimKeepK5` stay bound.
Non-vacuity: `InvF`, `FormTie` and `ClaimTie` at `u` are each false for some states (`OrderAll` fails at a
state with an out-of-order form; `FormTie` at one whose form disagrees with its slot), so the conclusion
rules out K5 breaking them; and the three laws hold for real instances (`*_of_st`, `claimKeepK5_of_unchanged`),
e.g. `ShapeOk := fun _ _ _ => True`, `RowsValid := fun _ => True` and an `I` whose `pendingDoor`, `ahead`,
`OtherOk` ignore the state. -/
theorem lawKeepK5 (hS : ShapeKeepK5 ShapeOk) (hR : RowsKeepK5 RowsValid) (hC : ClaimKeepK5 pl I) :
    LawKeepK5 ShapeOk RowsValid formVals Pt pl I := by
  intro s a hd G hs
  refine ⟨fun ⟨ho, hsh, hrv⟩ => ⟨orderAll_laid hs.here hd G ho, ?_, hR s a hd G hs hrv⟩, ?_⟩
  · intro p c hc
    rw [formAt_laid hs.here] at hc
    exact hS s a hd G hs p c hc (hsh p c hc)
  · intro w h hf hc
    exact ⟨formTie_laid formVals Pt pl hs.here hd G hf, claimTie_laid hC hs hd G hc⟩

end Law

/-! ## 5. The writer's form: `claimRelD` at `u` -/

section Writer

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  {ShapeOk : S → FPos → OnBytes.Form → Prop} {RowsValid : S → Prop}
  {H : CutHashI} {hH : H.InStatement}
  {formVals : OnBytes.Form → ops.V} {Pt : Parts Pl NL StageH ops} {pl : Pl}
  {I : ClaimIface Pl NL StageH ops}
  {kw : Nat} {Wc : Type} {ws : WitSplit (CutW I) kw Wc} {cb : Wc → ByteArray}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray}

/-- **`claimRelD_laid`**: chain 1's cut relation at `u = laid s a hd G`, from the one at `s`, the seat, new core
cells `c'` holding the handle of `u`'s erased core (e₁'s re-hash; `firstCore_eraseForms_laid` gives that core
from the old one, and `firstRelH_frame_move` the handle from the old opened blob handles), the rest cells and
the witness handle copied, and `LawKeepK5`. The context `R` is unchanged (K5 writes no context).
Non-vacuity: `claimRelD` pins the core handle to `u`'s erased core and the witness's `encD w.declC` to
`R.decl`; a wrong `c'` makes `hc` false. -/
theorem claimRelD_laid (hL : LawKeepK5 ShapeOk RowsValid formVals Pt pl I) {encD : I.DeclC → ByteArray}
    {x : (FlashVerify.Serial.ValueLaw.ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S} {R : Arm.RunCtx}
    (hx : claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD x s R)
    {a : AttOwn} (hs : SeatOk s a) (hd : Heard) (G : Fork) (c' : CoreHCut (F P))
    (hc : digestOf c'.coreH =
      FlashVerify.Serial.FirstSplit.firstSplit.handleC H cbF (firstCore (eraseForms (laid s a hd G)))) :
    claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD ((c', x.1.2), x.2)
      (laid s a hd G) R := by
  have hI : InvF ShapeOk RowsValid s :=
    claimRelWH_inv ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH
      (FlashVerify.Contract.ArmCut.claimRelWH_of_claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb
        HC absH hx)
  obtain ⟨h1, w, hdec, ⟨h, hf, ht⟩, hw⟩ := hx
  obtain ⟨hinv, htie⟩ := hL s a hd G hs
  refine ⟨?_, w, hdec, ⟨h, htie w h hf ht⟩, hw⟩
  exact FlashVerify.Serial.firstRelH_frame h1 (firstRest_laid s a hd G) c' hc (hinv hI)

end Writer

end FlashVerify.Lane.Layers.K5
