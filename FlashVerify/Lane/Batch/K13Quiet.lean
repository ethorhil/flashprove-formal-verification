import FlashVerify.Lane.Batch.K13Front

/-!
# K13-3: the block `quietB` of kind K13 (in front of W's commitment)

Upstream `Johnson/Desc/K13/Kind.lean:141` `quietB X p` has no round; its decision reads the part
("K13.at-the-chain's-end"), asks that the claim is laid ("K13.claim-laid": `lin.isSome`), then
`quiet st.codes p.lin` (`K13/Text.lean:144`): the shape is lawful under the codes
(`Own.linFits`, "K13.shape-lawful") and W's message is `Own.messageW p.lin` ("K13.message-W").
It writes `msg` only. Claims and after-checks: none.

* `quietB_ok_iff`: the block's yes, written out (value level, any lens).
* `circuit codes p`: the gadget. Cells (`QuietIn`): the "at the chain's end" flag and the
  "claim laid" flag. Everything else is on public data: the plan's `p.lin` and the codes `codes`
  of the stored plan; `staticOk codes p` (`linFits codes p.lin` and `messageW p.lin` is an answer)
  is one constant constraint. Cost: 2 cells, 3 constraints, no channel. W's message `msgW p` is a
  public constant (no cell).
* `Rep`: the flags are the state's, and the statement's codes are the public `codes` (the codes
  are laid at the start and never written: a fact of the common base's carried cells).
* **`quietB_sound`**: spec and `Rep` give `(quietB X p).decide t rs cl = .ok (X.set t {s with msg
  := msgW p})`.
* **`quietB_complete`**: `Rep` and upstream's yes give the spec (the circuit's constraints hold).
-/

namespace FlashVerify.Lane.Batch.K13Quiet
open FlashVerify.E3 (P)
open OnBytes OnBytes.Params
open VerifiableInference.Desc
open VerifiableInference.Desc.K13
open FlashVerify.Lane.Batch.K13Front (need_bind_iff there_bind_iff flag flag_one)

/-! ## 1. Upstream's block, written out -/

section Upstream
variable {T Cl : Type}

theorem quiet_ok_iff (codes : Codes) (S : LinShape) (m : Array OracleNotice) :
    quiet codes S = .ok m ↔ Own.linFits codes S = true ∧ Own.messageW S = .ok m := by
  unfold quiet
  rw [need_bind_iff]
  refine and_congr_right fun _ => ?_
  cases h : Own.messageW S <;> simp [K13.there, Except.toOption]

/-- **The quiet part's yes, written out.** -/
theorem quietB_ok_iff (X : Lens T) (p : Where) (t t' : T) (rs : List Fmt.RoundView)
    (cl : List (List (Nat × List UInt64))) :
    (quietB (Cl := Cl) X p).decide t rs cl = .ok t' ↔
      ∃ s m, X.get? t = some s ∧ s.lin.isSome = true ∧ Own.linFits s.d.st.codes p.lin = true ∧
        Own.messageW p.lin = .ok m ∧ t' = X.set t { s with msg := m } := by
  show (do
      let s ← X.part t
      K13.need "K13.claim-laid" s.lin.isSome
      let msg ← quiet s.d.st.codes p.lin
      pure (X.set t { s with msg := msg })) = .ok t' ↔ _
  unfold Lens.part
  rw [there_bind_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [need_bind_iff] at h
    obtain ⟨hl, h⟩ := h
    cases hq : quiet s.d.st.codes p.lin with
    | error e => rw [hq] at h; cases h
    | ok m =>
      rw [hq] at h
      obtain ⟨hf, hm⟩ := (quiet_ok_iff _ _ _).1 hq
      exact ⟨s, m, hs, hl, hf, hm, (Except.ok.inj h).symm⟩
  · rintro ⟨s, m, hs, hl, hf, hm, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [need_bind_iff]
    refine ⟨hl, ?_⟩
    rw [(quiet_ok_iff _ _ _).2 ⟨hf, hm⟩]
    rfl

end Upstream

/-! ## 2. The gadget -/

/-- The cells of the quiet part. -/
structure QuietIn (F : Type) where
  /-- 1: the state stands at the chain's end (the lens has the part) -/
  atEnd : F
  /-- 1: the claim is laid -/
  linSet : F
deriving ProvableStruct

/-- W's message, from the public shape (empty where `messageW` refuses; `staticOk` excludes it). -/
def msgW (p : Where) : Array OracleNotice :=
  match Own.messageW p.lin with
  | .ok m => m
  | .error _ => #[]

/-- The tests on public data: the shape is lawful under the codes; W's message is an answer. -/
def staticOk (codes : Codes) (p : Where) : Bool :=
  Own.linFits codes p.lin && (Own.messageW p.lin).isOk

def main (codes : Codes) (p : Where) (x : Var QuietIn (F P)) : Circuit (F P) Unit := do
  assertZero (Expression.const (if staticOk codes p then (0 : F P) else 1))
  assertZero (x.atEnd - 1)
  assertZero (x.linSet - 1)

instance elaborated (codes : Codes) (p : Where) :
    ElaboratedCircuit (F P) QuietIn unit (main codes p) := by
  elaborate_circuit

/-- What the constraints say. -/
def Spec (codes : Codes) (p : Where) (x : QuietIn (F P)) : Prop :=
  staticOk codes p = true ∧ x.atEnd = 1 ∧ x.linSet = 1

theorem soundness (codes : Codes) (p : Where) :
    GeneralFormalCircuit.Soundness (Input := QuietIn) (Output := unit) (F P) (main codes p)
      (fun _ _ => True) (fun x _ _ => Spec codes p x) := by
  circuit_proof_start [main]
  obtain ⟨hs, h1, h2⟩ := h_holds
  refine ⟨?_, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  by_contra hc
  rw [if_neg hc] at hs
  exact one_ne_zero hs

theorem completeness (codes : Codes) (p : Where) :
    GeneralFormalCircuit.Completeness (Input := QuietIn) (Output := unit) (F P) (main codes p)
      (fun x _ _ => Spec codes p x) (fun x _ _ => Spec codes p x) := by
  circuit_proof_start [main]
  have hS := h_assumptions
  obtain ⟨hs, h1, h2⟩ := h_assumptions
  exact ⟨⟨by rw [if_pos hs], by rw [h1, sub_self], by rw [h2, sub_self]⟩, hS⟩

/-- **The quiet part of kind K13** as a gadget. -/
def circuit (codes : Codes) (p : Where) : GeneralFormalCircuit (F P) QuietIn unit where
  main := main codes p
  elaborated := elaborated codes p
  Assumptions _ _ := True
  Spec x _ _ := Spec codes p x
  ProverAssumptions x _ _ := Spec codes p x
  ProverSpec x _ _ := Spec codes p x
  soundness := soundness codes p
  completeness := completeness codes p

/-! ## 3. Against upstream -/

section Against
variable {T Cl : Type}

/-- The cells are the data of the state `t`; the statement's codes are the public `codes`. -/
structure Rep (X : Lens T) (codes : Codes) (x : QuietIn (F P)) (t : T) : Prop where
  atEnd : x.atEnd = flag (X.get? t).isSome
  ofPart : ∀ s, X.get? t = some s → x.linSet = flag s.lin.isSome ∧ s.d.st.codes = codes

theorem msgW_eq {p : Where} {m : Array OracleNotice} (h : Own.messageW p.lin = .ok m) :
    msgW p = m := by
  unfold msgW; rw [h]

/-- **Soundness against upstream**: spec and `Rep` give the quiet part's yes, with W's message the
public `msgW p`. -/
theorem quietB_sound (X : Lens T) (codes : Codes) (p : Where) {x : QuietIn (F P)} {t : T}
    (h : Spec codes p x) (hr : Rep X codes x t) (rs : List Fmt.RoundView)
    (cl : List (List (Nat × List UInt64))) :
    ∃ s, X.get? t = some s ∧
      (quietB (Cl := Cl) X p).decide t rs cl = .ok (X.set t { s with msg := msgW p }) := by
  obtain ⟨hs, h1, h2⟩ := h
  simp only [staticOk, Bool.and_eq_true] at hs
  obtain ⟨hf, hm⟩ := hs
  obtain ⟨m, hmm⟩ := (K13.Own.isOk_iff _).1 hm
  obtain ⟨s, hsp⟩ := Option.isSome_iff_exists.1 (flag_one (hr.atEnd.symm.trans h1))
  obtain ⟨hl, hc⟩ := hr.ofPart s hsp
  refine ⟨s, hsp, (quietB_ok_iff X p t _ rs cl).2 ⟨s, m, hsp, flag_one (hl.symm.trans h2), ?_, hmm,
    by rw [msgW_eq hmm]⟩⟩
  rw [hc]; exact hf

/-- **Completeness against upstream**: `Rep` and upstream's yes give the spec. -/
theorem quietB_complete (X : Lens T) (codes : Codes) (p : Where) {x : QuietIn (F P)} {t t' : T}
    {rs : List Fmt.RoundView} {cl : List (List (Nat × List UInt64))}
    (hr : Rep X codes x t) (hok : (quietB (Cl := Cl) X p).decide t rs cl = .ok t') :
    Spec codes p x := by
  obtain ⟨s, m, hsp, hl, hf, hm, -⟩ := (quietB_ok_iff X p t t' rs cl).1 hok
  obtain ⟨hl', hc⟩ := hr.ofPart s hsp
  refine ⟨?_, by rw [hr.atEnd, hsp]; rfl, by rw [hl', hl]; rfl⟩
  simp only [staticOk, Bool.and_eq_true]
  refine ⟨by rw [← hc]; exact hf, ?_⟩
  rw [hm]; rfl

end Against

end FlashVerify.Lane.Batch.K13Quiet
