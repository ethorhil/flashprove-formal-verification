import FlashVerify.Lane.Prox.RecordGroup
import FlashVerify.Lane.Prox.K12Fold
import FlashVerify.Lane.Prox.K12Bat

/-! FOLD's epsilon and exhausted view prefix. Inputs are raw lengths, tags,
roots and extension words. No heard/prefix-success bit is supplied.
The root difference is checked as an integer difference of 32-bit cells. -/
namespace FlashVerify.Lane.Prox.RecordFoldView
open FlashVerify.E3 PartState Record RecordFront
open VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure Counts (F : Type) where
  rootsBefore : F
  rootsAfter : F
  vals : F
  tag : F
  elems : F
  poss : F
  trits : F
  rounds : F
  opened : F
deriving ProvableStruct

abbrev Inputs := ProvablePair Counts (ProvablePair Ext Ext)

def entryCheck (k : Nat) (e : Fmt.Entry) : Bool :=
  decide (e.roots < 2 ^ 32 ∧ 1 + k < P) &&
  (e.name == "FOLD epsilon" && e.count == 1 && e.msg == 24 + 32 * e.roots &&
    e.answers == 0 && e.drawE == 1 && e.drawNZ == 0 && e.poss == 0 && e.trits == 0)

def Spec (k : Nat) (e : Fmt.Entry) (i : Inputs (F P)) : Prop :=
  entryCheck k e = true ∧ i.1.rootsBefore.val < 2 ^ 32 ∧ i.1.rootsAfter.val < 2 ^ 32 ∧
  i.1.rootsBefore + (e.roots : F P) = i.1.rootsAfter ∧
  i.1.vals = 1 ∧ i.1.tag = 1 ∧ i.1.elems = 1 ∧ i.1.poss = 0 ∧ i.1.trits = 0 ∧
  i.1.rounds = ((1 + k : Nat) : F P) ∧ i.1.opened = 0

def main (k : Nat) (e : Fmt.Entry) (i : Var Inputs (F P)) : Circuit (F P) Unit := do
  RecordGroup.publicGuard (entryCheck k e) ()
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.1.rootsBefore
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.1.rootsAfter
  i.1.rootsBefore + Expression.const (e.roots : F P) === i.1.rootsAfter
  i.1.vals === 1
  i.1.tag === 1
  i.1.elems === 1
  i.1.poss === 0
  i.1.trits === 0
  i.1.rounds === Expression.const ((1 + k : Nat) : F P)
  i.1.opened === 0

instance elaborated (k : Nat) (e : Fmt.Entry) :
    ElaboratedCircuit (F P) Inputs unit (main k e) := by elaborate_circuit

theorem soundness (k : Nat) (e : Fmt.Entry) :
    FormalAssertion.Soundness (F P) (main k e) (fun _ => True) (Spec k e) := by
  circuit_proof_start [main, RecordGroup.publicGuard, Gadgets.ToBits.rangeCheck]
  have hc : ProvableStruct.eval env input_var.1 = input.1 := by
    simpa only [circuit_norm] using congrArg Prod.fst h_input
  rw [hc] at h_holds
  exact h_holds

theorem completeness (k : Nat) (e : Fmt.Entry) :
    FormalAssertion.Completeness (F P) (main k e) (fun _ => True) (Spec k e) := by
  circuit_proof_start [main, RecordGroup.publicGuard, Gadgets.ToBits.rangeCheck]
  have hc : ProvableStruct.eval env.toEnvironment input_var.1 = input.1 := by
    simpa only [circuit_norm] using congrArg Prod.fst h_input
  rw [hc]
  exact h_spec

def circuit (k : Nat) (e : Fmt.Entry) : FormalAssertion (F P) Inputs where
  main := main k e
  Spec := Spec k e
  soundness := soundness k e
  completeness := completeness k e

/-- Complete data decoding for the one epsilon value/draw. The tag is a data
tag: 1 is the extension constructor; all other tags decode to a field value.
Lengths are retained, so malformed nonempty tails cannot disappear. -/
def values (i : Inputs (F P)) : List Fmt.ItemValue :=
  List.ofFn fun _ : Fin i.1.vals.val =>
    if i.1.tag = 1 then .e (K12Base.words i.2.1) else .f 0

structure Reading (i : Inputs (F P)) (before after : Nat) (rs : List Fmt.RoundView)
    (rE : Fmt.RoundView) (rR : List Fmt.RoundView)
    (opened : List (Nat × Nat × List UInt64)) : Prop where
  before : i.1.rootsBefore.val = before
  after : i.1.rootsAfter.val = after
  vals : rE.vals = values i
  elems : rE.drawn.elems = List.ofFn (fun _ : Fin i.1.elems.val => K12Base.words i.2.2)
  poss : rE.drawn.poss.length = i.1.poss.val
  trits : rE.drawn.trits.length = i.1.trits.val
  rounds : rs.length = i.1.rounds.val
  first : rs = rE :: rR
  opened : opened.length = i.1.opened.val

theorem root_difference (a b : F P) (r : Nat)
    (ha : a.val < 2 ^ 32) (hr : r < 2 ^ 32) (he : a + (r : F P) = b) :
    b.val - a.val = r := by
  have hP : 2 ^ 33 < P := record_pow_lt 33 (by omega)
  have hv : (a + (r : F P)).val = a.val + r := by
    rw [ZMod.val_add_of_lt (by rw [ZMod.val_natCast_of_lt (by omega)]; omega),
      ZMod.val_natCast_of_lt (by omega)]
  rw [← he, hv]
  omega

structure Facts (k : Nat) (e : Fmt.Entry) (i : Inputs (F P)) (before after : Nat)
    (rs : List Fmt.RoundView) (rE : Fmt.RoundView) (rR : List Fmt.RoundView)
    (opened : List (Nat × Nat × List UInt64)) : Prop where
  rounds : rs.take (1 + k) = rE :: rR
  heard : First.Close.heard "FOLD epsilon" 1 e rE (after - before) =
    .ok ([K12Bat.word i.2.1], K12Bat.word i.2.2)
  roundsDone : rs.drop (1 + k) = []
  opened : opened = []

theorem facts_of_spec (k : Nat) (e : Fmt.Entry) (i : Inputs (F P))
    (before after : Nat) (rs : List Fmt.RoundView) (rE : Fmt.RoundView)
    (rR : List Fmt.RoundView) (opened : List (Nat × Nat × List UInt64))
    (rd : Reading i before after rs rE rR opened) (h : Spec k e i) :
    Facts k e i before after rs rE rR opened := by
  obtain ⟨hentry, hbefore, _, hroot, hv, htag, he, hp, ht, hr, ho⟩ := h
  have hp0 : rE.drawn.poss = [] := List.length_eq_zero_iff.mp (by simpa [hp] using rd.poss)
  have ht0 : rE.drawn.trits = [] := List.length_eq_zero_iff.mp (by simpa [ht] using rd.trits)
  have hone : (1 : F P).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by norm_num [P, Code.pGold_eq])
  simp only [entryCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hentry
  obtain ⟨hroots, hk, hn, hc, hm, ha, hd, hz, hposs, htrits⟩ := hentry
  have hdiff : after - before = e.roots := by
    rw [← rd.before, ← rd.after]
    exact root_difference _ _ _ hbefore hroots hroot
  have hlen : rs.length = 1 + k := by simpa only [hr, ZMod.val_natCast_of_lt hk] using rd.rounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.take_of_length_le (by omega), rd.first]
  · rw [hdiff]
    apply K12Fold.epsilon_heard_of_shape
      e.roots e rE (K12Base.words i.2.1) (K12Base.words i.2.2)
      ⟨hn, hc, hm, rfl, ha, hd, hz, hposs, htrits⟩
    · simpa [values, hv, htag, hone] using rd.vals
    · simpa [he, hone] using rd.elems
    · exact hp0
    · exact ht0
  · exact List.drop_eq_nil_iff.mpr (by omega)
  · apply List.length_eq_zero_iff.mp
    simpa only [ho, ZMod.val_zero] using rd.opened

theorem facts_of_circuit (k : Nat) (e : Fmt.Entry) (i : Inputs (F P))
    (before after : Nat) (rs : List Fmt.RoundView) (rE : Fmt.RoundView)
    (rR : List Fmt.RoundView) (opened : List (Nat × Nat × List UInt64))
    (rd : Reading i before after rs rE rR opened)
    (offset : Nat) (env : Environment (F P)) (iv : Var Inputs (F P))
    (hi : eval env iv = i)
    (hh : ConstraintsHold.Soundness env ((main k e iv).operations offset)) :
    Facts k e i before after rs rE rR opened :=
  facts_of_spec k e i before after rs rE rR opened rd
    ((soundness k e offset env iv i hi trivial hh).1)

end FlashVerify.Lane.Prox.RecordFoldView
