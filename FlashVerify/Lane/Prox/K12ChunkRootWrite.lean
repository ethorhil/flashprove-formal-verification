import FlashVerify.Lane.Prox.K12ChunkRoots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option Elab.async false

/-! A physical append into RC-1's own-root carry. The slot is a plan
constant, the old active count is checked, and the root bytes are decoded
from the caller's message words. The next reader's r/rho are copied rather
than hinted again. A separate shape wrapper supplies those same words and
reader cells from its authenticated round; this module does not assume a
free root-binding predicate. -/
namespace FlashVerify.Lane.Prox.K12ChunkRootWrite

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel

structure Input (R : Nat) (F : Type) where
  carry : CarryCut R F
  next : CarryC F
  words : K12ChunkRoots.Words F
deriving ProvableStruct

def write {R : Nat} {F : Type} (slot : Fin R) (count : F)
    (x : Input R F) (root : Digest32 F) : CarryCut R F :=
  ⟨x.next.r, x.next.rho, count, x.carry.roots.set slot.val root⟩

def main (R : Nat) (slot : Fin R) (x : Var (Input R) (F P)) :
    Circuit (F P) (Var (CarryCut R) (F P)) := do
  assertZero (x.carry.nRoots - Expression.const (slot.val : F P))
  let root ← K12ChunkRoots.circuit x.words
  return write slot (.const ((slot.val + 1 : Nat) : F P)) x root

instance elaborated (R : Nat) (slot : Fin R) :
    ElaboratedCircuit (F P) (Input R) (CarryCut R) (main R slot) := by
  elaborate_circuit

def Spec {R : Nat} (slot : Fin R) (x : Input R (F P)) (o : CarryCut R (F P)) : Prop :=
  x.carry.nRoots = (slot.val : Nat) ∧
    ∃ root, K12ChunkRoots.Spec x.words root ∧
      o = write slot ((slot.val + 1 : Nat) : F P) x root

def circuit (R : Nat) (slot : Fin R) :
    GeneralFormalCircuit (F P) (Input R) (CarryCut R) where
  main := main R slot
  elaborated := elaborated R slot
  Spec x o _ := Spec slot x o
  ProverAssumptions x _ _ :=
    x.carry.nRoots = (slot.val : Nat) ∧ ∀ j : Fin 4, x.words[j].Ok
  soundness := by
    circuit_proof_start [main, write]
    obtain ⟨hc, hn, hw⟩ := h_input
    obtain ⟨hcount, hroot⟩ := h_holds
    refine ⟨⟨?_, ?_⟩, Or.inr trivial⟩
    · simpa only [hc.2.2.1, sub_eq_zero] using hcount
    · let root : Var Digest32 (F P) := Narrow.NVertex.dBytes
        (varFromOffset U64 i₀) (varFromOffset U64 (i₀ + 8))
        (varFromOffset U64 (i₀ + 8 + 8)) (varFromOffset U64 (i₀ + 8 + 8 + 8))
      refine ⟨eval env root, ?_, ?_⟩
      · simpa only [K12ChunkRoots.circuit, circuit_norm, hw] using hroot trivial
      · have hcr := hc.2.2.2
        rw [eval_vector] at hcr
        simp only [eval_vector, Vector.map_set]
        rw [hcr]
  completeness := by
    circuit_proof_start [main, write]
    obtain ⟨hc, hn, hw⟩ := h_input
    refine ⟨?_, ?_⟩
    · simpa only [hc.2.2.1, sub_eq_zero] using h_assumptions.1
    · simpa only [K12ChunkRoots.circuit, circuit_norm, hw] using h_assumptions.2

/-- Appending preserves every previous active root, even when the unused
slots contain arbitrary values. No zero-padding convention is assumed. -/
theorem prefix_set {α : Type} {R : Nat} (roots : Vector α R) (slot : Fin R) (root : α) :
    (roots.set slot.val root).toList.take (slot.val + 1) =
      roots.toList.take slot.val ++ [root] := by
  rw [Vector.toList_set, List.take_succ_eq_append_getElem (by simpa using slot.isLt),
    List.take_set_of_le (Nat.le_refl _)]
  simp

/-- The circuit's output represents the actual extended semantic root
list. The reader and root-list equations come from RC-1, not a decoder
preimage. hroots is the equation that the final shape wrapper must derive
by selecting the authenticated message's four root words. -/
theorem holds {R : Nat} (slot : Fin R) (hR : R < P)
    (x : Input R (F P)) (o : CarryCut R (F P)) (c c' : ChainCarry)
    (hx : x.carry.Holds c) (hy : x.next.Holds c')
    (hs : Spec slot x o)
    (hroots : c'.roots = c.roots ++
      [FlashVerify.Transcript.Call.wordsBA (x.words.toList.map wordOf)])
    (hwork : c'.work = c.work) : o.Holds c' := by
  obtain ⟨hcount, root, hr, rfl⟩ := hs
  obtain ⟨hρ, hround, hcap, hprev, hw⟩ := hx
  obtain ⟨hρ', hround'⟩ := hy
  have hslot : slot.val < P := Nat.lt_trans slot.isLt hR
  have hnext : slot.val + 1 < P := lt_of_le_of_lt (by omega) hR
  have hcountv : x.carry.nRoots.val = slot.val := by
    rw [hcount, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt hslot
  refine ⟨hρ', hround', ?_, ?_, hwork.trans hw⟩
  · change ((slot.val + 1 : Nat) : F P).val ≤ R
    rw [ZMod.val_cast_of_lt hnext]
    omega
  · change c'.roots = ((x.carry.roots.set slot.val root).toList.take
      (((slot.val + 1 : Nat) : F P).val)).map digestOf
    rw [ZMod.val_cast_of_lt hnext, prefix_set, List.map_append]
    rw [hroots, hprev, hcountv]
    simp only [List.map_cons, List.map_nil, (K12ChunkRoots.digest x.words root hr).2]

/-- The epsilon messages that receive a root put it in the first four
words (proof:c2:p10 and key:c2:p10). This is a direct variable selection. -/
def prefixWords {F : Type} {n : Nat} (msg : Vector (Narrow.Word F) n)
    (hm : 4 ≤ n) : K12ChunkRoots.Words F :=
  #v[msg[0], msg[1], msg[2], msg[3]]

theorem prefixWords_values {n : Nat} (msg : Vector (Narrow.Word (F P)) n)
    (hm : 4 ≤ n) :
    (prefixWords msg hm).toList.map wordOf = (msg.toList.map wordOf).take 4 := by
  apply List.ext_getElem
  · simp [prefixWords, Nat.min_eq_left hm]
  · intro j hj hj'
    have hj4 : j < 4 := by simpa [prefixWords] using hj
    interval_cases j <;> simp [prefixWords] <;> rfl

theorem single_root (d : Fmt.DeclaredRound) (hitems : d.items = [.root, .e])
    (hm : 4 ≤ msgWords d) (hint : RIn (msgWords d) d.entry (sealedOf d) (F P)) :
    rootsOf (rvals d hint) =
      [FlashVerify.Transcript.Call.wordsBA ((prefixWords hint.msg hm).toList.map wordOf)] := by
  rw [prefixWords_values]
  simp [rvals, hitems, decodeItems, decodeItem, itemW, rootsOf]

/-- Connects the actual authenticated RC-1 reader to the physical writer
for a root-prefixed epsilon. There is no independent hroots premise here.
The selected message and next-reader cells are exactly the reader's cells.
The shape wrapper still has to call the two circuits on these substitutions. -/
theorem holds_of_round {R : Nat} (slot : Fin R) (hR : R < P)
    (lab : Nat) (d : Fmt.DeclaredRound) (k : Fmt.Kind)
    (hk : KindOf d k) (hlab : lab < P) (hw : itemWords d.items = msgWords d)
    (hitems : d.items = [.root, .e]) (hm : 4 ≤ msgWords d)
    (x : CarryCut R (F P)) (hint : RIn (msgWords d) d.entry (sealedOf d) (F P))
    (y : CarryC (F P)) (o : CarryCut R (F P)) (data : ProverData (F P))
    (hs : (K12ChunkRead.roundCircuit lab d k).Spec ⟨x.toC, hint⟩ y data)
    (ho : Spec slot ⟨x, y, prefixWords hint.msg hm⟩ o)
    (c : ChainCarry) (hc : x.Holds c) :
    ∃ c', readRound lab c d
      (rvals d (K12ChunkRead.roundInput ⟨x.toC, hint⟩), (wordOf hint.nonce).toNat) =
        some (viewOf (rvals d (K12ChunkRead.roundInput ⟨x.toC, hint⟩))
          (rmsg lab d (K12ChunkRead.roundInput ⟨x.toC, hint⟩)), c') ∧ o.Holds c' := by
  have hx : x.toC.Holds c := ⟨hc.1, hc.2.1⟩
  obtain ⟨c', hr, hy, hroots, hwork⟩ :=
    K12ChunkRead.round_exec lab d k hk hlab hw ⟨x.toC, hint⟩ y data hs c hx
  refine ⟨c', hr, holds slot hR ⟨x, y, prefixWords hint.msg hm⟩ o c c' hc hy ho ?_ hwork⟩
  rw [hroots, single_root d hitems hm]
  rfl

end FlashVerify.Lane.Prox.K12ChunkRootWrite
