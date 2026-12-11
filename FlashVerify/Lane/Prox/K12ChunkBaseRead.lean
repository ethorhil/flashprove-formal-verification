import FlashVerify.Lane.Prox.K12ChunkRead
import FlashVerify.Lane.Prox.K12ChunkSeq

/-! The deferred BASE read. Both authenticated reader inputs are actual cell
blocks; the second counter/rho are taken from the first reader's output.
These snapshots may ride through settle chunks without reading the transcript
again. The saved witness used at commit is derived from these snapshots. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ChunkBaseRead

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel

structure Input (d1 d2 : Fmt.DeclaredRound) (F : Type) where
  carry : CarryC F
  first : RIn (msgWords d1) d1.entry (sealedOf d1) F
  second : RIn (msgWords d2) d2.entry (sealedOf d2) F
deriving ProvableStruct

structure Saved (d1 d2 : Fmt.DeclaredRound) (F : Type) where
  entry : CarryC F
  first : RIn (msgWords d1) d1.entry (sealedOf d1) F
  middle : CarryC F
  second : RIn (msgWords d2) d2.entry (sealedOf d2) F
  after : CarryC F
deriving ProvableStruct

def wire {d : Fmt.DeclaredRound} {F : Type} (c : CarryC F)
    (h : RIn (msgWords d) d.entry (sealedOf d) F) :
    RIn (msgWords d) d.entry (sealedOf d) F :=
  { h with r := c.r, rho := c.rho }

section Circuit
variable (lab : Nat) (d1 d2 : Fmt.DeclaredRound) (k1 k2 : Fmt.Kind)

def main (a : Var (Input d1 d2) (F P)) : Circuit (F P) (Var (Saved d1 d2) (F P)) := do
  let first := wire (d := d1) a.carry a.first
  let middle ← readerCircuit lab d1 k1 first
  let second := wire (d := d2) middle a.second
  let after ← readerCircuit lab d2 k2 second
  return ⟨a.carry, first, middle, second, after⟩

instance elaborated : ElaboratedCircuit (F P) (Input d1 d2) (Saved d1 d2)
    (main lab d1 d2 k1 k2) := by
  elaborate_circuit

def Spec (a : Input d1 d2 (F P)) (o : Saved d1 d2 (F P)) : Prop :=
  o.entry = a.carry ∧ o.first = wire (d := d1) a.carry a.first ∧
  o.second = wire (d := d2) o.middle a.second ∧
  ReaderSpec lab d1 k1 o.first o.middle ∧ ReaderSpec lab d2 k2 o.second o.after

def circuit : GeneralFormalCircuit (F P) (Input d1 d2) (Saved d1 d2) where
  main := main lab d1 d2 k1 k2
  Spec a o _ := Spec lab d1 d2 k1 k2 a o
  ProverAssumptions a data hint :=
    (readerCircuit lab d1 k1).ProverAssumptions (wire (d := d1) a.carry a.first) data hint ∧
    (readerCircuit lab d2 k2).ProverAssumptions
      (wire (d := d2) ⟨a.carry.r + 1, a.first.next⟩ a.second) data hint
  requirementsChannelsLawful := by
    simp only [main, wire, readerCircuit, readerMain, circuit_norm, seval]
  soundness := by
    circuit_proof_start [main, Spec, wire]
    have hs1 := h_holds.1 trivial
    have hs2 := h_holds.2 trivial
    have hn := h_input.2.1.2.2.2.2.1
    have hn2 := h_input.2.2.2.2.2.2.1
    simp only [readerCircuit, readerMain, circuit_norm, h_input.1.1, hn, hn2] at hs1 hs2
    exact ⟨⟨hs1, hs2⟩, Or.inr trivial, Or.inr trivial⟩
  completeness := by
    circuit_proof_start [main, wire]
    have hn := h_input.2.1.2.2.2.2.1
    simpa only [readerCircuit, readerMain, circuit_norm, h_input.1.1, hn] using h_assumptions

end Circuit

/-- The BASE forest sees the second saved reader's positions and a fixed
carried root slot. Hint copies of either input cannot override them. -/
def openSaved {d1 d2 : Fmt.DeclaredRound} {R W s8 a nb : Nat} {F : Type}
    (o : Saved d1 d2 F) (roots : Vector (Digest32 F) R)
    (hint : TIn W s8 a nb d2.entry.poss F) : K12ChunkRead.OpenIn d2 R W s8 a nb F :=
  ⟨roots, o.second, hint⟩

def inputOf {d1 d2 : Fmt.DeclaredRound} (o : Saved d1 d2 (F P))
    (cols : List VerifiableInference.Desc.OpenedColumn) : K12ChunkSeq.Input :=
  ⟨[(rvals d1 o.first, (wordOf o.first.nonce).toNat),
    (rvals d2 o.second, (wordOf o.second.nonce).toNat)], cols⟩

/-- The witness is reconstructed from the saved, authenticated reader cells. -/
def views (lab : Nat) {d1 d2 : Fmt.DeclaredRound} (o : Saved d1 d2 (F P)) :=
  [viewOf (rvals d1 o.first) (rmsg lab d1 o.first),
    viewOf (rvals d2 o.second) (rmsg lab d2 o.second)]

theorem read_chain (lab : Nat) (d1 d2 : Fmt.DeclaredRound) (k1 k2 : Fmt.Kind)
    (hk1 : KindOf d1 k1) (hk2 : KindOf d2 k2) (hlab : lab < P)
    (hw1 : itemWords d1.items = msgWords d1) (hw2 : itemWords d2.items = msgWords d2)
    (a : Input d1 d2 (F P)) (o : Saved d1 d2 (F P))
    (h : Spec lab d1 d2 k1 k2 a o) :
    ReadChain lab o.entry [d1, d2] (inputOf o []).rounds (views lab o) o.after := by
  have h1 := reader_sound lab d1 k1 hk1 hlab hw1 o.first o.middle h.2.2.2.1
  have h2 := reader_sound lab d2 k2 hk2 hlab hw2 o.second o.after h.2.2.2.2
  have hi : (⟨o.first.r, o.first.rho⟩ : CarryC (F P)) = o.entry := by
    rw [h.2.1, h.1]
    rfl
  have hm : (⟨o.second.r, o.second.rho⟩ : CarryC (F P)) = o.middle := by
    rw [h.2.2.1]
    rfl
  rw [hi] at h1
  rw [hm] at h2
  exact chain_cons lab h1 (chain_cons lab h2 rfl)

/-- Two readers and the forest on their actual saved CS cells establish
readiness; a separately supplied columns/positions binding is not needed. -/
theorem ready (lab ft : Nat) (d1 d2 : Fmt.DeclaredRound) (k1 k2 : Fmt.Kind)
    (hk1 : KindOf d1 k1) (hk2 : KindOf d2 k2) (hlab : lab < P)
    (hw1 : itemWords d1.items = msgWords d1) (hw2 : itemWords d2.items = msgWords d2)
    (h1 : d1.stored = [] ∧ d1.opens = [])
    (hcount : DrawsCounted d1 ∧ DrawsCounted d2)
    (a : Input d1 d2 (F P)) (o : Saved d1 d2 (F P))
    (h : Spec lab d1 d2 k1 k2 a o) (c : ChainCarry) (hc : o.entry.Holds c)
    (R : Nat) (slot : Fin R) (sh : Fmt.Shape) (s8 nb : Nat)
    [NeZero d2.entry.poss] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
    (h4 : 4 ≤ FlashVerify.Leaf.L sh.W s8)
    (h64 : 8 * FlashVerify.Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)
    (hN : d2.entry.poss < P) (han : sh.a ≤ nb) (hnb : 2 ^ nb < P)
    (hA : 2 ^ (sh.a + 1) < P) (hkey : sh.tree - ft < P)
    (h2 : d2.stored = [] ∧ d2.opens = [(sh, .own slot.val)])
    (roots : Vector (Digest32 (F P)) R)
    (tree : TIn sh.W s8 sh.a nb d2.entry.poss (F P)) (data : ProverData (F P))
    (ht : (K12ChunkRead.openCircuit d2 R slot sh s8 (sh.tree - ft) nb sw cv h4 h64 ha).Spec
      (openSaved o roots tree) () data) :
    StepReady ft [d1, d2] (views lab o, colsOf tree.slots.toList) := by
  have hr := read_chain lab d1 d2 k1 k2 hk1 hk2 hlab hw1 hw2 a o h
  obtain ⟨c', hread, _⟩ := readsOfChain lab _ _ _ _ _ c hr hc
  have hopen := (K12ChunkRead.open_sound d2 R slot sh s8 (sh.tree - ft) nb sw cv
    h4 h64 ha hN han hnb hA hkey (openSaved o roots tree) () data ht).1
  have hm := treeMatch ft (sh, .own slot.val)
    (viewOf (rvals d2 o.second) (rmsg lab d2 o.second)).drawn tree.slots.toList hopen
  refine readyOfReads lab ft _ c _ _ c' ⟨hread, ?_⟩ ?_
  · unfold ColsMatch wantCols
    simp only [views, List.map_cons, List.map_nil]
    rw [groupsCons, groupsCons, groupsOf_nil]
    simp only [roundGroups, h1.1, h1.2, h2.1, h2.2, List.map_nil, List.map_cons,
      List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, id]
    exact hm
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact hcount.1
    · exact hcount.2

/-- Settling can delay commit: the same saved cells and unchanged part state
give the original executable readPart, with its already-authenticated views.
Tree readiness and the actual BASE arithmetic are established separately. -/
theorem commit_read (lab ft : Nat) (d1 d2 : Fmt.DeclaredRound) (k1 k2 : Fmt.Kind)
    (hk1 : KindOf d1 k1) (hk2 : KindOf d2 k2) (hlab : lab < P)
    (hw1 : itemWords d1.items = msgWords d1) (hw2 : itemWords d2.items = msgWords d2)
    (a : Input d1 d2 (F P)) (o : Saved d1 d2 (F P))
    (h : Spec lab d1 d2 k1 k2 a o)
    (b : VerifiableInference.Desc.Block VerifiableInference.Desc.K12.T12 Unit)
    (hb : b.rounds = [d1, d2]) (s : K12ChunkSeq.State)
    (hs : o.entry.Holds s.chain) (t' : VerifiableInference.Desc.K12.T12)
    (cols : List VerifiableInference.Desc.OpenedColumn)
    (step : blockStep ft b s.test (views lab o, cols) = some t') :
    ∃ c', K12ChunkSeq.readPart lab ft b s (inputOf o cols) =
      some (⟨t', c'⟩, (views lab o, cols)) ∧ o.after.Holds c' ∧
      c'.roots = s.chain.roots ++ (inputOf o cols).rounds.flatMap (fun r => rootsOf r.1) ∧
      c'.work = s.chain.work := by
  have hc := read_chain lab d1 d2 k1 k2 hk1 hk2 hlab hw1 hw2 a o h
  rw [← hb] at hc
  exact K12ChunkSeq.readPart_of_chain lab ft b s t' o.entry o.after
    (inputOf o cols) (views lab o) hc hs step

end FlashVerify.Lane.Prox.K12ChunkBaseRead
