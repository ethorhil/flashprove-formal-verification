import FlashVerify.Lane.Head.RoundChannel.Check

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option Elab.async false

/-! K12-C's concrete RC-1 wiring. Reader carries, drawn-position cells and
root cells are substituted into the sub-inputs, not supplied as equality
hypotheses. Tree depths, widths and slot counts remain parameters. -/
namespace FlashVerify.Lane.Prox.K12ChunkRead

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel

structure RoundIn (d : Fmt.DeclaredRound) (F : Type) where
  carry : CarryC F
  hint : RIn (msgWords d) d.entry (sealedOf d) F
deriving ProvableStruct

def roundInput {d : Fmt.DeclaredRound} {F : Type} (x : RoundIn d F) :
    RIn (msgWords d) d.entry (sealedOf d) F :=
  { x.hint with r := x.carry.r, rho := x.carry.rho }

section Round
variable (lab : Nat) (d : Fmt.DeclaredRound) (k : Fmt.Kind)

def roundMain (x : Var (RoundIn d) (F P)) : Circuit (F P) (Var CarryC (F P)) :=
  readerCircuit lab d k (roundInput x)

instance roundElaborated : ElaboratedCircuit (F P) (RoundIn d) CarryC (roundMain lab d k) := by
  elaborate_circuit

def roundCircuit : GeneralFormalCircuit (F P) (RoundIn d) CarryC where
  main := roundMain lab d k
  elaborated := roundElaborated lab d k
  Spec x y _ := ReaderSpec lab d k (roundInput x) y
  ProverAssumptions x _ _ :=
    ((roundInput x).r + 1) * (roundInput x).z = 1 ∧
      RoundOKOf d k (rmsg lab d (roundInput x))
  soundness := by
    circuit_proof_start [roundMain, roundInput]
    refine ⟨?_, Or.inr trivial⟩
    have hs := h_holds trivial
    simp_all only [readerCircuit, readerMain, circuit_norm]
  completeness := by
    circuit_proof_start [roundMain, roundInput]
    exact h_assumptions

theorem round_read (hk : KindOf d k) (hlab : lab < P) (hw : itemWords d.items = msgWords d)
    (x : RoundIn d (F P)) (y : CarryC (F P)) (data : ProverData (F P))
    (hs : (roundCircuit lab d k).Spec x y data) :
    ReadSpec lab d k x.carry (rmsg lab d (roundInput x)) (rvals d (roundInput x)) y :=
  reader_sound lab d k hk hlab hw (roundInput x) y hs

theorem round_exec (hk : KindOf d k) (hlab : lab < P) (hw : itemWords d.items = msgWords d)
    (x : RoundIn d (F P)) (y : CarryC (F P)) (data : ProverData (F P))
    (hs : (roundCircuit lab d k).Spec x y data) (c : ChainCarry) (hc : x.carry.Holds c) :
    ∃ c', readRound lab c d (rvals d (roundInput x),
        (wordOf (roundInput x).nonce).toNat) =
      some (viewOf (rvals d (roundInput x)) (rmsg lab d (roundInput x)), c') ∧
      y.Holds c' ∧ c'.roots = c.roots ++ rootsOf (rvals d (roundInput x)) ∧ c'.work = c.work :=
  readOfSpec lab d k x.carry (rmsg lab d (roundInput x)) (rvals d (roundInput x)) y c
    (round_read lab d k hk hlab hw x y data hs) hc

theorem round_ready (hk : KindOf d k) (hlab : lab < P) (hw : itemWords d.items = msgWords d)
    (hd : DrawsCounted d) (hn : d.stored = [] ∧ d.opens = [])
    (x : RoundIn d (F P)) (y : CarryC (F P)) (data : ProverData (F P))
    (hs : (roundCircuit lab d k).Spec x y data) (ft : Nat) :
    StepReady ft [d] ([viewOf (rvals d (roundInput x)) (rmsg lab d (roundInput x))], []) := by
  have hread := round_read lab d k hk hlab hw x y data hs
  refine ⟨fitOne d k _ _ hk hread.ok hread.cut hd, ?_⟩
  change [] = (VerifiableInference.Desc.groupsOf ft [d]
    [(viewOf (rvals d (roundInput x)) (rmsg lab d (roundInput x))).drawn]).flatMap id
  rw [groupsCons]
  simp [roundGroups, hn.1, hn.2, groupsOf_nil]

end Round

/-- A tree's root is a named carried slot. Its positions are the CS reader's
drawn cells. The copy of these fields in the raw hint is ignored. -/
structure OpenIn (d : Fmt.DeclaredRound) (R W s8 a nb : Nat) (F : Type) where
  roots : Vector (Digest32 F) R
  round : RIn (msgWords d) d.entry (sealedOf d) F
  hint : TIn W s8 a nb d.entry.poss F
deriving ProvableStruct

def openInput {d : Fmt.DeclaredRound} {R W s8 a nb : Nat} {F : Type}
    (slot : Fin R) (x : OpenIn d R W s8 a nb F) : TIn W s8 a nb d.entry.poss F :=
  { x.hint with root := x.roots[slot], dp := x.round.drawn.poss }

section Open
variable (d : Fmt.DeclaredRound) (R : Nat) (slot : Fin R) (sh : Fmt.Shape)
  (s8 key nb : Nat) [NeZero d.entry.poss] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
  (h4 : 4 ≤ FlashVerify.Leaf.L sh.W s8) (h64 : 8 * FlashVerify.Leaf.L sh.W s8 < 2 ^ 64)
  (ha : sh.a < 32)

def openMain (x : Var (OpenIn d R sh.W s8 sh.a nb) (F P)) : Circuit (F P) Unit :=
  treeC sh s8 key nb d.entry.poss sw cv h4 h64 ha (openInput slot x)

instance openElaborated : ElaboratedCircuit (F P) (OpenIn d R sh.W s8 sh.a nb) unit
    (openMain d R slot sh s8 key nb sw cv h4 h64 ha) := by
  elaborate_circuit

def openCircuit : GeneralFormalCircuit (F P) (OpenIn d R sh.W s8 sh.a nb) unit where
  main := openMain d R slot sh s8 key nb sw cv h4 h64 ha
  elaborated := openElaborated d R slot sh s8 key nb sw cv h4 h64 ha
  Spec x _ _ := TreeSpec sh s8 key nb d.entry.poss sw cv (openInput slot x)
  ProverAssumptions x _ _ := TreePA sh s8 key nb d.entry.poss sw cv (openInput slot x)
  soundness := by
    circuit_proof_start [openMain, openInput]
    have hroot : Vector.map (Expression.eval env) input_var_roots[slot.val] =
        input_roots[slot.val] := by
      have h := congrArg (fun v : Vector (Digest32 (F P)) R => v[slot.val]) h_input.1
      simpa only [eval_vector, Vector.getElem_map, circuit_norm] using h
    refine ⟨?_, Or.inr trivial⟩
    simpa only [treeC, hroot] using h_holds trivial
  completeness := by
    circuit_proof_start [openMain, openInput]
    have hroot : Vector.map (Expression.eval env.toEnvironment) input_var_roots[slot.val] =
        input_roots[slot.val] := by
      have h := congrArg (fun v : Vector (Digest32 (F P)) R => v[slot.val]) h_input.1
      simpa only [eval_vector, Vector.getElem_map, circuit_norm] using h
    simpa only [treeC, hroot] using h_assumptions

theorem open_sound (hN : d.entry.poss < P) (han : sh.a ≤ nb) (hnb : 2 ^ nb < P)
    (hA : 2 ^ (sh.a + 1) < P) (hkey : key < P)
    (x : OpenIn d R sh.W s8 sh.a nb (F P)) (u : unit (F P)) (data : ProverData (F P))
    (hs : (openCircuit d R slot sh s8 key nb sw cv h4 h64 ha).Spec x u data) :
    SlotsOK key sh.a (x.round.drawn.poss.toList.map posOf) x.hint.slots.toList ∧
      TreeOpened (baOf cv) (FlashVerify.Transcript.Call.wordsBA sw.toList)
        (digestOf x.roots[slot]) sh x.hint.slots
        (fun j => FlashVerify.Transcript.Call.wordsBA ((x.hint.salts[j]).toList.map wordOf))
        (omsg (cfgF cv) (openInput slot x)) :=
  tree_sound hN han hnb hA hkey (openInput slot x) hs

end Open

/-- When roots are cut carry slots, the root used by the forest is the
semantic own root, including the carry's active-prefix convention. -/
theorem own_root {R : Nat} (x : CarryCut R (F P)) (c : ChainCarry) (slot : Fin R)
    (hc : x.Holds c) (ha : slot.val < x.nRoots.val) :
    rootOf c (fun _ _ => none) (.own slot.val) = some (digestOf x.roots[slot]) := by
  rcases hc with ⟨_, _, _, hr, _⟩
  simp only [rootOf, hr, List.getElem?_map, List.getElem?_take]
  simp [ha, slot.isLt]

end FlashVerify.Lane.Prox.K12ChunkRead
