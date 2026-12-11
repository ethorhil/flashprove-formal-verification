import FlashVerify.Serial.FirstChainRel
import FlashVerify.Lane.Batch.K13Pile
import Johnson.Desc.Key.One

/-!
# K13-C: executable block boundaries and the whole-state cut

The proof sequence uses `atM3` and `atM4`, not the three constituent decisions as
separate positions. The key sequence uses `batchTableRows` (including `layPile`)
and the actual `sendW` block. W's commitment is supplied by the encoding lane.

`proofParting` separates the fields written by K13 from the rest of `First.S`.
`proofCutState` adds the existing witnessed recipe log for the pile. Its core
abstraction is a parameter: compact statement/claim recipes are still K13-C work;
this file does not claim an implementation of those cells or a chunk circuit.

The transcript replay and chain-carry bindings belong to Head/RC-1 and lead/4.7.
The sequences below are the block-state projections, before those bindings.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13Seq

open FlashVerify.Contract FlashVerify.Compose FlashVerify.Serial
open VerifiableInference.Desc
open VerifiableInference.Desc.First (S Here)
open OnBytes.Params (OneTime)

/-- The fields K13 writes. Read-only fields remain pinned by the rest log. -/
abbrev ProofPart := OnBytes.Statement × OnBytes.TreeBook × Nat × Option Nat × Here

def proofPart (s : S) : ProofPart := (s.st, s.book, s.roots, s.rowsOwed, s.here)

/-- Erase just the written fields, retaining every other field of the chain state. -/
def proofRest (s : S) : S :=
  { s with st := S.blank.st, book := {}, roots := 0, rowsOwed := none, here := .between }

def proofParting : Parting S ProofPart S where
  get := proofPart
  other := proofRest
  inj s t hp hr := by
    cases s
    cases t
    simp only [proofPart, Prod.mk.injEq] at hp
    simp only [proofRest, S.mk.injEq] at hr
    rcases hp with ⟨h₁, h₂, h₃, h₄, h₅⟩
    rcases hr with ⟨_, _, _, _, h₆, h₇, h₈, _, h₉⟩
    cases h₁; cases h₂; cases h₃; cases h₄; cases h₅
    cases h₆; cases h₇; cases h₈; cases h₉
    rfl

/-- K13 writes the book and roots as well as the statement. The fixed
`FirstBlockRel` parting leaves those fields in its rest, so it cannot be copied
through W's commitment. Reuse 4.4's generic transport on this wider parting. -/
theorem proofCore_transport (Core : TypeMap) [ProvableType Core]
    (absCore : Core (F P) → ProofPart) {x : ProvablePair Core RestCut (F P)} {s t : S}
    (h : (wholeLogState Core absCore proofParting).rel.Rel x s)
    (hf : proofRest t = proofRest s) (c : Core (F P)) (hc : absCore c = proofPart t) :
    (wholeLogState Core absCore proofParting).rel.Rel (c, x.2) t :=
  wholeRel_frame Core absCore proofParting h hf c hc

/-- 4.4's carry extension, with the same K13 touched fields. -/
def proofArmParting : Parting (S × ChainCarry) (ProofPart × ChainCarry) S :=
  proofParting.withCarry ChainCarry

/-- The arm form keeps the pending pile in the same witnessed recipe log,
instead of serializing its interpreted dense tensors into the residual log. -/
def proofArmPileLens : K13Pile.ListLens (S × ChainCarry) (S × ChainCarry) OnBytes.TensorRow where
  get p := p.1.out.pending
  rest p := (K13Pile.withPile p.1 [], p.2)
  inj p q hp hr := by
    obtain ⟨hrest, hcarry⟩ := Prod.mk.inj hr
    exact Prod.ext (K13Pile.firstLens.inj p.1 q.1 hp hrest) hcarry

def proofArmCut (Core : TypeMap) [ProvableType Core]
    (absCore : Core (F P) → ProofPart × ChainCarry) (lay : OnBytes.Model.WsLay)
    (shape : OnBytes.Params.LinShape) :=
  K13Pile.recipeState K13Pile.recipeC (K13Pile.interpRow lay shape) proofArmPileLens
    (wholeLogState Core absCore proofArmParting).toR

theorem proofArmCut_unique (Core : TypeMap) [ProvableType Core]
    (absCore : Core (F P) → ProofPart × ChainCarry) (lay : OnBytes.Model.WsLay)
    (shape : OnBytes.Params.LinShape)
    (x : (proofArmCut Core absCore lay shape).Cells (F P)) (s t : S × ChainCarry)
    (hs : (proofArmCut Core absCore lay shape).rel.Rel x s)
    (ht : (proofArmCut Core absCore lay shape).rel.Rel x t) : s = t ∨ HashCollision :=
  (proofArmCut Core absCore lay shape).rel.unique x s t hs ht

/-- A statement of the compact-core interface; no dense TensorRow is carried in the pile. -/
def proofCutState (Core : TypeMap) [ProvableType Core]
    (absCore : Core (F P) → ProofPart) (lay : OnBytes.Model.WsLay)
    (shape : OnBytes.Params.LinShape) :=
  K13Pile.pileState lay shape
    (wholeLogState Core absCore proofParting).toR

/-- The cut relation has the uniqueness law required by `ChunkVm.Std.kind`. -/
theorem proofCut_unique (Core : TypeMap) [ProvableType Core]
    (absCore : Core (F P) → ProofPart) (lay : OnBytes.Model.WsLay)
    (shape : OnBytes.Params.LinShape)
    (x : (proofCutState Core absCore lay shape).Cells (F P)) (s t : S)
    (hs : (proofCutState Core absCore lay shape).rel.Rel x s)
    (ht : (proofCutState Core absCore lay shape).rel.Rel x t) :
    s = t ∨ HashCollision :=
  (proofCutState Core absCore lay shape).rel.unique x s t hs ht

/-- The K13 lens changes only the named touched fields. -/
theorem proof_set_frame (s : S) (p : K13.Part) :
    proofRest (K13.atS.set s p) = proofRest s := by
  cases h : s.here <;> simp [K13.atS, h, proofRest]

theorem proof_enter_frame {s t : S} (h : K13.atS.enter s = some t) :
    proofRest t = proofRest s := by
  cases hh : s.here <;> simp [K13.atS, hh] at h
  case fin a =>
    cases h
    simp only [S.enterMem, hh, proofRest]

section Frames
variable {Cl : Type}

/-- Frame properties are stated on actual decisions, so they survive block joining. -/
def KeepsRest (b : Block S Cl) : Prop :=
  ∀ s t rs gs, b.decide s rs gs = .ok t → proofRest t = proofRest s

theorem keeps_andThen (name : String) (a b : Block S Cl)
    (ha : KeepsRest a) (hb : KeepsRest b) : KeepsRest (a.andThen name b) := by
  intro s t rs gs h
  obtain ⟨u, hu, ht⟩ := bind_eq_ok h
  exact (hb u t _ _ ht).trans (ha s u _ _ hu)

theorem front_keeps (p : K13.Where) : KeepsRest (K13.frontB K13.atS p : Block S Cl) := by
  intro s t rs gs h
  exact proof_enter_frame ((K13Front.frontB_ok_iff K13.atS p s t rs gs).1 h).1

theorem quiet_keeps (p : K13.Where) : KeepsRest (K13.quietB K13.atS p : Block S Cl) := by
  intro s t rs gs h
  obtain ⟨q, m, _, _, _, _, rfl⟩ := (K13Quiet.quietB_ok_iff K13.atS p s t rs gs).1 h
  exact proof_set_frame s _

theorem rows_keeps (p : K13.Where) : KeepsRest (K13.rowsB K13.atS p : Block S Cl) := by
  intro s t rs gs h
  obtain ⟨q, l, o, _, _, _, rfl⟩ := (K13Rows.rowsB_ok_iff K13.atS p s t rs gs).1 h
  exact proof_set_frame s _

theorem batt_keeps (p : K13.Where) :
    KeepsRest (K13.claimCombinationBlock K13.atS p : Block S Cl) := by
  intro s t rs gs h
  rw [K13Batt.claimCombination_decide] at h
  obtain ⟨q, _, h⟩ := bind_eq_ok h
  obtain ⟨u, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  have ht := Except.ok.inj h
  subst t
  exact proof_set_frame s _

theorem atM3_keeps (p : K13.Where) : KeepsRest (K13.atM3 p : Block S Cl) :=
  keeps_andThen "K13: the members' batching" _ _
    (keeps_andThen "the front and the batching" _ _ (front_keeps p) (batt_keeps p)) (quiet_keeps p)

/-- W's commitment must preserve the residual frame (owner: Encoding/K1). -/
theorem atM4_keeps (p : K13.Where) (commitW : Block S Cl) (hW : KeepsRest commitW) :
    KeepsRest (K13.atM4 p commitW) :=
  keeps_andThen _ _ _ hW (rows_keeps p)

theorem proofSteps_frame (p : K13.Where) (commitW : Block S Cl) (hW : KeepsRest commitW)
    (ft : Nat) (ws : List BWit) (s t : S)
    (h : steps ft [K13.atM3 p, K13.atM4 p commitW] ws s = some t) :
    (wholeSplit proofParting).closed t = (wholeSplit proofParting).closed s ∧
      (wholeSplit proofParting).tail t = (wholeSplit proofParting).tail s := by
  apply wholeSplit_frame
  refine steps_keeps ft (fun a b => proofRest b = proofRest a) (fun _ => rfl)
    (fun _ _ _ h₁ h₂ => h₂.trans h₁) _ ws s t ?_ h
  intro b hb a w c hs
  have hd := (Block.step_ok.1 (blockStep_eq_some.1 hs)).2.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact atM3_keeps p a c _ _ hd
  · exact atM4_keeps p commitW hW a c _ _ hd

end Frames

section Sequences
variable {Cl : Type}

/-- The two legal proof-file block boundaries, including the shared W commitment. -/
def proofBlocks (p : K13.Where) (commitW : Block S Cl) : List (Block S Cl) :=
  [K13.atM3 p, K13.atM4 p commitW]

def proofSeq (ft : Nat) (p : K13.Where) (commitW : Block S Cl) : SeqSpec :=
  blocksSeq ft (proofBlocks p commitW)

theorem proofSeq_len (ft : Nat) (p : K13.Where) (commitW : Block S Cl) :
    (proofSeq ft p commitW).len = 2 := rfl

theorem proofSeq_front (ft : Nat) (p : K13.Where) (commitW : Block S Cl)
    (s : S) (w : BWit) :
    (proofSeq ft p commitW).step 0 s w = blockStep ft (K13.atM3 (Cl := Cl) p) s w := rfl

theorem proofSeq_rows (ft : Nat) (p : K13.Where) (commitW : Block S Cl)
    (s : S) (w : BWit) :
    (proofSeq ft p commitW).step 1 s w = blockStep ft (K13.atM4 p commitW) s w := rfl

/-- A run is upstream's block fold with every supplied column consumed. -/
theorem proofSeq_chain (ft : Nat) (p : K13.Where) (commitW : Block S Cl) {s t : S}
    (h : (proofSeq ft p commitW).Runs s t) :
    ∃ ws : List BWit, ws.length = 2 ∧
      chainAt "K13" ft (proofBlocks p commitW) s (viewOf ws) = .ok t :=
  chainAt_of_runs "K13" ft (by simp [proofBlocks]) h

/-- One chunk covering the two complete blocks; a cap is not fixed here. -/
def proofCuts (ft : Nat) (p : K13.Where) (commitW : Block S Cl) :
    Cuts (proofSeq ft p commitW) 1 where
  pos k := if k = 0 then 0 else 2
  zero := rfl
  last := by simp [proofSeq_len]
  mono i _ := by split_ifs <;> omega

variable {β : Type}

/-- The key's touched fields include its in-block pile laying and W's sending. -/
abbrev KeyPart := Key.PlainState × Option Nat × Array Nat × Bool × List OnBytes.TensorRow ×
  Array OnBytes.OracleNotice × Array Nat × Option OnBytes.LinFirst

def keyPart (s : Key.ChainState β) : KeyPart :=
  (s.d, s.owed, s.sent, s.atEnd, s.pile, s.msgW, s.ids, s.lin)

def keyRest (s : Key.ChainState β) : Key.ChainState β :=
  { s with
    d := (Key.chainStart S.blank.st.codes s.base).d
    owed := none, sent := #[], atEnd := false, pile := [], msgW := #[], ids := #[], lin := none }

def keyParting : Parting (Key.ChainState β) KeyPart (Key.ChainState β) where
  get := keyPart
  other := keyRest
  inj s t hp hr := by
    cases s
    cases t
    simp only [keyPart, Prod.mk.injEq] at hp
    simp only [keyRest, Key.chainStart, Key.ChainState.mk.injEq] at hr
    rcases hp with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    rcases hr with ⟨h₉, _, _, _, h₁₀, h₁₁, h₁₂, _, _, _, _, _⟩
    cases h₁; cases h₂; cases h₃; cases h₄; cases h₅; cases h₆
    cases h₇; cases h₈; cases h₉; cases h₁₀; cases h₁₁; cases h₁₂
    rfl

def keyCutState [FlashVerify.Pilot.Ser β] (Core : TypeMap) [ProvableType Core]
    (absCore : Core (F P) → KeyPart) :=
  wholeLogState Core absCore (keyParting (β := β))

theorem keyCut_unique [FlashVerify.Pilot.Ser β] (Core : TypeMap) [ProvableType Core]
    (absCore : Core (F P) → KeyPart) (x : (keyCutState (β := β) Core absCore).Cells (F P))
    (s t : Key.ChainState β)
    (hs : (keyCutState Core absCore).rel.Rel x s)
    (ht : (keyCutState Core absCore).rel.Rel x t) : s = t ∨ HashCollision :=
  (keyCutState Core absCore).rel.unique x s t hs ht

/-- The key file lays its pile inside the batching block. -/
def keyBlocks (keysOf : β → List (List OnBytes.Lkp.Keys)) (one : OneTime)
    (pieces : Key.Pieces) (sent : Nat) (sendW : Block (Key.ChainState β) Cl) :
    List (Block (Key.ChainState β) Cl) :=
  [Key.batchTableRows keysOf one pieces sent, sendW]

def keySeq (ft : Nat) (keysOf : β → List (List OnBytes.Lkp.Keys)) (one : OneTime)
    (pieces : Key.Pieces) (sent : Nat) (sendW : Block (Key.ChainState β) Cl) : SeqSpec :=
  blocksSeq ft (keyBlocks keysOf one pieces sent sendW)

theorem keySeq_len (ft : Nat) (keysOf : β → List (List OnBytes.Lkp.Keys)) (one : OneTime)
    (pieces : Key.Pieces) (sent : Nat) (sendW : Block (Key.ChainState β) Cl) :
    (keySeq ft keysOf one pieces sent sendW).len = 2 := rfl

theorem keySeq_batch (ft : Nat) (keysOf : β → List (List OnBytes.Lkp.Keys)) (one : OneTime)
    (pieces : Key.Pieces) (sent : Nat) (sendW : Block (Key.ChainState β) Cl)
    (s : Key.ChainState β) (w : BWit) :
    (keySeq ft keysOf one pieces sent sendW).step 0 s w =
      blockStep ft (Key.batchTableRows (Cl := Cl) keysOf one pieces sent) s w := rfl

theorem keySeq_send (ft : Nat) (keysOf : β → List (List OnBytes.Lkp.Keys)) (one : OneTime)
    (pieces : Key.Pieces) (sent : Nat) (sendW : Block (Key.ChainState β) Cl)
    (s : Key.ChainState β) (w : BWit) :
    (keySeq ft keysOf one pieces sent sendW).step 1 s w = blockStep ft sendW s w := rfl

def keyCuts (ft : Nat) (keysOf : β → List (List OnBytes.Lkp.Keys)) (one : OneTime)
    (pieces : Key.Pieces) (sent : Nat) (sendW : Block (Key.ChainState β) Cl) :
    Cuts (keySeq ft keysOf one pieces sent sendW) 1 where
  pos k := if k = 0 then 0 else 2
  zero := rfl
  last := by simp [keySeq_len]
  mono i _ := by split_ifs <;> omega

/-- The send-W parameter must be the actual upstream block, including `rowsB`. -/
def KeySendW (one : OneTime) (pieces : Key.Pieces) (sent : Nat)
    (groups : List (List Nat)) (b : Block (Key.ChainState β) Cl) : Prop :=
  Key.sendW one pieces sent groups = some b

theorem keySeq_chain (ft : Nat) (keysOf : β → List (List OnBytes.Lkp.Keys)) (one : OneTime)
    (pieces : Key.Pieces) (sent : Nat) (sendW : Block (Key.ChainState β) Cl)
    {s t : Key.ChainState β} (h : (keySeq ft keysOf one pieces sent sendW).Runs s t) :
    ∃ ws : List BWit, ws.length = 2 ∧
      chainAt "K13 key" ft (keyBlocks keysOf one pieces sent sendW) s (viewOf ws) = .ok t :=
  chainAt_of_runs "K13 key" ft (by simp [keyBlocks]) h

end Sequences

end FlashVerify.Lane.Batch.K13Seq


