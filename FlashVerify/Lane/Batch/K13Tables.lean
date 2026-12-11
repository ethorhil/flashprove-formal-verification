import FlashVerify.Lane.Batch.K13Batt
import Clean.Air.FlatComponent

/-!
# K13 arithmetic side-table components

Demand tables for the pile-row arithmetic, the degree-two sumcheck round, and
the hiding walk. Each push is proved against its arithmetic spec. The hiding
walk's terminal row is different from an interior row: it contributes
`[1,g,g²]`, rather than two entries. Consumers still have to chain the table
messages and bind the pile/round values to the authenticated readers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13Tables

open FlashVerify.E3
open FlashVerify.Lane.Batch.K13Batt
open Air.Flat

structure HideIn (F : Type) where
  later : Ext F
  g : Ext F
deriving ProvableStruct

structure HideOut (F : Type) where
  first : Ext F
  second : Ext F
deriving ProvableStruct

def hideMain (x : Var HideIn (F P)) : Circuit (F P) (Var HideOut (F P)) := do
  let a ← E3.Mul ⟨x.later, x.g⟩
  let b ← E3.Mul ⟨a, x.g⟩
  return ⟨a, b⟩

instance hideElaborated : ElaboratedCircuit (F P) HideIn HideOut hideMain := by
  elaborate_circuit

def HideSpec (x : HideIn (F P)) (o : HideOut (F P)) : Prop :=
  toE o.first = toE x.later * toE x.g ∧
  toE o.second = toE x.later * toE x.g * toE x.g

theorem hide_soundness : Soundness (F P) hideMain (fun _ => True) HideSpec := by
  circuit_proof_start [hideMain, E3.Mul, E3.mulSpec]
  exact ⟨h_holds.1, by rw [h_holds.2, h_holds.1]⟩

theorem hide_completeness : Completeness (F P) hideMain (fun _ => True) := by
  circuit_proof_start [hideMain, E3.Mul]

def HideStep : FormalCircuit (F P) HideIn HideOut where
  main := hideMain
  Spec := HideSpec
  soundness := hide_soundness
  completeness := hide_completeness

theorem hide_length (x : Var HideIn (F P)) (i : Nat) : (hideMain x).localLength i = 6 := by
  simp [hideMain, E3.Mul, circuit_norm]

theorem hide_interior {x : HideIn (F P)} {o : HideOut (F P)} (h : HideSpec x o)
    (g' : Cb.Gl.E) (gs : List Cb.Gl.E) (hl : toE x.later = (hideM (g' :: gs)).2) :
    hideM (toE x.g :: g' :: gs) =
      ([toE o.first, toE o.second] ++ (hideM (g' :: gs)).1, toE o.first) := by
  rw [hideM_cons, h.1, h.2, hl]

theorem hide_terminal {x : HideIn (F P)} {o : HideOut (F P)}
    (h : HideSpec x o) (hl : toE x.later = 1) :
    hideM [toE x.g] = ([1, toE o.first, toE o.second], toE o.first) := by
  simp only [hideM, h.1, h.2, hl, one_mul]

structure PscIn (F : Type) where
  claim : Ext F
  sent : Vector (Ext F) 2
  r : Ext F
deriving ProvableStruct

def pscMain (x : Var PscIn (F P)) : Circuit (F P) (Var Ext (F P)) := do
  FlashVerify.Round.PscRound 2 1 (by decide)
    ⟨x.claim, x.sent, #v[⟨2, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩], x.r⟩

instance pscElaborated : ElaboratedCircuit (F P) PscIn Ext pscMain := by
  elaborate_circuit

def PscSpec (x : PscIn (F P)) (o : Ext (F P)) : Prop :=
  toE o = roundP (x.sent.toList.map toE) (toE x.claim) (toE x.r)

theorem psc_soundness : Soundness (F P) pscMain (fun _ => True) PscSpec := by
  circuit_proof_start [pscMain, FlashVerify.Round.PscRound]
  have h1 : toE (⟨1, 0, 0⟩ : Ext (F P)) = 1 := by
    apply Code.Cubic.ext <;> simp [toE]
  have h2 : toE (⟨2, 0, 0⟩ : Ext (F P)) = 1 + 1 := by
    apply Code.Cubic.ext <;>
      simp only [toE, Code.Cubic.add_c0, Code.Cubic.add_c1, Code.Cubic.add_c2,
        Code.Cubic.one_c0, Code.Cubic.one_c1, Code.Cubic.one_c2] <;> norm_num
  have ht := roundP_of_spec _ _ h_holds (by
    simp [eval_vector, circuit_norm, explicit_provable_type, h1, h2])
  simpa [PscSpec, circuit_norm, explicit_provable_type] using ht

theorem psc_completeness : Completeness (F P) pscMain (fun _ => True) := by
  circuit_proof_start [pscMain, FlashVerify.Round.PscRound]

def PscStep : FormalCircuit (F P) PscIn Ext where
  main := pscMain
  Spec := PscSpec
  soundness := psc_soundness
  completeness := psc_completeness

theorem psc_length (x : Var PscIn (F P)) (i : Nat) : (pscMain x).localLength i = 12 := by
  simpa only [pscMain, circuit_norm] using
    FlashVerify.Round.round_localLength 2 1 (by decide)
      ⟨x.claim, x.sent, #v[⟨2, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩], x.r⟩

/-! The same table construction for each arithmetic circuit. No theorem about
upstream acceptance is an argument to this construction. -/

abbrev CalcRow (I : TypeMap) := ProvablePair I field

variable {I O : TypeMap} [ProvableType I] [ProvableType O]

def channel (name : String) (f : FormalCircuit (F P) I O) :
    Channel (F P) (ProvablePair I O) where
  name := name
  Guarantees m _ := f.Spec m.1 m.2

def tableMain (name : String) (f : FormalCircuit (F P) I O)
    (x : Var (CalcRow I) (F P)) : Circuit (F P) Unit := do
  let out ← f x.1
  (channel name f).emit x.2 (x.1, out)

instance tableElaborated (name : String) (f : FormalCircuit (F P) I O) :
    ElaboratedCircuit (F P) (CalcRow I) unit (tableMain name f) := by
  elaborate_circuit

def table (name : String) (f : FormalCircuit (F P) I O)
    (hA : ∀ x, f.Assumptions x) : GeneralFormalCircuit (F P) (CalcRow I) unit where
  name := name
  main := tableMain name f
  elaborated := tableElaborated name f
  Spec _ _ _ := True
  channelsWithRequirements := f.channelsWithRequirements ++ [(channel name f).toRaw]
  soundness := by
    circuit_proof_start [tableMain, channel]
    exact ⟨Or.inr (hA _), fun _ => h_holds (hA _)⟩
  completeness := by
    circuit_proof_start [tableMain, channel]
    exact hA _

def component (name : String) (f : FormalCircuit (F P) I O) (hA : ∀ x, f.Assumptions x) :
    Component (F P) where
  circuit := table name f hA
  generation := .demand {
    trigger := .pull
    channel := channel name f
    input msg := pure ⟨msg.1, .multiplicity⟩ }

def pileComponent (k : Nat) [NeZero k] : Component (F P) :=
  component "k13.pile-row" (RowStep k) (fun _ => trivial)

def pscComponent : Component (F P) :=
  component "k13.psc-round" PscStep (fun _ => trivial)

def hideComponent : Component (F P) :=
  component "k13.hiding-walk" HideStep (fun _ => trivial)

end FlashVerify.Lane.Batch.K13Tables
