import FlashVerify.Lane.Layers.HA.LogWrite
import FlashVerify.Lane.Layers.K5Seat

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G13: the heard values into the log, and `lay`

**MS-1 r2 (write-only ledger) applies here as well:** there is no heard table that later rows pull.
The values the heard record keeps (each sum's `T`, `eps`, challenges and last claim, the batch
elements, the points) are written once, in round order, so they are logged like the slot writes:
absorbed into the same running handle (the pilot's `K3Log` stream mixes writes and challenges the
same way), as the pilot's `Ev.chal v` codes (**5 cells**: tags `1, 0`, then `v`). A value a later
row of the same chunk needs rides in `C`.

* **`LogStep t nw nc`** (`10 ≤ t + 8 nw + 5 nc`): one `LogTable.Pull` absorbing `nw` slot writes
  (G1's cells) then `nc` heard values: the one log update a step row makes. `nw = 0` is the pure
  heard write. `Spec`: `LogAppend.Spec` of the handle and `evF ws ++ evH vs`. Sound with no
  assumption. (`t + 8 nw + 5 nc < 10` steps use the tail form, as `LogWriteTail`.)
* Spec side:
  - `evH_enc`: cells meaning values `us` are the codes of `us.map Ev.chal`;
    `step_enc`: a step's cells are the codes of `ws.map evOfW ++ us.map Ev.chal`;
  - `chalsOf`: the heard values read back off the events (`chalsOf_step`), as `writesOf` the
    writes; so the log (with the plan) determines every value field of the heard record;
  - **lay** (`heardOf_fields`, `laid_fields`): K5's `lay` is state assembly: `K5Seat.laid` puts the
    record and the ledger in the arm, nothing computed; a sum's record (`K3Tie.heardOf`) is the plan
    fields (`start`, `first`, `vars`, `sEnd`) and the four value fields `target`, `eps`, `claim`,
    `r`. No gadget cells.
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3 (Ext toE)
open FlashVerify.Narrow (Word)
open FlashVerify.Draw (P P_eq)
open FlashVerify.Pilot
open FlashVerify.Pilot.LogAppend (Out cat)
open FlashVerify.Round (tw)
open FlashVerify.Pilot.K3Log (Ev evOfW writesOf writesOf_map writesOf_append)
open FlashVerify.Pilot.K3Tie (W)

/-! ## 1. Cells -/

/-- A heard value's 5 log cells (as expressions): tags 1, 0, then the value. -/
def hV (x : Var Ext (F P)) : Vector (Expression (F P)) 5 := #v[1, 0, x.c0, x.c1, x.c2]

def hF (x : Ext (F P)) : Vector (F P) 5 := #v[1, 0, x.c0, x.c1, x.c2]

def evHV {m : ℕ} (vs : Vector (Var Ext (F P)) m) : Vector (Expression (F P)) (m * 5) := (vs.map hV).flatten

def evH {m : ℕ} (vs : Vector (Ext (F P)) m) : Vector (F P) (m * 5) := (vs.map hF).flatten

theorem eval_hV (env : Environment (F P)) (x : Var Ext (F P)) :
    (hV x).map (Expression.eval env) = hF (ProvableStruct.eval env x) := by
  simp [hV, hF, circuit_norm, explicit_provable_type]

theorem eval_evHV {m : ℕ} (env : Environment (F P)) (vs : Vector (Var Ext (F P)) m) :
    (evHV vs).map (Expression.eval env) = evH (vs.map (ProvableStruct.eval env)) := by
  unfold evHV evH
  rw [Vector.map_flatten, Vector.map_map, Vector.map_map]
  congr 1
  apply Vector.map_congr_left
  intro x _
  exact eval_hV env x

theorem eval_vs {m : ℕ} (env : Environment (F P)) (vs : Var (ProvableVector Ext m) (F P)) :
    (eval env vs : Vector (Ext (F P)) m) = vs.map (ProvableStruct.eval env) := by
  rw [eval_vector]
  congr 1
  funext x
  exact ProvableStruct.eval_eq_eval env x

/-! ## 2. The step's log update -/

/-- The input: the handle, the writes, the heard values, the claimed new handle (a hint). -/
structure SIn (nw nc : ℕ) (F : Type) where
  h : Out F
  ws : Vector (WCell F) nw
  vs : Vector (Ext F) nc
  o : Out F
deriving ProvableStruct

variable (t nw nc : ℕ)

/-- **What the step's update leaves**: the handle with the writes' cells, then the values' cells. -/
def StepSpec (i : SIn nw nc (F P)) (o : Out (F P)) : Prop :=
  LogAppend.Spec t ⟨i.h.dig, i.h.tl, evF i.ws ++ evH i.vs⟩ o

namespace LogStep

def main (x : Var (SIn nw nc) (F P)) : Circuit (F P) (Var Out (F P)) :=
  LogTable.Pull.circuit t (nw * 8 + nc * 5) ⟨⟨x.h.dig, x.h.tl, evV x.ws ++ evHV x.vs⟩, x.o⟩

instance elaborated : ElaboratedCircuit (F P) (SIn nw nc) Out (main t nw nc) := by
  elaborate_circuit

theorem eval_ev (env : Environment (F P)) (ws : Vector (Var WCell (F P)) nw)
    (vs : Vector (Var Ext (F P)) nc) :
    Vector.map (Expression.eval env) (evV ws ++ evHV vs) =
      evF (ws.map (ProvableStruct.eval env)) ++ evH (vs.map (ProvableStruct.eval env)) := by
  rw [Vector.map_append, eval_evV, eval_evHV]

theorem soundness : GeneralFormalCircuit.Soundness (Input := SIn nw nc) (Output := Out) (F P)
    (main t nw nc) (fun _ _ => True) (fun i o _ => StepSpec t nw nc i o) := by
  circuit_proof_start [main, LogTable.Pull.circuit, LogTable.Pull.main, LogTable.logChannel]
  obtain ⟨⟨hd, htl⟩, hws, hvs, ⟨hod, hotl⟩⟩ := h_input
  have e : Vector.map (Expression.eval env) (evV input_var_ws ++ evHV input_var_vs) =
      evF input_ws ++ evH input_vs := by
    rw [eval_ev, ← hws, ← hvs, eval_ws, eval_vs]
  simp only [e] at h_holds
  exact h_holds

theorem completeness : GeneralFormalCircuit.Completeness (Input := SIn nw nc) (Output := Out) (F P)
    (main t nw nc) (fun i _ _ => StepSpec t nw nc i i.o) (fun i o _ => StepSpec t nw nc i o) := by
  circuit_proof_start [main, LogTable.Pull.circuit, LogTable.Pull.main, LogTable.logChannel]
  obtain ⟨⟨hd, htl⟩, hws, hvs, ⟨hod, hotl⟩⟩ := h_input
  have e : Vector.map (Expression.eval env.toEnvironment) (evV input_var_ws ++ evHV input_var_vs) =
      evF input_ws ++ evH input_vs := by
    rw [eval_ev, ← hws, ← hvs, eval_ws, eval_vs]
  simp only [e]
  exact ⟨h_assumptions, h_assumptions⟩

end LogStep

/-- **G13 `LogStep t nw nc`**: a step's one log update, `nw` slot writes then `nc` heard values
(`8 nw + 5 nc` cells; one `LogTable.Pull`, for `10 ≤ t + 8 nw + 5 nc`). -/
def LogStep : GeneralFormalCircuit (F P) (SIn nw nc) Out where
  main := LogStep.main t nw nc
  elaborated := LogStep.elaborated t nw nc
  Spec i o _ := StepSpec t nw nc i o
  ProverAssumptions i _ _ := StepSpec t nw nc i i.o
  ProverSpec i o _ := StepSpec t nw nc i o
  soundness := LogStep.soundness t nw nc
  completeness := LogStep.completeness t nw nc

/-! ## 3. Spec side: codes and read-back -/

variable {t nw nc}

theorem hF_enc (x : Ext (F P)) (u : OnBytes.E) (h : toE x = tw u) :
    (hF x).toList = (Ser.enc (Ev.chal u)).map (fun (n : ℕ) => (n : F P)) := by
  rw [K3Cells.chal_cellsP h]
  rfl

theorem evH_toList {m : ℕ} (vs : Vector (Ext (F P)) m) :
    (evH vs).toList = vs.toList.flatMap fun x => (hF x).toList := by
  rw [evH, toList_flat, Vector.toList_map, List.map_map, List.flatMap]
  rfl

/-- **The heard values' cells are the events' codes.** -/
theorem evH_enc {m : ℕ} (vs : Vector (Ext (F P)) m) (us : List OnBytes.E)
    (h : List.Forall₂ (fun x u => toE x = tw u) vs.toList us) :
    (evH vs).toList = ((us.map Ev.chal).flatMap Ser.enc).map (fun (n : ℕ) => (n : F P)) := by
  rw [evH_toList]
  generalize vs.toList = l at h
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, List.map_append, hF_enc _ _ hm, ih]

/-- **A step's cells are the codes of its events**: the writes, then the heard values. -/
theorem step_enc (ws : Vector (WCell (F P)) nw) (vs : Vector (Ext (F P)) nc) (us : List W)
    (es : List OnBytes.E) (hw : List.Forall₂ Means ws.toList us)
    (hv : List.Forall₂ (fun x u => toE x = tw u) vs.toList es) :
    (evF ws ++ evH vs).toList =
      ((us.map evOfW ++ es.map Ev.chal).flatMap Ser.enc).map (fun (n : ℕ) => (n : F P)) := by
  rw [Vector.toList_append, evF_enc ws us hw, evH_enc vs es hv, List.flatMap_append, List.map_append]

/-- The heard values in the log, in order. -/
def chalsOf : List Ev → List OnBytes.E
  | [] => []
  | .chal r :: l => r :: chalsOf l
  | _ :: l => chalsOf l

theorem chalsOf_append (a b : List Ev) : chalsOf (a ++ b) = chalsOf a ++ chalsOf b := by
  induction a with
  | nil => rfl
  | cons e a ih => cases e <;> simp [chalsOf, ih]

theorem chalsOf_writes (us : List W) : chalsOf (us.map evOfW) = [] := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [chalsOf, evOfW, ih]

theorem chalsOf_chals (es : List OnBytes.E) : chalsOf (es.map Ev.chal) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [chalsOf, ih]

theorem writesOf_chals (es : List OnBytes.E) : writesOf (es.map Ev.chal) = [] := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [writesOf, ih]

/-- **Read-back**: a step's events give back its writes and its heard values. -/
theorem step_readback (us : List W) (es : List OnBytes.E) :
    writesOf (us.map evOfW ++ es.map Ev.chal) = us ∧ chalsOf (us.map evOfW ++ es.map Ev.chal) = es := by
  rw [writesOf_append, chalsOf_append, writesOf_map, writesOf_chals, chalsOf_writes, chalsOf_chals]
  simp

/-! ## 4. `lay`: state assembly -/

open VerifiableInference.Desc.Part.MaskedSum (Heard Call Read after ownSlots)
open OnBytes.Model (Aff Fork)

/-- **A sum's record is its plan fields and four value fields**: `heardOf` is the start form, the
first slot, the variables and `sEnd` (plan) with `target`, `eps`, the last claim and the challenges
(the logged values). -/
theorem heardOf_fields (C : Aff) (k : Call) (F : Fork) (T : OnBytes.E) (R : Read) :
    FlashVerify.Pilot.K3Tie.heardOf C k F T R =
      { start := C, target := T, eps := R.eps,
        claim := after k.all R.rounds (OnBytes.addE R.mu (OnBytes.mulE R.eps T)),
        first := F.next, vars := k.all, r := R.rounds.map (·.2),
        sEnd := F.next + ownSlots k.all } := rfl

open VerifiableInference.Desc.First (S AttOwn) in
/-- **K5's `lay` computes nothing**: the laid state is the arm with the ledger and the record put in. -/
theorem laid_fields (s : S) (a : AttOwn) (h : _) (G : Fork) :
    FlashVerify.Lane.Layers.K5.laid s a h G =
      { s with rowsOwed := none, here := .att { a with F := G, heard5 := some h } } := rfl

end FlashVerify.Lane.Layers.HA
