import FlashVerify.Lane.Head.K11WireLink

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11-W (4): `TapeLink` discharged; K11's soundness with `Rounds` and `TapeLink` built

* `tlC mp`: the link row on the reader cells (`RdC mp`) and the transcript cells (`TrC`): `ElL` for
  mu, each plain round's two coefficients, the closing coefficient and the end value; `ExtEq` for
  eps, each challenge and beta. Its spec is `TSpec` (`tlSoundness`).
* `tapeW : TapeLink mp (wired lab mp hlab)`: its `sound` is `tape_of` (rho is the batching round's
  drawn element).
* **`soundness_today_wired`**: `K11Merge.soundness_today_merge` at `RG := wired`, `TL := tapeW`.
  Premises left: `RecOpen`, `ADot`, `Lay`, `InvKept mp Inv` (and, outside this theorem, `ClaimLedger.PosSpecB` for
  the claim step), plus `lab < P` and the channel-name side conditions.
-/

namespace FlashVerify.Lane.Head.K11Wire

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.K11Chunk (Rounds rounds)
open FlashVerify.Lane.Head.K11Merge (TrC TlIn TapeLink RecOpen ADot Lay merge
  soundness_today_merge)
open FlashVerify.Lane.Head.HaLocal (RndC)
open Johnson.Desc.First.ForkMerge (HeadMergeP)
open VerifiableInference.Desc.First (S)
open OnBytes.Model (WsUnit)

/-! ## 1. The link row -/

section Link

variable (mp : HeadMergeP)

instance instInhPl {n : ℕ} : Inhabited (Var (PlIn n) (F P)) := ⟨varFromOffset (PlIn n) 0⟩

/-- The plain rounds' link inputs. -/
def plIns (p : Vector (Var (RCd (dP mp)) (F P)) mp.lay.lk)
    (rs : Vector (Var RndC (F P)) mp.lay.lk) :
    Vector (Var (PlIn (msgWords (dP mp))) (F P)) mp.lay.lk :=
  Vector.ofFn fun k => ⟨p[k.val].msg, el0 p[k.val].drawn.elems, rs[k.val]⟩

def tlMain (i : Var (TlIn (RdC mp) unit mp.lay.lk) (F P)) : Circuit (F P) Unit := do
  ElL _ 0 (hmE mp) ⟨i.rd.e.msg, i.tr.mu⟩
  ExtEq ⟨el0 i.rd.e.drawn.elems, i.tr.eps⟩
  Circuit.forEach (plIns mp i.rd.p i.tr.rs) fun x => PlainL _ (hmP mp) x
  ElL _ 0 (hmY mp) ⟨i.rd.y.msg, i.tr.sY⟩
  ExtEq ⟨el0 i.rd.y.drawn.elems, i.tr.beta⟩
  ElL _ 0 hmV ⟨i.rd.v.msg, i.tr.vEnd⟩

instance tlElaborated : ElaboratedCircuit (F P) (TlIn (RdC mp) unit mp.lay.lk) unit (tlMain mp) := by
  elaborate_circuit

/-- An honest prover's reader and transcript cells. -/
structure TPre (rd : RdC mp (F P)) (tr : TrC mp.lay.lk (F P)) : Prop where
  mu : ElPre _ 0 (hmE mp) rd.e.msg tr.mu
  eps : el0 rd.e.drawn.elems = tr.eps
  plain : ∀ k (hk : k < mp.lay.lk), PlPre (hmP mp) rd.p[k].msg (el0 rd.p[k].drawn.elems) tr.rs[k]
  sY : ElPre _ 0 (hmY mp) rd.y.msg tr.sY
  beta : el0 rd.y.drawn.elems = tr.beta
  vEnd : ElPre _ 0 hmV rd.v.msg tr.vEnd

theorem ev_el0 (env : Environment (F P)) (v : Vector (Ext (Expression (F P))) 1) :
    ProvableStruct.eval env (el0 v) = el0 (eval env v : Vector (Ext (F P)) 1) := by
  unfold el0
  rw [ev_getElem]

theorem tlSoundness :
    GeneralFormalCircuit.Soundness (Input := TlIn (RdC mp) unit mp.lay.lk) (Output := unit) (F P)
      (tlMain mp) (fun _ _ => True) (fun i _ _ => TSpec i.rd i.tr) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, tlMain, ElL, ExtEq, PlainL, plIns, Vector.getElem_ofFn, ev_el0,
    ev_getElem] at h_holds ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_holds
  exact ⟨h1, h2, fun k hk => h3 ⟨k, hk⟩, h4, h5, h6⟩

theorem tlCompleteness :
    GeneralFormalCircuit.Completeness (Input := TlIn (RdC mp) unit mp.lay.lk) (Output := unit) (F P)
      (tlMain mp) (fun i _ _ => TPre mp i.rd i.tr) (fun _ _ _ => True) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm] at h_assumptions
  simp only [circuit_norm, tlMain, ElL, ExtEq, PlainL, plIns, Vector.getElem_ofFn, ev_el0,
    ev_getElem] at h_env ⊢
  exact ⟨h_assumptions.mu, h_assumptions.eps, fun i => h_assumptions.plain i i.isLt,
    h_assumptions.sY, h_assumptions.beta, h_assumptions.vEnd⟩

/-- **The link row.** -/
def tlC : GeneralFormalCircuit (F P) (TlIn (RdC mp) unit mp.lay.lk) unit where
  main := tlMain mp
  elaborated := tlElaborated mp
  Spec i _ _ := TSpec i.rd i.tr
  ProverAssumptions i _ _ := TPre mp i.rd i.tr
  soundness := tlSoundness mp
  completeness := tlCompleteness mp

/-- **`TapeLink` for the wired rounds** (`TapeLink`'s `sound` is `tape_of`). -/
def tapeW (lab : ℕ) (hlab : lab < P) : TapeLink mp (wired lab mp hlab) where
  Ht := unit
  circuit := tlC mp
  assume _ _ := trivial
  sound i _ _ h := ⟨_, tape_of i.rd i.tr h⟩

end Link

/-! ## 2. K11's chunk with `Rounds` and `TapeLink` built -/

section Chunk

open FlashVerify.Pilot
open Air.Flat
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Head.K11Chunk (Cut SH step gadget cuts2 cuts2_pos cuts2_len kind rel sb InvKept)
open Air.Flat.WitnessGeneration (Cell)

variable {lab ft : ℕ} {mp : HeadMergeP} {u : WsUnit} [NeZero mp.lay.lk]

/-- **K11's chunk today, with `Rounds` and `TapeLink` built** (`wired`, `tapeW`): for the record
premises `RecOpen`, `ADot`, `Lay`, every ensemble with the kind's verifier gives `ChunkSpecR` for
K11's chunk (`K11Merge.soundness_today_merge` at `RG := wired`, `TL := tapeW`). -/
theorem soundness_today_wired (hlab : lab < P) (R : ℕ) (Inv : S → Prop)
    (RO : RecOpen stateHashI mp u) (AD : ADot stateHashI mp u)
    (LY : Lay stateHashI mp) (hI : InvKept mp Inv)
    (h2 : 2 ≤ ProvableType.size (Cut R)) (hL : 8 * (ProvableType.size (Cut R) + 2) < 2 ^ 64)
    {nP nO : ℕ} (Start Finish : PubIn nP nO (F P) → Cut R (F P) → Prop)
    (hfin : (1 : Fin 2).val + 1 = 2 → ∀ pub x, Finish pub x) (name : String)
    (hstepN : ∀ ch ∈ (step R (wired lab mp hlab) (merge (tapeW mp lab hlab) RO AD LY)).channelsWithGuarantees ++
      (step R (wired lab mp hlab) (merge (tapeW mp lab hlab) RO AD LY)).channelsWithRequirements,
      ch.name ≠ name)
    (hG : ∀ ch ∈ (gadget R h2 hL).circuit.channelsWithGuarantees ++
      (gadget R h2 hL).circuit.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg (Cut R)) (F P) →
      SH (wired lab mp hlab).Hr (merge (tapeW mp lab hlab) RO AD LY).Hm (Cell (F P)))
    (entryHint : Var (Msg (Cut R)) (F P) → Cut R (Cell (F P)))
    (stepPad : StepIn (Cut R) (SH (wired lab mp hlab).Hr (merge (tapeW mp lab hlab) RO AD LY).Hm) (F P))
    (entryPad : EnIn (Cut R) (F P))
    (exitPad : ExIn (Cut R) unit (F P)) {balance : Balance (F P)}
    (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kind R Inv (wired lab mp hlab) (merge (tapeW mp lab hlab) RO AD LY)
      stateHashI_inStatement hI rfl (gadget R h2 hL)
      (cuts2 (lab := lab) (ft := ft) (mp := mp)) 1 (by decide)
      (cuts2_pos (lab := lab) (ft := ft) (mp := mp)) (cuts2_len (lab := lab) (ft := ft) (mp := mp))
      Start Finish hfin name hstepN hG stepHint entryHint stepPad entryPad exitPad).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (rel R Inv stateHashI stateHashI_inStatement)
        (cuts2 (lab := lab) (ft := ft) (mp := mp)) (sb R) Start Finish 1) :=
  soundness_today_merge R Inv (wired lab mp hlab) (tapeW mp lab hlab) RO AD LY hI h2 hL Start Finish hfin
    name hstepN hG stepHint entryHint stepPad entryPad exitPad ens hv hA

end Chunk

end FlashVerify.Lane.Head.K11Wire
