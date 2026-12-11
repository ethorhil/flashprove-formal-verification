import FlashVerify.Lane.Layers.K4ChunkSeq
import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Pilot.K7
import FlashVerify.Narrow.Vertex
import FlashVerify.Transcript.Draws
import FlashVerify.Pilot.RoundFactD

/-!
# K4-C: one K4 "PSC round" as a step row, and the chunk kind (G2)

One step row = one round of a run of K4's "PSC round" rounds (`k4Q`, `w = 1` position per step,
`n` steps; the chunk cap `n` is a parameter). The row:
* pulls the round fact on `round:<e.name>` (kind `elems`, no work, `Kb` blocks) at the carried chain
  value, counter `r0 + k - 1` (the step's own counter cell `k`, so one table serves every round);
* reads the message's two elements (`ElemW`, as K3's chunk row: the words are `Ok`, below `P`);
* runs the shared round gadget `Round.PscRound 2 f` with the weight's moments as cells (equality at
  the point's head `zs[0]`: `1, z, z`, fixed coefficient 0; plain: `2, 1, 1`, fixed 1) and the drawn
  element as the challenge;
* outputs the next chain value, the new claim, the point shifted by one, the challenge shifted in.

`step_ok`: the row's spec gives `ChunkVm.StepOK` (one position of `k4Q`). `kind`: the standard
many-row kind (`ChunkVm.Std.kind`), cut digests through a gadget `G : CutDigest.Gadget H` (the
hash a parameter, CS-0; `hH : H.hash = stateHash`).
-/

namespace FlashVerify.Lane.Layers.K4C

open OnBytes (E zeroE oneE addE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Transcript.Draws (DrawL DrawLSpec)
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK Kind)
open FlashVerify.Draw (P_eq)
open Air.Flat

/-! ## Three words to an element (K3's chunk row's `ElemW`, here so that this file does not
import the heavy `K3Chunk`) -/

namespace ElemW

/-- The three words are canonical and the cells are those words. -/
def Spec (msg : Vector (Word (F P)) 3) (x : Ext (F P)) : Prop :=
  (∀ j : Fin 3, msg[j].Ok ∧ msg[j].toU.toNat < P) ∧
    extWordsOf x = (msg[0].toU, msg[1].toU, msg[2].toU)

def Honest (msg : Vector (Word (F P)) 3) : Prop := ∀ j : Fin 3, msg[j].Ok ∧ msg[j].toU.toNat < P

def main (msg : Var (ProvableVector Word 3) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let _ ← DWord.circuit msg[0]
  let _ ← DWord.circuit msg[1]
  let _ ← DWord.circuit msg[2]
  let c0 ← DrawL msg[0]
  let c1 ← DrawL msg[1]
  let c2 ← DrawL msg[2]
  return ⟨c0, c1, c2⟩

instance elaborated : ElaboratedCircuit (F P) (ProvableVector Word 3) Ext main := by
  elaborate_circuit

theorem soundness : GeneralFormalCircuit.Soundness (Input := ProvableVector Word 3) (Output := Ext)
    (F P) main (fun _ _ => True) (fun m x _ => Spec m x) := by
  circuit_proof_start [main, DWord.circuit, DWord.Spec, DrawL, DrawLSpec]
  obtain ⟨⟨n0, p0⟩, ⟨n1, p1⟩, ⟨n2, p2⟩, q0, q1, q2⟩ := h_holds
  have e : ∀ j (hj : j < 3), ProvableStruct.eval env input_var[j] = input[j] := fun j hj => by
    rw [← h_input, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  rw [e 0 (by omega)] at p0 q0 ⊢
  rw [e 1 (by omega)] at p1 q1 ⊢
  rw [e 2 (by omega)] at p2 q2 ⊢
  have o0 : input[0].Ok := p0 ▸ (packV_ok n0).1
  have o1 : input[1].Ok := p1 ▸ (packV_ok n1).1
  have o2 : input[2].Ok := p2 ▸ (packV_ok n2).1
  obtain ⟨l0, v0⟩ := q0 o0
  obtain ⟨l1, v1⟩ := q1 o1
  obtain ⟨l2, v2⟩ := q2 o2
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    · exact ⟨o0, l0⟩
    · exact ⟨o1, l1⟩
    · exact ⟨o2, l2⟩
  · simp only [extWordsOf, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · apply UInt64.toNat_inj.mp; rw [K7.u64OfF_toNat]; exact v0
    · apply UInt64.toNat_inj.mp; rw [K7.u64OfF_toNat]; exact v1
    · apply UInt64.toNat_inj.mp; rw [K7.u64OfF_toNat]; exact v2

theorem completeness : GeneralFormalCircuit.Completeness (Input := ProvableVector Word 3)
    (Output := Ext) (F P) main (fun m _ _ => Honest m) (fun m x _ => Spec m x) := by
  circuit_proof_start [main, DWord.circuit, DWord.Spec, DrawL, DrawLSpec]
  obtain ⟨-, -, -, q0, q1, q2⟩ := h_env
  have e : ∀ j (hj : j < 3), ProvableStruct.eval env.toEnvironment input_var[j] = input[j] :=
    fun j hj => by rw [← h_input, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  rw [e 0 (by omega)] at q0 ⊢
  rw [e 1 (by omega)] at q1 ⊢
  rw [e 2 (by omega)] at q2 ⊢
  obtain ⟨o0, l0⟩ := h_assumptions 0
  obtain ⟨o1, l1⟩ := h_assumptions 1
  obtain ⟨o2, l2⟩ := h_assumptions 2
  have v0 := (q0 ⟨o0, l0⟩).2.2
  have v1 := (q1 ⟨o1, l1⟩).2.2
  have v2 := (q2 ⟨o2, l2⟩).2.2
  refine ⟨⟨o0, o1, o2, ⟨o0, l0⟩, ⟨o1, l1⟩, ⟨o2, l2⟩⟩, h_assumptions, ?_⟩
  simp only [extWordsOf, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp; rw [K7.u64OfF_toNat]; exact v0
  · apply UInt64.toNat_inj.mp; rw [K7.u64OfF_toNat]; exact v1
  · apply UInt64.toNat_inj.mp; rw [K7.u64OfF_toNat]; exact v2

def circuit : GeneralFormalCircuit (F P) (ProvableVector Word 3) Ext where
  main := main
  elaborated := elaborated
  Spec m x _ := Spec m x
  ProverAssumptions m _ _ := Honest m
  ProverSpec m x _ := Spec m x
  soundness := soundness
  completeness := completeness

/-- The element the words spell is the one upstream reads (`elems3`). -/
theorem ofTriple_eq {msg : Vector (Word (F P)) 3} {x : Ext (F P)} (h : Spec msg x) :
    OnBytes.E.ofTriple (msg[0].toU, msg[1].toU, msg[2].toU) = eOfExt x := by
  rw [← h.2]; rfl

end ElemW

/-! ## Values and evaluation helpers (before the section variables, so that no statement pulls
`hm`/`hE` in; lean-pitfalls "`by omega` in a statement") -/

/-- The fixed (not sent) coefficient of the weight: 0 for the equality weight, 1 for the plain. -/
def fx (atPt : Bool) : ℕ := if atPt then 0 else 1

theorem fx_le (atPt : Bool) : fx atPt ≤ 2 := by unfold fx; split <;> omega

theorem wOf_fixed (atPt : Bool) (z : E) : (wOf atPt z).fixed = fx atPt := by
  unfold wOf fx; split <;> rfl

/-- The weight's moments as cells. -/
def momOf {α : Type} [Zero α] [One α] [OfNat α 2] (atPt : Bool) (z : Ext α) : Vector (Ext α) 3 :=
  if atPt then #v[⟨1, 0, 0⟩, z, z] else #v[⟨2, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩]

theorem lt6a {k : ℕ} (hk : k < 2) : 3 * k < 6 := by omega
theorem lt6b {k : ℕ} (hk : k < 2) : 3 * k + 1 < 6 := by omega
theorem lt6c {k : ℕ} (hk : k < 2) : 3 * k + 2 < 6 := by omega

/-- Three of six words: element `k`. -/
def w3 {α : Type} (v : Vector α 6) (k : ℕ) (hk : k < 2) : Vector α 3 :=
  #v[v[3 * k]'(lt6a hk), v[3 * k + 1]'(lt6b hk), v[3 * k + 2]'(lt6c hk)]

theorem vec6_toList {α : Type} (v : Vector α 6) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_, _, _, _, _, _], _ => rfl

theorem vec2_toList {α : Type} (v : Vector α 2) : v.toList = [v[0], v[1]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_, _], _ => rfl

theorem vec1_toList {α : Type} {k : ℕ} (v : Vector α k) (hk : k = 1) (h0 : 0 < k) :
    v.toList = [v[0]'h0] := by
  subst hk
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_], _ => rfl

theorem elems3_six (a b c d f g : UInt64) :
    elems3 [a, b, c, d, f, g] = [OnBytes.E.ofTriple (a, b, c), OnBytes.E.ofTriple (d, f, g)] := rfl

theorem toE_one3 : toE (⟨1, 0, 0⟩ : Ext (F P)) = 1 := by
  apply Code.Cubic.ext <;> simp [toE]

theorem toE_two3 : toE (⟨2, 0, 0⟩ : Ext (F P)) = 1 + 1 := by
  apply Code.Cubic.ext <;> simp [toE] <;> norm_num

/-- The moment cells mean the weight's moments. -/
theorem toE_momOf (atPt : Bool) (z : Ext (F P)) :
    (momOf atPt z).toList.map toE = (wOf atPt (eOfExt z)).moment.map Round.tw := by
  cases atPt
  · show [toE ⟨2, 0, 0⟩, toE ⟨1, 0, 0⟩, toE ⟨1, 0, 0⟩] =
      [Round.tw (addE oneE oneE), Round.tw oneE, Round.tw oneE]
    rw [Round.tw_add, Round.tw_one, toE_one3, toE_two3]
  · show [toE ⟨1, 0, 0⟩, toE z, toE z] = [Round.tw oneE, Round.tw (eOfExt z), Round.tw (eOfExt z)]
    rw [Round.tw_one, Pilot.K3Cells.tw_eOfExt, toE_one3]

theorem eval_w3 (env : Environment (F P)) (v : ProvableVector Word 6 (Expression (F P))) (k : ℕ)
    (hk : k < 2) :
    eval env (w3 v k hk : ProvableVector Word 3 (Expression (F P))) =
      w3 (eval env v : ProvableVector Word 6 (F P)) k hk := by
  rw [eval_vector, eval_vector]
  simp [w3]

theorem eval_momOf (env : Environment (F P)) (atPt : Bool) (z : Var Ext (F P)) :
    eval env (momOf atPt z : ProvableVector Ext 3 (Expression (F P))) =
      momOf atPt (ProvableStruct.eval env z) := by
  rw [eval_vector]
  cases atPt
  · simp [momOf, circuit_norm, explicit_provable_type]
  · simp [momOf, circuit_norm, explicit_provable_type]

theorem eval_sent (env : Environment (F P)) (a b : Var Ext (F P)) :
    eval env (#v[a, b] : Var (ProvableVector Ext 2) (F P)) =
      #v[ProvableStruct.eval env a, ProvableStruct.eval env b] := by
  rw [eval_vector, ← ProvableStruct.eval_eq_eval, ← ProvableStruct.eval_eq_eval]
  first | rfl | simp | (apply Vector.ext; intro i hi; match i, hi with | 0, _ => rfl | 1, _ => rfl)

theorem eval_shiftZ {m : ℕ} (env : Environment (F P)) (z : Ext (Expression (F P)))
    (v : ProvableVector Ext m (Expression (F P))) :
    eval env (shiftZ m z v : ProvableVector Ext m (Expression (F P))) =
      shiftZ m (eval env z) (eval env v : ProvableVector Ext m (F P)) := by
  rw [eval_vector, eval_vector]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map, shiftZ, Vector.getElem_ofFn]
  split <;> rfl

/-! ## One round's arithmetic as a sub-circuit: two elements read, the round gadget -/

/-- The round's input: the running claim, the six message words, the point's head `z`, the
challenge. -/
structure RIn (F : Type) where
  claim : Ext F
  msg : Vector (Word F) 6
  z : Ext F
  r : Ext F
deriving ProvableStruct

namespace Rnd2

/-- Two elements the words spell, and the gadget's spec at the weight's moments. -/
def Spec (atPt : Bool) (i : RIn (F P)) (o : Ext (F P)) : Prop :=
  ∃ s0 s1 : Ext (F P),
    ElemW.Spec (w3 i.msg 0 (by norm_num)) s0 ∧ ElemW.Spec (w3 i.msg 1 (by norm_num)) s1 ∧
    Round.roundSpec 2 (fx atPt) ⟨i.claim, #v[s0, s1], momOf atPt i.z, i.r⟩ o

def Honest (i : RIn (F P)) : Prop :=
  ElemW.Honest (w3 i.msg 0 (by norm_num)) ∧ ElemW.Honest (w3 i.msg 1 (by norm_num))

def main (atPt : Bool) (i : Var RIn (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let s0 ← ElemW.circuit (w3 i.msg 0 (by norm_num))
  let s1 ← ElemW.circuit (w3 i.msg 1 (by norm_num))
  Round.PscRound 2 (fx atPt) (fx_le atPt) ⟨i.claim, #v[s0, s1], momOf atPt i.z, i.r⟩

set_option maxHeartbeats 4000000 in
instance elaborated (atPt : Bool) : ElaboratedCircuit (F P) RIn Ext (main atPt) := by
  elaborate_circuit

set_option maxHeartbeats 8000000 in
theorem soundness (atPt : Bool) : GeneralFormalCircuit.Soundness (Input := RIn) (Output := Ext)
    (F P) (main atPt) (fun _ _ => True) (fun i o _ => Spec atPt i o) := by
  circuit_proof_start [main, ElemW.circuit, Round.PscRound]
  obtain ⟨_, hmsg, hz, _⟩ := h_input
  obtain ⟨h0, h1, hP⟩ := h_holds
  rw [eval_w3, hmsg] at h0 h1
  refine ⟨_, _, h0, h1, ?_⟩
  rw [eval_momOf, eval_sent] at hP
  obtain ⟨z0, z1, z2⟩ := hz
  convert hP using 2
  all_goals first
    | rfl
    | (rw [eval_vector]; rfl)
    | (simp only [if_pos (show 0 < 3 by norm_num)]; rfl)
    | simp [circuit_norm, explicit_provable_type, z0, z1, z2]
    | (rw [eval_vector]; simp [circuit_norm, explicit_provable_type])
    | (rw [eval_vector]; ext i hi; simp [circuit_norm, explicit_provable_type]; omega)

set_option maxHeartbeats 8000000 in
theorem completeness (atPt : Bool) : GeneralFormalCircuit.Completeness (Input := RIn)
    (Output := Ext) (F P) (main atPt) (fun i _ _ => Honest i) (fun _ _ _ => True) := by
  circuit_proof_start [main, ElemW.circuit, Round.PscRound]
  obtain ⟨_, hmsg, _⟩ := h_input
  obtain ⟨a0, a1⟩ := h_assumptions
  simp only [eval_w3, hmsg]
  first
    | exact ⟨a0, a1⟩
    | exact ⟨a0, a1, trivial⟩
    | (refine ⟨a0, a1, ?_⟩; simp)
    | (simp only [and_true, true_and]; exact ⟨a0, a1⟩)

def circuit (atPt : Bool) : GeneralFormalCircuit (F P) RIn Ext where
  main := main atPt
  elaborated := elaborated atPt
  Spec i o _ := Spec atPt i o
  ProverAssumptions i _ _ := Honest i
  soundness := soundness atPt
  completeness := completeness atPt

end Rnd2

theorem ofTriple_w3 {msg : Vector (Word (F P)) 6} {k : ℕ} {hk : k < 2} {x : Ext (F P)}
    (h : ElemW.Spec (w3 msg k hk) x) :
    OnBytes.E.ofTriple ((msg[3 * k]'(lt6a hk)).toU, (msg[3 * k + 1]'(lt6b hk)).toU,
      (msg[3 * k + 2]'(lt6c hk)).toU) = eOfExt x :=
  ElemW.ofTriple_eq h

/-- **The new claim is upstream's**: `Rnd2`'s spec at cells that mean the claim, the message, the
point's head and the challenge gives `polyAt (w.complete sent claim) r` for `w = wOf atPt z`. -/
theorem claim_eq (atPt : Bool) (claim z r c' : Ext (F P)) (msg : Vector (Word (F P)) 6)
    (h : Rnd2.Spec atPt ⟨claim, msg, z, r⟩ c') :
    OnBytes.Psc.polyAt ((wOf atPt (eOfExt z)).complete (elems3 (msg.toList.map Word.toU))
      (eOfExt claim)) (OnBytes.E.ofTriple (extWordsOf r)) = eOfExt c' := by
  obtain ⟨s0, s1, hs0, hs1, hrs⟩ := h
  rw [vec6_toList]
  simp only [List.map_cons, List.map_nil]
  rw [elems3_six, (ofTriple_w3 hs0 : OnBytes.E.ofTriple (msg[0].toU, msg[1].toU, msg[2].toU) = _),
    (ofTriple_w3 hs1 : OnBytes.E.ofTriple (msg[3].toU, msg[4].toU, msg[5].toU) = _)]
  apply Pilot.K3Cells.eq_eOfExt (canonE_polyAt _ _)
  rw [← wOf_fixed atPt (eOfExt z)] at hrs
  refine (Round.round_spec_tie (wOf atPt _) (wOf_fixedInv atPt _) _ c' [eOfExt s0, eOfExt s1]
    (eOfExt claim) (OnBytes.E.ofTriple (extWordsOf r)) hrs ?_ ?_ ?_ ?_).symm
  · exact (Pilot.K3Cells.tw_eOfExt _).symm
  · exact (Pilot.K3Cells.tw_eOfExt r).symm
  · show [toE s0, toE s1] = [Round.tw (eOfExt s0), Round.tw (eOfExt s1)]
    rw [Pilot.K3Cells.tw_eOfExt, Pilot.K3Cells.tw_eOfExt]
  · exact toE_momOf atPt _

/-! ## The step row -/

/-- The step's own hint cells: the round's message words, nonce, next chain value and draws. -/
structure SH (e : Fmt.Entry) (F : Type) where
  msg : Vector (Word F) 6
  nonce : Word F
  nx : Vector (Word F) 4
  d : DrawnCells e false F
deriving ProvableStruct

abbrev KI (m : ℕ) (e : Fmt.Entry) := KX (K4Cut m) (SH e)

theorem pos1 {e : Fmt.Entry} (hE : e.drawE = 1) : 0 < e.drawE := by omega

theorem drawn_elems {e : Fmt.Entry} (hE : e.drawE = 1) (d : DrawnCells e false (F P)) :
    (drawnOf d).elems = [extWordsOf (d.elems[0]'(pos1 hE))] := by
  show d.elems.toList.map extWordsOf = _
  rw [vec1_toList d.elems hE (pos1 hE)]
  rfl

theorem rOf_val (r0 : ℕ) (k : F P) (hk1 : 1 ≤ k.val) (hr : r0 + k.val < P) :
    ((r0 : F P) + k - 1).val = r0 + (k.val - 1) := by
  have e : (r0 : F P) + k - 1 = ((r0 + (k.val - 1) : ℕ) : F P) := by
    rw [Nat.cast_add, Nat.cast_sub hk1, ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]

variable (lab r0 : ℕ) (e : Fmt.Entry) (Kb : ℕ) (atPt : Bool) (n m : ℕ) (hm : 0 < m)
  (hE : e.drawE = 1)

/-- The round counter of step `k` (`k ≥ 1`): chain round `r0 + k - 1`. -/
def rOf (k : Expression (F P)) : Expression (F P) := Expression.const (r0 : F P) + k - 1

/-- The zero element as cells. -/
def zeroX : Var Ext (F P) := ⟨0, 0, 0⟩

/-- The step's spec on values: the round fact, the round's arithmetic (`Rnd2`), the wiring. -/
def StepSpec (a : KI m e (F P)) (o : K4Cut m (F P)) : Prop :=
  RoundOK .elems 0 Kb (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx,
    a.h.d⟩ : RoundMsg 6 e false (F P)) ∧
  Rnd2.Spec atPt ⟨a.x.claim, a.h.msg, a.x.zs[0]'hm, a.h.d.elems[0]'(pos1 hE)⟩ o.claim ∧
    o.rho = a.h.nx ∧ o.zs = shiftZ m ⟨0, 0, 0⟩ a.x.zs ∧
    o.rs = shiftZ m (a.h.d.elems[0]'(pos1 hE)) a.x.rs

def stepMain (a : Var (KI m e) (F P)) : Circuit (F P) (Var (K4Cut m) (F P)) := do
  (roundChannel 6 e false .elems 0 Kb).pull
    ⟨Expression.const (lab : F P), rOf r0 a.k, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩
  let c ← Rnd2.circuit atPt ⟨a.x.claim, a.h.msg, a.x.zs[0]'hm, a.h.d.elems[0]'(pos1 hE)⟩
  return ⟨a.h.nx, c, shiftZ m zeroX a.x.zs, shiftZ m (a.h.d.elems[0]'(pos1 hE)) a.x.rs⟩

set_option maxHeartbeats 4000000 in
instance stepElaborated : ElaboratedCircuit (F P) (KI m e) (K4Cut m)
    (stepMain lab r0 e Kb atPt m hm hE) := by
  elaborate_circuit

/-- **One position of `k4Q` from the step row's facts**: the round fact at the carried chain value
(counter `r0 + k - 1`) and the round's arithmetic give the step from the state the input cells mean
to the state the output cells mean. -/
theorem segment_of_spec (hlab : lab < 2 ^ 48) (a : KI m e (F P)) (o : K4Cut m (F P))
    (hk1 : 1 ≤ a.k.val) (hr : r0 + a.k.val < P) (h : StepSpec lab r0 e Kb atPt m hm hE a o) :
    (k4Q lab r0 e Kb atPt n).Segment (a.k.val - 1) a.k.val (absP m a.x) (absP m o) := by
  obtain ⟨⟨blocks, hq, hd⟩, hrs, ho1, ho2, ho3⟩ := h
  dsimp only at hq hd
  rw [RoundFactD.lab_val lab hlab, rOf_val r0 a.k hk1 hr] at hq
  simp only [wordOf] at hq
  have hw : (a.h.msg.toList.map Word.toU).length = 6 := by simp
  have hstep : (k4Q lab r0 e Kb atPt n).step (a.k.val - 1) (absP m a.x)
      (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat) = some (absP m o) := by
    show (if (a.h.msg.toList.map Word.toU).length = 6 then
      match Fmt.Chain.queryW (m := Id) Fmt.formatHash
          ⟨lab, wordsBA (a.x.rho.toList.map Word.toU), r0 + (a.k.val - 1)⟩
          (wordsBA (a.h.msg.toList.map Word.toU)) .elems 0 a.h.nonce.toU.toNat Kb with
      | none => none
      | some (c, blocks) => roundStep atPt (absP m a.x) c (a.h.msg.toList.map Word.toU)
          (Fmt.drawRound .two e .elems (Fmt.rowOf blocks))
      else none) = _
    rw [if_pos hw]
    erw [hq]
    show roundStep atPt (absP m a.x) _ _ (Fmt.drawRound .two e .elems (Fmt.rowOf blocks)) = _
    rw [← hd]
    unfold roundStep
    rw [drawn_elems hE]
    show some _ = some _
    congr 1
    obtain ⟨orho, oc, ozs, ors⟩ := o
    simp only at ho1 ho2 ho3 hrs
    subst ho1 ho2 ho3
    simp only [absP]
    rw [headD_map m eOfExt zeroE a.x.zs hm, claim_eq atPt a.x.claim _ _ oc a.h.msg hrs,
      shiftZ_toList m eOfExt _ _ hm, shiftZ_toList m eOfExt _ _ hm, eOfExt_zero]
    rfl
  refine ⟨fun _ => (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat), ?_⟩
  rw [show a.k.val - (a.k.val - 1) = 1 by omega]
  show ((k4Q lab r0 e Kb atPt n).step (a.k.val - 1) (absP m a.x) _).bind (fun y => some y) = _
  rw [hstep]
  rfl

set_option maxHeartbeats 8000000 in
theorem stepSoundness :
    GeneralFormalCircuit.Soundness (Input := KI m e) (Output := K4Cut m) (F P)
    (stepMain lab r0 e Kb atPt m hm hE) (fun _ _ => True)
    (fun a o _ => StepSpec lab r0 e Kb atPt m hm hE a o) := by
  circuit_proof_start [stepMain, roundChannel, Rnd2.circuit, rOf]
  obtain ⟨_, ⟨_, _, hzs, hrs⟩, hmsg, _, _, hel, _⟩ := h_input
  obtain ⟨hR, hP⟩ := h_holds
  refine ⟨hR, ?_, rfl, ?_, ?_⟩
  · convert hP using 3
    · rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, hzs]
    · rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, hel]
  · dsimp only
    rw [eval_shiftZ, hzs]
    first | rfl | simp [zeroX, circuit_norm, explicit_provable_type]
  · dsimp only
    rw [eval_shiftZ, getElem_eval_vector, hel, hrs]

/-- The honest prover's step: the round fact is true, the message's words are canonical. -/
def StepHonest (a : KI m e (F P)) : Prop :=
  RoundOK .elems 0 Kb (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx,
    a.h.d⟩ : RoundMsg 6 e false (F P)) ∧
  Rnd2.Honest ⟨a.x.claim, a.h.msg, a.x.zs[0]'hm, a.h.d.elems[0]'(pos1 hE)⟩

set_option maxHeartbeats 8000000 in
theorem stepCompleteness : GeneralFormalCircuit.Completeness (Input := KI m e)
    (Output := K4Cut m) (F P) (stepMain lab r0 e Kb atPt m hm hE)
    (fun a _ _ => StepHonest lab r0 e Kb m hm hE a) (fun _ _ _ => True) := by
  circuit_proof_start [stepMain, roundChannel, Rnd2.circuit, rOf]
  obtain ⟨_, _, hmsg, _, _, hel, _⟩ := h_input
  obtain ⟨hR, hH⟩ := h_assumptions
  refine ⟨hR, ?_⟩
  first
    | exact hH
    | (simp only [Rnd2.Honest] at hH ⊢; simp only [eval_w3, hmsg] at *; exact hH)
    | (convert hH using 2 <;> simp [circuit_norm, hmsg, hel, getElem_eval_vector])

/-- **The K4 PSC-round step** as a general circuit. -/
def step : GeneralFormalCircuit (F P) (KI m e) (K4Cut m) where
  main := stepMain lab r0 e Kb atPt m hm hE
  elaborated := stepElaborated lab r0 e Kb atPt m hm hE
  Spec a o _ := StepSpec lab r0 e Kb atPt m hm hE a o
  ProverAssumptions a _ _ := StepHonest lab r0 e Kb m hm hE a
  soundness := stepSoundness lab r0 e Kb atPt m hm hE
  completeness := stepCompleteness lab r0 e Kb atPt m hm hE

/-- **The step's duty** (`ChunkVm.StepOK` for chunk 0 of `cuts4`, `n` steps of one position). -/
theorem step_ok (hlab : lab < 2 ^ 48) (hr : r0 + n < P) :
    ∀ a o d, (step lab r0 e Kb atPt m hm hE).Spec a o d →
      StepOK (cuts4 lab r0 e Kb atPt n) (0 : Fin 1) (R4 m).toR.Rel 1 n a.k.val a.x o := by
  intro a o d h hk1 hk2 s hs
  left
  refine ⟨_, rfl, ?_⟩
  rw [hs]
  show (k4Q lab r0 e Kb atPt n).Segment (n * 0 + (a.k.val - 1) * 1) (n * 0 + a.k.val * 1) _ _
  rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.mul_one, Nat.mul_one]
  exact segment_of_spec lab r0 e Kb atPt n m hm hE hlab a o hk1 (by omega) h

end FlashVerify.Lane.Layers.K4C
