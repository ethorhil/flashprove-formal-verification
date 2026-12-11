import FlashVerify.Lane.Layers.K5RunSeq
import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Pilot.K7
import FlashVerify.Narrow.Vertex
import FlashVerify.Transcript.Draws
import FlashVerify.Pilot.RoundFactD

/-!
# K5-C: one K5 "PSC round" as a step row (G2)

One step row = one round of a run of K5's "PSC round" rounds (`k5Q`, `w = 1` position per step,
`n` steps; the chunk cap `n` is a parameter). The row:
* pulls the round fact on `round:<e.name>` (kind `elems`, no work, `Kb` blocks) at the carried chain
  value, counter `r0 + k - 1` (the step's own counter cell `k`, so one table serves every round);
* runs `Rnd3`: reads the message's three elements (`ElemW`: the words are `Ok`, below `P`), then
  the shared round gadget `Round.PscRound 3 1` with the plain weight's moments `2, 1, 1, 1` as cells
  (K3's `momOf (.plain 4) 4`, fixed coefficient 1) and the drawn element as the challenge;
* outputs the next chain value, the new claim, the challenge shifted in.

`claim_eq` ties the gadget to upstream's round (`MaskedSum.valueAt (complete (.plain 4) …)`,
through `K3.masked_round`); `segment_of_spec`, `step_ok`: the row's spec gives `ChunkVm.StepOK`.
The same layout as K4-C's step (`K4ChunkStep`), at three sent elements.
-/

namespace FlashVerify.Lane.Layers.K5C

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
open VerifiableInference.Desc.Part.MaskedSum (Var complete valueAt)
open Air.Flat

/-! ## Three words to an element (K3's chunk row's `ElemW`, without importing `K3Chunk`) -/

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

/-! ## Values and evaluation helpers (before the section variables: their statements must not
pull `hm`/`hE` in, lean-pitfalls "`by omega` in a statement") -/

/-- The plain weight's moments as cells: `2, 1, 1, 1` (K3's `momOf (.plain 4) 4`). -/
def momP {α : Type} [Zero α] [One α] [OfNat α 2] : Vector (Ext α) 4 :=
  #v[⟨2, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩]

theorem lt9a {k : ℕ} (hk : k < 3) : 3 * k < 9 := by omega
theorem lt9b {k : ℕ} (hk : k < 3) : 3 * k + 1 < 9 := by omega
theorem lt9c {k : ℕ} (hk : k < 3) : 3 * k + 2 < 9 := by omega

/-- Three of nine words: element `k`. -/
def t3 {α : Type} (v : Vector α 9) (k : ℕ) (hk : k < 3) : Vector α 3 :=
  #v[v[3 * k]'(lt9a hk), v[3 * k + 1]'(lt9b hk), v[3 * k + 2]'(lt9c hk)]

theorem vec9_toList {α : Type} (v : Vector α 9) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_, _, _, _, _, _, _, _, _], _ => rfl

theorem vec3_toList {α : Type} (v : Vector α 3) : v.toList = [v[0], v[1], v[2]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_, _, _], _ => rfl

theorem vec1_toList {α : Type} {k : ℕ} (v : Vector α k) (hk : k = 1) (h0 : 0 < k) :
    v.toList = [v[0]'h0] := by
  subst hk
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_], _ => rfl

theorem elems3_nine (a b c d f g h i j : UInt64) :
    elems3 [a, b, c, d, f, g, h, i, j] = [OnBytes.E.ofTriple (a, b, c), OnBytes.E.ofTriple (d, f, g),
      OnBytes.E.ofTriple (h, i, j)] := rfl

theorem toE_one3 : toE (⟨1, 0, 0⟩ : Ext (F P)) = 1 := by
  apply Code.Cubic.ext <;> simp [toE]

theorem toE_two3 : toE (⟨2, 0, 0⟩ : Ext (F P)) = 1 + 1 := by
  apply Code.Cubic.ext <;> simp [toE] <;> norm_num

/-- The moment cells mean the plain weight's moments (K3's `momOf`). -/
theorem toE_momP : (momP : Vector (Ext (F P)) 4).toList.map toE = Pilot.K3.momOf v4 4 := by
  show [toE ⟨2, 0, 0⟩, toE ⟨1, 0, 0⟩, toE ⟨1, 0, 0⟩, toE ⟨1, 0, 0⟩] = [2, 1, 1, 1]
  rw [toE_one3, toE_two3, one_add_one_eq_two]

theorem eval_t3 (env : Environment (F P)) (v : ProvableVector Word 9 (Expression (F P))) (k : ℕ)
    (hk : k < 3) :
    eval env (t3 v k hk : ProvableVector Word 3 (Expression (F P))) =
      t3 (eval env v : ProvableVector Word 9 (F P)) k hk := by
  rw [eval_vector, eval_vector]
  simp [t3]

theorem eval_shiftZ {m : ℕ} (env : Environment (F P)) (z : Ext (Expression (F P)))
    (v : ProvableVector Ext m (Expression (F P))) :
    eval env (shiftZ m z v : ProvableVector Ext m (Expression (F P))) =
      shiftZ m (eval env z) (eval env v : ProvableVector Ext m (F P)) := by
  rw [eval_vector, eval_vector]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map, shiftZ, Vector.getElem_ofFn]
  split <;> rfl

/-- An element of a vector of element cells, evaluated (`ProvableStruct.eval` of a vector entry is
the entry of the vector's `eval`). -/
theorem ps_eval_getElem {k : ℕ} (env : Environment (F P)) (v : ProvableVector Ext k (Expression (F P)))
    (i : ℕ) (h : i < k) : ProvableStruct.eval env (v[i]'h) = (eval env v)[i]'h := by
  rw [← getElem_eval_vector, ProvableStruct.eval_eq_eval]

/-! ## One round's arithmetic as a sub-circuit: three elements read, the masked round -/

/-- The round's input: the running claim, the nine message words, the challenge. -/
structure RIn (F : Type) where
  claim : Ext F
  msg : Vector (Word F) 9
  r : Ext F
deriving ProvableStruct

namespace Rnd3

/-- Three elements the words spell, moments meaning the plain weight's, and the gadget's spec. -/
def Spec (i : RIn (F P)) (o : Ext (F P)) : Prop :=
  ∃ (s : Vector (Ext (F P)) 3) (mom : Vector (Ext (F P)) 4),
    ElemW.Spec (t3 i.msg 0 (by norm_num)) s[0] ∧ ElemW.Spec (t3 i.msg 1 (by norm_num)) s[1] ∧
    ElemW.Spec (t3 i.msg 2 (by norm_num)) s[2] ∧ mom.toList.map toE = Pilot.K3.momOf v4 4 ∧
    Round.roundSpec 3 1 ⟨i.claim, s, mom, i.r⟩ o

def Honest (i : RIn (F P)) : Prop :=
  ElemW.Honest (t3 i.msg 0 (by norm_num)) ∧ ElemW.Honest (t3 i.msg 1 (by norm_num)) ∧
    ElemW.Honest (t3 i.msg 2 (by norm_num))

def main (i : Var RIn (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let s0 ← ElemW.circuit (t3 i.msg 0 (by norm_num))
  let s1 ← ElemW.circuit (t3 i.msg 1 (by norm_num))
  let s2 ← ElemW.circuit (t3 i.msg 2 (by norm_num))
  Round.PscRound 3 1 (by norm_num) ⟨i.claim, #v[s0, s1, s2], momP, i.r⟩

set_option maxHeartbeats 4000000 in
instance elaborated : ElaboratedCircuit (F P) RIn Ext main := by
  elaborate_circuit

theorem eval_momP (env : Environment (F P)) :
    eval env (momP : ProvableVector Ext 4 (Expression (F P))) = momP := by
  rw [eval_vector]
  first
    | rfl
    | simp [momP, circuit_norm]
    | (simp only [momP, Vector.map_mk]; simp [circuit_norm])

/-- The round gadget's spec at an output equal to another (the circuit's output cells come out as
`eval` of an `if 0 < 4` term, lean-pitfalls). -/
theorem rspec_out {i : Round.RoundIn 3 (3 + 1) (F P)} {o o' : Ext (F P)}
    (h : Round.roundSpec 3 1 i o) (he : o = o') : Round.roundSpec 3 1 i o' := he ▸ h

set_option maxHeartbeats 8000000 in
theorem soundness : GeneralFormalCircuit.Soundness (Input := RIn) (Output := Ext) (F P) main
    (fun _ _ => True) (fun i o _ => Spec i o) := by
  circuit_proof_start [main, ElemW.circuit, Round.PscRound]
  obtain ⟨_, hmsg, _⟩ := h_input
  obtain ⟨h0, h1, h2, hP⟩ := h_holds
  refine ⟨_, _, ?_, ?_, ?_, ?_, rspec_out hP ?_⟩
  · rw [← hmsg, ← eval_t3, ← getElem_eval_vector]
    first | exact h0 | simpa [circuit_norm] using h0 | (convert h0 using 1)
  · rw [← hmsg, ← eval_t3, ← getElem_eval_vector]
    first | exact h1 | simpa [circuit_norm] using h1 | (convert h1 using 1)
  · rw [← hmsg, ← eval_t3, ← getElem_eval_vector]
    first | exact h2 | simpa [circuit_norm] using h2 | (convert h2 using 1)
  · rw [eval_momP]; exact toE_momP
  · first
      | rfl
      | (simp only [show (0 : ℕ) < 4 by norm_num, if_true]; rfl)
      | simp [circuit_norm]

set_option maxHeartbeats 8000000 in
theorem completeness : GeneralFormalCircuit.Completeness (Input := RIn) (Output := Ext) (F P) main
    (fun i _ _ => Honest i) (fun _ _ _ => True) := by
  circuit_proof_start [main, ElemW.circuit, Round.PscRound]
  obtain ⟨_, hmsg, _⟩ := h_input
  obtain ⟨a0, a1, a2⟩ := h_assumptions
  simp only [eval_t3, hmsg]
  first
    | exact ⟨a0, a1, a2⟩
    | exact ⟨a0, a1, a2, trivial⟩
    | (refine ⟨a0, a1, a2, ?_⟩; simp)
    | (simp only [and_true, true_and]; exact ⟨a0, a1, a2⟩)

def circuit : GeneralFormalCircuit (F P) RIn Ext where
  main := main
  elaborated := elaborated
  Spec i o _ := Spec i o
  ProverAssumptions i _ _ := Honest i
  soundness := soundness
  completeness := completeness

end Rnd3

theorem ofTriple_t3 {msg : Vector (Word (F P)) 9} {k : ℕ} {hk : k < 3} {x : Ext (F P)}
    (h : ElemW.Spec (t3 msg k hk) x) :
    OnBytes.E.ofTriple ((msg[3 * k]'(lt9a hk)).toU, (msg[3 * k + 1]'(lt9b hk)).toU,
      (msg[3 * k + 2]'(lt9c hk)).toU) = eOfExt x :=
  ElemW.ofTriple_eq h

/-- **The new claim is upstream's**: `Rnd3`'s spec at cells that mean the claim and the message
gives `valueAt (complete (.plain 4) sent claim) r`, `sent` the message's three elements. -/
theorem claim_eq {m : ℕ} (x : K5Cut m (F P)) (r c' : Ext (F P)) (msg : Vector (Word (F P)) 9)
    (h : Rnd3.Spec ⟨x.claim, msg, r⟩ c') :
    valueAt (complete v4 (elems3 (msg.toList.map Word.toU)) (eOfExt x.claim))
      (OnBytes.E.ofTriple (extWordsOf r)) = eOfExt c' := by
  obtain ⟨s, mom, hs0, hs1, hs2, hmom, hrs⟩ := h
  rw [vec9_toList]
  simp only [List.map_cons, List.map_nil]
  rw [elems3_nine,
    (ofTriple_t3 hs0 : OnBytes.E.ofTriple (msg[0].toU, msg[1].toU, msg[2].toU) = _),
    (ofTriple_t3 hs1 : OnBytes.E.ofTriple (msg[3].toU, msg[4].toU, msg[5].toU) = _),
    (ofTriple_t3 hs2 : OnBytes.E.ofTriple (msg[6].toU, msg[7].toU, msg[8].toU) = _)]
  apply Pilot.K3Cells.eq_eOfExt (canonE_valueAt _ _)
  have hr' : Round.tw (OnBytes.E.ofTriple (extWordsOf r)) = toE r := Pilot.K3Cells.tw_eOfExt r
  rw [Pilot.K3.masked_round v4 [eOfExt s[0], eOfExt s[1], eOfExt s[2]] _ _ (by simp), hrs, hr']
  show _ = Round.roundM 1 (mom.toList.map toE) (s.toList.map toE) (toE x.claim) (toE r)
  rw [hmom, vec3_toList s]
  simp only [List.map_cons, List.map_nil, Pilot.K3Cells.tw_eOfExt]
  rfl

/-! ## The step row -/

/-- The step's own hint cells: the round's message words, nonce, next chain value and draws. -/
structure SH (e : Fmt.Entry) (F : Type) where
  msg : Vector (Word F) 9
  nonce : Word F
  nx : Vector (Word F) 4
  d : DrawnCells e false F
deriving ProvableStruct

abbrev KI (m : ℕ) (e : Fmt.Entry) := KX (K5Cut m) (SH e)

theorem pos1 {e : Fmt.Entry} (hE : e.drawE = 1) : 0 < e.drawE := by omega

theorem drawn_elems {e : Fmt.Entry} (hE : e.drawE = 1) (d : DrawnCells e false (F P)) :
    (drawnOf d).elems = [extWordsOf (d.elems[0]'(pos1 hE))] := by
  show d.elems.toList.map extWordsOf = _
  rw [vec1_toList d.elems hE (pos1 hE)]
  rfl

theorem rOf_val' (r0 : ℕ) (k : F P) (hk1 : 1 ≤ k.val) (hr : r0 + k.val < P) :
    ((r0 : F P) + k - 1).val = r0 + (k.val - 1) := by
  have e : (r0 : F P) + k - 1 = ((r0 + (k.val - 1) : ℕ) : F P) := by
    rw [Nat.cast_add, Nat.cast_sub hk1, ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]

variable (lab r0 : ℕ) (e : Fmt.Entry) (Kb : ℕ) (n m : ℕ) (hm : 0 < m) (hE : e.drawE = 1)

/-- The round counter of step `k` (`k ≥ 1`): chain round `r0 + k - 1`. -/
def rOf (k : Expression (F P)) : Expression (F P) := Expression.const (r0 : F P) + k - 1

/-- The step's spec on values: the round fact, the round's arithmetic (`Rnd3`), the wiring. -/
def StepSpec (a : KI m e (F P)) (o : K5Cut m (F P)) : Prop :=
  RoundOK .elems 0 Kb (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx,
    a.h.d⟩ : RoundMsg 9 e false (F P)) ∧
  Rnd3.Spec ⟨a.x.claim, a.h.msg, a.h.d.elems[0]'(pos1 hE)⟩ o.claim ∧
    o.rho = a.h.nx ∧ o.rs = shiftZ m (a.h.d.elems[0]'(pos1 hE)) a.x.rs

def stepMain (a : Var (KI m e) (F P)) : Circuit (F P) (Var (K5Cut m) (F P)) := do
  (roundChannel 9 e false .elems 0 Kb).pull
    ⟨Expression.const (lab : F P), rOf r0 a.k, a.x.rho, a.h.msg, a.h.nonce, a.h.nx, a.h.d⟩
  let c ← Rnd3.circuit ⟨a.x.claim, a.h.msg, a.h.d.elems[0]'(pos1 hE)⟩
  return ⟨a.h.nx, c, shiftZ m (a.h.d.elems[0]'(pos1 hE)) a.x.rs⟩

set_option maxHeartbeats 4000000 in
instance stepElaborated : ElaboratedCircuit (F P) (KI m e) (K5Cut m)
    (stepMain lab r0 e Kb m hE) := by
  elaborate_circuit

include hm in
/-- **One position of `k5Q` from the step row's facts**: the round fact at the carried chain value
(counter `r0 + k - 1`) and the round's arithmetic give the step from the state the input cells mean
to the state the output cells mean. -/
theorem segment_of_spec (hlab : lab < 2 ^ 48) (a : KI m e (F P)) (o : K5Cut m (F P))
    (hk1 : 1 ≤ a.k.val) (hr : r0 + a.k.val < P) (h : StepSpec lab r0 e Kb m hE a o) :
    (k5Q lab r0 e Kb n).Segment (a.k.val - 1) a.k.val (absP m a.x) (absP m o) := by
  obtain ⟨⟨blocks, hq, hd⟩, hrs, ho1, ho3⟩ := h
  dsimp only at hq hd
  rw [RoundFactD.lab_val lab hlab, rOf_val' r0 a.k hk1 hr] at hq
  simp only [wordOf] at hq
  have hw : (a.h.msg.toList.map Word.toU).length = 9 := by simp
  have hstep : (k5Q lab r0 e Kb n).step (a.k.val - 1) (absP m a.x)
      (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat) = some (absP m o) := by
    show (if (a.h.msg.toList.map Word.toU).length = 9 then
      match Fmt.Chain.queryW (m := Id) Fmt.formatHash
          ⟨lab, wordsBA (a.x.rho.toList.map Word.toU), r0 + (a.k.val - 1)⟩
          (wordsBA (a.h.msg.toList.map Word.toU)) .elems 0 a.h.nonce.toU.toNat Kb with
      | none => none
      | some (c, blocks) => roundStep (absP m a.x) c (a.h.msg.toList.map Word.toU)
          (Fmt.drawRound .two e .elems (Fmt.rowOf blocks))
      else none) = _
    rw [if_pos hw]
    erw [hq]
    show roundStep (absP m a.x) _ _ (Fmt.drawRound .two e .elems (Fmt.rowOf blocks)) = _
    rw [← hd]
    unfold roundStep
    rw [drawn_elems hE]
    show some _ = some _
    congr 1
    obtain ⟨orho, oc, ors⟩ := o
    simp only at ho1 ho3 hrs
    subst ho1 ho3
    simp only [absP]
    rw [claim_eq a.x _ oc a.h.msg hrs, shiftZ_toList m eOfExt _ _ hm]
    rfl
  refine ⟨fun _ => (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat), ?_⟩
  rw [show a.k.val - (a.k.val - 1) = 1 by omega]
  show ((k5Q lab r0 e Kb n).step (a.k.val - 1) (absP m a.x) _).bind (fun y => some y) = _
  rw [hstep]
  rfl

set_option maxHeartbeats 8000000 in
theorem stepSoundness :
    GeneralFormalCircuit.Soundness (Input := KI m e) (Output := K5Cut m) (F P)
    (stepMain lab r0 e Kb m hE) (fun _ _ => True)
    (fun a o _ => StepSpec lab r0 e Kb m hE a o) := by
  circuit_proof_start [stepMain, roundChannel, Rnd3.circuit, rOf]
  obtain ⟨_, ⟨_, _, hrs⟩, hmsg, _, _, hel, _⟩ := h_input
  obtain ⟨hR, hP⟩ := h_holds
  refine ⟨hR, ?_, rfl, ?_⟩
  · try rw [ps_eval_getElem] at hP
    first
      | (convert hP using 1 <;> simp [circuit_norm, ← hmsg, ← hel])
      | (rw [hel] at hP; exact hP)
      | (simp only [hel] at hP; exact hP)
      | (convert hP using 2 <;> simp [circuit_norm, ← hmsg, ← hel])
      | exact hP
      | (rw [← hmsg, ← hel, ← getElem_eval_vector] ; exact hP)
      | (convert hP using 2 <;> simp [circuit_norm, ← hmsg, ← hel, getElem_eval_vector])
      | (convert hP using 1 <;> simp [circuit_norm, ← hmsg, ← hel] <;>
          rw [← getElem_eval_vector, ProvableStruct.eval_eq_eval])
      | (convert hP using 1 <;> simp [circuit_norm, ← hmsg, ← hel, ← getElem_eval_vector,
          ProvableStruct.eval_eq_eval])
  · rw [eval_shiftZ, getElem_eval_vector, hel, hrs]

/-- The honest prover's step: the round fact is true, the message's words are canonical. -/
def StepHonest (a : KI m e (F P)) : Prop :=
  RoundOK .elems 0 Kb (⟨(lab : F P), (r0 : F P) + a.k - 1, a.x.rho, a.h.msg, a.h.nonce, a.h.nx,
    a.h.d⟩ : RoundMsg 9 e false (F P)) ∧
  Rnd3.Honest ⟨a.x.claim, a.h.msg, a.h.d.elems[0]'(pos1 hE)⟩

set_option maxHeartbeats 8000000 in
theorem stepCompleteness : GeneralFormalCircuit.Completeness (Input := KI m e)
    (Output := K5Cut m) (F P) (stepMain lab r0 e Kb m hE)
    (fun a _ _ => StepHonest lab r0 e Kb m hE a) (fun _ _ _ => True) := by
  circuit_proof_start [stepMain, roundChannel, Rnd3.circuit, rOf]
  obtain ⟨_, _, hmsg, _, _, hel, _⟩ := h_input
  obtain ⟨hR, hH⟩ := h_assumptions
  refine ⟨hR, ?_⟩
  first
    | exact hH
    | (simp only [Rnd3.Honest] at hH ⊢; simp only [eval_t3, hmsg] at *; exact hH)
    | (convert hH using 2 <;> simp [circuit_norm, hmsg, hel, getElem_eval_vector])

/-- **The K5 PSC-round step** as a general circuit. -/
def step : GeneralFormalCircuit (F P) (KI m e) (K5Cut m) where
  main := stepMain lab r0 e Kb m hE
  elaborated := stepElaborated lab r0 e Kb m hE
  Spec a o _ := StepSpec lab r0 e Kb m hE a o
  ProverAssumptions a _ _ := StepHonest lab r0 e Kb m hE a
  soundness := stepSoundness lab r0 e Kb m hE
  completeness := stepCompleteness lab r0 e Kb m hE

include hm in
/-- **The step's duty** (`ChunkVm.StepOK` for chunk 0 of `cuts5`, `n` steps of one position). -/
theorem step_ok (hlab : lab < 2 ^ 48) (hr : r0 + n < P) :
    ∀ a o d, (step lab r0 e Kb m hE).Spec a o d →
      StepOK (cuts5 lab r0 e Kb n) (0 : Fin 1) (R5 m).toR.Rel 1 n a.k.val a.x o := by
  intro a o d h hk1 hk2 s hs
  left
  refine ⟨_, rfl, ?_⟩
  rw [hs]
  show (k5Q lab r0 e Kb n).Segment (n * 0 + (a.k.val - 1) * 1) (n * 0 + a.k.val * 1) _ _
  rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.mul_one, Nat.mul_one]
  exact segment_of_spec lab r0 e Kb n m hm hE hlab a o hk1 (by omega) h

end FlashVerify.Lane.Layers.K5C
