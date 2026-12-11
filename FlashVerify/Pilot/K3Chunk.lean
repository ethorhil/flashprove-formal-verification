import FlashVerify.Pilot.K3S
import FlashVerify.Pilot.LogAppend
import FlashVerify.Pilot.LogTable
import FlashVerify.Pilot.RoundFactD
import FlashVerify.Pilot.CutHash
import FlashVerify.Pilot.K7
import FlashVerify.Pilot.K3Fwd

/-!
# Step 4.5 pilot: the K3 part-level chunk (the tie's first sumcheck between two cuts in the place)

One chunk row runs `K3S.q3`'s three rounds from a cut before "PSC epsilon" to a cut after
"PSC values": it pulls the three round facts (`roundChannel`, pushed by `RoundFactD` rows with the
counter as a cell and the drawn elements), reads the scalars off the message words (`ElemW`), runs
Y's round (`Round.PscRound`), computes the tie's row (β², β³, the constant), lays out the 89 event
cells (`chal ε`, `chal β`, seven writes, the row), appends them to the side log (`LogAppend`), and
hashes both cuts (`CutHash` over the 42 `K3Cut` cells) into the chunk fact.

* **`soundness`**: the emitted fact meets `chunkChannel`'s guarantee, the forward `ChunkSpecR` for
  chunk 1 (by `chunk_of_env` → `chunk_of_row` → `K3Fwd.fwd`; the input digest fixes the cells via
  `Contract.eq_or_collision`). `completeness` for an `Honest` prover; `chunkRow lab t nP nO ht hlab`.
* The row's facts are destructured in one step (`elim32`/`elim25`) and bridged by lemmas stated in
  the shape `circuit_proof_start` leaves: each further tactic step after `circuit_proof_start` on
  this row costs minutes in `instantiateMVars`, and `obtain` on the completeness `h_input` ~10 min.
-/

namespace FlashVerify.Pilot.K3Chunk

open FlashVerify.Contract (RoundMsg roundChannel RoundOK ChunkPub PubIn ChunkSpecR DrawnCells extWordsOf)
open FlashVerify.Narrow
open FlashVerify.E3 (Ext)
open FlashVerify.Draw (P P_eq)
open FlashVerify.Transcript.Draws (DrawL DrawLSpec)
open FlashVerify.Pilot.K3S

/-! ## Three words to an element -/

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

end ElemW

/-! ## The chunk row -/

/-- The tie's round shapes: kinds and blocks (from the stored rounds, `fixtures/k3/tie-rounds.json`). -/
abbrev k0 : Fmt.Kind := .join
abbrev kY : Fmt.Kind := .elems
abbrev kV : Fmt.Kind := .nothing

/-- The chunk fact's channel is fixed later (it names the sequence); the row's input: -/
structure In (nP nO : ℕ) (F : Type) where
  pub : PubIn nP nO F
  x : K3Cut F
  m0 : Vector (Word F) 3
  mY : Vector (Word F) 9
  mV : Vector (Word F) 9
  n0 : Word F
  nY : Word F
  nV : Word F
  rho1 : Vector (Word F) 4
  rho2 : Vector (Word F) 4
  rho3 : Vector (Word F) 4
  eps : Ext F
  beta : Ext F
  lo : LogAppend.Out F
  mult : F
deriving ProvableStruct

/-- The cells of a write `(j, y, m)`. -/
def writeCells (j : Expression (F P)) (y m : Var Ext (F P)) : List (Expression (F P)) :=
  [0, j, y.c0, y.c1, y.c2, m.c0, m.c1, m.c2]

/-- **The 89 event cells of the tie's three steps**: `chal ε`, `chal β`, the end values under
`n+4 … n+6` with factor β, 0 under `n … n+3` with factor −1, then the row (no entries; slots
`(n, 1), (n+1, β), (n+2, β²), (n+3, β³)`; the constant). -/
def evCells (n : Expression (F P)) (eps beta v0 v1 v2 b2 b3 cst : Var Ext (F P)) : List (Expression (F P)) :=
  [1, 0, eps.c0, eps.c1, eps.c2] ++ [1, 0, beta.c0, beta.c1, beta.c2] ++
    writeCells (n + 4) v0 beta ++ writeCells (n + 5) v1 beta ++ writeCells (n + 6) v2 beta ++
    writeCells n ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ++ writeCells (n + 1) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ++
    writeCells (n + 2) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ++ writeCells (n + 3) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ++
    [1, 1, 0, 4, n, 1, 0, 0, n + 1, beta.c0, beta.c1, beta.c2, n + 2, b2.c0, b2.c1, b2.c2,
      n + 3, b3.c0, b3.c1, b3.c2, cst.c0, cst.c1, cst.c2]

theorem evCells_length (n : Expression (F P)) (eps beta v0 v1 v2 b2 b3 cst : Var Ext (F P)) :
    (evCells n eps beta v0 v1 v2 b2 b3 cst).length = 89 := rfl

def evV (n : Expression (F P)) (eps beta v0 v1 v2 b2 b3 cst : Var Ext (F P)) : Vector (Expression (F P)) 89 :=
  ⟨(evCells n eps beta v0 v1 v2 b2 b3 cst).toArray, by simp [evCells_length]⟩

/-! ### The event cells as values (for the honest prover's log claim) -/

def subE (a b : Ext (F P)) : Ext (F P) := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩

def writeVals (j : F P) (y m : Ext (F P)) : List (F P) := [0, j, y.c0, y.c1, y.c2, m.c0, m.c1, m.c2]

def evVals (n : F P) (eps beta v0 v1 v2 b2 b3 cst : Ext (F P)) : List (F P) :=
  [1, 0, eps.c0, eps.c1, eps.c2] ++ [1, 0, beta.c0, beta.c1, beta.c2] ++
    writeVals (n + 4) v0 beta ++ writeVals (n + 5) v1 beta ++ writeVals (n + 6) v2 beta ++
    writeVals n ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ++ writeVals (n + 1) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ++
    writeVals (n + 2) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ++ writeVals (n + 3) ⟨0, 0, 0⟩ ⟨-1, 0, 0⟩ ++
    [1, 1, 0, 4, n, 1, 0, 0, n + 1, beta.c0, beta.c1, beta.c2, n + 2, b2.c0, b2.c1, b2.c2,
      n + 3, b3.c0, b3.c1, b3.c2, cst.c0, cst.c1, cst.c2]

def evVal (n : F P) (eps beta v0 v1 v2 b2 b3 cst : Ext (F P)) : Vector (F P) 89 :=
  ⟨(evVals n eps beta v0 v1 v2 b2 b3 cst).toArray, rfl⟩

theorem eval_evV (env : Environment (F P)) (n : Expression (F P)) (eps beta v0 v1 v2 b2 b3 : Var Ext (F P))
    (t1 c1 : Var Ext (F P)) :
    Vector.map (Expression.eval env) (evV n eps beta v0 v1 v2 b2 b3 (E3.subV t1 c1)) =
      evVal (n.eval env) (ProvableStruct.eval env eps) (ProvableStruct.eval env beta)
        (ProvableStruct.eval env v0) (ProvableStruct.eval env v1) (ProvableStruct.eval env v2)
        (ProvableStruct.eval env b2) (ProvableStruct.eval env b3)
        (subE (ProvableStruct.eval env t1) (ProvableStruct.eval env c1)) := by
  apply Vector.toArray_inj.mp
  simp [evV, evVal, evCells, evVals, writeCells, writeVals, E3.subV, subE, circuit_norm,
    explicit_provable_type]

def e3 {α : Type} (v : Vector α 9) (k : ℕ) (hk : k < 3) : Vector α 3 :=
  #v[v[3 * k], v[3 * k + 1], v[3 * k + 2]]

/-- The pilot's family: chunk 0 is the empty start segment, chunk 1 the tie's three rounds (both
cuts inside the place). -/
def cuts3 (lab : ℕ) : Contract.Cuts (q3 lab (fun k => [k0, kY, kV].getD k kV) (fun _ => 0)
    (fun k => [5, 9, 0].getD k 0)) 2 where
  pos i := if i < 2 then 0 else 3
  zero := rfl
  last := rfl
  mono i _ := by split_ifs <;> omega

/-- The cut cells' bytes (canonical, 8 per cell). -/
def sbRel : Contract.StateRel Unit := ⟨K3Cut, fun _ => ()⟩
def sb3 : Contract.StateBytes K3Cut (8 * ProvableType.size K3Cut) := (Compose.stateBytesFor sbRel).toStateBytes

/-- **The chunk fact**: its public cells meet the forward `ChunkSpecR` for chunk 1. -/
def chunkChannel (lab nP nO : ℕ) : Channel (F P) (ChunkPub nP nO) where
  name := "chunk"
  Guarantees c _ := ChunkSpecR k3LogState.rel (cuts3 lab) sb3 (fun _ _ => True) (fun _ _ => True) ⟨1, by decide⟩ c

/-- Two cuts with one digest: the canonical bytes of the cut cells behind the four words. -/
theorem dig_of (D : Vector (Word (F P)) 4) (y : K3Cut (F P)) (c0 c1 c2 c3 : U64 (F P))
    (hs : CutHash.Spec (ProvableType.toElements y) D) (h0 : DWord.Spec D[0] c0)
    (h1 : DWord.Spec D[1] c1) (h2 : DWord.Spec D[2] c2) (h3 : DWord.Spec D[3] c3) :
    Contract.digestOf (NVertex.dBytes c0 c1 c2 c3) = Contract.stateHash (sb3.enc y) := by
  have t : ∀ (w : Word (F P)) (c : U64 (F P)), DWord.Spec w c → G.toU c = w.toU :=
    fun w c h => by rw [← (packV_ok h.1).2, h.2]
  unfold Contract.digestOf NVertex.dBytes
  rw [← Bytes.bytes32_toBA h0.1 h1.1 h2.1 h3.1 0 0 0 0, Leaf.bytes32_eq]
  simp only [t _ _ h0, t _ _ h1, t _ _ h2, t _ _ h3]
  rw [show [D[0].toU, D[1].toU, D[2].toU, D[3].toU] = D.toList.map Word.toU by
    rw [Log.Absorb.toList4]; rfl, hs.2]
  show _ = Contract.stateHash (Contract.Ledger.stateBytesCanon sbRel y)
  unfold Contract.Ledger.stateBytesCanon Log.cellBytes
  rw [List.map_map]
  rfl

variable (lab t nP nO : ℕ) (ht : t < 10)

/-- The cut cells after the chunk. -/
def cutOut (x : Var K3Cut (F P)) (c1 eps beta : Var Ext (F P)) (rho3 : Var (ProvableVector Word 4) (F P))
    (o : Var LogAppend.Out (F P)) : Var K3Cut (F P) :=
  ⟨x.next + 7, c1, eps, beta, rho3, x.r + 3, x.fac, o.dig, x.cnt + (((t + 89) / 10 : ℕ) : F P), o.tl,
    (((t + 89) % 10 : ℕ) : F P)⟩

theorem p32 : 2 ^ 32 < P := by rw [P_eq]; norm_num

/-- (`_ht`: the tail length the layout fixes; kept so the row's signature stays the pilot's.) -/
def main (_ht : t < 10) (i : Var (In nP nO) (F P)) : Circuit (F P) Unit := do
  i.x.tlen === ((t : ℕ) : F P)
  -- the counters stay far below `P`, so `+ 7`, `+ 3`, `+ blocks` do not wrap
  Gadgets.ToBits.rangeCheck 32 p32 i.x.next
  Gadgets.ToBits.rangeCheck 32 p32 i.x.r
  Gadgets.ToBits.rangeCheck 32 p32 i.x.cnt
  (roundChannel 3 e0 false k0 0 5).pull
    ⟨Expression.const (lab : F P), i.x.r, i.x.rho, i.m0, i.n0, i.rho1, ⟨#v[i.eps], #v[], #v[], #v[]⟩⟩
  (roundChannel 9 eY false kY 0 9).pull
    ⟨Expression.const (lab : F P), i.x.r + 1, i.rho1, i.mY, i.nY, i.rho2, ⟨#v[i.beta], #v[], #v[], #v[]⟩⟩
  (roundChannel 9 eV false kV 0 0).pull
    ⟨Expression.const (lab : F P), i.x.r + 2, i.rho2, i.mV, i.nV, i.rho3, ⟨#v[], #v[], #v[], #v[]⟩⟩
  let mu ← ElemW.circuit i.m0
  let s0 ← ElemW.circuit (e3 i.mY 0 (by norm_num))
  let s1 ← ElemW.circuit (e3 i.mY 1 (by norm_num))
  let s2 ← ElemW.circuit (e3 i.mY 2 (by norm_num))
  let v0 ← ElemW.circuit (e3 i.mV 0 (by norm_num))
  let v1 ← ElemW.circuit (e3 i.mV 1 (by norm_num))
  let v2 ← ElemW.circuit (e3 i.mV 2 (by norm_num))
  let c1 ← Round.PscRound 3 0 (by norm_num) ⟨mu, #v[s0, s1, s2], #v[⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩], i.beta⟩
  let p1 ← E3.Mul ⟨v1, v1⟩
  let p2 ← E3.Mul ⟨p1, v2⟩
  let p3 ← E3.Mul ⟨i.x.fac, p2⟩
  let t1 ← E3.Mul ⟨i.eps, E3.subV v0 p3⟩
  let b2 ← E3.Mul ⟨i.beta, i.beta⟩
  let b3 ← E3.Mul ⟨b2, i.beta⟩
  let o ← LogTable.Pull.circuit t 89
    ⟨⟨i.x.dig, i.x.tail, evV i.x.next i.eps i.beta v0 v1 v2 b2 b3 (E3.subV t1 c1)⟩, i.lo⟩
  let dIn ← CutHash.circuit 42 (by norm_num) (by norm_num) (ProvableType.toElements (M := K3Cut) i.x)
  let dOut ← CutHash.circuit 42 (by norm_num) (by norm_num)
    (ProvableType.toElements (M := K3Cut) (cutOut t i.x c1 i.eps i.beta i.rho3 o))
  let a0 ← DWord.circuit dIn[0]
  let a1 ← DWord.circuit dIn[1]
  let a2 ← DWord.circuit dIn[2]
  let a3 ← DWord.circuit dIn[3]
  let b0 ← DWord.circuit dOut[0]
  let b1 ← DWord.circuit dOut[1]
  let b2' ← DWord.circuit dOut[2]
  let b3' ← DWord.circuit dOut[3]
  (chunkChannel lab nP nO).emit i.mult ⟨i.pub, NVertex.dBytes a0 a1 a2 a3, NVertex.dBytes b0 b1 b2' b3'⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
instance elaborated : ElaboratedCircuit (F P) (In nP nO) unit (main lab t nP nO ht) := by
  elaborate_circuit


/-! ## Evaluation lemmas for the row's soundness -/

section EvalLemmas

theorem eval_ext3 (env : Environment (F P)) (a b c : Expression (F P)) :
    ProvableStruct.eval env (⟨a, b, c⟩ : Var Ext (F P)) =
      ⟨Expression.eval env a, Expression.eval env b, Expression.eval env c⟩ := by
  simp only [circuit_norm, explicit_provable_type]

theorem eval_varExt (env : Environment (F P)) (i j k : ℕ) :
    ProvableStruct.eval env (⟨var ⟨i⟩, var ⟨j⟩, var ⟨k⟩⟩ : Var Ext (F P)) =
      ⟨env.get i, env.get j, env.get k⟩ := by
  simp only [circuit_norm, explicit_provable_type]

theorem eval_extW (env : Environment (F P)) (w0 w1 w2 : Word (Expression (F P))) :
    ProvableStruct.eval env (⟨w0.lo + w0.hi * 4294967296, w1.lo + w1.hi * 4294967296,
      w2.lo + w2.hi * 4294967296⟩ : Var Ext (F P)) =
      ⟨(ProvableStruct.eval env w0).lo + (ProvableStruct.eval env w0).hi * 4294967296,
        (ProvableStruct.eval env w1).lo + (ProvableStruct.eval env w1).hi * 4294967296,
        (ProvableStruct.eval env w2).lo + (ProvableStruct.eval env w2).hi * 4294967296⟩ := by
  simp only [circuit_norm, explicit_provable_type]

theorem eval_e3 (env : Environment (F P)) (v : Var (ProvableVector Word 9) (F P)) (k : ℕ) (hk : k < 3) :
    (eval env (e3 v k hk : Var (ProvableVector Word 3) (F P)) : Vector (Word (F P)) 3) =
      e3 (eval env v : Vector (Word (F P)) 9) k hk := by
  apply Vector.ext
  intro j hj
  rw [← getElem_eval_vector]
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp only [e3, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ] <;> rw [getElem_eval_vector]

theorem drawn_e0 (env : Environment (F P)) (a b c : Expression (F P)) :
    ProvableStruct.eval env (⟨#v[⟨a, b, c⟩], #v[], #v[], #v[]⟩ : Var (DrawnCells e0 false) (F P)) =
      ⟨#v[⟨Expression.eval env a, Expression.eval env b, Expression.eval env c⟩], #v[], #v[], #v[]⟩ := by
  simp only [ProvableStruct.eval, FlashVerify.Contract.DrawnCells.toComponents_mk]
  unfold_projs
  unfold ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go
    ProvableStruct.eval.go
  dsimp only
  simp [circuit_norm, explicit_provable_type]
  refine ⟨?_, Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _),
    Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _), Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  show (eval env (#v[⟨a, b, c⟩] : Var (ProvableVector Ext 1) (F P)) : Vector (Ext (F P)) 1) = _
  rw [eval_vector]
  simp [circuit_norm, explicit_provable_type]

theorem drawn_eY (env : Environment (F P)) (a b c : Expression (F P)) :
    ProvableStruct.eval env (⟨#v[⟨a, b, c⟩], #v[], #v[], #v[]⟩ : Var (DrawnCells eY false) (F P)) =
      ⟨#v[⟨Expression.eval env a, Expression.eval env b, Expression.eval env c⟩], #v[], #v[], #v[]⟩ := by
  simp only [ProvableStruct.eval, FlashVerify.Contract.DrawnCells.toComponents_mk]
  unfold_projs
  unfold ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go
    ProvableStruct.eval.go
  dsimp only
  simp [circuit_norm, explicit_provable_type]
  refine ⟨?_, Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _),
    Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _), Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  show (eval env (#v[⟨a, b, c⟩] : Var (ProvableVector Ext 1) (F P)) : Vector (Ext (F P)) 1) = _
  rw [eval_vector]
  simp [circuit_norm, explicit_provable_type]

theorem drawn_eV (env : Environment (F P)) :
    ProvableStruct.eval env (⟨#v[], #v[], #v[], #v[]⟩ : Var (DrawnCells eV false) (F P)) =
      ⟨#v[], #v[], #v[], #v[]⟩ := by
  simp only [ProvableStruct.eval, FlashVerify.Contract.DrawnCells.toComponents_mk]
  unfold_projs
  unfold ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go
    ProvableStruct.eval.go
  dsimp only
  simp [circuit_norm, explicit_provable_type]
  refine ⟨Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _), Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _),
    Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _), Vector.ext fun i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem mom_eval (env : Environment (F P)) :
    List.map E3.toE (eval env (#v[⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩] :
      Var (ProvableVector Ext 4) (F P)) : Vector (Ext (F P)) 4).toList = [1, 0, 0, 0] := by
  rw [eval_vector]
  simp [circuit_norm, explicit_provable_type]
  exact ⟨by apply Code.Cubic.ext <;> rfl, Round.toE_zero_ext⟩

theorem sent_eval (env : Environment (F P)) (a b c : Var Ext (F P)) :
    (eval env (#v[a, b, c] : Var (ProvableVector Ext 3) (F P)) : Vector (Ext (F P)) 3).toList =
      [ProvableStruct.eval env a, ProvableStruct.eval env b, ProvableStruct.eval env c] := by
  rw [eval_vector]
  simp [ProvableStruct.eval_eq_eval]

theorem evV_toList (env : Environment (F P)) (n : Expression (F P))
    (eps beta v0 v1 v2 b2 b3 cst : Var Ext (F P)) :
    (Vector.map (Expression.eval env) (evV n eps beta v0 v1 v2 b2 b3 cst)).toList =
      K3Cells.tieCells (Expression.eval env n) (ProvableStruct.eval env eps) (ProvableStruct.eval env beta)
        (ProvableStruct.eval env v0) (ProvableStruct.eval env v1) (ProvableStruct.eval env v2)
        (ProvableStruct.eval env b2) (ProvableStruct.eval env b3) (ProvableStruct.eval env cst) := by
  rcases eps with ⟨e0, e1, e2⟩
  rcases beta with ⟨f0, f1, f2⟩
  rcases v0 with ⟨g0, g1, g2⟩
  rcases v1 with ⟨h0, h1, h2⟩
  rcases v2 with ⟨i0, i1, i2⟩
  rcases b2 with ⟨j0, j1, j2⟩
  rcases b3 with ⟨k0, k1, k2⟩
  rcases cst with ⟨l0, l1, l2⟩
  simp only [eval_ext3]
  simp only [evV, evCells, writeCells, Vector.toList_map, K3Cells.tieCells, K3Cells.chalCells,
    K3Cells.wsCells, K3Cells.wCells, K3Cells.rowCells, K3Cells.zeroX, K3Cells.negOne]
  simp [circuit_norm]

theorem toElems_eval (env : Environment (F P)) (x : Var K3Cut (F P)) :
    Vector.map (Expression.eval env) (ProvableType.toElements x) =
      ProvableType.toElements (eval env x : K3Cut (F P)) := by
  rw [← ProvableType.toElements_eval]

theorem eval_cutOut (t : ℕ) (env : Environment (F P)) (x : Var K3Cut (F P)) (c1 eps beta : Var Ext (F P))
    (rho3 : Var (ProvableVector Word 4) (F P)) (D : Var (ProvableVector Word 4) (F P))
    (TL : Vector (Expression (F P)) 10) :
    (eval env (cutOut t x c1 eps beta rho3 ⟨D, TL⟩) : K3Cut (F P)) =
      K3Fwd.cutV t (eval env x) (ProvableStruct.eval env c1) (ProvableStruct.eval env eps)
        (ProvableStruct.eval env beta) (eval env rho3) (eval env D) (Vector.map (Expression.eval env) TL) := by
  simp only [cutOut, K3Fwd.cutV, circuit_norm, explicit_provable_type]

/-- An element read off three message words (cells, values). -/
def wV (w0 w1 w2 : Word (F P)) : Ext (F P) :=
  ⟨w0.lo + w0.hi * 4294967296, w1.lo + w1.hi * 4294967296, w2.lo + w2.hi * 4294967296⟩

/-- An element read off three message words (expressions). -/
def wE (w0 w1 w2 : Word (Expression (F P))) : Var Ext (F P) :=
  ⟨w0.lo + w0.hi * 4294967296, w1.lo + w1.hi * 4294967296, w2.lo + w2.hi * 4294967296⟩

/-- Three consecutive witness cells as an element (values). -/
def gE (env : Environment (F P)) (k : ℕ) : Ext (F P) := ⟨env.get k, env.get (k + 1), env.get (k + 1 + 1)⟩

/-- Three consecutive witness cells as an element (expressions). -/
def vE (k : ℕ) : Var Ext (F P) := ⟨var ⟨k⟩, var ⟨k + 1⟩, var ⟨k + 1 + 1⟩⟩

theorem eval_wE (env : Environment (F P)) (w0 w1 w2 : Word (Expression (F P))) :
    ProvableStruct.eval env (wE w0 w1 w2) =
      wV (ProvableStruct.eval env w0) (ProvableStruct.eval env w1) (ProvableStruct.eval env w2) :=
  eval_extW env w0 w1 w2

theorem eval_vE (env : Environment (F P)) (k : ℕ) : ProvableStruct.eval env (vE k) = gE env k :=
  eval_varExt env k (k + 1) (k + 1 + 1)

theorem eval_cut (env : Environment (F P)) (n r cnt tlen : Expression (F P)) (cl ep la fa : Var Ext (F P))
    (rho dig : Var (ProvableVector Word 4) (F P)) (tail : Vector (Expression (F P)) 10) :
    (eval env (⟨n, cl, ep, la, rho, r, fa, dig, cnt, tail, tlen⟩ : Var K3Cut (F P)) : K3Cut (F P)) =
      ⟨Expression.eval env n, ProvableStruct.eval env cl, ProvableStruct.eval env ep,
        ProvableStruct.eval env la, eval env rho, Expression.eval env r, ProvableStruct.eval env fa,
        eval env dig, Expression.eval env cnt, Vector.map (Expression.eval env) tail,
        Expression.eval env tlen⟩ := by
  rw [ProvableStruct.eval_eq_eval]
  simp only [ProvableStruct.eval, K3Cut.toComponents_mk]
  unfold_projs
  unfold ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go
    ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go
    ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go ProvableStruct.eval.go
  dsimp only
  simp [circuit_norm, explicit_provable_type]

end EvalLemmas

/-! ## The row's facts on values give the chunk fact -/

section Facts

open FlashVerify.Narrow.NVertex (dBytes)
open FlashVerify.Pilot.K3Fwd (cutV fwd)
open FlashVerify.Pilot.K3Cells (tieCells)

include ht in
/-- **The chunk row's facts on values give the chunk fact's guarantee** (chunk 1 of the pilot's
family: no start clause; the step clause by `K3Fwd.fwd` once the input digest fixes the cells). -/
theorem chunk_of_row (hlab : lab < P) (pub : PubIn nP nO (F P)) (x : K3Cut (F P))
    (M0 : Vector (Word (F P)) 3) (MY MV : Vector (Word (F P)) 9) (N0 NY NV : Word (F P))
    (R1 R2 R3 : Vector (Word (F P)) 4)
    (eps beta mu s0 s1 s2 v0 v1 v2 c1 p1 p2 p3 t1 b2 b3 cst : Ext (F P))
    (htlen : x.tlen = ((t : ℕ) : F P)) (hnx : x.next.val < 2 ^ 32) (hrr : x.r.val < 2 ^ 32)
    (hcnt : x.cnt.val < 2 ^ 32)
    (h0 : RoundOK k0 0 5 (⟨(lab : F P), x.r, x.rho, M0, N0, R1, ⟨#v[eps], #v[], #v[], #v[]⟩⟩ :
      RoundMsg 3 e0 false (F P)))
    (hY : RoundOK kY 0 9 (⟨(lab : F P), x.r + 1, R1, MY, NY, R2, ⟨#v[beta], #v[], #v[], #v[]⟩⟩ :
      RoundMsg 9 eY false (F P)))
    (hV : RoundOK kV 0 0 (⟨(lab : F P), x.r + 2, R2, MV, NV, R3, ⟨#v[], #v[], #v[], #v[]⟩⟩ :
      RoundMsg 9 eV false (F P)))
    (hE0 : ElemW.Spec M0 mu) (hE1 : ElemW.Spec (e3 MY 0 (by norm_num)) s0)
    (hE2 : ElemW.Spec (e3 MY 1 (by norm_num)) s1) (hE3 : ElemW.Spec (e3 MY 2 (by norm_num)) s2)
    (hE4 : ElemW.Spec (e3 MV 0 (by norm_num)) v0) (hE5 : ElemW.Spec (e3 MV 1 (by norm_num)) v1)
    (hE6 : ElemW.Spec (e3 MV 2 (by norm_num)) v2)
    (hpsc : E3.toE c1 = Round.roundM 0 [1, 0, 0, 0] [E3.toE s0, E3.toE s1, E3.toE s2] (E3.toE mu)
      (E3.toE beta))
    (hp1 : E3.toE p1 = E3.toE v1 * E3.toE v1) (hp2 : E3.toE p2 = E3.toE p1 * E3.toE v2)
    (hp3 : E3.toE p3 = E3.toE x.fac * E3.toE p2) (ht1 : E3.toE t1 = E3.toE eps * (E3.toE v0 - E3.toE p3))
    (hb2 : E3.toE b2 = E3.toE beta * E3.toE beta) (hb3 : E3.toE b3 = E3.toE b2 * E3.toE beta)
    (hcst : E3.toE cst = E3.toE t1 - E3.toE c1)
    (EV : Vector (F P) 89) (hEV : EV.toList = tieCells x.next eps beta v0 v1 v2 b2 b3 cst)
    (o : LogAppend.Out (F P)) (hlog : LogAppend.Spec t ⟨x.dig, x.tail, EV⟩ o)
    (DIN DOUT : Vector (Word (F P)) 4) (hin : CutHash.Spec (ProvableType.toElements x) DIN)
    (hout : CutHash.Spec (ProvableType.toElements (cutV t x c1 eps beta R3 o.dig o.tl)) DOUT)
    (a0 a1 a2 a3 d0 d1 d2 d3 : U64 (F P))
    (ha0 : DWord.Spec DIN[0] a0) (ha1 : DWord.Spec DIN[1] a1) (ha2 : DWord.Spec DIN[2] a2)
    (ha3 : DWord.Spec DIN[3] a3) (hd0 : DWord.Spec DOUT[0] d0) (hd1 : DWord.Spec DOUT[1] d1)
    (hd2 : DWord.Spec DOUT[2] d2) (hd3 : DWord.Spec DOUT[3] d3) :
    ChunkSpecR k3LogState.rel (cuts3 lab) sb3 (fun _ _ => True) (fun _ _ => True) ⟨1, by decide⟩
      ⟨pub, dBytes a0 a1 a2 a3, dBytes d0 d1 d2 d3⟩ := by
  refine ⟨fun h => absurd h (by decide), fun y s hy hs => ?_⟩
  rcases Contract.eq_or_collision sb3 ((dig_of DIN x a0 a1 a2 a3 hin ha0 ha1 ha2 ha3).symm.trans hy)
    with rfl | hc
  · obtain ⟨s', hrel', hseg⟩ := fwd lab t ht hlab (fun k => [k0, kY, kV].getD k kV) (fun _ => 0)
      (fun k => [5, 9, 0].getD k 0) rfl rfl rfl rfl rfl rfl rfl rfl rfl x s hs M0 MY MV N0 NY NV R1 R2 R3
      eps beta mu s0 s1 s2 v0 v1 v2 c1 b2 b3 cst h0 hY hV hE0.2 hE1.2 hE2.2 hE3.2 hE4.2 hE5.2 hE6.2
      hpsc hb2 hb3 (by rw [hcst, ht1, hp3, hp2, hp1]) hnx hrr hcnt htlen EV hEV o hlog
    exact Or.inl ⟨cutV t x c1 eps beta R3 o.dig o.tl, s',
      dig_of DOUT _ d0 d1 d2 d3 hout hd0 hd1 hd2 hd3, hrel', hseg, fun _ => trivial⟩
  · exact Or.inr hc

theorem lt3_0 : 0 < 3 := by decide
theorem lt3_1 : 1 < 3 := by decide
theorem lt3_2 : 2 < 3 := by decide

set_option maxHeartbeats 4000000 in
include ht in
/-- **The row's facts as `circuit_proof_start` leaves them give the chunk fact**: the bridge from the
row's constraint facts (in the shape of the elaborated circuit) to `chunk_of_row`, kept outside the
soundness proof so that proof stays one step after `circuit_proof_start`. -/
theorem chunk_of_env (hlab : lab < P) (env : Environment (F P))
    (vxn vxr vxcnt vxtlen vxc0 vxc1 vxc2 vxe0 vxe1 vxe2 vxl0 vxl1 vxl2 vxf0 vxf1 vxf2 : Expression (F P))
    (vxrho vxdig : Vector (Word (Expression (F P))) 4) (vxtail : Vector (Expression (F P)) 10)
    (vm0 : Vector (Word (Expression (F P))) 3) (vmY vmV : Vector (Word (Expression (F P))) 9)
    (vrho3 : Vector (Word (Expression (F P))) 4) (ve0 ve1 ve2 vb0 vb1 vb2 : Expression (F P))
    (xn xr xcnt xtlen xc0 xc1 xc2 xe0 xe1 xe2 xl0 xl1 xl2 xf0 xf1 xf2 : F P)
    (xrho xdig : Vector (Word (F P)) 4) (xtail : Vector (F P) 10)
    (M0 : Vector (Word (F P)) 3) (MY MV : Vector (Word (F P)) 9) (R1 R2 R3 : Vector (Word (F P)) 4)
    (n0l n0h nYl nYh nVl nVh eps0 eps1 eps2 bt0 bt1 bt2 : F P) (pub : PubIn nP nO (F P))
    (ex1 : Expression.eval env vxn = xn) (ec0 : Expression.eval env vxc0 = xc0)
    (ec1 : Expression.eval env vxc1 = xc1) (ec2 : Expression.eval env vxc2 = xc2)
    (ee0 : Expression.eval env vxe0 = xe0) (ee1 : Expression.eval env vxe1 = xe1)
    (ee2 : Expression.eval env vxe2 = xe2) (el0 : Expression.eval env vxl0 = xl0)
    (el1 : Expression.eval env vxl1 = xl1) (el2 : Expression.eval env vxl2 = xl2)
    (exrho : (eval env vxrho : Vector (Word (F P)) 4) = xrho) (exr : Expression.eval env vxr = xr)
    (ef0 : Expression.eval env vxf0 = xf0) (ef1 : Expression.eval env vxf1 = xf1)
    (ef2 : Expression.eval env vxf2 = xf2) (exdig : (eval env vxdig : Vector (Word (F P)) 4) = xdig)
    (excnt : Expression.eval env vxcnt = xcnt) (extail : Vector.map (Expression.eval env) vxtail = xtail)
    (extlen : Expression.eval env vxtlen = xtlen)
    (emY : (eval env vmY : Vector (Word (F P)) 9) = MY) (emV : (eval env vmV : Vector (Word (F P)) 9) = MV)
    (er3 : (eval env vrho3 : Vector (Word (F P)) 4) = R3)
    (hv0 : Expression.eval env ve0 = eps0) (hv1 : Expression.eval env ve1 = eps1)
    (hv2 : Expression.eval env ve2 = eps2) (hw0 : Expression.eval env vb0 = bt0)
    (hw1 : Expression.eval env vb1 = bt1) (hw2 : Expression.eval env vb2 = bt2)
    {c1v : Var Ext (F P)} {k1 k2 k3 kt kb2 kb3 : ℕ} {Dv DINv DOUTv : Var (ProvableVector Word 4) (F P)}
    {TLv : Vector (Expression (F P)) 10} {a0v a1v a2v a3v d0v d1v d2v d3v : U64 (Expression (F P))}
    (htlen : xtlen = ((t : ℕ) : F P)) (hnx : xn.val < 2 ^ 32) (hrr : xr.val < 2 ^ 32)
    (hcnt : xcnt.val < 2 ^ 32)
    (hR0 : RoundOK k0 0 5 (⟨(lab : F P), xr, xrho, M0, ⟨n0l, n0h⟩, R1,
      ProvableStruct.eval env (⟨#v[⟨ve0, ve1, ve2⟩], #v[], #v[], #v[]⟩ : Var (DrawnCells e0 false) (F P))⟩ :
        RoundMsg 3 e0 false (F P)))
    (hRY : RoundOK kY 0 9 (⟨(lab : F P), xr + 1, R1, MY, ⟨nYl, nYh⟩, R2,
      ProvableStruct.eval env (⟨#v[⟨vb0, vb1, vb2⟩], #v[], #v[], #v[]⟩ : Var (DrawnCells eY false) (F P))⟩ :
        RoundMsg 9 eY false (F P)))
    (hRV : RoundOK kV 0 0 (⟨(lab : F P), xr + 2, R2, MV, ⟨nVl, nVh⟩, R3,
      ProvableStruct.eval env (⟨#v[], #v[], #v[], #v[]⟩ : Var (DrawnCells eV false) (F P))⟩ :
        RoundMsg 9 eV false (F P)))
    (hE0 : ElemW.Spec M0 (wV (ProvableStruct.eval env vm0[0]) (ProvableStruct.eval env vm0[1])
      (ProvableStruct.eval env vm0[2])))
    (hE1 : ElemW.Spec (eval env (e3 vmY 0 lt3_0 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmY 0 lt3_0)[0])
        (ProvableStruct.eval env (e3 vmY 0 lt3_0)[1]) (ProvableStruct.eval env (e3 vmY 0 lt3_0)[2])))
    (hE2 : ElemW.Spec (eval env (e3 vmY 1 lt3_1 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmY 1 lt3_1)[0])
        (ProvableStruct.eval env (e3 vmY 1 lt3_1)[1]) (ProvableStruct.eval env (e3 vmY 1 lt3_1)[2])))
    (hE3 : ElemW.Spec (eval env (e3 vmY 2 lt3_2 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmY 2 lt3_2)[0])
        (ProvableStruct.eval env (e3 vmY 2 lt3_2)[1]) (ProvableStruct.eval env (e3 vmY 2 lt3_2)[2])))
    (hE4 : ElemW.Spec (eval env (e3 vmV 0 lt3_0 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmV 0 lt3_0)[0])
        (ProvableStruct.eval env (e3 vmV 0 lt3_0)[1]) (ProvableStruct.eval env (e3 vmV 0 lt3_0)[2])))
    (hE5 : ElemW.Spec (eval env (e3 vmV 1 lt3_1 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmV 1 lt3_1)[0])
        (ProvableStruct.eval env (e3 vmV 1 lt3_1)[1]) (ProvableStruct.eval env (e3 vmV 1 lt3_1)[2])))
    (hE6 : ElemW.Spec (eval env (e3 vmV 2 lt3_2 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmV 2 lt3_2)[0])
        (ProvableStruct.eval env (e3 vmV 2 lt3_2)[1]) (ProvableStruct.eval env (e3 vmV 2 lt3_2)[2])))
    (hpsc : E3.toE (ProvableStruct.eval env c1v) = Round.roundM 0
      (List.map E3.toE (eval env (#v[⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩] :
        Var (ProvableVector Ext 4) (F P)) : Vector (Ext (F P)) 4).toList)
      (List.map E3.toE (eval env (#v[wE (e3 vmY 0 lt3_0)[0] (e3 vmY 0 lt3_0)[1]
          (e3 vmY 0 lt3_0)[2], wE (e3 vmY 1 lt3_1)[0] (e3 vmY 1 lt3_1)[1]
          (e3 vmY 1 lt3_1)[2], wE (e3 vmY 2 lt3_2)[0] (e3 vmY 2 lt3_2)[1]
          (e3 vmY 2 lt3_2)[2]] : Var (ProvableVector Ext 3) (F P)) : Vector (Ext (F P)) 3).toList)
      (E3.toE (wV (ProvableStruct.eval env vm0[0]) (ProvableStruct.eval env vm0[1])
        (ProvableStruct.eval env vm0[2]))) (E3.toE ⟨bt0, bt1, bt2⟩))
    (hp1 : E3.toE (gE env k1) =
      E3.toE (wV (ProvableStruct.eval env (e3 vmV 1 lt3_1)[0])
        (ProvableStruct.eval env (e3 vmV 1 lt3_1)[1]) (ProvableStruct.eval env (e3 vmV 1 lt3_1)[2])) *
      E3.toE (wV (ProvableStruct.eval env (e3 vmV 1 lt3_1)[0])
        (ProvableStruct.eval env (e3 vmV 1 lt3_1)[1]) (ProvableStruct.eval env (e3 vmV 1 lt3_1)[2])))
    (hp2 : E3.toE (gE env k2) = E3.toE (gE env k1) *
      E3.toE (wV (ProvableStruct.eval env (e3 vmV 2 lt3_2)[0])
        (ProvableStruct.eval env (e3 vmV 2 lt3_2)[1]) (ProvableStruct.eval env (e3 vmV 2 lt3_2)[2])))
    (hp3 : E3.toE (gE env k3) = E3.toE ⟨xf0, xf1, xf2⟩ * E3.toE (gE env k2))
    (ht1 : E3.toE (gE env kt) = E3.toE ⟨eps0, eps1, eps2⟩ *
      E3.toE (ProvableStruct.eval env (E3.subV (wE (e3 vmV 0 lt3_0)[0] (e3 vmV 0 lt3_0)[1]
        (e3 vmV 0 lt3_0)[2]) (vE k3))))
    (hb2 : E3.toE (gE env kb2) = E3.toE ⟨bt0, bt1, bt2⟩ * E3.toE ⟨bt0, bt1, bt2⟩)
    (hb3 : E3.toE (gE env kb3) = E3.toE (gE env kb2) * E3.toE ⟨bt0, bt1, bt2⟩)
    (hlog : LogAppend.Spec t ⟨xdig, xtail, Vector.map (Expression.eval env) (evV vxn ⟨ve0, ve1, ve2⟩
      ⟨vb0, vb1, vb2⟩ (wE (e3 vmV 0 lt3_0)[0] (e3 vmV 0 lt3_0)[1] (e3 vmV 0 lt3_0)[2])
      (wE (e3 vmV 1 lt3_1)[0] (e3 vmV 1 lt3_1)[1] (e3 vmV 1 lt3_1)[2])
      (wE (e3 vmV 2 lt3_2)[0] (e3 vmV 2 lt3_2)[1] (e3 vmV 2 lt3_2)[2])
      (vE kb2) (vE kb3) (E3.subV (vE kt) c1v))⟩
      ⟨(eval env Dv : Vector (Word (F P)) 4), Vector.map (Expression.eval env) TLv⟩)
    (hin : CutHash.Spec (Vector.map (Expression.eval env) (ProvableType.toElements
      (⟨vxn, ⟨vxc0, vxc1, vxc2⟩, ⟨vxe0, vxe1, vxe2⟩, ⟨vxl0, vxl1, vxl2⟩, vxrho, vxr, ⟨vxf0, vxf1, vxf2⟩, vxdig,
        vxcnt, vxtail, vxtlen⟩ : Var K3Cut (F P)))) (eval env DINv : Vector (Word (F P)) 4))
    (hout : CutHash.Spec (Vector.map (Expression.eval env) (ProvableType.toElements
      (cutOut t (⟨vxn, ⟨vxc0, vxc1, vxc2⟩, ⟨vxe0, vxe1, vxe2⟩, ⟨vxl0, vxl1, vxl2⟩, vxrho, vxr,
        ⟨vxf0, vxf1, vxf2⟩, vxdig, vxcnt, vxtail, vxtlen⟩ : Var K3Cut (F P)) c1v ⟨ve0, ve1, ve2⟩
        ⟨vb0, vb1, vb2⟩ vrho3 ⟨Dv, TLv⟩))) (eval env DOUTv : Vector (Word (F P)) 4))
    (hd0 : DWord.Spec (ProvableStruct.eval env DINv[0]) (eval env a0v))
    (hd1 : DWord.Spec (ProvableStruct.eval env DINv[1]) (eval env a1v))
    (hd2 : DWord.Spec (ProvableStruct.eval env DINv[2]) (eval env a2v))
    (hd3 : DWord.Spec (ProvableStruct.eval env DINv[3]) (eval env a3v))
    (hd4 : DWord.Spec (ProvableStruct.eval env DOUTv[0]) (eval env d0v))
    (hd5 : DWord.Spec (ProvableStruct.eval env DOUTv[1]) (eval env d1v))
    (hd6 : DWord.Spec (ProvableStruct.eval env DOUTv[2]) (eval env d2v))
    (hd7 : DWord.Spec (ProvableStruct.eval env DOUTv[3]) (eval env d3v)) :
    ChunkSpecR k3LogState.rel (cuts3 lab) sb3 (fun _ _ => True) (fun _ _ => True) ⟨1, by decide⟩
      ⟨pub, Vector.map (Expression.eval env) (dBytes a0v a1v a2v a3v),
        Vector.map (Expression.eval env) (dBytes d0v d1v d2v d3v)⟩ := by
  rw [drawn_e0, hv0, hv1, hv2] at hR0
  rw [drawn_eY, hw0, hw1, hw2] at hRY
  rw [drawn_eV] at hRV
  rw [eval_e3, emY] at hE1 hE2 hE3
  rw [eval_e3, emV] at hE4 hE5 hE6
  rw [mom_eval, sent_eval, eval_wE, eval_wE, eval_wE] at hpsc
  simp only [List.map_cons, List.map_nil] at hpsc
  rw [Round.toE_eval_subV, eval_wE, eval_vE] at ht1
  have hEV := evV_toList env vxn ⟨ve0, ve1, ve2⟩ ⟨vb0, vb1, vb2⟩ (wE (e3 vmV 0 lt3_0)[0] (e3 vmV 0 lt3_0)[1] (e3 vmV 0 lt3_0)[2])
    (wE (e3 vmV 1 lt3_1)[0] (e3 vmV 1 lt3_1)[1] (e3 vmV 1 lt3_1)[2]) (wE (e3 vmV 2 lt3_2)[0] (e3 vmV 2 lt3_2)[1] (e3 vmV 2 lt3_2)[2]) (vE kb2) (vE kb3) (E3.subV (vE kt) c1v)
  rw [eval_ext3, eval_ext3, hv0, hv1, hv2, hw0, hw1, hw2, eval_wE, eval_wE, eval_wE, eval_vE, eval_vE, ex1]
    at hEV
  have hcst := Round.toE_eval_subV env (vE kt) c1v
  rw [eval_vE] at hcst
  rw [toElems_eval, eval_cut, eval_ext3, eval_ext3, eval_ext3, eval_ext3, ex1, ec0, ec1, ec2, ee0, ee1, ee2,
    el0, el1, el2, exrho, exr, ef0, ef1, ef2, exdig, excnt, extail, extlen] at hin
  rw [toElems_eval, eval_cutOut, eval_cut, eval_ext3, eval_ext3, eval_ext3, eval_ext3, eval_ext3, eval_ext3,
    ex1, ec0, ec1, ec2, ee0, ee1, ee2, el0, el1, el2, exrho, exr, ef0, ef1, ef2, exdig, excnt, extail, extlen,
    hv0, hv1, hv2, hw0, hw1, hw2, er3] at hout
  obtain ⟨DIN, hDIN⟩ : ∃ D : Vector (Word (F P)) 4, (eval env DINv : Vector (Word (F P)) 4) = D := ⟨_, rfl⟩
  obtain ⟨DOUT, hDOUT⟩ : ∃ D : Vector (Word (F P)) 4, (eval env DOUTv : Vector (Word (F P)) 4) = D :=
    ⟨_, rfl⟩
  have eI : ∀ i (h : i < 4), ProvableStruct.eval env DINv[i] = DIN[i] := fun i h => by
    rw [← hDIN, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  have eO : ∀ i (h : i < 4), ProvableStruct.eval env DOUTv[i] = DOUT[i] := fun i h => by
    rw [← hDOUT, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  rw [eI 0 (by decide)] at hd0
  rw [eI 1 (by decide)] at hd1
  rw [eI 2 (by decide)] at hd2
  rw [eI 3 (by decide)] at hd3
  rw [eO 0 (by decide)] at hd4
  rw [eO 1 (by decide)] at hd5
  rw [eO 2 (by decide)] at hd6
  rw [eO 3 (by decide)] at hd7
  rw [hDIN] at hin
  rw [hDOUT] at hout
  rw [NVertex.map_dBytes, NVertex.map_dBytes]
  exact chunk_of_row lab t nP nO ht hlab pub
    ⟨xn, ⟨xc0, xc1, xc2⟩, ⟨xe0, xe1, xe2⟩, ⟨xl0, xl1, xl2⟩, xrho, xr, ⟨xf0, xf1, xf2⟩, xdig, xcnt, xtail, xtlen⟩
    M0 MY MV ⟨n0l, n0h⟩ ⟨nYl, nYh⟩ ⟨nVl, nVh⟩ R1 R2 R3 ⟨eps0, eps1, eps2⟩ ⟨bt0, bt1, bt2⟩
    (wV (ProvableStruct.eval env vm0[0]) (ProvableStruct.eval env vm0[1]) (ProvableStruct.eval env vm0[2]))
    (wV (ProvableStruct.eval env (e3 vmY 0 lt3_0)[0]) (ProvableStruct.eval env (e3 vmY 0 lt3_0)[1])
      (ProvableStruct.eval env (e3 vmY 0 lt3_0)[2]))
    (wV (ProvableStruct.eval env (e3 vmY 1 lt3_1)[0]) (ProvableStruct.eval env (e3 vmY 1 lt3_1)[1])
      (ProvableStruct.eval env (e3 vmY 1 lt3_1)[2]))
    (wV (ProvableStruct.eval env (e3 vmY 2 lt3_2)[0]) (ProvableStruct.eval env (e3 vmY 2 lt3_2)[1])
      (ProvableStruct.eval env (e3 vmY 2 lt3_2)[2]))
    (wV (ProvableStruct.eval env (e3 vmV 0 lt3_0)[0]) (ProvableStruct.eval env (e3 vmV 0 lt3_0)[1])
      (ProvableStruct.eval env (e3 vmV 0 lt3_0)[2]))
    (wV (ProvableStruct.eval env (e3 vmV 1 lt3_1)[0]) (ProvableStruct.eval env (e3 vmV 1 lt3_1)[1])
      (ProvableStruct.eval env (e3 vmV 1 lt3_1)[2]))
    (wV (ProvableStruct.eval env (e3 vmV 2 lt3_2)[0]) (ProvableStruct.eval env (e3 vmV 2 lt3_2)[1])
      (ProvableStruct.eval env (e3 vmV 2 lt3_2)[2]))
    (ProvableStruct.eval env c1v) (gE env k1) (gE env k2) (gE env k3) (gE env kt) (gE env kb2) (gE env kb3)
    (ProvableStruct.eval env (E3.subV (vE kt) c1v))
    htlen hnx hrr hcnt hR0 hRY hRV hE0 hE1 hE2 hE3 hE4 hE5 hE6 hpsc hp1 hp2 hp3 ht1 hb2 hb3 hcst
    (Vector.map (Expression.eval env) (evV vxn ⟨ve0, ve1, ve2⟩ ⟨vb0, vb1, vb2⟩ (wE (e3 vmV 0 lt3_0)[0] (e3 vmV 0 lt3_0)[1] (e3 vmV 0 lt3_0)[2])
      (wE (e3 vmV 1 lt3_1)[0] (e3 vmV 1 lt3_1)[1] (e3 vmV 1 lt3_1)[2]) (wE (e3 vmV 2 lt3_2)[0] (e3 vmV 2 lt3_2)[1] (e3 vmV 2 lt3_2)[2]) (vE kb2) (vE kb3) (E3.subV (vE kt) c1v))) hEV
    ⟨(eval env Dv : Vector (Word (F P)) 4), Vector.map (Expression.eval env) TLv⟩ hlog
    DIN DOUT hin hout (eval env a0v) (eval env a1v) (eval env a2v) (eval env a3v)
    (eval env d0v) (eval env d1v) (eval env d2v) (eval env d3v) hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7

end Facts


theorem eval_subV (env : Environment (F P)) (a b : Var Ext (F P)) :
    ProvableStruct.eval env (E3.subV a b) = subE (ProvableStruct.eval env a) (ProvableStruct.eval env b) := by
  simp [E3.subV, subE, circuit_norm, explicit_provable_type]

set_option linter.all false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
/-- **The honest prover's log claim, in the shape `circuit_proof_start` leaves it**: given the row's
sub-circuit facts and `Honest`'s log clause, the claimed log update is the true one for the event
cells the row computes. -/
theorem log_of_env (env : Environment (F P)) (vxn : Expression (F P)) (xn : F P)
    (vm0 : Vector (Word (Expression (F P))) 3) (vmY vmV : Vector (Word (Expression (F P))) 9)
    (ve0 ve1 ve2 vb0 vb1 vb2 : Expression (F P)) (xf0 xf1 xf2 : F P)
    (xdig : Vector (Word (F P)) 4) (xtail : Vector (F P) 10)
    (M0 : Vector (Word (F P)) 3) (MY MV : Vector (Word (F P)) 9)
    (eps0 eps1 eps2 bt0 bt1 bt2 : F P) (lo : LogAppend.Out (F P))
    (ex1 : Expression.eval env vxn = xn)
    (emY : (eval env vmY : Vector (Word (F P)) 9) = MY) (emV : (eval env vmV : Vector (Word (F P)) 9) = MV)
    (hv0 : Expression.eval env ve0 = eps0) (hv1 : Expression.eval env ve1 = eps1)
    (hv2 : Expression.eval env ve2 = eps2) (hw0 : Expression.eval env vb0 = bt0)
    (hw1 : Expression.eval env vb1 = bt1) (hw2 : Expression.eval env vb2 = bt2)
    {c1v : Var Ext (F P)} {k1 k2 k3 kt kb2 kb3 : ℕ}
    (hon0 : ElemW.Honest M0) (hon1 : ElemW.Honest (e3 MY 0 lt3_0)) (hon2 : ElemW.Honest (e3 MY 1 lt3_1))
    (hon3 : ElemW.Honest (e3 MY 2 lt3_2)) (hon4 : ElemW.Honest (e3 MV 0 lt3_0))
    (hon5 : ElemW.Honest (e3 MV 1 lt3_1)) (hon6 : ElemW.Honest (e3 MV 2 lt3_2))
    (H : ∀ (mu s0 s1 s2 v0 v1 v2 c1 p1 p2 p3 t1 b2 b3 : Ext (F P)),
      ElemW.Spec M0 mu → ElemW.Spec (e3 MY 0 lt3_0) s0 → ElemW.Spec (e3 MY 1 lt3_1) s1 →
      ElemW.Spec (e3 MY 2 lt3_2) s2 → ElemW.Spec (e3 MV 0 lt3_0) v0 →
      ElemW.Spec (e3 MV 1 lt3_1) v1 → ElemW.Spec (e3 MV 2 lt3_2) v2 →
      Round.roundSpec 3 0 ⟨mu, #v[s0, s1, s2], #v[⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩], ⟨bt0, bt1, bt2⟩⟩ c1 →
      E3.mulSpec ⟨v1, v1⟩ p1 → E3.mulSpec ⟨p1, v2⟩ p2 → E3.mulSpec ⟨⟨xf0, xf1, xf2⟩, p2⟩ p3 →
      E3.mulSpec ⟨⟨eps0, eps1, eps2⟩, subE v0 p3⟩ t1 → E3.mulSpec ⟨⟨bt0, bt1, bt2⟩, ⟨bt0, bt1, bt2⟩⟩ b2 →
      E3.mulSpec ⟨b2, ⟨bt0, bt1, bt2⟩⟩ b3 →
      LogAppend.Spec t ⟨xdig, xtail, evVal xn ⟨eps0, eps1, eps2⟩ ⟨bt0, bt1, bt2⟩ v0 v1 v2 b2 b3 (subE t1 c1)⟩ lo)
    (hE0 : ElemW.Honest M0 →
      ElemW.Spec M0 (wV (ProvableStruct.eval env vm0[0]) (ProvableStruct.eval env vm0[1])
      (ProvableStruct.eval env vm0[2])))
    (hE1 : ElemW.Honest (eval env (e3 vmY 0 lt3_0 : Var (ProvableVector Word 3) (F P))) →
      ElemW.Spec (eval env (e3 vmY 0 lt3_0 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmY 0 lt3_0)[0])
        (ProvableStruct.eval env (e3 vmY 0 lt3_0)[1]) (ProvableStruct.eval env (e3 vmY 0 lt3_0)[2])))
    (hE2 : ElemW.Honest (eval env (e3 vmY 1 lt3_1 : Var (ProvableVector Word 3) (F P))) →
      ElemW.Spec (eval env (e3 vmY 1 lt3_1 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmY 1 lt3_1)[0])
        (ProvableStruct.eval env (e3 vmY 1 lt3_1)[1]) (ProvableStruct.eval env (e3 vmY 1 lt3_1)[2])))
    (hE3 : ElemW.Honest (eval env (e3 vmY 2 lt3_2 : Var (ProvableVector Word 3) (F P))) →
      ElemW.Spec (eval env (e3 vmY 2 lt3_2 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmY 2 lt3_2)[0])
        (ProvableStruct.eval env (e3 vmY 2 lt3_2)[1]) (ProvableStruct.eval env (e3 vmY 2 lt3_2)[2])))
    (hE4 : ElemW.Honest (eval env (e3 vmV 0 lt3_0 : Var (ProvableVector Word 3) (F P))) →
      ElemW.Spec (eval env (e3 vmV 0 lt3_0 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmV 0 lt3_0)[0])
        (ProvableStruct.eval env (e3 vmV 0 lt3_0)[1]) (ProvableStruct.eval env (e3 vmV 0 lt3_0)[2])))
    (hE5 : ElemW.Honest (eval env (e3 vmV 1 lt3_1 : Var (ProvableVector Word 3) (F P))) →
      ElemW.Spec (eval env (e3 vmV 1 lt3_1 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmV 1 lt3_1)[0])
        (ProvableStruct.eval env (e3 vmV 1 lt3_1)[1]) (ProvableStruct.eval env (e3 vmV 1 lt3_1)[2])))
    (hE6 : ElemW.Honest (eval env (e3 vmV 2 lt3_2 : Var (ProvableVector Word 3) (F P))) →
      ElemW.Spec (eval env (e3 vmV 2 lt3_2 : Var (ProvableVector Word 3) (F P)))
      (wV (ProvableStruct.eval env (e3 vmV 2 lt3_2)[0])
        (ProvableStruct.eval env (e3 vmV 2 lt3_2)[1]) (ProvableStruct.eval env (e3 vmV 2 lt3_2)[2])))
    (hpsc : E3.toE (ProvableStruct.eval env c1v) = Round.roundM 0
      (List.map E3.toE (eval env (#v[⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩] :
        Var (ProvableVector Ext 4) (F P)) : Vector (Ext (F P)) 4).toList)
      (List.map E3.toE (eval env (#v[wE (e3 vmY 0 lt3_0)[0] (e3 vmY 0 lt3_0)[1]
          (e3 vmY 0 lt3_0)[2], wE (e3 vmY 1 lt3_1)[0] (e3 vmY 1 lt3_1)[1]
          (e3 vmY 1 lt3_1)[2], wE (e3 vmY 2 lt3_2)[0] (e3 vmY 2 lt3_2)[1]
          (e3 vmY 2 lt3_2)[2]] : Var (ProvableVector Ext 3) (F P)) : Vector (Ext (F P)) 3).toList)
      (E3.toE (wV (ProvableStruct.eval env vm0[0]) (ProvableStruct.eval env vm0[1])
        (ProvableStruct.eval env vm0[2]))) (E3.toE ⟨bt0, bt1, bt2⟩))
    (hp1 : E3.toE (gE env k1) =
      E3.toE (wV (ProvableStruct.eval env (e3 vmV 1 lt3_1)[0])
        (ProvableStruct.eval env (e3 vmV 1 lt3_1)[1]) (ProvableStruct.eval env (e3 vmV 1 lt3_1)[2])) *
      E3.toE (wV (ProvableStruct.eval env (e3 vmV 1 lt3_1)[0])
        (ProvableStruct.eval env (e3 vmV 1 lt3_1)[1]) (ProvableStruct.eval env (e3 vmV 1 lt3_1)[2])))
    (hp2 : E3.toE (gE env k2) = E3.toE (gE env k1) *
      E3.toE (wV (ProvableStruct.eval env (e3 vmV 2 lt3_2)[0])
        (ProvableStruct.eval env (e3 vmV 2 lt3_2)[1]) (ProvableStruct.eval env (e3 vmV 2 lt3_2)[2])))
    (hp3 : E3.toE (gE env k3) = E3.toE ⟨xf0, xf1, xf2⟩ * E3.toE (gE env k2))
    (ht1 : E3.toE (gE env kt) = E3.toE ⟨eps0, eps1, eps2⟩ *
      E3.toE (ProvableStruct.eval env (E3.subV (wE (e3 vmV 0 lt3_0)[0] (e3 vmV 0 lt3_0)[1]
        (e3 vmV 0 lt3_0)[2]) (vE k3))))
    (hb2 : E3.toE (gE env kb2) = E3.toE ⟨bt0, bt1, bt2⟩ * E3.toE ⟨bt0, bt1, bt2⟩)
    (hb3 : E3.toE (gE env kb3) = E3.toE (gE env kb2) * E3.toE ⟨bt0, bt1, bt2⟩)
     :
    LogAppend.Spec t ⟨xdig, xtail, Vector.map (Expression.eval env) (evV vxn ⟨ve0, ve1, ve2⟩
      ⟨vb0, vb1, vb2⟩ (wE (e3 vmV 0 lt3_0)[0] (e3 vmV 0 lt3_0)[1] (e3 vmV 0 lt3_0)[2])
      (wE (e3 vmV 1 lt3_1)[0] (e3 vmV 1 lt3_1)[1] (e3 vmV 1 lt3_1)[2])
      (wE (e3 vmV 2 lt3_2)[0] (e3 vmV 2 lt3_2)[1] (e3 vmV 2 lt3_2)[2])
      (vE kb2) (vE kb3) (E3.subV (vE kt) c1v))⟩ lo := by
  have h1 := hE1 (by rw [eval_e3, emY]; exact hon1)
  have h2 := hE2 (by rw [eval_e3, emY]; exact hon2)
  have h3 := hE3 (by rw [eval_e3, emY]; exact hon3)
  have h4 := hE4 (by rw [eval_e3, emV]; exact hon4)
  have h5 := hE5 (by rw [eval_e3, emV]; exact hon5)
  have h6 := hE6 (by rw [eval_e3, emV]; exact hon6)
  rw [eval_e3, emY] at h1 h2 h3
  rw [eval_e3, emV] at h4 h5 h6
  rw [mom_eval, sent_eval, eval_wE, eval_wE, eval_wE] at hpsc
  simp only [List.map_cons, List.map_nil] at hpsc
  rw [eval_subV, eval_wE, eval_vE] at ht1
  rw [eval_evV, eval_ext3, eval_ext3, hv0, hv1, hv2, hw0, hw1, hw2, eval_wE, eval_wE, eval_wE, eval_vE,
    eval_vE, eval_vE, ex1]
  exact H _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hE0 hon0) h1 h2 h3 h4 h5 h6
    (by unfold Round.roundSpec; exact hpsc) hp1 hp2 hp3 ht1 hb2 hb3


/-! ## Soundness of the chunk row -/

/-- Destructure a 32-fold conjunction in one step (keeps the row's proof term small). -/
theorem elim32 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 G : Prop} (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13 ∧ a14 ∧ a15 ∧ a16 ∧ a17 ∧ a18 ∧ a19 ∧ a20 ∧ a21 ∧ a22 ∧ a23 ∧ a24 ∧ a25 ∧ a26 ∧ a27 ∧ a28 ∧ a29 ∧ a30 ∧ a31 ∧ a32) (k : a1 → a2 → a3 → a4 → a5 → a6 → a7 → a8 → a9 → a10 → a11 → a12 → a13 → a14 → a15 → a16 → a17 → a18 → a19 → a20 → a21 → a22 → a23 → a24 → a25 → a26 → a27 → a28 → a29 → a30 → a31 → a32 → G) : G := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := h
  exact k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32


set_option maxHeartbeats 8000000 in
/-- **Soundness of the K3 chunk row**: when its constraints hold and its pulled round facts meet
their guarantees, the emitted chunk fact meets its guarantee (the forward `ChunkSpecR` for chunk 1). -/
theorem soundness (hlab : lab < P) :
    GeneralFormalCircuit.Soundness (Input := In nP nO) (Output := unit) (F P)
      (main lab t nP nO ht) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, ElemW.circuit, CutHash.circuit, DWord.circuit, DWord.Spec,
    roundChannel, chunkChannel, LogTable.Pull.circuit, Round.PscRound, Round.roundSpec, E3.Mul, E3.mulSpec,
    Gadgets.ToBits.rangeCheck]
  intro _
  obtain ⟨-, ⟨ex1, ⟨ec0, ec1, ec2⟩, ⟨ee0, ee1, ee2⟩, ⟨el0, el1, el2⟩, exrho, exr, ⟨ef0, ef1, ef2⟩, exdig,
    excnt, extail, extlen⟩, -, emY, emV, -, -, -, -, -, er3, ⟨hv0, hv1, hv2⟩, ⟨hw0, hw1, hw2⟩, ⟨elod, elot⟩, -⟩ := h_input
  subst elod elot
  exact elim32 h_holds (chunk_of_env lab t nP nO ht hlab env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨input_pub_commitment, input_pub_prompt, input_pub_output⟩ ex1 ec0 ec1 ec2 ee0 ee1 ee2 el0 el1 el2 exrho
    exr ef0 ef1 ef2 exdig excnt extail extlen emY emV er3 hv0 hv1 hv2 hw0 hw1 hw2)


/-! ## Completeness of the chunk row -/

/-- **What the honest prover's row needs**: the tail length and the counters' ranges, the three
pulled round facts, canonical message words, and an `Ok` input digest. -/
@[irreducible] def Honest (i : In nP nO (F P)) : Prop :=
  i.x.tlen = ((t : ℕ) : F P) ∧ i.x.next.val < 2 ^ 32 ∧ i.x.r.val < 2 ^ 32 ∧ i.x.cnt.val < 2 ^ 32 ∧
  RoundOK k0 0 5 (⟨(lab : F P), i.x.r, i.x.rho, i.m0, i.n0, i.rho1, ⟨#v[i.eps], #v[], #v[], #v[]⟩⟩ :
    RoundMsg 3 e0 false (F P)) ∧
  RoundOK kY 0 9 (⟨(lab : F P), i.x.r + 1, i.rho1, i.mY, i.nY, i.rho2, ⟨#v[i.beta], #v[], #v[], #v[]⟩⟩ :
    RoundMsg 9 eY false (F P)) ∧
  RoundOK kV 0 0 (⟨(lab : F P), i.x.r + 2, i.rho2, i.mV, i.nV, i.rho3, ⟨#v[], #v[], #v[], #v[]⟩⟩ :
    RoundMsg 9 eV false (F P)) ∧
  ElemW.Honest i.m0 ∧ ElemW.Honest (e3 i.mY 0 lt3_0) ∧ ElemW.Honest (e3 i.mY 1 lt3_1) ∧
  ElemW.Honest (e3 i.mY 2 lt3_2) ∧ ElemW.Honest (e3 i.mV 0 lt3_0) ∧ ElemW.Honest (e3 i.mV 1 lt3_1) ∧
  ElemW.Honest (e3 i.mV 2 lt3_2) ∧ (∀ k : Fin 4, i.x.dig[k].Ok) ∧
  -- the claimed log update is the true one, for the values the row's sub-circuits determine
  ∀ (mu s0 s1 s2 v0 v1 v2 c1 p1 p2 p3 t1 b2 b3 : Ext (F P)),
    ElemW.Spec i.m0 mu → ElemW.Spec (e3 i.mY 0 lt3_0) s0 → ElemW.Spec (e3 i.mY 1 lt3_1) s1 →
    ElemW.Spec (e3 i.mY 2 lt3_2) s2 → ElemW.Spec (e3 i.mV 0 lt3_0) v0 →
    ElemW.Spec (e3 i.mV 1 lt3_1) v1 → ElemW.Spec (e3 i.mV 2 lt3_2) v2 →
    Round.roundSpec 3 0 ⟨mu, #v[s0, s1, s2], #v[⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩], i.beta⟩ c1 →
    E3.mulSpec ⟨v1, v1⟩ p1 → E3.mulSpec ⟨p1, v2⟩ p2 → E3.mulSpec ⟨i.x.fac, p2⟩ p3 →
    E3.mulSpec ⟨i.eps, subE v0 p3⟩ t1 → E3.mulSpec ⟨i.beta, i.beta⟩ b2 → E3.mulSpec ⟨b2, i.beta⟩ b3 →
    LogAppend.Spec t ⟨i.x.dig, i.x.tail, evVal i.x.next i.eps i.beta v0 v1 v2 b2 b3 (subE t1 c1)⟩ i.lo

/-- `Honest`'s canonical-word clauses, for any input (so a proof never unfolds `Honest` on the
row's big input literal). -/
theorem honest_elem {i : In nP nO (F P)} (h : Honest lab t nP nO i) :
    ElemW.Honest i.m0 ∧ ElemW.Honest (e3 i.mY 0 lt3_0) ∧ ElemW.Honest (e3 i.mY 1 lt3_1) ∧
    ElemW.Honest (e3 i.mY 2 lt3_2) ∧ ElemW.Honest (e3 i.mV 0 lt3_0) ∧ ElemW.Honest (e3 i.mV 1 lt3_1) ∧
    ElemW.Honest (e3 i.mV 2 lt3_2) := by
  unfold Honest at h
  obtain ⟨-, -, -, -, -, -, -, o0, o1, o2, o3, o4, o5, o6, -, -⟩ := h
  exact ⟨o0, o1, o2, o3, o4, o5, o6⟩

/-- `Honest`'s log clause, for any input. -/
theorem honest_log {i : In nP nO (F P)} (h : Honest lab t nP nO i) :
    ∀ (mu s0 s1 s2 v0 v1 v2 c1 p1 p2 p3 t1 b2 b3 : Ext (F P)),
    ElemW.Spec i.m0 mu → ElemW.Spec (e3 i.mY 0 lt3_0) s0 → ElemW.Spec (e3 i.mY 1 lt3_1) s1 →
    ElemW.Spec (e3 i.mY 2 lt3_2) s2 → ElemW.Spec (e3 i.mV 0 lt3_0) v0 →
    ElemW.Spec (e3 i.mV 1 lt3_1) v1 → ElemW.Spec (e3 i.mV 2 lt3_2) v2 →
    Round.roundSpec 3 0 ⟨mu, #v[s0, s1, s2], #v[⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩], i.beta⟩ c1 →
    E3.mulSpec ⟨v1, v1⟩ p1 → E3.mulSpec ⟨p1, v2⟩ p2 → E3.mulSpec ⟨i.x.fac, p2⟩ p3 →
    E3.mulSpec ⟨i.eps, subE v0 p3⟩ t1 → E3.mulSpec ⟨i.beta, i.beta⟩ b2 → E3.mulSpec ⟨b2, i.beta⟩ b3 →
    LogAppend.Spec t ⟨i.x.dig, i.x.tail, evVal i.x.next i.eps i.beta v0 v1 v2 b2 b3 (subE t1 c1)⟩ i.lo := by
  unfold Honest at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Destructure a 25-fold conjunction in one step. -/
theorem elim25 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 G : Prop} (h : a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ a10 ∧ a11 ∧ a12 ∧ a13 ∧ a14 ∧ a15 ∧ a16 ∧ a17 ∧ a18 ∧ a19 ∧ a20 ∧ a21 ∧ a22 ∧ a23 ∧ a24 ∧ a25) (k : a1 → a2 → a3 → a4 → a5 → a6 → a7 → a8 → a9 → a10 → a11 → a12 → a13 → a14 → a15 → a16 → a17 → a18 → a19 → a20 → a21 → a22 → a23 → a24 → a25 → G) : G := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩ := h
  exact k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25

set_option maxHeartbeats 4000000 in
/-- **The honest row's obligations**, in the shape `circuit_proof_start` leaves them. -/
theorem complete_of (env : Environment (F P)) (vmY vmV : Vector (Word (Expression (F P))) 9)
    (ve0 ve1 ve2 vb0 vb1 vb2 : Expression (F P))
    (xn xr xcnt xtlen xc0 xc1 xc2 xe0 xe1 xe2 xl0 xl1 xl2 xf0 xf1 xf2 : F P)
    (xrho xdig : Vector (Word (F P)) 4) (xtail : Vector (F P) 10)
    (M0 : Vector (Word (F P)) 3) (MY MV : Vector (Word (F P)) 9) (R1 R2 R3 : Vector (Word (F P)) 4)
    (n0l n0h nYl nYh nVl nVh eps0 eps1 eps2 bt0 bt1 bt2 mult : F P) (lo : LogAppend.Out (F P))
    (pub : PubIn nP nO (F P))
    (emY : (eval env vmY : Vector (Word (F P)) 9) = MY) (emV : (eval env vmV : Vector (Word (F P)) 9) = MV)
    (hv0 : Expression.eval env ve0 = eps0) (hv1 : Expression.eval env ve1 = eps1)
    (hv2 : Expression.eval env ve2 = eps2) (hw0 : Expression.eval env vb0 = bt0)
    (hw1 : Expression.eval env vb1 = bt1) (hw2 : Expression.eval env vb2 = bt2)
    {a b : Vector (F P) 42} {DINv DOUTv : Var (ProvableVector Word 4) (F P)}
    (h : Honest lab t nP nO ⟨pub, ⟨xn, ⟨xc0, xc1, xc2⟩, ⟨xe0, xe1, xe2⟩, ⟨xl0, xl1, xl2⟩, xrho, xr, ⟨xf0, xf1, xf2⟩, xdig, xcnt, xtail, xtlen⟩, M0, MY, MV, ⟨n0l, n0h⟩, ⟨nYl, nYh⟩, ⟨nVl, nVh⟩, R1, R2, R3,
      ⟨eps0, eps1, eps2⟩, ⟨bt0, bt1, bt2⟩, lo, mult⟩)
    (hin : CutHash.Spec a (eval env DINv : Vector (Word (F P)) 4))
    (hout : CutHash.Spec b (eval env DOUTv : Vector (Word (F P)) 4)) {Q : Prop} (hQ : Q) :
    xtlen = ((t : ℕ) : F P) ∧ xn.val < 2 ^ 32 ∧ xr.val < 2 ^ 32 ∧ xcnt.val < 2 ^ 32 ∧
    RoundOK k0 0 5 (⟨(lab : F P), xr, xrho, M0, ⟨n0l, n0h⟩, R1,
      ProvableStruct.eval env (⟨#v[⟨ve0, ve1, ve2⟩], #v[], #v[], #v[]⟩ : Var (DrawnCells e0 false) (F P))⟩ :
        RoundMsg 3 e0 false (F P)) ∧
    RoundOK kY 0 9 (⟨(lab : F P), xr + 1, R1, MY, ⟨nYl, nYh⟩, R2,
      ProvableStruct.eval env (⟨#v[⟨vb0, vb1, vb2⟩], #v[], #v[], #v[]⟩ : Var (DrawnCells eY false) (F P))⟩ :
        RoundMsg 9 eY false (F P)) ∧
    RoundOK kV 0 0 (⟨(lab : F P), xr + 2, R2, MV, ⟨nVl, nVh⟩, R3,
      ProvableStruct.eval env (⟨#v[], #v[], #v[], #v[]⟩ : Var (DrawnCells eV false) (F P))⟩ :
        RoundMsg 9 eV false (F P)) ∧
    ElemW.Honest M0 ∧
    ElemW.Honest (eval env (e3 vmY 0 lt3_0 : Var (ProvableVector Word 3) (F P))) ∧
    ElemW.Honest (eval env (e3 vmY 1 lt3_1 : Var (ProvableVector Word 3) (F P))) ∧
    ElemW.Honest (eval env (e3 vmY 2 lt3_2 : Var (ProvableVector Word 3) (F P))) ∧
    ElemW.Honest (eval env (e3 vmV 0 lt3_0 : Var (ProvableVector Word 3) (F P))) ∧
    ElemW.Honest (eval env (e3 vmV 1 lt3_1 : Var (ProvableVector Word 3) (F P))) ∧
    ElemW.Honest (eval env (e3 vmV 2 lt3_2 : Var (ProvableVector Word 3) (F P))) ∧
    Q ∧
    (ProvableStruct.eval env DINv[0]).Ok ∧ (ProvableStruct.eval env DINv[1]).Ok ∧
    (ProvableStruct.eval env DINv[2]).Ok ∧ (ProvableStruct.eval env DINv[3]).Ok ∧
    (ProvableStruct.eval env DOUTv[0]).Ok ∧ (ProvableStruct.eval env DOUTv[1]).Ok ∧
    (ProvableStruct.eval env DOUTv[2]).Ok ∧ (ProvableStruct.eval env DOUTv[3]).Ok := by
  unfold Honest at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -, -⟩ := h
  obtain ⟨DIN, hDIN⟩ : ∃ D : Vector (Word (F P)) 4, (eval env DINv : Vector (Word (F P)) 4) = D := ⟨_, rfl⟩
  obtain ⟨DOUT, hDOUT⟩ : ∃ D : Vector (Word (F P)) 4, (eval env DOUTv : Vector (Word (F P)) 4) = D :=
    ⟨_, rfl⟩
  have eI : ∀ i (h : i < 4), ProvableStruct.eval env DINv[i] = DIN[i] := fun i h => by
    rw [← hDIN, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  have eO : ∀ i (h : i < 4), ProvableStruct.eval env DOUTv[i] = DOUT[i] := fun i h => by
    rw [← hDOUT, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  rw [hDIN] at hin
  rw [hDOUT] at hout
  rw [drawn_e0, hv0, hv1, hv2, drawn_eY, hw0, hw1, hw2, drawn_eV, eval_e3, eval_e3, eval_e3, eval_e3, eval_e3,
    eval_e3, emY, emV, eI 0 (by decide), eI 1 (by decide), eI 2 (by decide), eI 3 (by decide),
    eO 0 (by decide), eO 1 (by decide), eO 2 (by decide), eO 3 (by decide)]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hQ, hin.1 0, hin.1 1, hin.1 2, hin.1 3,
    hout.1 0, hout.1 1, hout.1 2, hout.1 3⟩

set_option linter.all false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 40000000 in
/-- **Completeness of the K3 chunk row** for an honest prover (`Honest`). Kept in separate steps
(`refine`, `have`, `exact`): as one `exact elim25 … (complete_of … (log_of_env …))` it did not finish in
3 h (docs/lean-pitfalls.md). -/
theorem completeness : GeneralFormalCircuit.Completeness (Input := In nP nO) (Output := unit) (F P)
    (main lab t nP nO ht) (fun i _ _ => Honest lab t nP nO i) (fun _ _ _ => True) := by
  circuit_proof_start [main, ElemW.circuit, CutHash.circuit, DWord.circuit, DWord.Spec,
    roundChannel, chunkChannel, LogTable.Pull.circuit, Round.PscRound, Round.roundSpec, E3.Mul, E3.mulSpec,
    Gadgets.ToBits.rangeCheck]
  have hO := honest_elem lab t nP nO h_assumptions
  have hL := honest_log lab t nP nO h_assumptions
  refine elim25 h_env (fun e0 e1 e2 e3' e4 e5 e6 epsc ep1 ep2 ep3 et1 eb2 eb3 _ hin hout _ _ _ _ _ _ _ _ => ?_)
  have hlog := log_of_env t env.toEnvironment (ex1 := h_input.2.1.1) (emY := h_input.2.2.2.1)
    (emV := h_input.2.2.2.2.1) (hv0 := h_input.2.2.2.2.2.2.2.2.2.2.2.1.1)
    (hv1 := h_input.2.2.2.2.2.2.2.2.2.2.2.1.2.1) (hv2 := h_input.2.2.2.2.2.2.2.2.2.2.2.1.2.2)
    (hw0 := h_input.2.2.2.2.2.2.2.2.2.2.2.2.1.1) (hw1 := h_input.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
    (hw2 := h_input.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2) (hon0 := hO.1) (hon1 := hO.2.1) (hon2 := hO.2.2.1)
    (hon3 := hO.2.2.2.1) (hon4 := hO.2.2.2.2.1) (hon5 := hO.2.2.2.2.2.1) (hon6 := hO.2.2.2.2.2.2)
    (H := hL) (hE0 := e0) (hE1 := e1) (hE2 := e2)
    (hE3 := e3') (hE4 := e4) (hE5 := e5) (hE6 := e6) (hpsc := epsc) (hp1 := ep1) (hp2 := ep2)
    (hp3 := ep3) (ht1 := et1) (hb2 := eb2) (hb3 := eb3)
  exact complete_of lab t nP nO env.toEnvironment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h_input.2.2.2.1) (h_input.2.2.2.2.1)
    (h_input.2.2.2.2.2.2.2.2.2.2.2.1.1) (h_input.2.2.2.2.2.2.2.2.2.2.2.1.2.1)
    (h_input.2.2.2.2.2.2.2.2.2.2.2.1.2.2) (h_input.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
    (h_input.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1) (h_input.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2) h_assumptions hin hout hlog

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The K3 chunk row** as a general circuit: it emits the chunk fact, whose guarantee is the
forward `ChunkSpecR` (`soundness`); an honest prover can fill it (`completeness`). -/
def chunkRow (hlab : lab < P) : GeneralFormalCircuit (F P) (In nP nO) unit where
  name := "k3chunk"
  main := main lab t nP nO ht
  elaborated := elaborated lab t nP nO ht
  Spec _ _ _ := True
  ProverAssumptions i _ _ := Honest lab t nP nO i
  channelsWithRequirements := [(chunkChannel lab nP nO).toRaw]
  soundness := soundness lab t nP nO ht hlab
  completeness := completeness lab t nP nO ht

end FlashVerify.Pilot.K3Chunk
