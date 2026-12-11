import FlashVerify.Lane.Layers.K5GroupSeq
import FlashVerify.Lane.Layers.K5RunStep
import FlashVerify.Lane.Layers.HA.Heard
import FlashVerify.Pilot.LogTable

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the group step's shared row pieces

* `ElemsW n`: the `n` elements of a message of `3 n` words (K5-C's `ElemW` per element);
  `elems_eq`: the cells mean upstream's `elems3` of the words.
* `rel_step`: the cut relation `R5G` carried over one round: cells representing a state, a log
  update of a multiple of 10 cells that are the codes of the round's events, and output cells whose
  core means the new hearing state, represent the new state (the log through `HA.view_append`).
* `chain_of_round`: the round fact at the carried chain value gives the group's `chainStep`;
  `stepAt_of`: the plan entry, the chain step and `hstep` give the group's step.
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE addE subE mulE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Log (canonE eOfExt splitOf)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev evOfW writesOf)
open Air.Flat

/-! ## 1. A message's elements -/

/-- Element `i`'s three words. -/
def tri {α : Type} {n : ℕ} (v : Vector α (3 * n)) (i : Fin n) : Vector α 3 :=
  #v[v[3 * i.val]'(by omega), v[3 * i.val + 1]'(by omega), v[3 * i.val + 2]'(by omega)]

theorem eval_tri {n : ℕ} (env : Environment (F P)) (v : Var (ProvableVector Word (3 * n)) (F P))
    (i : Fin n) :
    eval env (tri v i : Var (ProvableVector Word 3) (F P)) = tri (eval env v : Vector (Word (F P)) (3 * n)) i := by
  rw [eval_vector, eval_vector]
  simp [tri]

namespace ElemsW

variable (n : ℕ) [NeZero n]

def main (msg : Var (ProvableVector Word (3 * n)) (F P)) : Circuit (F P) (Var (ProvableVector Ext n) (F P)) :=
  Circuit.mapFinRange n fun i => K5C.ElemW.circuit (tri msg i)

instance elaborated : ElaboratedCircuit (F P) (ProvableVector Word (3 * n)) (ProvableVector Ext n) (main n) := by
  elaborate_circuit

def Spec (msg : Vector (Word (F P)) (3 * n)) (o : Vector (Ext (F P)) n) : Prop :=
  ∀ i : Fin n, K5C.ElemW.Spec (tri msg i) o[i]

def Honest (msg : Vector (Word (F P)) (3 * n)) : Prop := ∀ i : Fin n, K5C.ElemW.Honest (tri msg i)

theorem soundness : GeneralFormalCircuit.Soundness (Input := ProvableVector Word (3 * n))
    (Output := ProvableVector Ext n) (F P) (main n) (fun _ _ => True) (fun m o _ => Spec n m o) := by
  circuit_proof_start [main, K5C.ElemW.circuit]
  intro i
  have h := h_holds i
  rw [← h_input, ← eval_tri]
  first
    | exact h
    | simpa [circuit_norm] using h
    | (convert h using 1; simp [circuit_norm, eval_vector])

theorem completeness : GeneralFormalCircuit.Completeness (Input := ProvableVector Word (3 * n))
    (Output := ProvableVector Ext n) (F P) (main n) (fun m _ _ => Honest n m) (fun _ _ _ => True) := by
  circuit_proof_start [main, K5C.ElemW.circuit]
  intro i
  rw [eval_tri, h_input]
  exact h_assumptions i

def circuit : GeneralFormalCircuit (F P) (ProvableVector Word (3 * n)) (ProvableVector Ext n) where
  main := main n
  elaborated := elaborated n
  Spec m o _ := Spec n m o
  ProverAssumptions m _ _ := Honest n m
  soundness := soundness n
  completeness := completeness n

end ElemsW

theorem elems3_cons (a b c : UInt64) (l : List UInt64) :
    K3S.elems3 (a :: b :: c :: l) = OnBytes.E.ofTriple (a, b, c) :: K3S.elems3 l := rfl

theorem elems3_length : ∀ (l : List UInt64), (K3S.elems3 l).length = l.length / 3
  | a :: b :: c :: l => by
    rw [elems3_cons, List.length_cons, elems3_length l]
    simp only [List.length_cons]
    omega
  | [] => by simp [K3S.elems3]
  | [_] => by simp [K3S.elems3]
  | [_, _] => by simp [K3S.elems3]

theorem elems3_get : ∀ (l : List UInt64) (i : ℕ) (h : 3 * i + 2 < l.length),
    (K3S.elems3 l)[i]? = some (OnBytes.E.ofTriple (l[3 * i], l[3 * i + 1], l[3 * i + 2]))
  | a :: b :: c :: l, 0, _ => rfl
  | a :: b :: c :: l, i + 1, h => by
    rw [elems3_cons, List.getElem?_cons_succ, elems3_get l i (by simp at h; omega)]
    congr 2
  | [], _, h => absurd h (by simp)
  | [_], _, h => absurd h (by simp)
  | [_, _], _, h => absurd h (by simp)

/-- **The elements' cells mean upstream's `elems3` of the words.** -/
theorem elems_eq {n : ℕ} {msg : Vector (Word (F P)) (3 * n)} {o : Vector (Ext (F P)) n}
    (h : ∀ i : Fin n, K5C.ElemW.Spec (tri msg i) o[i]) :
    K3S.elems3 (msg.toList.map Word.toU) = o.toList.map eOfExt := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [elems3_get _ i (by simp; omega)]
    rw [List.getElem?_map, Vector.getElem?_toList, Vector.getElem?_eq_getElem hi, Option.map_some]
    congr 1
    have e := K5C.ElemW.ofTriple_eq (h ⟨i, hi⟩)
    simp only [tri, Vector.getElem_mk, List.getElem_map, Vector.getElem_toList] at e ⊢
    simpa [Fin.getElem_fin] using e
  · rw [List.getElem?_eq_none (by rw [elems3_length]; simp; omega),
      List.getElem?_eq_none (by simp; omega)]

/-- **Every word of the message is below the prime** (the first conjunct of each element's
`K5C.ElemW.Spec`, i.e. the chunk circuit's `DrawL` on every sent word). At the CHUNK-CIRCUIT layer:
this is what the cells give, read off as the words `stepAt` sends. -/
theorem elemsW_lt {n : ℕ} {msg : Vector (Word (F P)) (3 * n)} {o : Vector (Ext (F P)) n}
    (h : ∀ i : Fin n, K5C.ElemW.Spec (tri msg i) o[i]) :
    ∀ x ∈ msg.toList.map Word.toU, x.toNat < P := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hj' : j < 3 * n := by simpa using hj
  obtain ⟨q, hq⟩ : ∃ q, j = 3 * q ∨ j = 3 * q + 1 ∨ j = 3 * q + 2 := ⟨j / 3, by omega⟩
  have hqn : q < n := by omega
  have hb := (h ⟨q, hqn⟩).1
  rcases hq with rfl | rfl | rfl
  · have h0 := (hb 0).2
    simpa [tri, Fin.getElem_fin, Vector.getElem_toList] using h0
  · have h1 := (hb 1).2
    simpa [tri, Fin.getElem_fin, Vector.getElem_toList] using h1
  · have h2 := (hb 2).2
    simpa [tri, Fin.getElem_fin, Vector.getElem_toList] using h2

/-! ## 2. The cut relation over one round -/

theorem rel_core {x : GCut (F P)} {s : GS} (h : R5G.Rel x s) : gCompact s = some (coreOf x) := by
  have h1 := h.1
  simp only [R5G, Contract.Ledger.LogStateFor.rel, StateRelR.ofLogs, gLogState, splitOf] at h1
  revert h1
  cases gCompact s with
  | none => intro h1; cases h1
  | some c => intro h1; rw [Sum.inl.inj h1]

theorem compact_parts {s : GS} {c : Core} (h : gCompact s = some c) :
    c = ⟨s.rho, s.h.claim, s.h.beta, s.h.tp, s.h.vw⟩ ∧ ∀ n ∈ s.h.ev.flatMap Ser.enc, n < P := by
  unfold gCompact at h
  split_ifs at h with hc
  exact ⟨(Option.some.inj h).symm, hc.2.2.2.2⟩

theorem compact_of {s : GS} (c1 : canonE s.h.claim) (c2 : canonE s.h.beta) (c3 : canonE s.h.tp)
    (c4 : ∀ e ∈ s.h.vw, canonE e) (c5 : ∀ n ∈ s.h.ev.flatMap Ser.enc, n < P) :
    gCompact s = some ⟨s.rho, s.h.claim, s.h.beta, s.h.tp, s.h.vw⟩ := by
  unfold gCompact
  rw [if_pos ⟨c1, c2, c3, c4, c5⟩]

/-- **The cut relation over one round.** -/
theorem rel_step {x o : GCut (F P)} {s : GS} {h' : HS} {rho' : ByteArray} {es : List Ev} {L : ℕ}
    {cells : Vector (F P) L} {tl0 : Vector (F P) 10} {otl : Vector (F P) 10}
    (hx : R5G.Rel x s) (hev : h'.ev = s.h.ev ++ es)
    (hcells : cells.toList = (es.flatMap Ser.enc).map fun (n : ℕ) => (n : F P))
    (hsmall : ∀ n ∈ es.flatMap Ser.enc, n < P) (hL : L % 10 = 0)
    (hlog : LogAppend.Spec 0 ⟨x.dig, tl0, cells⟩ ⟨o.dig, otl⟩)
    (hcnt : o.cnt.val = x.cnt.val + L / 10)
    (hcore : coreOf o = ⟨rho', h'.claim, h'.beta, h'.tp, h'.vw⟩) :
    R5G.Rel o ⟨rho', h'⟩ := by
  have hc := rel_core hx
  obtain ⟨hce, hsm⟩ := compact_parts hc
  have hco : gCompact ⟨rho', h'⟩ = some (coreOf o) := by
    rw [hcore]
    have e := congrArg Core.claim hcore
    have e2 := congrArg Core.beta hcore
    have e3 := congrArg Core.tp hcore
    have e4 := congrArg Core.vw hcore
    simp only [coreOf] at e e2 e3 e4
    refine compact_of ?_ ?_ ?_ ?_ ?_
    · show canonE h'.claim; rw [← e]; exact K3Cells.canonE_eOfExt _
    · show canonE h'.beta; rw [← e2]; exact K3Cells.canonE_eOfExt _
    · show canonE h'.tp; rw [← e3]; exact K3Cells.canonE_eOfExt _
    · show ∀ e ∈ h'.vw, canonE e
      rw [← e4]
      intro y hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
      exact K3Cells.canonE_eOfExt _
    · show ∀ n ∈ h'.ev.flatMap Ser.enc, n < P
      rw [hev, List.flatMap_append]
      intro n hn
      rcases List.mem_append.mp hn with hn | hn
      · exact hsm n hn
      · exact hsmall n hn
  have hst : gStream ⟨rho', h'⟩ = gStream s ++ cells.toList := by
    simp only [gStream, hev, List.flatMap_append]
    rw [K3Cells.castL, K3Cells.castL, hcells, List.map_append]
  have hv := (hx.2 0)
  simp only [R5G, Contract.Ledger.LogStateFor.rel, StateRelR.ofLogs, gLogState] at hv
  obtain ⟨hd, hn, ht⟩ := hv
  have := HA.view_append gCompact gStream gCompact_inj s ⟨rho', h'⟩ (t := 0) (by norm_num)
    ⟨x.dig, tl0⟩ cells ⟨o.dig, otl⟩ hst hd (by rw [ht]; rfl) hlog
  obtain ⟨d1, d2, d3⟩ := this
  refine ⟨?_, fun j => ?_⟩
  · simp only [R5G, Contract.Ledger.LogStateFor.rel, StateRelR.ofLogs, gLogState, splitOf, hco]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp only [R5G, Contract.Ledger.LogStateFor.rel, StateRelR.ofLogs, gLogState]
    refine ⟨d1, ?_, ?_⟩
    · rw [d2, hn, hcnt, Nat.zero_add]
    · rw [d3, Nat.zero_add, show L % 10 = 0 from hL]; rfl

end FlashVerify.Lane.Layers.K5G
