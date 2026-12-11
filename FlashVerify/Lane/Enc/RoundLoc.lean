import FlashVerify.Pilot.RoundFactD
import FlashVerify.Lane.Enc.Positions

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A `positions` round-fact row (the round «LOC»)

`Pilot.RoundFactD.row` serves rounds without positions. A K2 switch's round «LOC» is of kind
`positions`: it draws `e.poss` positions (no elements, no trits, no seal), position `j` being row
word `j` mod `2 ^ e.logN` (`Fmt.drawPos`, no rejection; `drawRound_loc`).

`row`: the counter as a cell and `QueryC` at the hashed index `r + 1` (as `RoundFactD.main`), then
SW-1's `Positions.circuit e.logN` on the row's first `e.poss` words, then the push of the round's
message on `round:<name>` with the contract's `RoundOK .positions`. `e.poss` is a plan parameter
(`Circuit.map` inside `Positions.circuit`, never unrolled).

* `roundOK_of`, `soundness`: sound against the round fact.
* `completeness`: every honest round passes (positions always take their first try).
-/

namespace FlashVerify.Lane.Enc.RoundLoc

open FlashVerify.Contract (RoundMsg roundChannel RoundOK wordOf drawnOf posOf DrawnCells sealCount)
open FlashVerify.Narrow
open FlashVerify.Transcript
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Transcript.Draws (rowCall rowWord rowWord_lt msgBlocks)
open FlashVerify.Pilot.RoundFactD (RowIn rowCall_lt rowAt rowAt_toU eval_rowAt idx_toNat lab_val)
open FlashVerify.Pilot.RoundFact (nextOf eval_nextOf nc nh half_nextOf)
open FlashVerify.Draw (P P_eq)

/-- A round of kind `positions` with no elements, trits or seal: upstream's draws of its row
(as SW-2's `Loc.drawRound_loc`). -/
theorem drawRound_loc (e : Fmt.Entry) (r : Fmt.Row) (ht : e.trits = 0) (hE : e.drawE = 0)
    (hz : e.drawNZ = 0) :
    Fmt.drawRound .two e .positions r =
      ⟨[], List.ofFn (n := e.poss) fun j => (r j).toNat % 2 ^ e.logN, [], none⟩ := by
  rw [Draws.drawRound_eq e .positions r ht (by decide) (by decide)
    (fun j hj => by rw [hE] at hj; omega) (by omega) (fun j h1 h2 => by omega)]
  rw [List.ofFn_eq_nil_iff.2 (by omega : e.drawE - e.drawNZ = 0), List.ofFn_eq_nil_iff.2 hz]
  rfl

/-- The drawn cells of a round with no elements and no trits (and no seal): its positions. -/
theorem drawnOf_loc {e : Fmt.Entry} (d : DrawnCells e false (F P)) (hE : e.drawE = 0)
    (ht : e.trits = 0) : drawnOf d = ⟨[], d.poss.toList.map posOf, [], none⟩ := by
  have h1 : d.elems.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hE])
  have h3 : d.trits.toList = [] := List.eq_nil_of_length_eq_zero (by simp [ht])
  have h4 : d.digest.toList = [] := List.eq_nil_of_length_eq_zero (by simp [sealCount])
  unfold drawnOf
  rw [h1, h3, h4]
  rfl

/-- **The round guarantee from the row's facts, on values** (kind `positions`). `Y j`: row word
`j` (from the calls `CS`); `HP`: the positions' gadget spec. -/
theorem roundOK_of {n : ℕ} (lab : ℕ) (w K : ℕ) (e : Fmt.Entry)
    (hlab : lab < 2 ^ 48) (ht : e.trits = 0) (hE : e.drawE = 0) (hz0 : e.drawNZ = 0)
    (hK : e.poss ≤ 4 * K)
    (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) (rv zv : F P)
    (rho : Vector (Word (F P)) 4) (msg : Vector (Word (F P)) n) (nonce : Word (F P))
    (hz : (rv + 1) * zv - 1 = 0)
    (HQ : QueryC.Spec lab .positions w K ⟨⟨rv + 1, 0⟩, rho, msg, nonce⟩ CS)
    (Y : ProvableVector Word e.poss (F P))
    (hY : ∀ j : Fin e.poss, Y[j.val] = (CS[rowCall w j]'(rowCall_lt w K _ (by omega)))[rowWord w j]'
        (rowWord_lt w _))
    (D : DrawnCells e false (F P))
    (HP : (∀ j : Fin e.poss, (Y[j.val]).Ok) → ∀ j : Fin e.poss, D.poss[j.val].val = (Y[j.val]).toU.toNat % 2 ^ e.logN) :
    RoundOK .positions w K (⟨((lab : ℕ) : F P), rv, rho, msg, nonce, nextOf w K CS, D⟩ :
      RoundMsg n e false (F P)) := by
  have hQ := HQ rv.val (idx_toNat hz)
  unfold Query.Spec at hQ
  obtain ⟨hq, hok⟩ := hQ
  refine ⟨msgBlocks w K CS, ?_, ?_⟩
  · show Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨((lab : ℕ) : F P).val, _, rv.val⟩
      _ .positions w _ K = _
    rw [lab_val lab hlab]
    rw [show (wordsBA ((nextOf w K CS).toList.map wordOf)) =
      wordsBA (Query.half (Query.csW CS (nc w)) (nh w)) from congrArg wordsBA (half_nextOf w K CS)]
    exact hq
  · have wok : ∀ j : Fin e.poss, (Y[j.val]).Ok := by
      intro j
      rw [hY j]
      exact hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩
    have hp := HP wok
    rw [drawRound_loc e _ ht hE hz0, drawnOf_loc D hE ht]
    congr 1
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < e.poss := by simpa using h1
    simp only [List.getElem_map, Vector.getElem_toList, List.getElem_ofFn, posOf]
    rw [hp ⟨j, hj⟩, hY ⟨j, hj⟩, rowAt_toU w K CS _ (by omega)]

/-- The row's first `m` words, as limb words. -/
def wordsAt (w K m : ℕ) (cs : Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) :
    Var (ProvableVector Word m) (F P) :=
  Vector.ofFn fun j : Fin m => rowAt w K (constW 0) cs j.val

theorem words_eval (w K : ℕ) (env : Environment (F P)) (m : ℕ)
    (cs : Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P))
    (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) (hCS : eval env cs = CS)
    (hm : m ≤ 4 * K) (ws : ProvableVector Word m (F P)) (hws : eval env (wordsAt w K m cs) = ws)
    (j : Fin m) :
    ws[j.val] = (CS[rowCall w j]'(rowCall_lt w K _ (by omega)))[rowWord w j]'(rowWord_lt w _) := by
  subst hws
  rw [← getElem_eval_vector]
  simp only [wordsAt, Vector.getElem_ofFn]
  rw [ProvableStruct.eval_eq_eval]
  exact eval_rowAt w K env cs CS hCS _ (by omega)

/-! ## The row -/

variable (n lab : ℕ) (w K : ℕ) (e : Fmt.Entry)
  (hn : 8 * n + 32 < 2 ^ 64) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48)
  (hk : e.logN ≤ 32)

def main (i : Var (RowIn n) (F P)) : Circuit (F P) Unit := do
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr (i.r + 1)) : field (Witgen.FExpr (F P)))
  assertZero ((i.r + 1) * z - 1)
  let cs ← QueryC.circuit n lab .positions w K hn hw hlab (Or.inl (by decide))
    ⟨⟨i.r + 1, 0⟩, i.rho, i.msg, i.nonce⟩
  let ps ← Positions.circuit e.logN hk e.poss (wordsAt w K e.poss cs)
  (roundChannel n e false .positions w K).emit i.mult
    ⟨Expression.const (lab : F P), i.r, i.rho, i.msg, i.nonce, nextOf w K cs,
      ⟨Vector.replicate e.drawE ⟨0, 0, 0⟩, ps, Vector.replicate e.trits 0,
        Vector.replicate (sealCount false) (Vector.replicate 32 0)⟩⟩

instance elaborated : ElaboratedCircuit (F P) (RowIn n) unit (main n lab w K e hn hw hlab hk) := by
  elaborate_circuit

set_option maxHeartbeats 4000000 in
theorem soundness (ht : e.trits = 0) (hE : e.drawE = 0) (hz0 : e.drawNZ = 0) (hK : e.poss ≤ 4 * K) :
    GeneralFormalCircuit.Soundness (Input := RowIn n) (Output := unit) (F P)
      (main n lab w K e hn hw hlab hk) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, QueryC.circuit, roundChannel, Positions.circuit, Positions.Spec]
  intro _
  obtain ⟨hz, HQ, HP⟩ := h_holds
  generalize (Vector.mapFinRange (Query.calls w K) _ :
    Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) = csV at HQ HP ⊢
  rw [eval_nextOf]
  generalize hCS : (eval env csV : ProvableVector (ProvableVector Word 8) (Query.calls w K) (F P))
    = CS at HQ ⊢
  generalize hws : (eval env (wordsAt w K e.poss csV) : ProvableVector Word e.poss (F P)) = ws at HP
  refine roundOK_of lab w K e hlab ht hE hz0 hK CS _ _ _ _ _ hz HQ
    ws (fun j => words_eval w K env e.poss csV CS hCS hK ws hws j) _ ?_
  intro hok j
  have := HP hok j
  convert this using 2
  all_goals first
    | rfl
    | simp

/-- The honest prover's row: the counter is small and `Query.Assumptions` hold at round `r`. -/
def Assumptions (i : RowIn n (F P)) : Prop :=
  i.r.val + 1 < 2 ^ 32 ∧ Query.Assumptions lab i.r.val .positions w ⟨i.rho, i.msg, i.nonce⟩

set_option maxHeartbeats 4000000 in
theorem completeness (hK : e.poss ≤ 4 * K) :
    GeneralFormalCircuit.Completeness (Input := RowIn n) (Output := unit)
    (F P) (main n lab w K e hn hw hlab hk)
    (fun i _ _ => Assumptions n lab w i) (fun _ _ _ => True) := by
  circuit_proof_start [main, QueryC.circuit, roundChannel, Positions.circuit]
  obtain ⟨hr, hQA⟩ := h_assumptions
  obtain ⟨hzv, HQ, -⟩ := h_env
  have hP := P_eq
  have hrl := ZMod.val_lt input_r
  have hv : (input_r + 1).val = input_r.val + 1 := by
    rw [ZMod.val_add, ZMod.val_one]; exact Nat.mod_eq_of_lt (by omega)
  have hne : input_r + 1 ≠ 0 := by
    intro h0; rw [h0, ZMod.val_zero] at hv; omega
  have hidx : (⟨input_r + 1, 0⟩ : Word (F P)).toU.toNat = input_r.val + 1 := by
    simp only [Word.toU, Word.value, ZMod.val_zero, Nat.mul_zero, Nat.add_zero, hv,
      UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hA : QueryC.Assumptions lab .positions w (⟨⟨input_r + 1, 0⟩, input_rho, input_msg,
      ⟨input_nonce_lo, input_nonce_hi⟩⟩ : CallC.Inputs n (F P)) :=
    ⟨⟨by rw [hv]; omega, by rw [ZMod.val_zero]; norm_num⟩, input_r.val, hidx, hQA⟩
  have hS := HQ hA
  refine ⟨by rw [hzv, mul_inv_cancel₀ hne, sub_self], hA, ?_⟩
  generalize (Vector.mapFinRange (Query.calls w K) _ :
    Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) = csV at hS ⊢
  generalize hCS : (eval env.toEnvironment csV :
    ProvableVector (ProvableVector Word 8) (Query.calls w K) (F P)) = CS at hS
  have hQ := hS input_r.val hidx
  unfold Query.Spec at hQ
  intro j
  rw [words_eval w K env.toEnvironment e.poss csV CS hCS hK _ rfl j]
  exact hQ.2 ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩

/-- **The `positions` round-fact row** (the round «LOC»): `QueryC` at the hashed index `r + 1`,
SW-1's positions on the row's first `e.poss` words, then the push of the round's message with the
contract's `RoundOK .positions`. For entries without elements or trits; `hK`: the positions fit in
the `K` verifier blocks; `hk`: positions of at most 32 bits. -/
def row (ht : e.trits = 0) (hE : e.drawE = 0) (hz0 : e.drawNZ = 0) (hK : e.poss ≤ 4 * K) :
    GeneralFormalCircuit (F P) (RowIn n) unit where
  name := "round:" ++ e.name
  main := main n lab w K e hn hw hlab hk
  elaborated := elaborated n lab w K e hn hw hlab hk
  Spec _ _ _ := True
  ProverAssumptions i _ _ := Assumptions n lab w i
  channelsWithRequirements := [(roundChannel n e false .positions w K).toRaw]
  soundness := soundness n lab w K e hn hw hlab hk ht hE hz0 hK
  completeness := completeness n lab w K e hn hw hlab hk hK

end FlashVerify.Lane.Enc.RoundLoc
