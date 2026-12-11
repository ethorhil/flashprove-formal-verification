import FlashVerify.Transcript.Draws
import FlashVerify.Contract.Channels

/-!
# Step 4.5 pilot: the round-fact row (the pusher of the contract's `roundChannel`)

One row per transcript round: `Transcript.Query` (FlashProve's `Chain.queryW` at `formatHash`, proved)
on the round's chain value, message words and nonce; the label and counter cells fixed to the
round's position; the next chain value read off the calls' words; then a push of the round's message
`(lab, r, rho, msg, nonce, next, drawn)` with the contract's guarantee `RoundOK`. Here for rounds that
draw nothing and do not seal (K7's `REPLY`; `hdraw` is the entry's fact that `drawRound` is empty,
`rfl` at a concrete entry). Rounds with draws add the proved draw gadgets (`Transcript.Draws`) to the
same row.

The label `lab` and counter `r` are constants of the row (the round's position in its chain), as
`Query` takes them. A table whose rows serve many positions needs the counter as a cell inside
`Query`'s hash input (a later gadget change; K3's 1,046 rounds want it).
-/

namespace FlashVerify.Pilot.RoundFact

open FlashVerify.Contract (RoundMsg roundChannel RoundOK wordOf drawnOf)
open FlashVerify.Narrow
open FlashVerify.Transcript
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Draw (P P_eq)

/-- The row's cells: the round's chain value, message words, nonce and drawn cells, and the
multiplicity (how many pulls it answers). The label, the counter and the next chain value are not
cells of the input: the row computes them. -/
structure RowIn (n : ℕ) (e : Fmt.Entry) (F : Type) where
  rho : Vector (Word F) 4
  msg : Vector (Word F) n
  nonce : Word F
  drawn : Contract.DrawnCells e false F
  mult : F
deriving ProvableStruct

/-- Which call and which half carry the next chain value. -/
def nc (w : ℕ) : ℕ := (Fmt.firstBlock w - 1) / 2
def nh (w : ℕ) : ℕ := (Fmt.firstBlock w - 1) % 2

theorem nc_lt (w K : ℕ) : nc w < Query.calls w K := by
  unfold nc Query.calls
  have := Query.firstBlock_pos w
  omega

theorem nh_lt (w : ℕ) : nh w < 2 := by unfold nh; omega

/-- The next chain value's four words, from the calls' output. -/
def nextOf (w K : ℕ) {α : Type} (cs : Vector (Vector α 8) (Query.calls w K)) : Vector α 4 :=
  let c := cs[nc w]'(nc_lt w K)
  #v[c[4 * nh w]'(by have := nh_lt w; omega), c[4 * nh w + 1]'(by have := nh_lt w; omega),
    c[4 * nh w + 2]'(by have := nh_lt w; omega), c[4 * nh w + 3]'(by have := nh_lt w; omega)]

theorem eval_nextOf (w K : ℕ) (env : Environment (F P))
    (V : Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) :
    (eval env (nextOf w K V : Var (ProvableVector Word 4) (F P)) : Vector (Word (F P)) 4) =
      nextOf w K (eval env V : ProvableVector (ProvableVector Word 8) (Query.calls w K) (F P)) := by
  simp only [nextOf, eval_vector, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil]
  simp only [getElem_eval_vector]

theorem half_nextOf (w K : ℕ) (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) :
    (nextOf w K CS).toList.map Word.toU = Query.half (Query.csW CS (nc w)) (nh w) := by
  have hn := nh_lt w
  unfold Query.csW Query.half nextOf
  rw [List.getD_eq_getElem _ _ (by simpa using nc_lt w K)]
  simp only [Vector.getElem_toList]
  generalize CS[nc w]'(nc_lt w K) = c
  rcases c with ⟨⟨l⟩, hl⟩
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    have : nh w = 0 ∨ nh w = 1 := by omega
    rcases this with h | h <;> simp [h] <;> rfl

theorem drawn_empty {e : Fmt.Entry} (he : e.drawE = 0 ∧ e.poss = 0 ∧ e.trits = 0)
    (d : Contract.DrawnCells e false (F P)) : drawnOf d = ⟨[], [], [], none⟩ := by
  unfold drawnOf
  have h1 : d.elems.toList = [] := List.eq_nil_of_length_eq_zero (by simp [he.1])
  have h2 : d.poss.toList = [] := List.eq_nil_of_length_eq_zero (by simp [he.2.1])
  have h3 : d.trits.toList = [] := List.eq_nil_of_length_eq_zero (by simp [he.2.2])
  have h4 : d.digest.toList = [] := List.eq_nil_of_length_eq_zero (by simp [Contract.sealCount])
  rw [h1, h2, h3, h4]
  rfl

variable (n lab r : ℕ) (kind : Fmt.Kind) (w K : ℕ) (e : Fmt.Entry)
  (hn : 8 * n + 32 < 2 ^ 64) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48)
  (hk : kind ≠ .nothing ∨ w = 0)

def main (i : Var (RowIn n e) (F P)) : Circuit (F P) Unit := do
  let cs ← Query.circuit n lab r kind w K hn hw hlab hk ⟨i.rho, i.msg, i.nonce⟩
  (roundChannel n e false kind w K).emit i.mult
    ⟨Expression.const (lab : F P), Expression.const (r : F P), i.rho, i.msg, i.nonce,
      nextOf w K cs, i.drawn⟩

instance elaborated : ElaboratedCircuit (F P) (RowIn n e) unit (main n lab r kind w K e hn hw hlab hk) := by
  elaborate_circuit

theorem soundness (hdraw : ∀ row, Fmt.drawRound .two e kind row = ⟨[], [], [], none⟩)
    (he : e.drawE = 0 ∧ e.poss = 0 ∧ e.trits = 0) (hr : r < 2 ^ 48) :
    GeneralFormalCircuit.Soundness (Input := RowIn n e) (Output := unit) (F P)
      (main n lab r kind w K e hn hw hlab hk) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, Query.circuit, roundChannel]
  intro _
  rw [eval_nextOf]
  generalize (eval env (Vector.mapFinRange (Query.calls w K) _ :
    Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) :
      ProvableVector (ProvableVector Word 8) (Query.calls w K) (F P)) = CS at h_holds ⊢
  unfold Query.Spec at h_holds
  have hP : ∀ x : ℕ, x < 2 ^ 48 → ((x : F P)).val = x := fun x hx =>
    ZMod.val_natCast_of_lt (lt_trans hx (by rw [P_eq]; norm_num))
  refine ⟨Array.ofFn (n := K) fun k =>
      wordsBA (Query.half (Query.csW CS ((Fmt.firstBlock w + k) / 2)) ((Fmt.firstBlock w + k) % 2)),
    ?_, ?_⟩
  · show Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨((lab : ℕ) : F P).val, _, ((r : ℕ) : F P).val⟩
      _ kind w _ K = _
    rw [hP lab hlab, hP r hr]
    rw [show (wordsBA ((nextOf w K CS).toList.map wordOf)) =
      wordsBA (Query.half (Query.csW CS (nc w)) (nh w)) from congrArg wordsBA (half_nextOf w K CS)]
    exact h_holds.1
  · rw [drawn_empty he, hdraw]

theorem completeness : GeneralFormalCircuit.Completeness (Input := RowIn n e) (Output := unit)
    (F P) (main n lab r kind w K e hn hw hlab hk)
    (fun i _ _ => Query.Assumptions lab r kind w ⟨i.rho, i.msg, i.nonce⟩) (fun _ _ _ => True) := by
  circuit_proof_start [main, Query.circuit, roundChannel]
  exact h_assumptions

/-- **The round-fact row** for a round that draws nothing and does not seal: `Query`, then the
push of the round's message with the contract's `RoundOK`. -/
def row (hdraw : ∀ row, Fmt.drawRound .two e kind row = ⟨[], [], [], none⟩)
    (he : e.drawE = 0 ∧ e.poss = 0 ∧ e.trits = 0) (hr : r < 2 ^ 48) :
    GeneralFormalCircuit (F P) (RowIn n e) unit where
  name := "round:" ++ e.name
  main := main n lab r kind w K e hn hw hlab hk
  elaborated := elaborated n lab r kind w K e hn hw hlab hk
  Spec _ _ _ := True
  ProverAssumptions i _ _ := Query.Assumptions lab r kind w ⟨i.rho, i.msg, i.nonce⟩
  channelsWithRequirements := [(roundChannel n e false kind w K).toRaw]
  soundness := soundness n lab r kind w K e hn hw hlab hk hdraw he hr
  completeness := completeness n lab r kind w K e hn hw hlab hk

end FlashVerify.Pilot.RoundFact
