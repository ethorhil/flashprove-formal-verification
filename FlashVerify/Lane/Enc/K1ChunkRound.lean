import FlashVerify.Pilot.RoundFactD
import FlashVerify.Transcript.DrawKinds
import FlashVerify.Lane.Enc.K1ChunkSeq

/-!
# K1-C: the `SEND seed` round-fact row (kind `seeds`)

`Pilot.RoundFactD.row` serves every kind but `seeds` and `sealed`. A K1 send's seed round is of kind
`seeds` with one seed (`drawNZ = 1`): its `drawE` elements are the seed's point and, last, its factor
(not 0). That is exactly `RoundFactD.main`'s layout (plain elements first, the `drawNZ` non-zero ones
last), so the row is `RoundFactD.main` unchanged at kind `seeds`; only the draws' law differs:
`Transcript.DrawKinds.drawRound_seeds_of_specs` in place of `Draws.drawRound_of_specs`.

* `drawn_eq_seeds`: the pushed drawn cells are FlashProve's `drawRound .two e .seeds` (one seed).
* `roundOK_seeds`: the round guarantee from the row's facts (as `RoundFactD.roundOK_of`).
* `soundnessS`, `rowS`: the row, with `RoundFactD.completeness` (which holds for every kind).
-/

namespace FlashVerify.Lane.Enc.K1Chunk

open FlashVerify.Contract (RoundMsg roundChannel RoundOK wordOf drawnOf extWordsOf DrawnCells)
open FlashVerify.Narrow
open FlashVerify.Transcript
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Transcript.Draws (DrawESpec W3 rowCall rowWord rowWord_lt msgBlocks elemAt)
open FlashVerify.Pilot.RoundFactD (rowCall_lt rowAt_toU idx_toNat outV lab_val ext_of w3_facts
  elems_eval w3At)
open FlashVerify.Pilot.RoundFact (nextOf eval_nextOf nc nh half_nextOf)
open FlashVerify.Draw (P P_eq)
open FlashVerify.E3 (toE)

/-- **The drawn cells of a one-seed round are FlashProve's draws** (no positions, trits or seal):
element `i` a `DrawE` of row words `3 i …`, the last (the factor) not 0. -/
theorem drawn_eq_seeds (e : Fmt.Entry) (row : Fmt.Row) (hp : e.poss = 0) (ht : e.trits = 0)
    (hnz : e.drawNZ = 1) (hE : 1 ≤ e.drawE)
    (xs : Fin e.drawE → W3 (F P)) (ys : Fin e.drawE → E3.Ext (F P))
    (hx : ∀ i : Fin e.drawE, (xs i).a.toU = row (3 * i) ∧
      (xs i).b.toU = row (3 * i + 1) ∧ (xs i).c.toU = row (3 * i + 2))
    (hy : ∀ i, DrawESpec (xs i) (ys i))
    (hz : ∀ i : Fin e.drawE, e.drawE - e.drawNZ ≤ i → toE (ys i) ≠ 0)
    (d : DrawnCells e false (F P)) (hd' : ∀ i : Fin e.drawE, d.elems[i] = ys i) :
    drawnOf d = Fmt.drawRound .two e .seeds row := by
  have hsv : DrawKinds.seedV e = e.drawE - 1 := by simp [DrawKinds.seedV, hnz]
  have hsa : DrawKinds.seedA e = 0 := by unfold DrawKinds.seedA; rw [hnz]; exact Nat.mod_one _
  rw [DrawKinds.drawRound_seeds_of_specs e row (by omega) xs ys
    (fun i => by simp only [hp, Nat.zero_add]; exact hx i) hy
    (fun i hi => hz _ (by show e.drawE - e.drawNZ ≤ (DrawKinds.seedV e + 1) * i + DrawKinds.seedV e
                          rw [hsv, hnz]; omega))]
  rw [drawnOf_plain d hp ht]
  have hP : List.ofFn (n := e.poss) (fun i => (row i).toNat % 2 ^ e.logN) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [hp])
  have hT : Fmt.tritsOf (DrawKinds.tritWords e row) e.trits = [] := by
    simp [DrawKinds.tritWords, ht, Fmt.tritsOf]
  have hA : List.ofFn (n := DrawKinds.seedA e)
      (fun j => elemAt row (e.poss + 3 * ((DrawKinds.seedV e + 1) * e.drawNZ) + 3 * j)) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [hsa])
  rw [hP, hT, hA, List.append_nil]
  have hL : (List.ofFn (n := e.drawNZ) fun i => List.ofFn (n := DrawKinds.seedV e + 1) fun j =>
      elemAt row (e.poss + 3 * ((DrawKinds.seedV e + 1) * i + j))).flatten =
      List.ofFn (n := DrawKinds.seedV e + 1) fun j => elemAt row (3 * j) := by
    rw [List.ofFn_congr hnz, List.ofFn_succ, List.ofFn_zero, List.flatten_singleton]
    simp [hp]
  rw [hL]
  congr 1
  apply List.ext_getElem (by simp [hsv]; omega)
  intro j h1 h2
  simp only [List.getElem_map, Vector.getElem_toList, List.getElem_ofFn]
  have hj : j < e.drawE := by simpa using h1
  have := hd' ⟨j, hj⟩
  simp only [Fin.getElem_fin] at this
  rw [this]
  exact ext_of (hy _) (hx ⟨j, hj⟩)

/-- **The `SEND seed` round guarantee from the row's facts** (as `RoundFactD.roundOK_of`, kind
`seeds`, one seed). -/
theorem roundOK_seeds {n : ℕ} (lab : ℕ) (w K : ℕ) (e : Fmt.Entry)
    (hlab : lab < 2 ^ 48) (hp : e.poss = 0) (ht : e.trits = 0) (hnz : e.drawNZ = 1) (hE : 1 ≤ e.drawE)
    (hK : 3 * e.drawE ≤ 4 * K)
    (CS : Vector (Vector (Word (F P)) 8) (Query.calls w K)) (rv zv : F P)
    (rho : Vector (Word (F P)) 4) (msg : Vector (Word (F P)) n) (nonce : Word (F P))
    (hz : (rv + 1) * zv - 1 = 0)
    (HQ : QueryC.Spec lab .seeds w K ⟨⟨rv + 1, 0⟩, rho, msg, nonce⟩ CS)
    (X : ℕ → W3 (F P))
    (hX : ∀ i (h : 3 * i + 2 < 4 * K),
      (X i).a = (CS[rowCall w (3 * i)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i)]'
        (rowWord_lt w _) ∧
      (X i).b = (CS[rowCall w (3 * i + 1)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 1)]'
        (rowWord_lt w _) ∧
      (X i).c = (CS[rowCall w (3 * i + 2)]'(rowCall_lt w K _ (by omega)))[rowWord w (3 * i + 2)]'
        (rowWord_lt w _))
    (HP : ∀ i : Fin (e.drawE - e.drawNZ), (X i).a.Ok ∧ (X i).b.Ok ∧ (X i).c.Ok →
      DrawESpec (X i) (outV (X i)))
    (HN : ∀ i : Fin e.drawNZ,
      (X (e.drawE - e.drawNZ + i)).a.Ok ∧ (X (e.drawE - e.drawNZ + i)).b.Ok ∧
        (X (e.drawE - e.drawNZ + i)).c.Ok →
      DrawESpec (X (e.drawE - e.drawNZ + i)) (outV (X (e.drawE - e.drawNZ + i))) ∧
        toE (outV (X (e.drawE - e.drawNZ + i))) ≠ 0)
    (D : DrawnCells e false (F P)) (hD : ∀ i : Fin e.drawE, D.elems[i] = outV (X i)) :
    RoundOK .seeds w K (⟨((lab : ℕ) : F P), rv, rho, msg, nonce, nextOf w K CS, D⟩ :
      RoundMsg n e false (F P)) := by
  have hQ := HQ rv.val (idx_toNat hz)
  unfold Query.Spec at hQ
  obtain ⟨hq, hok⟩ := hQ
  refine ⟨msgBlocks w K CS, ?_, ?_⟩
  · show Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨((lab : ℕ) : F P).val, _, rv.val⟩
      _ .seeds w _ K = _
    rw [lab_val lab hlab]
    rw [show (wordsBA ((nextOf w K CS).toList.map wordOf)) =
      wordsBA (Query.half (Query.csW CS (nc w)) (nh w)) from congrArg wordsBA (half_nextOf w K CS)]
    exact hq
  · have wok : ∀ i : Fin e.drawE, (X i).a.Ok ∧ (X i).b.Ok ∧ (X i).c.Ok := by
      intro i
      have hi := i.isLt
      obtain ⟨a, b, c⟩ := hX i (by omega)
      rw [a, b, c]
      exact ⟨hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩,
        hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩,
        hok ⟨_, rowCall_lt w K _ (by omega)⟩ ⟨_, rowWord_lt w _⟩⟩
    have wrow : ∀ i : Fin e.drawE, (X i).a.toU = Fmt.rowOf (msgBlocks w K CS) (3 * i) ∧
        (X i).b.toU = Fmt.rowOf (msgBlocks w K CS) (3 * i + 1) ∧
        (X i).c.toU = Fmt.rowOf (msgBlocks w K CS) (3 * i + 2) := by
      intro i
      have hi := i.isLt
      obtain ⟨a, b, c⟩ := hX i (by omega)
      rw [a, b, c, rowAt_toU w K CS _ (by omega), rowAt_toU w K CS _ (by omega),
        rowAt_toU w K CS _ (by omega)]
      exact ⟨rfl, rfl, rfl⟩
    have hNZ : ∀ i : Fin e.drawE, e.drawE - e.drawNZ ≤ i →
        DrawESpec (X i) (outV (X i)) ∧ toE (outV (X i)) ≠ 0 := by
      intro i hi
      have hi2 := i.isLt
      have h := HN ⟨i.val - (e.drawE - e.drawNZ), by omega⟩
      have hh : e.drawE - e.drawNZ + (i.val - (e.drawE - e.drawNZ)) = i.val := by omega
      simp only [hh] at h
      exact h (wok i)
    apply drawn_eq_seeds e _ hp ht hnz hE (fun i => X i) (fun i => outV (X i)) wrow
    · intro i
      by_cases h : i.val < e.drawE - e.drawNZ
      · exact HP ⟨i.val, h⟩ (wok i)
      · exact (hNZ i (by omega)).1
    · intro i hi
      exact (hNZ i hi).2
    · exact hD

open FlashVerify.Pilot.RoundFactD (RowIn Assumptions)

variable (n lab : ℕ) (w K : ℕ) (e : Fmt.Entry)
  (hn : 8 * n + 32 < 2 ^ 64) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48)

set_option maxHeartbeats 4000000 in
theorem soundnessS (hp : e.poss = 0) (ht : e.trits = 0) (hnz : e.drawNZ = 1) (hE : 1 ≤ e.drawE)
    (hK : 3 * e.drawE ≤ 4 * K) :
    GeneralFormalCircuit.Soundness (Input := RowIn n) (Output := unit) (F P)
      (Pilot.RoundFactD.main n lab .seeds w K e hn hw hlab (Or.inl (by decide))) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [Pilot.RoundFactD.main, QueryC.circuit, roundChannel, Draws.DrawE, Pilot.RoundFactD.DrawNZE]
  intro _
  obtain ⟨hz, HQ, HP, HN⟩ := h_holds
  generalize (Vector.mapFinRange (Query.calls w K) _ :
    Var (ProvableVector (ProvableVector Word 8) (Query.calls w K)) (F P)) = csV at HQ HP HN ⊢
  rw [eval_nextOf]
  generalize hCS : (eval env csV : ProvableVector (ProvableVector Word 8) (Query.calls w K) (F P))
    = CS at HQ ⊢
  exact roundOK_seeds lab w K e hlab hp ht hnz hE hK CS _ _ _ _ _ hz HQ
    (fun i => ProvableStruct.eval env (w3At w K csV i))
    (fun i h => w3_facts w K env csV CS hCS i h) HP HN _ (elems_eval w K _ _ env csV)

/-- **The `SEND seed` round-fact row** (kind `seeds`, one seed): `RoundFactD.main` at kind `seeds`,
pushing the round's message on `round:SEND seed` with the contract's `RoundOK .seeds`. -/
def rowS (hp : e.poss = 0) (ht : e.trits = 0) (hnz : e.drawNZ = 1) (hE : 1 ≤ e.drawE)
    (hK : 3 * e.drawE ≤ 4 * K) :
    GeneralFormalCircuit (F P) (RowIn n) unit where
  name := "round:" ++ e.name
  main := Pilot.RoundFactD.main n lab .seeds w K e hn hw hlab (Or.inl (by decide))
  elaborated := Pilot.RoundFactD.elaborated n lab .seeds w K e hn hw hlab (Or.inl (by decide))
  Spec _ _ _ := True
  ProverAssumptions i _ _ := Assumptions n lab .seeds w K e i
  channelsWithRequirements := [(roundChannel n e false .seeds w K).toRaw]
  soundness := soundnessS n lab w K e hn hw hlab hp ht hnz hE hK
  completeness := Pilot.RoundFactD.completeness n lab .seeds w K e hn hw hlab (Or.inl (by decide)) (by omega) hK

end FlashVerify.Lane.Enc.K1Chunk
