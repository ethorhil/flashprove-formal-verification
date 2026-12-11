import FlashVerify.Pilot.LogTable

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G1, capped form: one log update as `m + 1` pulls of `B` cells

`LogTable.Pull` absorbs a whole update in one table row, so a row that writes many cells (K5's
code `p`: 1,650 cells, 165 blocks) needs a log table of that width (`log:0:1650`, 19.9 MB of
generated Rust). Here the same update is split into `m + 1` pulls of `B` cells each (`B` a multiple
of 10), on the small table `log:0:B`, chained through `m` intermediate digests that the prover
gives as hint cells (`mid`). Piece `i` is cells `B i … B i + B - 1`, in order.

* `PullN B m L hL` (`(m + 1) B = L`): `en` boolean (asserted here, so the pulls' requirements
  hold), then for each piece one `pullIf en` of `log:0:B` from digest `D i` to `D (i + 1)`
  (`D 0` the handle's digest, `D (m + 1)` the claimed result's; every pull claims the result's
  tail cells, which are not read at `t = 0`).
* **`NSpec`**: on an enabled row, `LogAppend.Spec 0` of the whole update: the spec of one pull of
  `log:0:L` (`LogTable.Pull`), so a row proof that used the single pull keeps its statement.
  Sound with no assumption (`spec_chain`: the pieces' updates compose, `LogAppend.chunks10_append`).
* `NHonest`: the honest prover's `mid` are the digests after each piece.

The ledger stays write-only: the pieces are the same cells, absorbed in the same order.
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.Narrow (Word)
open FlashVerify.Draw (P)
open FlashVerify.Pilot
open FlashVerify.Pilot.LogAppend (Out In)
open FlashVerify.Log (chunks10 blockBytes)
open FlashVerify.Contract (logStep)
open FlashVerify.Transcript.Call (wordsBA)

/-- An intermediate digest (hint cells). -/
structure Dig (F : Type) where
  d : Vector (Word F) 4
deriving ProvableStruct

/-- The input: enable bit, the handle's digest, the update's `L` cells, the `m` intermediate
digests, the claimed result. -/
structure NIn (m L : ℕ) (F : Type) where
  en : F
  h : Vector (Word F) 4
  ev : Vector F L
  mid : Vector (Dig F) m
  o : Out F
deriving ProvableStruct

variable {B m L : ℕ}

theorem blk_le (hL : (m + 1) * B = L) (i : Fin (m + 1)) : B * i.val + B ≤ L := by
  have hi := i.2
  calc B * i.val + B = B * (i.val + 1) := by ring
    _ ≤ B * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = L := by rw [← hL]; ring

theorem idx_lt (hL : (m + 1) * B = L) (i : Fin (m + 1)) (j : Fin B) : B * i.val + j.val < L := by
  have := blk_le hL i
  have := j.2
  omega

/-! ## The chain's digests and pieces (any cell type) -/

/-- Digest `k` of the chain: the handle's (`k = 0`), the hints, the result's (`k > m`). -/
def digG {T : Type} (h : Vector (Word T) 4) (mid : Vector (Dig T) m) (od : Vector (Word T) 4)
    (k : ℕ) : Vector (Word T) 4 :=
  if k = 0 then h else if hk : k - 1 < m then (mid[k - 1]'hk).d else od

/-- Piece `i`: cells `B i … B i + B - 1`. -/
def pcG (hL : (m + 1) * B = L) {T : Type} (ev : Vector T L) (i : Fin (m + 1)) : Vector T B :=
  Vector.ofFn fun j => ev[B * i.val + j.val]'(idx_lt hL i j)

/-- Piece `i`'s pull message. -/
def msgV (hL : (m + 1) * B = L) (x : Var (NIn m L) (F P)) (i : Fin (m + 1)) : Var (LogTable.Msg B) (F P) :=
  ⟨digG x.h x.mid x.o.dig i.val, Vector.replicate 10 0, pcG hL x.ev i,
    digG x.h x.mid x.o.dig (i.val + 1), x.o.tl⟩

def msgF (hL : (m + 1) * B = L) (x : NIn m L (F P)) (i : Fin (m + 1)) : LogTable.Msg B (F P) :=
  ⟨digG x.h x.mid x.o.dig i.val, Vector.replicate 10 0, pcG hL x.ev i,
    digG x.h x.mid x.o.dig (i.val + 1), x.o.tl⟩

/-- A `NIn` cell variable's value, field by field. -/
theorem eval_parts (env : Environment (F P)) (x : Var (NIn m L) (F P)) :
    ProvableStruct.eval env x = ⟨Expression.eval env x.en, eval env x.h, eval env x.ev, eval env x.mid,
      eval env x.o⟩ := by
  rcases x with ⟨en, h, ev, mid, o⟩
  simp only [circuit_norm, explicit_provable_type]

theorem eval_out_dig (env : Environment (F P)) (o : Var Out (F P)) :
    (eval env o : Out (F P)).dig = eval env o.dig := by
  rcases o with ⟨d, tl⟩
  simp only [circuit_norm, explicit_provable_type]

theorem eval_out_tl (env : Environment (F P)) (o : Var Out (F P)) :
    (eval env o : Out (F P)).tl = eval env o.tl := by
  rcases o with ⟨d, tl⟩
  simp only [circuit_norm, explicit_provable_type]

theorem eval_dig_d (env : Environment (F P)) (g : Var Dig (F P)) :
    (eval env g : Dig (F P)).d = eval env g.d := by
  rcases g with ⟨d⟩
  simp only [circuit_norm, explicit_provable_type]

theorem eval_digG (env : Environment (F P)) (x : Var (NIn m L) (F P)) (k : ℕ) :
    (eval env (digG x.h x.mid x.o.dig k : Var (ProvableVector Word 4) (F P)) : Vector (Word (F P)) 4) =
      digG (ProvableStruct.eval env x).h (ProvableStruct.eval env x).mid
        (ProvableStruct.eval env x).o.dig k := by
  rw [eval_parts]
  unfold digG
  split_ifs with h0 h1
  · rfl
  · show _ = (eval env x.mid : Vector (Dig (F P)) m)[k - 1].d
    rw [← getElem_eval_vector, eval_dig_d]
  · show _ = (eval env x.o : Out (F P)).dig
    rw [eval_out_dig]

theorem eval_msg (hL : (m + 1) * B = L) (env : Environment (F P)) (x : Var (NIn m L) (F P))
    (i : Fin (m + 1)) :
    (ProvableStruct.eval env (msgV hL x i) : LogTable.Msg B (F P)) = msgF hL (ProvableStruct.eval env x) i := by
  have e0 := eval_digG env x i.val
  have e1 := eval_digG env x (i.val + 1)
  simp only [msgV, msgF, circuit_norm]
  rw [eval_parts]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← eval_parts, ← e0]
  · apply Vector.ext
    intro j hj
    simp [circuit_norm]
  · apply Vector.ext
    intro j hj
    simp [pcG, circuit_norm]
  · rw [← eval_parts, ← e1]
  · show _ = (eval env x.o : Out (F P)).tl
    rw [eval_out_tl]
    simp only [circuit_norm]

/-! ## The value-level chain -/

/-- **The pieces' updates compose** to the whole update (each piece a multiple of 10 cells, so
every intermediate tail is empty). -/
theorem spec_chain (hL : (m + 1) * B = L) (hB : B % 10 = 0) (X : NIn m L (F P))
    (hp : ∀ i : Fin (m + 1), LogAppend.Spec 0
      (⟨digG X.h X.mid X.o.dig i.val, Vector.replicate 10 0, pcG hL X.ev i⟩ : In B (F P))
      ⟨digG X.h X.mid X.o.dig (i.val + 1), X.o.tl⟩) :
    LogAppend.Spec 0 (⟨X.h, Vector.replicate 10 0, X.ev⟩ : In L (F P)) X.o := by
  set D := digG X.h X.mid X.o.dig with hD
  have hlen : X.ev.toList.length = L := by simp
  have hpc : ∀ i : Fin (m + 1), (pcG hL X.ev i).toList = (X.ev.toList.drop (B * i.val)).take B := by
    intro i
    apply List.ext_getElem
    · have := blk_le hL i
      simp only [Vector.length_toList, List.length_take, List.length_drop]
      omega
    · intro j h1 h2
      simp [pcG]
  have key : ∀ k, k ≤ m + 1 →
      wordsBA ((D k).toList.map Word.toU) =
        ((chunks10 (X.ev.toList.take (B * k))).1.map blockBytes).foldl logStep
          (wordsBA (X.h.toList.map Word.toU)) ∧
      (chunks10 (X.ev.toList.take (B * k))).2 = [] ∧ (0 < k → ∀ j : Fin 4, (D k)[j].Ok) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.mul_zero, List.take_zero, LogAppend.chunks10_lt [] (by simp)]
      simp [D, digG]
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2, -⟩ := ih (by omega)
      have hpk := hp ⟨k, by omega⟩
      dsimp only at hpk
      obtain ⟨hok, hdig, htl⟩ := hpk
      have hcat : LogAppend.cat 0 (Vector.replicate 10 (0 : F P)) (pcG hL X.ev ⟨k, by omega⟩) =
          (X.ev.toList.drop (B * k)).take B := by
        simp only [LogAppend.cat, List.take_zero, List.nil_append, hpc]
      rw [hcat] at hdig htl
      rw [Nat.zero_add, hB, List.take_zero] at htl
      have htake : X.ev.toList.take (B * (k + 1)) =
          X.ev.toList.take (B * k) ++ (X.ev.toList.drop (B * k)).take B := by
        rw [show B * (k + 1) = B * k + B by ring, List.take_add]
      have hch := LogAppend.chunks10_append (X.ev.toList.take (B * k)).length (X.ev.toList.take (B * k))
        ((X.ev.toList.drop (B * k)).take B) le_rfl
      rw [ih2, List.nil_append] at hch
      refine ⟨?_, ?_, fun _ => hok⟩
      · rw [htake, hch, List.map_append, List.foldl_append, ← ih1]
        exact hdig
      · rw [htake, hch]
        exact htl.symm
  obtain ⟨k1, k2, k3⟩ := key (m + 1) le_rfl
  have hall : X.ev.toList.take (B * (m + 1)) = X.ev.toList := by
    rw [show B * (m + 1) = L by rw [← hL]; ring]
    exact List.take_of_length_le (by omega)
  have hDm : D (m + 1) = X.o.dig := by simp [D, digG]
  rw [hall] at k1 k2
  rw [hDm] at k1 k3
  have hcatL : LogAppend.cat 0 (Vector.replicate 10 (0 : F P)) X.ev = X.ev.toList := by
    simp only [LogAppend.cat, List.take_zero, List.nil_append]
  refine ⟨k3 (by omega), ?_, ?_⟩
  · show wordsBA (X.o.dig.toList.map Word.toU) =
      ((chunks10 (LogAppend.cat 0 (Vector.replicate 10 (0 : F P)) X.ev)).1.map blockBytes).foldl logStep
        (wordsBA (X.h.toList.map Word.toU))
    rw [hcatL]
    exact k1
  · show X.o.tl.toList.take ((0 + L) % 10) =
      (chunks10 (LogAppend.cat 0 (Vector.replicate 10 (0 : F P)) X.ev)).2
    rw [hcatL, k2, show (0 + L) % 10 = 0 by rw [← hL, Nat.zero_add, Nat.mul_mod, hB, Nat.mul_zero,
      Nat.zero_mod], List.take_zero]

/-! ## The circuit -/

instance : Inhabited (Fin (m + 1)) := ⟨0⟩

def main (hL : (m + 1) * B = L) (x : Var (NIn m L) (F P)) : Circuit (F P) Unit := do
  assertZero (x.en * (x.en - 1))
  Circuit.forEach (Vector.finRange (m + 1)) fun i => (LogTable.logChannel 0 B).pullIf x.en (msgV hL x i)

instance elaborated (hL : (m + 1) * B = L) : ElaboratedCircuit (F P) (NIn m L) unit (main hL) := by
  elaborate_circuit

/-- **What the pulls give**: `en` boolean; on an enabled row the whole update's spec. -/
def NSpec (x : NIn m L (F P)) : Prop :=
  (x.en = 0 ∨ x.en = 1) ∧
    (x.en = 1 → LogAppend.Spec 0 (⟨x.h, Vector.replicate 10 0, x.ev⟩ : In L (F P)) x.o)

/-- **The honest prover**: `en` boolean; on an enabled row each piece's update is true (the `mid`
are the digests after each piece). -/
def NHonest (hL : (m + 1) * B = L) (x : NIn m L (F P)) : Prop :=
  (x.en = 0 ∨ x.en = 1) ∧
    (x.en = 1 → ∀ i : Fin (m + 1), LogAppend.Spec 0
      (⟨(msgF hL x i).prev, (msgF hL x i).tail, (msgF hL x i).ev⟩ : In B (F P))
      ⟨(msgF hL x i).dig, (msgF hL x i).tl⟩)

theorem soundness (hL : (m + 1) * B = L) (hB : B % 10 = 0) :
    GeneralFormalCircuit.Soundness (Input := NIn m L) (Output := unit) (F P)
    (main hL) (fun _ _ => True) (fun x _ _ => NSpec x) := by
  intro i₀ env xv x h_input _ h_holds
  simp only [main, circuit_norm] at h_holds ⊢
  have hx : ProvableStruct.eval env xv = x := by rw [← ProvableStruct.eval_eq_eval]; exact h_input
  rw [hx] at h_holds ⊢
  obtain ⟨hb, hpull⟩ := h_holds
  have hen : x.en = 0 ∨ x.en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  refine ⟨⟨hen, fun he => spec_chain hL hB x fun i => ?_⟩, hen⟩
  have h := hpull i he
  simp only [Fin.eta] at h
  rw [eval_msg, hx] at h
  exact h

theorem completeness (hL : (m + 1) * B = L) :
    GeneralFormalCircuit.Completeness (Input := NIn m L) (Output := unit) (F P)
    (main hL) (fun x _ _ => NHonest hL x) (fun _ _ _ => True) := by
  intro i₀ env xv _ x h_input h_ass
  simp only [main, circuit_norm] at h_ass ⊢
  have hx : ProvableStruct.eval env.toEnvironment xv = x := by
    rw [← h_input]
    first
      | rfl
      | (rw [← ProvableStruct.eval_eq_eval]; rfl)
      | simp only [circuit_norm, explicit_provable_type]
  rw [hx]
  obtain ⟨hen, hp⟩ := h_ass
  refine ⟨?_, fun i he => ?_⟩
  · rcases hen with h | h
    · rw [h]; ring
    · rw [h]; ring
  · simp only [Fin.eta]
    rw [eval_msg, hx]
    exact hp he i

/-- **G1, capped: `PullN B m L`**: one log update of `L = (m + 1) B` cells as `m + 1` pulls of
`log:0:B` chained through `m` hint digests. Sound with no assumption: on an enabled row the whole
update's `LogAppend.Spec 0`, as one pull of `log:0:L` gives. -/
def PullN (hL : (m + 1) * B = L) (hB : B % 10 = 0) : GeneralFormalCircuit (F P) (NIn m L) unit where
  main := main hL
  elaborated := elaborated hL
  Spec x _ _ := NSpec x
  ProverAssumptions x _ _ := NHonest hL x
  requirementsChannelsLawful := by
    simp only [circuit_norm, seval, main]
    intro _
    exact ⟨fun _ h => h, fun _ h => (mul_eq_zero.mp h).imp id sub_eq_zero.mp⟩
  soundness := soundness hL hB
  completeness := completeness hL

end FlashVerify.Lane.Layers.HA
