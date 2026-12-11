import FlashVerify.Lane.Enc.Send

/-!
# K1-1b: receiving the messages (`Spec.recv`) and the state tests (`Spec.state`)

At `groundG`, `recv` is `recvP`: the clauses `recvL`, the tree laying `treesMade`, then the new
messages get the numbers `n0, n0 + 1, …` (`n0` = the messages before), the statement gets them
unsampled (`stSent`), and `roots` grows by the number of trees.

* `recvP_spec`: what a successful `recvP` gives (ids, statement, roots).
* `Roots.circuit k`: `roots' = roots + k` as one constraint, sound and complete (`k` = the
  plan-fixed number of trees).
* `stateOk_iff`: the state tests in plain terms (something to sample, rising, none sampled).
* `state_of_recv`: after `recvP`, rising and unsampled hold by themselves, so the state test is
  only "something to sample", which is plan-fixed (`todoOf ids` is a constant at a fixed place).
-/

namespace FlashVerify.Lane.Enc.Send
open OnBytes Desc.Plain
open FlashVerify.Draw (P P_eq)

variable {L : Type}

/-- **A successful `recvP`:** its clauses hold, the trees are laid, the numbers are the next ones,
the new messages are appended unsampled, and `roots` grows by the number of trees. -/
theorem recvP_spec (ft : Nat) (d d₁ : DState L) (sent : Array OracleNotice) (ids : Array Nat)
    (h : VerifiableInference.Desc.Ground.recvP ft d sent = some (ids, d₁)) :
    VerifiableInference.Desc.Ground.ok
        (VerifiableInference.Desc.Ground.recvL d.st d.book sent) = true ∧
      ∃ lay, VerifiableInference.Desc.Own.treesMade d.st.codes sent = some lay ∧
        ids = (Array.range sent.size).map (· + d.st.oracles.size) ∧
        d₁.st = OnBytes.Slice.stSent d.st sent ∧ d₁.roots = d.roots + lay.shapes.size := by
  simp only [VerifiableInference.Desc.Ground.recvP] at h
  split at h
  · rename_i hok
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨lay, hl, rfl, rfl⟩ := h
    exact ⟨hok, lay, hl, rfl, rfl, rfl⟩
  · exact absurd h (by simp)

/-- Strictly rising lists pass `rising`. -/
theorem rising_of_pairwise : ∀ {l : List Nat}, l.Pairwise (· < ·) →
    VerifiableInference.Desc.Own.rising l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    simp only [VerifiableInference.Desc.Own.rising, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨List.rel_of_pairwise_cons h (by simp), rising_of_pairwise h.of_cons⟩

theorem pairwise_of_rising : ∀ {l : List Nat}, VerifiableInference.Desc.Own.rising l = true →
    l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [VerifiableInference.Desc.Own.rising, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_rising h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

/-- **The state tests in plain terms.** -/
theorem stateOk_iff (todo : List Nat) (S : Statement) :
    stateOk todo S = true ↔ todo ≠ [] ∧ todo.Pairwise (· < ·) ∧
      ∀ o ∈ todo, ∃ x, S.oracles[o]? = some x ∧ x.sampled = false := by
  simp only [stateOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true]
  rw [and_assoc]
  refine and_congr (by simp [List.isEmpty_iff]) (and_congr ⟨pairwise_of_rising, rising_of_pairwise⟩
    (forall₂_congr fun o _ => ?_))
  cases S.oracles[o]? <;> simp

/-- **After `recvP` the state tests are "something to sample":** the numbers rise (they are
`n0, n0 + 1, …` filtered) and every new message is unsampled. -/
theorem state_of_recv (ft : Nat) (d d₁ : DState L) (sent : Array OracleNotice) (ids : Array Nat)
    (h : VerifiableInference.Desc.Ground.recvP ft d sent = some (ids, d₁)) :
    stateOk (todoOf ids d₁.st) d₁.st = true ↔ todoOf ids d₁.st ≠ [] := by
  obtain ⟨-, lay, -, rfl, hst, -⟩ := recvP_spec ft d d₁ sent ids h
  rw [stateOk_iff]
  have hsub : ∀ o ∈ todoOf ((Array.range sent.size).map (· + d.st.oracles.size)) d₁.st,
      ∃ i < sent.size, o = i + d.st.oracles.size := by
    intro o ho
    simp only [todoOf, List.mem_filter, Array.toList_map, List.mem_map, Array.toList_range,
      List.mem_range] at ho
    obtain ⟨⟨i, hi, rfl⟩, -⟩ := ho
    exact ⟨i, hi, rfl⟩
  have hpw : (todoOf ((Array.range sent.size).map (· + d.st.oracles.size)) d₁.st).Pairwise
      (· < ·) := by
    refine List.Pairwise.sublist List.filter_sublist ?_
    simp only [Array.toList_map, Array.toList_range, List.pairwise_map]
    exact List.pairwise_lt_range.imp (by omega)
  refine ⟨fun h => h.1, fun hne => ⟨hne, hpw, fun o ho => ?_⟩⟩
  obtain ⟨i, hi, rfl⟩ := hsub o ho
  rw [hst]
  refine ⟨{ shape := sent[i].shape }, ?_, rfl⟩
  simp only [OnBytes.Slice.stSent]
  rw [Array.getElem?_append_right (by omega)]
  simp [hi]

/-! ## Rows: roots grow by the number of trees -/

/-- The roots counter before and after. -/
structure RootsC (F : Type) where
  r : F
  r' : F
deriving ProvableStruct

def rootsMain (k : ℕ) (x : Var RootsC (F P)) : Circuit (F P) Unit :=
  assertZero (x.r' - x.r - Expression.const (k : F P))

instance rootsElaborated (k : ℕ) : ElaboratedCircuit (F P) RootsC unit (rootsMain k) := by
  elaborate_circuit

/-- **`roots += k`, as one row** (no witness). Spec: `r' = r + k` as numbers, for `r + k < P`. -/
def Roots.circuit (k : ℕ) : FormalAssertion (F P) RootsC where
  main := rootsMain k
  Assumptions x := x.r.val + k < P
  Spec x := x.r'.val = x.r.val + k
  soundness := by
    circuit_proof_start [rootsMain]
    have e : input_r' = input_r + (k : F P) := by
      rw [← sub_eq_zero, ← sub_sub]; simpa using h_holds
    rw [e, ← ZMod.natCast_zmod_val input_r, ← Nat.cast_add, ZMod.val_natCast_of_lt h_assumptions,
      ZMod.natCast_zmod_val]
  completeness := by
    circuit_proof_start [rootsMain]
    have e : input_r' = input_r + (k : F P) := by
      apply ZMod.val_injective
      rw [h_spec, ← ZMod.natCast_zmod_val input_r, ← Nat.cast_add,
        ZMod.val_natCast_of_lt h_assumptions, ZMod.natCast_zmod_val]
    rw [e]; ring

/-- **`Spec.recv` at `groundG` gives the roots row's spec** with `k` = the number of trees laid. -/
theorem roots_of_recv (p : GPar) (d d₁ : DState L) (sent : Array OracleNotice) (ids : Array Nat)
    (h : (groundG : Ground L).recv p d sent = some (ids, d₁)) :
    ∃ lay, VerifiableInference.Desc.Own.treesMade d.st.codes sent = some lay ∧
      d₁.roots = d.roots + lay.shapes.size := by
  obtain ⟨-, lay, hl, -, -, hr⟩ := recvP_spec p.firstTree d d₁ sent ids h
  exact ⟨lay, hl, hr⟩

end FlashVerify.Lane.Enc.Send
