import FlashVerify.Log.Split
import FlashVerify.Log.Absorb

/-!
# Step 4.5 pilot: appending to a side log inside a chunk

A logged state's stream is cut into closed blocks of ten and an open tail (`Log.chunks10`).
Appending cells `E` to the stream keeps the closed blocks and closes the full blocks of
`tail ++ E` (`chunks10_append`), so a chunk updates the log by absorbing exactly those blocks into
the digest (`Log.Absorb`, one compression each) and carrying the rest as the new tail. Where the
events per step have fixed lengths, the tail length at every cut is a constant of the layout, and
the blocks are fixed slices of `tail ++ E`: no multiplexing.

* `chunks10_append`: `chunks10 (S ++ E)` from `chunks10 S` and `chunks10 (tail ++ E)`.
* `appendView`: the new digest and tail of a log view after appending; `logDigest_append`.
-/

namespace FlashVerify.Pilot.LogAppend

open FlashVerify.Log
open FlashVerify.Contract (logStep logDigest stateHash)

theorem chunks10_lt {α : Type} (l : List α) (h : l.length < 10) : chunks10 l = ([], l) := by
  rw [chunks10, if_neg (by omega)]

theorem chunks10_ge {α : Type} (l : List α) (h : 10 ≤ l.length) :
    chunks10 l = ((l.take 10) :: (chunks10 (l.drop 10)).1, (chunks10 (l.drop 10)).2) := by
  rw [chunks10, if_pos h]

/-- **Appending to a stream**: the closed blocks of `S` stay, then the closed blocks of
`tail S ++ E`; the new tail is that list's tail. -/
theorem chunks10_append {α : Type} : ∀ (n : ℕ) (S E : List α), S.length ≤ n →
    chunks10 (S ++ E) =
      ((chunks10 S).1 ++ (chunks10 ((chunks10 S).2 ++ E)).1, (chunks10 ((chunks10 S).2 ++ E)).2)
  | 0, S, E, h => by
    have : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [chunks10_lt [] (by simp)]
    simp
  | n + 1, S, E, h => by
    by_cases hS : 10 ≤ S.length
    · rw [chunks10_ge S hS, chunks10_ge (S ++ E) (by simp; omega)]
      have ht : (S ++ E).take 10 = S.take 10 := by
        rw [List.take_append_of_le_length hS]
      have hd : (S ++ E).drop 10 = S.drop 10 ++ E := by
        rw [List.drop_append_of_le_length hS]
      rw [ht, hd, chunks10_append n (S.drop 10) E (by simp; omega)]
      simp
    · rw [chunks10_lt S (by omega)]
      simp

/-! ## Blocks as fixed slices -/

/-- Block `k` of a list: its cells `10 k … 10 k + 9`. -/
def slices {α : Type} (l : List α) (nb : ℕ) : List (List α) := (List.range nb).map fun k => (l.drop (10 * k)).take 10

theorem slices_succ {α : Type} (l : List α) (nb : ℕ) :
    slices l (nb + 1) = l.take 10 :: slices (l.drop 10) nb := by
  unfold slices
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, List.drop_drop]
  congr 2
  omega

/-- **The closed blocks are the fixed slices**: for a list of `10 nb + rem` cells (`rem < 10`). -/
theorem chunks10_slices {α : Type} : ∀ (nb : ℕ) (l : List α), 10 * nb ≤ l.length →
    l.length < 10 * nb + 10 → chunks10 l = (slices l nb, l.drop (10 * nb))
  | 0, l, _, h2 => by
    rw [chunks10_lt l (by omega)]
    simp [slices]
  | nb + 1, l, h1, h2 => by
    rw [chunks10_ge l (by omega), chunks10_slices nb (l.drop 10) (by simp; omega) (by simp; omega),
      slices_succ, List.drop_drop]
    rw [show 10 + 10 * nb = 10 * (nb + 1) by ring]

/-! ## The circuit -/

open FlashVerify.Narrow
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Draw (P P_eq)

/-- The log update's inputs: the digest, the open tail (its first `t` cells), the `L` new cells. -/
structure In (L : ℕ) (F : Type) where
  prev : Vector (Word F) 4
  tail : Vector F 10
  ev : Vector F L
deriving ProvableStruct

/-- The new digest and the new open tail (its first `(t + L) % 10` cells; zeros after). -/
structure Out (F : Type) where
  dig : Vector (Word F) 4
  tl : Vector F 10
deriving ProvableStruct

/-- The cells the update closes into blocks: the old tail's `t` cells, then the new ones. -/
def cat {L : ℕ} {α : Type} (t : ℕ) (tail : Vector α 10) (ev : Vector α L) : List α :=
  tail.toList.take t ++ ev.toList

variable (t L : ℕ)

/-- Number of blocks closed, minus one (at least one block: `10 ≤ t + L`). -/
def nbm1 : ℕ := (t + L) / 10 - 1

def blkV (i : Var (In L) (F P)) (k : Fin (nbm1 t L + 1)) : Vector (Expression (F P)) 10 :=
  Vector.ofFn fun j => (cat t i.tail i.ev).getD (10 * k.val + j.val) 0

def tlV (i : Var (In L) (F P)) : Vector (Expression (F P)) 10 :=
  Vector.ofFn fun j => if j.val < (t + L) % 10 then (cat t i.tail i.ev).getD (10 * ((t + L) / 10) + j.val) 0 else 0

def main (i : Var (In L) (F P)) : Circuit (F P) (Var Out (F P)) := do
  let d ← Circuit.foldl (Vector.ofFn (blkV t L i)) i.prev fun acc b => Log.Absorb.circuit ⟨acc, b⟩
  return ⟨d, tlV t L i⟩

instance elaborated : ElaboratedCircuit (F P) (In L) Out (main t L) := by
  elaborate_circuit

/-- **The update's spec**: the new digest is the old one with the closed blocks of
`tail ++ new cells` absorbed (`logStep`, as `Compose.logDigest` folds), its words `Ok`; the new
tail is what is left. -/
def Spec {L : ℕ} (i : In L (F P)) (o : Out (F P)) : Prop :=
  (∀ k : Fin 4, o.dig[k].Ok) ∧
  wordsBA (o.dig.toList.map Word.toU) = ((chunks10 (cat t i.tail i.ev)).1.map blockBytes).foldl logStep
    (wordsBA (i.prev.toList.map Word.toU)) ∧
  o.tl.toList.take ((t + L) % 10) = (chunks10 (cat t i.tail i.ev)).2

/-- The fold's `k`-th digest, as the elaborated circuit names it. -/
abbrev outA (i₀ k : ℕ) : Vector (Word (Expression (F P))) 4 :=
  #v[Vector.get (varFromOffset (ProvableVector Word 8) (i₀ + k * (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + 8 * 2)))))))))) + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9)) 0,
    Vector.get (varFromOffset (ProvableVector Word 8) (i₀ + k * (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + 8 * 2)))))))))) + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9)) 1,
    Vector.get (varFromOffset (ProvableVector Word 8) (i₀ + k * (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + 8 * 2)))))))))) + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9)) 2,
    Vector.get (varFromOffset (ProvableVector Word 8) (i₀ + k * (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + (9 + 8 * 2)))))))))) + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9 + 9)) 3]

/-- **A chain of absorbs is the log fold.** -/
theorem fold_absorb (prev : Vector (Word (F P)) 4) (bl : ℕ → Vector (F P) 10) (n : ℕ)
    (out : ℕ → Vector (Word (F P)) 4) (h0 : Log.Absorb.Spec ⟨prev, bl 0⟩ (out 0))
    (hs : ∀ k, k + 1 < n + 1 → Log.Absorb.Spec ⟨out k, bl (k + 1)⟩ (out (k + 1))) :
    ∀ m, m ≤ n → (∀ j : Fin 4, (out m)[j].Ok) ∧
      wordsBA ((out m).toList.map Word.toU) = ((List.range (m + 1)).map fun k =>
        cellBytes ((bl k).toList.map ZMod.val)).foldl logStep (wordsBA (prev.toList.map Word.toU))
  | 0, _ => ⟨h0.1, by simpa [logStep] using h0.2⟩
  | m + 1, hm => by
    obtain ⟨-, ih⟩ := fold_absorb prev bl n out h0 hs m (by omega)
    obtain ⟨ok, e⟩ := hs m (by omega)
    refine ⟨ok, ?_⟩
    rw [List.range_succ, List.map_append, List.foldl_append, ← ih]
    simpa [logStep] using e

theorem ofFn_getD_toList {α : Type} (l : List α) (a : ℕ) (d : α) (h : a + 10 ≤ l.length) :
    (Vector.ofFn (n := 10) fun j => l.getD (a + j.val) d).toList = (l.drop a).take 10 := by
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [Vector.toList_ofFn, List.getElem_ofFn, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

theorem cat_map {L : ℕ} {α β : Type} (f : α → β) (t : ℕ) (tail : Vector α 10) (ev : Vector α L) :
    (cat t tail ev).map f = cat t (tail.map f) (ev.map f) := by
  simp [cat, List.map_take, Vector.toList_map]

theorem cat_length {L : ℕ} {α : Type} (t : ℕ) (ht : t < 10) (tail : Vector α 10) (ev : Vector α L) :
    (cat t tail ev).length = t + L := by
  simp [cat]; omega

theorem nb_eq (hb : 10 ≤ t + L) : nbm1 t L + 1 = (t + L) / 10 := by
  unfold nbm1; omega

theorem spec_of_chain (ht : t < 10) (hb : 10 ≤ t + L) (env : Environment (F P)) (i₀ : ℕ)
    (input_var_prev : Vector (Word (Expression (F P))) 4) (input_var_tail : Vector (Expression (F P)) 10)
    (input_var_ev : Vector (Expression (F P)) L) (input_prev : Vector (Word (F P)) 4)
    (input_tail : Vector (F P) 10) (input_ev : Vector (F P) L)
    (htl : Vector.map (Expression.eval env) input_var_tail = input_tail)
    (hev : Vector.map (Expression.eval env) input_var_ev = input_ev)
    (h0 : Log.Absorb.Spec ⟨input_prev, Vector.map (Expression.eval env)
      (blkV t L ⟨input_var_prev, input_var_tail, input_var_ev⟩ ⟨0, Nat.succ_pos _⟩)⟩ (eval env (outA i₀ 0)))
    (hS : ∀ k (hk : k + 1 < nbm1 t L + 1), Log.Absorb.Spec ⟨eval env (outA i₀ k), Vector.map (Expression.eval env)
      (blkV t L ⟨input_var_prev, input_var_tail, input_var_ev⟩ ⟨k + 1, hk⟩)⟩ (eval env (outA i₀ (k + 1)))) :
    Spec t ⟨input_prev, input_tail, input_ev⟩
      ⟨eval env (outA i₀ (nbm1 t L)), Vector.map (Expression.eval env) (tlV t L ⟨input_var_prev, input_var_tail, input_var_ev⟩)⟩ := by
  -- the blocks, evaluated
  have hcat : (cat t input_var_tail input_var_ev).map (Expression.eval env) = cat t input_tail input_ev := by
    rw [cat_map, htl, hev]
  have hbl : ∀ k (hk : k < nbm1 t L + 1),
      Vector.map (Expression.eval env) (blkV t L ⟨input_var_prev, input_var_tail, input_var_ev⟩ ⟨k, hk⟩) =
        Vector.ofFn fun j : Fin 10 => (cat t input_tail input_ev).getD (10 * k + j.val) 0 := by
    intro k hk
    ext j hj
    simp only [blkV, Vector.getElem_map, Vector.getElem_ofFn]
    rw [← hcat, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (cat t input_var_tail input_var_ev)[10 * k + j]? <;> rfl
  have h0' : Log.Absorb.Spec ⟨input_prev, Vector.ofFn fun j : Fin 10 => (cat t input_tail input_ev).getD (10 * 0 + j.val) 0⟩
      (eval env (outA i₀ 0)) := by
    rw [← hbl 0 (Nat.succ_pos _)]; exact h0
  have hS' : ∀ k, k + 1 < nbm1 t L + 1 → Log.Absorb.Spec ⟨eval env (outA i₀ k),
      Vector.ofFn fun j : Fin 10 => (cat t input_tail input_ev).getD (10 * (k + 1) + j.val) 0⟩
      (eval env (outA i₀ (k + 1))) := fun k hk => by rw [← hbl (k + 1) hk]; exact hS k hk
  have FA := fold_absorb input_prev (fun k => Vector.ofFn fun j : Fin 10 => (cat t input_tail input_ev).getD (10 * k + j.val) 0)
    (nbm1 t L) (fun k => eval env (outA i₀ k)) h0' hS' (nbm1 t L) le_rfl
  have hlen := cat_length t ht input_tail input_ev
  have hnb := nb_eq t L hb
  have hch := chunks10_slices (nbm1 t L + 1) (cat t input_tail input_ev) (by rw [hlen, hnb]; omega)
    (by rw [hlen, hnb]; omega)
  refine ⟨FA.1, ?_, ?_⟩
  · rw [FA.2, hch]
    congr 1
    unfold slices
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    simp only [Function.comp, blockBytes]
    rw [ofFn_getD_toList _ _ _ (by rw [hlen]; have := List.mem_range.mp hk; omega)]
  · rw [hch]
    have hget : ∀ n, Expression.eval env ((cat t input_var_tail input_var_ev).getD n 0) =
        (cat t input_tail input_ev).getD n 0 := by
      intro n
      rw [← hcat, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (cat t input_var_tail input_var_ev)[n]? <;> rfl
    simp only
    rw [hnb]
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro k h1 h2
      have hk : k < (t + L) % 10 := by simp at h1; omega
      simp only [List.getElem_take, Vector.getElem_toList, Vector.getElem_map, tlV, Vector.getElem_ofFn,
        List.getElem_drop]
      rw [if_pos hk, hget, List.getD_eq_getElem _ _ (by rw [hlen]; omega)]

theorem soundness (ht : t < 10) (hb : 10 ≤ t + L) :
    GeneralFormalCircuit.Soundness (Input := In L) (Output := Out) (F P) (main t L) (fun _ _ => True)
      (fun i o _ => Spec t i o) := by
  circuit_proof_start [main, Log.Absorb.circuit]
  obtain ⟨hp, htl, hev⟩ := h_input
  obtain ⟨h0, hS⟩ := h_holds
  simp only [show 0 < nbm1 t L + 1 from Nat.succ_pos _, dite_true, Nat.add_sub_cancel]
  exact spec_of_chain t L ht hb env i₀ _ _ _ input_prev input_tail input_ev htl hev
    (by simpa only [outA, Nat.zero_mul, Nat.add_zero] using h0) hS

theorem completeness (ht : t < 10) (hb : 10 ≤ t + L) :
    GeneralFormalCircuit.Completeness (Input := In L) (Output := Out) (F P) (main t L)
      (fun i _ _ => ∀ k : Fin 4, i.prev[k].Ok) (fun i o _ => Spec t i o) := by
  circuit_proof_start [main, Log.Absorb.circuit]
  obtain ⟨hp, htl, hev⟩ := h_input
  obtain ⟨h0, hS⟩ := h_env
  have S0 : Log.Absorb.Spec ⟨input_prev, Vector.map (Expression.eval env.toEnvironment)
      (blkV t L ⟨input_var_prev, input_var_tail, input_var_ev⟩ ⟨0, Nat.succ_pos _⟩)⟩
      (eval env.toEnvironment (outA i₀ 0)) := by
    simpa only [outA, Nat.zero_mul, Nat.add_zero] using h0 h_assumptions
  have SS : ∀ k (hk : k < nbm1 t L + 1), ∀ j : Fin 4, (eval env.toEnvironment (outA i₀ k))[j].Ok := by
    intro k
    induction k with
    | zero => intro _; exact S0.1
    | succ k ih => intro hk; exact (hS k hk (ih (by omega))).1
  simp only [show 0 < nbm1 t L + 1 from Nat.succ_pos _, dite_true, Nat.add_sub_cancel]
  refine ⟨⟨h_assumptions, fun k hk => SS k (by omega)⟩, ?_⟩
  exact spec_of_chain t L ht hb env.toEnvironment i₀ _ _ _ input_prev input_tail input_ev htl hev S0
    (fun k hk => hS k hk (SS k (by omega)))

/-- **The log update**: `(t + L) / 10` absorbs (106 cells and one compression each). Sound with no
assumption; complete when the old digest's words are `Ok`. -/
def circuit (ht : t < 10) (hb : 10 ≤ t + L) : GeneralFormalCircuit (F P) (In L) Out where
  main := main t L
  elaborated := elaborated t L
  Spec i o _ := Spec t i o
  ProverAssumptions i _ _ := ∀ k : Fin 4, i.prev[k].Ok
  ProverSpec i o _ := Spec t i o
  soundness := soundness t L ht hb
  completeness := completeness t L ht hb

/-! ## The log relation after an append -/

/-- **A `splitOf` log after appending `E` to the stream**: the closed blocks grow by the closed
blocks of `tail ++ E`; the tail is what is left. -/
theorem split_append {S C : Type} (compact : S → Option C) (stream : S → List (F P))
    (hinj : ∀ s s' c, compact s = some c → compact s' = some c → stream s = stream s' → s = s')
    (s s' : S) (E : List (F P)) (hs : stream s' = stream s ++ E) :
    (splitOf compact stream hinj).closed s' 0 = (splitOf compact stream hinj).closed s 0 ++
        (chunks10 ((splitOf compact stream hinj).tail s 0 ++ E)).1.map blockBytes ∧
      (splitOf compact stream hinj).tail s' 0 = (chunks10 ((splitOf compact stream hinj).tail s 0 ++ E)).2 := by
  simp only [splitOf]
  rw [hs, chunks10_append (stream s).length (stream s) E le_rfl]
  simp

theorem logDigest_append (a b : List ByteArray) : logDigest (a ++ b) = b.foldl logStep (logDigest a) := by
  unfold logDigest; rw [List.foldl_append]

end FlashVerify.Pilot.LogAppend
