import FlashVerify.Lane.Head.RoundChannel.Tree
import FlashVerify.Contract.CanonicalWord

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-1, stage 2b (2), opt-in: the tree reader with range-checked column words

`slotCanonC` is `slotC` followed by `CanonicalWordL` on each opened column word, so its spec adds
`IsFieldWord` (`Ok` and below `P`) for every word of the slot's column. `treeCanonC` is `treeC` with
`slotCanonC` in place of `slotC`. Opt-in: `SlotSpec`, `SlotPA`, `slotC`, `TreeSpec`, `TreePA` and
`treeC` are unchanged; the new circuits' specs and prover assumptions are those of the old ones
conjoined with the word condition. `treeCanon_words` restates the word condition over the list of
the tree's columns.
-/

namespace FlashVerify.Lane.Head.RoundChannel

open FlashVerify.Contract
open FlashVerify.Narrow (Word)

/-- Every word of the slot's column is a field word (`Ok` and below `P`). A name for the conjunct
`∀ i : Fin W, IsFieldWord x.c.words[i]`, definitionally that statement, so that the tree proofs can
rewrite `eval` through it as through `SlotSpec`. -/
def SlotWords {W s8 a : ℕ} (x : SlotIn W s8 a (F P)) : Prop := ∀ i : Fin W, IsFieldWord x.c.words[i]

section SlotCanon

variable (sh : Fmt.Shape) (s8 key : ℕ) (sw : Vector UInt64 4) (h4 : 4 ≤ Leaf.L sh.W s8)
  (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)

def slotCanonMain (x : Var (SlotIn sh.W s8 sh.a) (F P)) : Circuit (F P) Unit := do
  slotC sh s8 key sw h4 h64 ha x
  Circuit.forEach x.c.words fun w => CanonicalWordL w

instance slotCanonElaborated : ElaboratedCircuit (F P) (SlotIn sh.W s8 sh.a) unit
    (slotCanonMain sh s8 key sw h4 h64 ha) := by
  elaborate_circuit

theorem slotCanonSoundness :
    GeneralFormalCircuit.Soundness (Input := SlotIn sh.W s8 sh.a) (Output := unit) (F P)
      (slotCanonMain sh s8 key sw h4 h64 ha) (fun _ _ => True)
      (fun x _ _ => SlotSpec sh s8 key sw x ∧ SlotWords x) := by
  circuit_proof_start [slotCanonMain, slotC, CanonicalWordL, SlotWords]
  obtain ⟨⟨-, -, -, hw⟩, -⟩ := h_input
  obtain ⟨hS, hC⟩ := h_holds
  refine ⟨hS, fun i => ?_⟩
  rw [← hw, ← getElem_eval_vector]
  simpa only [ProvableStruct.eval_eq_eval] using hC i

theorem slotCanonCompleteness :
    GeneralFormalCircuit.Completeness (Input := SlotIn sh.W s8 sh.a) (Output := unit) (F P)
      (slotCanonMain sh s8 key sw h4 h64 ha)
      (fun x _ _ => SlotPA sh s8 key sw x ∧ SlotWords x)
      (fun _ _ _ => True) := by
  circuit_proof_start [slotCanonMain, slotC, CanonicalWordL, SlotWords]
  obtain ⟨⟨-, -, -, hw⟩, -⟩ := h_input
  obtain ⟨hP, hC⟩ := h_assumptions
  refine ⟨hP, fun i => ?_⟩
  rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, hw]
  exact hC i

/-- **One slot, column words range-checked**: `slotC` plus `CanonicalWordL` on each column word. -/
def slotCanonC : GeneralFormalCircuit (F P) (SlotIn sh.W s8 sh.a) unit where
  main := slotCanonMain sh s8 key sw h4 h64 ha
  elaborated := slotCanonElaborated sh s8 key sw h4 h64 ha
  Spec x _ _ := SlotSpec sh s8 key sw x ∧ SlotWords x
  ProverAssumptions x _ _ := SlotPA sh s8 key sw x ∧ SlotWords x
  soundness := slotCanonSoundness sh s8 key sw h4 h64 ha
  completeness := slotCanonCompleteness sh s8 key sw h4 h64 ha

end SlotCanon

section TreeCanon

variable (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
  (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)

def treeCanonMain (r : Var (TIn sh.W s8 sh.a nb N) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.finRange N) fun j => slotCanonC sh s8 key sw h4 h64 ha (slotIn r j)
  permC sh.W N sh.a nb (permIn r)
  (openChannelOf N sh.a).pull (omsg (cfgE cv) r)

instance treeCanonElaborated : ElaboratedCircuit (F P) (TIn sh.W s8 sh.a nb N) unit
    (treeCanonMain sh s8 key nb N sw cv h4 h64 ha) := by
  elaborate_circuit

theorem treeCanonSoundness :
    GeneralFormalCircuit.Soundness (Input := TIn sh.W s8 sh.a nb N) (Output := unit) (F P)
      (treeCanonMain sh s8 key nb N sw cv h4 h64 ha) (fun _ _ => True)
      (fun r _ _ => TreeSpec sh s8 key nb N sw cv r ∧
        ∀ j : Fin N, ∀ i : Fin sh.W, IsFieldWord (slotIn r j).c.words[i]) := by
  circuit_proof_start [treeCanonMain, slotCanonC, permC, openChannelOf, forestChannelP, TreeSpec]
  obtain ⟨hsl, hsa, hb, hlf, hinv, hpa, hroot, hdp, hdb, hS⟩ := h_input
  subst hsl hsa hb hlf hinv hpa hroot hdp hdb hS
  obtain ⟨hSl, hP, hF⟩ := h_holds
  refine ⟨⟨fun j => ?_, ?_, ?_⟩, fun j => ?_⟩
  · have := (hSl j).1
    rw [eval_slotIn] at this
    simpa [circuit_norm] using this
  · rw [eval_permIn] at hP
    simpa [circuit_norm] using hP
  · rw [eval_omsg] at hF
    simpa [circuit_norm] using hF
  · have := (hSl j).2
    rw [eval_slotIn] at this
    intro i
    simpa [circuit_norm] using this i

theorem treeCanonCompleteness :
    GeneralFormalCircuit.Completeness (Input := TIn sh.W s8 sh.a nb N) (Output := unit) (F P)
      (treeCanonMain sh s8 key nb N sw cv h4 h64 ha)
      (fun r _ _ => TreePA sh s8 key nb N sw cv r ∧
        ∀ j : Fin N, ∀ i : Fin sh.W, IsFieldWord (slotIn r j).c.words[i])
      (fun _ _ _ => True) := by
  circuit_proof_start [treeCanonMain, slotCanonC, permC, openChannelOf, forestChannelP, TreePA]
  obtain ⟨hsl, hsa, hb, hlf, hinv, hpa, hroot, hdp, hdb, hS⟩ := h_input
  subst hsl hsa hb hlf hinv hpa hroot hdp hdb hS
  obtain ⟨⟨hSl, hP, hF⟩, hW⟩ := h_assumptions
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [eval_slotIn]
    exact ⟨by simpa [circuit_norm] using hSl j, fun i => by simpa [circuit_norm] using hW j i⟩
  · rw [eval_permIn]
    simpa [circuit_norm] using hP
  · rw [eval_omsg]
    simpa [circuit_norm] using hF

/-- **The tree-reader row, column words range-checked**: `treeC` with `slotCanonC` per slot. -/
def treeCanonC : GeneralFormalCircuit (F P) (TIn sh.W s8 sh.a nb N) unit where
  main := treeCanonMain sh s8 key nb N sw cv h4 h64 ha
  elaborated := treeCanonElaborated sh s8 key nb N sw cv h4 h64 ha
  Spec r _ _ := TreeSpec sh s8 key nb N sw cv r ∧
    ∀ j : Fin N, ∀ i : Fin sh.W, IsFieldWord (slotIn r j).c.words[i]
  ProverAssumptions r _ _ := TreePA sh s8 key nb N sw cv r ∧
    ∀ j : Fin N, ∀ i : Fin sh.W, IsFieldWord (slotIn r j).c.words[i]
  soundness := treeCanonSoundness sh s8 key nb N sw cv h4 h64 ha
  completeness := treeCanonCompleteness sh s8 key nb N sw cv h4 h64 ha

end TreeCanon

/-- **The column words on values**: from `treeCanonC`'s spec, every word of every opened column of
the tree is a field word, stated over the list of the tree's columns. -/
theorem treeCanon_words {sh : Fmt.Shape} {s8 key nb N : ℕ} {sw : Vector UInt64 4}
    {cv : Vector UInt8 32} {r : TIn sh.W s8 sh.a nb N (F P)}
    (h : TreeSpec sh s8 key nb N sw cv r ∧
      ∀ j : Fin N, ∀ i : Fin sh.W, IsFieldWord (slotIn r j).c.words[i]) :
    ∀ c ∈ (List.ofFn fun j => (slotIn r j).c), ∀ i : Fin sh.W, IsFieldWord c.words[i] := by
  intro c hc i
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
  exact h.2 j i

end FlashVerify.Lane.Head.RoundChannel
