import FlashVerify.Lane.Prox.K12ChunkBaseRead
import FlashVerify.Lane.Prox.K12ChunkSeqG
import FlashVerify.Lane.Prox.K12ValsBelow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

/-! # Route (A), chunk side: the base read pays `armStepB`'s guard from its cells (prox-6, 14 Nov)

`K12ChunkBaseRead.commit_read` builds the unguarded `readPart … (inputOf o cols)` from the saved
reader cells. Here the same cells build the **guarded** `readPartG`. The guard has three parts:

* **paths** (`hopens`): from the open circuit's `TreeOpened` (`K12ChunkRead.open_sound`) through a
  bridge to `slotOK`. **Not built here**: it is a proof, not new circuit, since the open circuit
  already checks the paths.
* **words**: proved below from `WordsObligation`, plus `hdrawn` (Head's half: drawn elements come
  from the draw rules).
* **columns are the leaves' columns** (`hcols`): bookkeeping at the call site.

## ⚠️ `WordsObligation` is the CIRCUIT'S OBLIGATION, not a premise

It says every message word cell and every column word cell has `value < P`. These words are
**prover-supplied**. Assuming the property of them would assume away exactly what an adversary
controls (lead's ruling, 14 Nov: option (ii) refused on soundness). It must be **established in the
circuit** by a `canonicalWord` range check per word (`Contract/Repr.lean:182`: named, not yet built;
the gadget is owned by the Head lane in `Contract/`; instances go in Head's reader and Prox's open
circuits). Until those instances exist, every theorem below taking `WordsObligation` is **conditional
on unbuilt circuit work**. Read it as a to-do, never as background.

**Context (Gate C, ruling 134).** `commit_readG` takes a VALUE-LEVEL `X : Arm.BCtx`; it is sound
when the caller instantiates `X := Arm.BCtx.of K R` with `R` the state's context (as
`K12PathHalf.basePart_guarded` does), never with a `BCtx` fixed inside a family. The switch it waited
on is done in the same change (`Lloc₁₂ := seqGR`, `armLift` without `OpensTie`). Still open: the
guarded chunk soundness that pays `K12Duty.FwdR` over `seqGR` from these lemmas (Q1). -/

namespace FlashVerify.Lane.Prox.K12ChunkBaseReadG

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Prox.K12ChunkBaseRead
open FlashVerify.Lane.Prox.K12ChunkSeqG (InputG readPartG readPartG_of)
open FlashVerify.Lane.Prox.K12ValsBelow (valsBelow rvals_below wordOf_below)
open VerifiableInference.Desc (fieldPrimeWord viewWordsBelowPrime)

/-- **THE CIRCUIT'S OBLIGATION** (see the module docstring): every word cell of both round messages
and of every column slot is below `P`. To be paid by `canonicalWord` instances, never assumed. -/
def WordsObligation {d1 d2 : Fmt.DeclaredRound} {W : ℕ} (o : Saved d1 d2 (F P))
    (sl : List (ColCells W (F P))) : Prop :=
  (∀ w ∈ o.first.msg.toList, w.value < P) ∧ (∀ w ∈ o.second.msg.toList, w.value < P) ∧
    ∀ c ∈ sl, ∀ i : Fin W, c.words[i].value < P

theorem valsBelow_filter (vs : List Fmt.ItemValue) (p : Fmt.ItemValue → Bool)
    (h : valsBelow vs = true) : valsBelow (vs.filter p) = true := by
  simp only [valsBelow, List.all_eq_true] at h ⊢
  intro x hx
  exact h x (List.mem_filter.1 hx).1

theorem colsOf_below {W : ℕ} (sl : List (ColCells W (F P)))
    (h : ∀ c ∈ sl, ∀ i : Fin W, c.words[i].value < P) :
    (colsOf sl).all (fun o => o.2.2.all (· < fieldPrimeWord)) = true := by
  simp only [colsOf, colOf, List.all_eq_true, List.mem_map, List.mem_filter]
  rintro _ ⟨c, ⟨hc, -⟩, rfl⟩ x hx
  simp only [List.mem_map] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  simp only [decide_eq_true_eq]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have := h c hc ⟨i, by simpa using hi⟩
  exact wordOf_below _ (by simpa using this)

/-- **The words half of the guard, from the cells.** `hdrawn` is Head's half (the draw rules);
`hob` is the circuit's obligation. -/
theorem words_of_cells (lab : ℕ) {d1 d2 : Fmt.DeclaredRound} {W : ℕ} (o : Saved d1 d2 (F P))
    (sl : List (ColCells W (F P)))
    (hdrawn : ∀ r ∈ views lab o, (r.drawn.elems.all fun x =>
      x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord) = true)
    (hob : WordsObligation o sl) :
    viewWordsBelowPrime ⟨views lab o, colsOf sl⟩ = true := by
  obtain ⟨h1, h2, h3⟩ := hob
  rw [K12ValsBelow.viewWordsBelowPrime_eq]
  simp only [Bool.and_eq_true]
  refine ⟨?_, colsOf_below sl h3⟩
  apply List.all_eq_true.2
  intro r hr
  rw [Bool.and_eq_true]
  refine ⟨hdrawn r hr, ?_⟩
  simp only [views, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact valsBelow_filter _ _ (rvals_below d1 o.first h1)
  · exact valsBelow_filter _ _ (rvals_below d2 o.second h2)

/-- **`commit_read`, guarded**: the saved cells, an accepted block step, and the three guard parts
give the guarded part step. The words part comes from `words_of_cells`. -/
theorem commit_readG (lab ft : Nat) (d1 d2 : Fmt.DeclaredRound) (k1 k2 : Fmt.Kind)
    (hk1 : KindOf d1 k1) (hk2 : KindOf d2 k2) (hlab : lab < P)
    (hw1 : itemWords d1.items = msgWords d1) (hw2 : itemWords d2.items = msgWords d2)
    (a : K12ChunkBaseRead.Input d1 d2 (F P)) (o : Saved d1 d2 (F P))
    (h : Spec lab d1 d2 k1 k2 a o)
    (b : VerifiableInference.Desc.Block VerifiableInference.Desc.K12.T12 Unit)
    (hb : b.rounds = [d1, d2]) (s : K12ChunkSeq.State)
    (hs : o.entry.Holds s.chain) (t' : VerifiableInference.Desc.K12.T12)
    (X : Arm.BCtx) {W : ℕ} (sl : List (ColCells W (F P))) (leaves : List OpenedLeaf)
    (step : blockStep ft b s.test (views lab o, colsOf sl) = some t')
    (hopens : Arm.opensOK X s.chain.roots b.rounds ((views lab o).map (·.drawn))
      (inputOf o (colsOf sl)).rounds leaves = true)
    (hcols : leaves.map Arm.colOfLeaf = colsOf sl)
    (hdrawn : ∀ r ∈ views lab o, (r.drawn.elems.all fun x =>
      x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord) = true)
    (hob : WordsObligation o sl) :
    ∃ c', readPartG X lab ft b s ⟨inputOf o (colsOf sl), leaves⟩ =
      some (⟨t', c'⟩, (views lab o, colsOf sl)) ∧ o.after.Holds c' := by
  obtain ⟨c', hr, hc, -, -⟩ :=
    commit_read lab ft d1 d2 k1 k2 hk1 hk2 hlab hw1 hw2 a o h b hb s hs t' (colsOf sl) step
  refine ⟨c', readPartG_of X lab ft b s _ ⟨inputOf o (colsOf sl), leaves⟩ _ hr ?_, hc⟩
  simp only [FlashVerify.Lane.Prox.K12ChunkSeqG.guard, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨hopens, words_of_cells lab o sl hdrawn hob⟩, hcols⟩

end FlashVerify.Lane.Prox.K12ChunkBaseReadG
