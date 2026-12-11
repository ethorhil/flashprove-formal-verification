import FlashVerify.Lane.Batch.K10Wire

/-!
# K10-C: the run-row blob read (chunk D's `RunRowsRead` and `FoldReadAt`)

**Superseded (9 Nov) for chunk D** by `K10RowVals` (skeleton plus values; reader 0 compressions):
`K10ChunkSound` no longer uses `rowBytes`, `rowHandle`, `readerCells` or `read_of_hash`. Kept for
the record; `itemsS` and `b2n` are still used by `K10RowVals`.

**Where the run rows are.** The run rows (`Slice.runRows s.st G`) and the batched row live in the
statement `s.st`, which is in the *core* of the first-chain cut (`Serial.firstCore`), read only
through the abstract `absCore`. The rest log (`firstRest`: book, roots, out, req) does not hold them,
so nothing already logged can be read for them. Chunk D therefore gets them as **one blob whose
handle is in its entry cut** (`K10RowCut.relR`), written by the producer of the entry cut (the same
chunk that writes the shape view: Lookup K8-C), and read here.

**The blob (`rowBytes s`).** One stream of numbers, cast to cells, 8 bytes per cell
(`Ledger.cellListBytes`), hashed by the cut hash `stateHash`:

* the fold-row operands: `foldNatsT (foldT s)`: the three counts, then the pairs of
  `K10Vals.foldTests` of the batched row (taken at the draw `zeroE`; `FoldFree s` says every draw
  gives the same tests);
* the run-row items: `natsV it` for every item `it ∈ itemsOf (rowV row)` of every run row at the
  frame's group (`itemsS s`), one tag cell per item (placements at index 0 get the cheaper `place0`
  form).

If the state is not well formed (`WF s`: every number below `P`, the tensors' pair bits as many as
their dense variables, `FoldFree s`), the blob is empty; no reader stream (never empty) matches it.

**The reader.** The step's item cells and fold cells, written out as numbers (`readerNats`: the
fold cells' counts and pairs, then `natsC c` per item cell), cast to cells (`readerCells`), hashed.
**`read_of_hash`**: if that hash is the handle (`rowHandle s`) and the reader's numbers are below `P`
(only the layout's constants `k`, `e`, `l`, `n` can fail this), then every item of every run row is
read by an item cell (`K10Wire.Covers`) and the fold cells read every batched row's operands
(`K10Vals.FoldRead`), or there is a `HashCollision`. The parse is one tag per item
(`item_prefix`, `items_parse`) and counts before the fold pairs (`fold_prefix`).

**Cost** (cells of the stream; one BLAKE2b compression per 16 cells): items 3-6 cells each (a tensor
with `k + 1` dense variables `5 + 2 (k + 1)`), fold part `3 + 2 (e + l + n)`. See `docs/lanes/batch.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10RowRead

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open FlashVerify.Contract
open FlashVerify.Lane.Batch.K10RowCheck (ItemV TenV RunV itemsOf rowV)
open FlashVerify.Lane.Batch.K10Wire (ItemCell ItemReads Covers)
open FlashVerify.Lane.Batch.K10Vals (Tests PairCells FoldCells readTests foldTests FoldRead absPair)
open ProofFile.Honest.K10.YesFree (baseData BaseData)

/-! ## 1. Item streams and their parse -/

/-- A pair bit as a number. -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- **The reader's numbers for one item cell**: a tag, then the cells' values (for a tensor with
`k + 1` dense variables also `k`). A placement without the variables check drops the vars cell. -/
def natsC : ItemCell → List ℕ
  | .place false o p _ index => [0, o.val, p.val, index.val]
  | .place true o p vars index => [1, o.val, p.val, vars.val, index.val]
  | .place0 false o p _ => [2, o.val, p.val]
  | .place0 true o p vars => [3, o.val, p.val, vars.val]
  | .ten0 x => [4, x.vars.val]
  | .tenD k x => 5 :: k :: x.vars.val :: x.first.val :: x.vsize.val ::
      ((List.finRange (k + 1)).map (fun i => x.dense[i].val) ++
        (List.finRange (k + 1)).map (fun i => x.pairOk[i].val))
  | .run o p first step size => [6, o.val, p.val, first.val, step.val, size.val]

/-- **The writer's numbers for one item** (what the honest item cell reads as). -/
def natsV : ItemV → List ℕ
  | .place o p none index => if index = 0 then [2, o, p] else [0, o, p, index]
  | .place o p (some v) index => if index = 0 then [3, o, p, v] else [1, o, p, v, index]
  | .ten t => if t.dense = [] then [4, t.vars] else
      5 :: (t.dense.length - 1) :: t.vars :: t.first :: t.vsize :: (t.dense ++ t.pairOk.map b2n)
  | .run w => [6, w.o, w.p, w.first, w.step, w.size]

/-- A tensor item has one pair bit per dense variable (true of every `tenV v`). -/
def TenWF : ItemV → Prop
  | .ten t => t.pairOk.length = t.dense.length
  | _ => True

theorem natsV_ne (it : ItemV) : natsV it ≠ [] := by
  cases it with
  | place o p v i => cases v <;> by_cases hi : i = 0 <;> simp [natsV, hi]
  | ten t => by_cases ht : t.dense = [] <;> simp [natsV, ht]
  | run w => simp [natsV]

theorem pair_bits {k : ℕ} (x : Vector (F P) (k + 1)) (bs : List Bool)
    (h : (List.finRange (k + 1)).map (fun i => x[i].val) = bs.map b2n) :
    bs = (List.finRange (k + 1)).map fun i => decide (x[i] = 1) := by
  have h1 := congrArg (List.map fun n => decide (n = 1)) h
  simp only [List.map_map] at h1
  have hb : ((fun n => decide (n = 1)) ∘ b2n) = id := by
    funext b
    cases b <;> simp [b2n]
  rw [hb, List.map_id] at h1
  rw [← h1]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, decide_eq_decide]
  constructor
  · intro hv
    apply ZMod.val_injective P
    rw [hv, ZMod.val_one]
  · intro hv
    rw [hv, ZMod.val_one]

/-- **One item from the front of both streams**: equal streams give the reading and equal rests. -/
theorem item_prefix {c : ItemCell} {it : ItemV} {r r' : List ℕ} (hw : TenWF it)
    (h : natsC c ++ r = natsV it ++ r') : ItemReads c it ∧ r = r' := by
  cases c with
  | place cv o p vars index =>
    cases it with
    | place o' p' vs i' =>
      cases cv <;> cases vs <;> by_cases hi : i' = 0 <;>
        simp only [natsC, natsV, hi, if_true, if_false, List.cons_append, List.nil_append,
          List.cons.injEq, OfNat.zero_ne_ofNat, false_and,
          true_and, Nat.reduceEqDiff] at h
      all_goals first
        | (obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
        | (obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
    | ten t =>
      cases cv <;> by_cases ht : t.dense = [] <;> simp [natsC, natsV, ht] at h
    | run w => cases cv <;> simp [natsC, natsV] at h
  | place0 cv o p vars =>
    cases it with
    | place o' p' vs i' =>
      cases cv <;> cases vs <;> by_cases hi : i' = 0 <;>
        simp only [natsC, natsV, hi, if_true, if_false, List.cons_append, List.nil_append,
          List.cons.injEq, OfNat.ofNat_ne_zero, false_and,
          true_and, Nat.reduceEqDiff] at h
      all_goals first
        | (subst hi; obtain ⟨rfl, rfl, h⟩ := h; exact ⟨rfl, h⟩)
        | (subst hi; obtain ⟨rfl, rfl, rfl, h⟩ := h; exact ⟨rfl, h⟩)
    | ten t =>
      cases cv <;> by_cases ht : t.dense = [] <;> simp [natsC, natsV, ht] at h
    | run w => cases cv <;> simp [natsC, natsV] at h
  | ten0 x =>
    cases it with
    | place o' p' vs i' => cases vs <;> by_cases hi : i' = 0 <;> simp [natsC, natsV, hi] at h
    | ten t =>
      by_cases ht : t.dense = []
      · simp only [natsC, natsV, ht, if_true, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨h1, h2⟩ := h
        have hp : t.pairOk = [] := by
          have : t.pairOk.length = 0 := by rw [show t.pairOk.length = t.dense.length from hw, ht]; rfl
          exact List.eq_nil_of_length_eq_zero this
        exact ⟨⟨t, rfl, h1.symm, ht, hp⟩, h2⟩
      · simp [natsC, natsV, ht] at h
    | run w => simp [natsC, natsV] at h
  | tenD k x =>
    cases it with
    | place o' p' vs i' => cases vs <;> by_cases hi : i' = 0 <;> simp [natsC, natsV, hi] at h
    | ten t =>
      by_cases ht : t.dense = []
      · simp [natsC, natsV, ht] at h
      · simp only [natsC, natsV, ht, if_false, List.cons_append, List.cons.injEq, true_and,
          List.append_assoc] at h
        obtain ⟨hk, h1, h2, h3, h4⟩ := h
        have hlen : t.dense.length = k + 1 := by
          have := List.length_pos_of_ne_nil ht
          omega
        obtain ⟨hd, h5⟩ := List.append_inj h4 (by rw [hlen]; simp)
        have hw' : t.pairOk.length = t.dense.length := hw
        obtain ⟨hp, h6⟩ := List.append_inj h5 (by simp [hw', hlen])
        exact ⟨⟨t, rfl, h1.symm, h2.symm, h3.symm, hd.symm, pair_bits x.pairOk t.pairOk hp⟩, h6⟩
    | run w => simp [natsC, natsV] at h
  | run o p first step size =>
    cases it with
    | place o' p' vs i' => cases vs <;> by_cases hi : i' = 0 <;> simp [natsC, natsV, hi] at h
    | ten t => by_cases ht : t.dense = [] <;> simp [natsC, natsV, ht] at h
    | run w =>
      simp only [natsC, natsV, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨?_, h6⟩
      show ItemV.run w = ItemV.run ⟨o.val, p.val, first.val, step.val, size.val⟩
      rw [h1, h2, h3, h4, h5]

/-- **The item part**: equal streams give, for every written item, a reading item cell. -/
theorem items_parse : ∀ (I : List ItemV) (cs : List ItemCell), (∀ it ∈ I, TenWF it) →
    cs.flatMap natsC = I.flatMap natsV → ∀ it ∈ I, ∃ c ∈ cs, ItemReads c it
  | [], _, _, _ => fun _ h => absurd h List.not_mem_nil
  | it :: I, [], _, h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.1 h.symm).1 (natsV_ne it)
  | it :: I, c :: cs, hw, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨hr, ht⟩ := item_prefix (hw it List.mem_cons_self) h
    have ih := items_parse I cs (fun j hj => hw j (List.mem_cons_of_mem _ hj)) ht
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨c, List.mem_cons_self, hr⟩
    · obtain ⟨c', hc', hr'⟩ := ih j hj
      exact ⟨c', List.mem_cons_of_mem _ hc', hr'⟩

/-! ## 2. The fold-operand stream -/

/-- Pairs of numbers, flat. -/
def flatN : List (ℕ × ℕ) → List ℕ
  | [] => []
  | q :: qs => q.1 :: q.2 :: flatN qs

theorem flatN_append_inj : ∀ {A B : List (ℕ × ℕ)} {r r' : List ℕ}, A.length = B.length →
    flatN A ++ r = flatN B ++ r' → A = B ∧ r = r'
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => absurd hl (by simp)
  | _ :: _, [], _, _, hl, _ => absurd hl (by simp)
  | a :: A, b :: B, _, _, hl, h => by
    simp only [flatN, List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hA, hr⟩ := flatN_append_inj (by simpa using hl) h3
    exact ⟨by rw [Prod.ext h1 h2, hA], hr⟩

/-- **The reader's fold numbers**: the three counts, then the pairs' values. -/
def foldNatsC {e l n : ℕ} (x : FoldCells e l n (F P)) : List ℕ :=
  e :: l :: n :: (flatN (x.eqs.toList.map absPair) ++ flatN (x.les.toList.map absPair) ++
    flatN (x.nes.toList.map absPair))

/-- **The writer's fold numbers**: the counts, then the test pairs. -/
def foldNatsT (T : Tests) : List ℕ :=
  T.eqs.length :: T.les.length :: T.nes.length :: (flatN T.eqs ++ flatN T.les ++ flatN T.nes)

/-- **The fold part from the front of both streams.** -/
theorem fold_prefix {e l n : ℕ} {x : FoldCells e l n (F P)} {T : Tests} {r r' : List ℕ}
    (h : foldNatsC x ++ r = foldNatsT T ++ r') : readTests x = T ∧ r = r' := by
  simp only [foldNatsC, foldNatsT, List.cons_append, List.cons.injEq, List.append_assoc] at h
  obtain ⟨he, hl, hn, h⟩ := h
  obtain ⟨h1, h⟩ := flatN_append_inj (by simp [he]) h
  obtain ⟨h2, h⟩ := flatN_append_inj (by simp [hl]) h
  obtain ⟨h3, h⟩ := flatN_append_inj (by simp [hn]) h
  refine ⟨?_, h⟩
  cases T
  simp only [readTests]
  rw [h1, h2, h3]

/-! ## 3. The blob and the read -/

/-- The state's items: every item of every run row at the frame's group (none if it is missing). -/
def itemsS (s : First.S) : List ItemV :=
  match s.st.groups[(K9.recOf s).frame.group]? with
  | some G => (Slice.runRows s.st G).toList.flatMap fun row => itemsOf (rowV row)
  | none => []

/-- The batched row's operand tests, at the draw `zeroE` (`{}` where there is none). -/
def foldT (s : First.S) : Tests :=
  match baseData (K9.recOf s) with
  | some D =>
    match Own.batch (D.S1 (K9.recOf s)) (K9.recOf s).frame.group (K10Vals.inputOf (K9.recOf s) D)
        zeroE with
    | some row => foldTests (spent (D.S1 (K9.recOf s)) D.m) (D.F (K9.recOf s)) row
    | none => {}
  | none => {}

/-- **The operand tests do not depend on the draw**: every draw's batched row has the tests of
`foldT s`. (True of `Own.batch`, whose draw scales only scalars and coefficients; the proof is a
walk through `Own.batch`, not done: until then it is part of `WF`, the producer's side.) -/
def FoldFree (s : First.S) : Prop :=
  ∀ (D : BaseData) (y : E) (row : GroupRow), baseData (K9.recOf s) = some D →
    Own.batch (D.S1 (K9.recOf s)) (K9.recOf s).frame.group (K10Vals.inputOf (K9.recOf s) D) y =
      some row →
    foldTests (spent (D.S1 (K9.recOf s)) D.m) (D.F (K9.recOf s)) row = foldT s

/-- The writer's numbers: fold part, then items. -/
def stateNats (s : First.S) : List ℕ := foldNatsT (foldT s) ++ (itemsS s).flatMap natsV

/-- **A well-formed state**: every number below `P`, tensors' bits as many as their dense
variables, and the operand tests free of the draw. -/
def WF (s : First.S) : Prop :=
  (∀ k ∈ stateNats s, k < P) ∧ (∀ it ∈ itemsS s, TenWF it) ∧ FoldFree s

open Classical in
/-- **Chunk D's run-row blob**: the writer's numbers as cells, 8 bytes each (empty if not `WF`). -/
noncomputable def rowBytes (s : First.S) : ByteArray :=
  if WF s then FlashVerify.Contract.Ledger.cellListBytes ((stateNats s).map fun k => (k : F P))
  else ByteArray.empty

/-- **The handle the entry cut carries** (`K10RowCut.relR`). -/
noncomputable def rowHandle (s : First.S) : ByteArray := stateHash (rowBytes s)

/-- The reader's numbers: the fold cells, then the item cells. -/
def readerNats {e l n : ℕ} (cs : List ItemCell) (x : FoldCells e l n (F P)) : List ℕ :=
  foldNatsC x ++ cs.flatMap natsC

/-- **The reader's stream** (the cells the step's hash gadget absorbs). -/
def readerCells {e l n : ℕ} (cs : List ItemCell) (x : FoldCells e l n (F P)) : List (F P) :=
  (readerNats cs x).map fun k => (k : F P)

theorem cast_list_inj : ∀ {A B : List ℕ}, (∀ a ∈ A, a < P) → (∀ b ∈ B, b < P) →
    A.map (fun a => (a : F P)) = B.map (fun a => (a : F P)) → A = B
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: A, b :: B, hA, hB, h => by
    have h' : ((a : F P) :: A.map (fun a => (a : F P))) = ((b : F P) :: B.map (fun a => (a : F P))) :=
      h
    obtain ⟨h1, h2⟩ := List.cons.inj h'
    have hab : a = b := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hA a List.mem_cons_self),
        Nat.mod_eq_of_lt (hB b List.mem_cons_self)] at this
    rw [hab, cast_list_inj (fun x hx => hA x (List.mem_cons_of_mem _ hx))
      (fun x hx => hB x (List.mem_cons_of_mem _ hx)) h2]

/-- **The read**: a reader stream that hashes to the state's handle, with numbers below `P`, covers
every item of every run row and reads every batched row's operand tests, or there is a collision. -/
theorem read_of_hash {e l n : ℕ} {cs : List ItemCell} {x : FoldCells e l n (F P)} {s : First.S}
    (hsm : ∀ k ∈ readerNats cs x, k < P)
    (h : stateHash (FlashVerify.Contract.Ledger.cellListBytes (readerCells cs x)) = rowHandle s) :
    (Covers s cs ∧ ∀ (D : BaseData) (y : E) (row : GroupRow), baseData (K9.recOf s) = some D →
      Own.batch (D.S1 (K9.recOf s)) (K9.recOf s).frame.group (K10Vals.inputOf (K9.recOf s) D) y =
        some row →
      FoldRead (spent (D.S1 (K9.recOf s)) D.m) (D.F (K9.recOf s)) row x) ∨ HashCollision := by
  by_cases hc : HashCollision
  · exact Or.inr hc
  left
  have hb : FlashVerify.Contract.Ledger.cellListBytes (readerCells cs x) = rowBytes s := by
    by_contra hne
    exact hc ⟨_, _, hne, h⟩
  unfold rowBytes at hb
  split at hb
  · rename_i hw
    have hn := cast_list_inj hsm hw.1 (FlashVerify.Contract.Ledger.cellListBytes_inj hb)
    obtain ⟨hT, hI⟩ := fold_prefix hn
    refine ⟨fun G hG row hrow it hit => items_parse (itemsS s) cs hw.2.1 hI it ?_,
      fun D y row hD hbat => hT.trans (hw.2.2 D y row hD hbat).symm⟩
    unfold itemsS
    rw [hG]
    exact List.mem_flatMap.2 ⟨row, hrow, hit⟩
  · exfalso
    have h1 := congrArg ByteArray.size hb
    rw [FlashVerify.Contract.Ledger.cellListBytes_size] at h1
    have h0 : ByteArray.empty.size = 0 := rfl
    simp [readerCells, readerNats, foldNatsC, h0] at h1

/-! ## 4. Cost -/

/-- Stream cells of one item. -/
theorem natsC_length_tenD (k : ℕ) (x : K10RowItems.TenIn (k + 1) (F P)) :
    (natsC (.tenD k x)).length = 5 + 2 * (k + 1) := by
  simp [natsC]
  omega

/-- Stream cells of the fold part. -/
theorem foldNatsC_length {e l n : ℕ} (x : FoldCells e l n (F P)) :
    (foldNatsC x).length = 3 + 2 * (e + l + n) := by
  have hf : ∀ A : List (ℕ × ℕ), (flatN A).length = 2 * A.length := by
    intro A
    induction A with
    | nil => rfl
    | cons a A ih => simp [flatN, ih]; omega
  simp [foldNatsC, hf]
  omega

end FlashVerify.Lane.Batch.K10RowRead
