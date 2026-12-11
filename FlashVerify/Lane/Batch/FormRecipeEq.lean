import FlashVerify.Lane.Batch.FormRecipe

/-!
# FV-1b: the recipe of `c` for rows that are not quiet

FV-1 (`FormRecipe.lean`) reads the batched row's `c` as a recipe only for rows whose terms, single
entries and runs are quiet (`RowQuiet`: mask tables, kept members). Upstream's `Send.form`
(`OnBytes/Iop/Send.lean:140-162`) makes, for a sampled oracle message `o`, a main term
`Tensor.eq (z.take mainBits) (front z c mainBits false)` and one single entry per pad place
(`Send.pad`, :94-112), on the main table when `o` has no mask rows. When `o` is a member that is not
kept, these land in `c` (`Own.termInto`, `Own.entryInto`, `Own/Batch.lean:65-103`). Door, entry
and other initial rows may have such terms, single entries and runs too (`Own.runInto`, :106-110).

**The point of the eq tensor is public-coin.** `z` and `β` are the seed of the answer, cut by
`Send.seedsOf` from the elements that `Blk.close "SEND seed" .seeds answers` draws (`Send.verify`,
Send.lean:186-203): verifier challenges, not prover values. The pads' places, indices and bases
(`thetaE t`) are fixed by the codes and the oracle's shape (`Send.pad`).

**The recipe** (section 1): `RFE` = FV-1's tensor recipe `RF` plus a list of single entries
(index, value), entry `j` = `t.val j + entK es j`. Operations with value laws: `fixLow` (the
entries move to `i / 2^|g|` with weight `eqK g i`, as upstream's `Form.fixLow`), `insertChoice`
(`shiftIn`, as `Form.insertChoice`), `switchLift`. The tie `ReadsE`, kept by each (`readsE_*`), and
`dot_of_readsE` (`Form.dot`).

**Where a row lands in `c`** (section 2), as public functions of the layout: `mainAt` (the first
row of a member whose main rows are folded), `loudAt` (the group index of an entry that lands in
`c`, else none). `addEntryTo_loud`: every single entry, quiet or not, adds `x · coeff` at its
`loudAt` place and nothing else. Runs likewise (`addRunTo_loud`), also after the batch merges them
(`runs_merge`, `runsVal_addScaled`).

**The batch** (section 3): **`reads_batch'`**: for any rows whose terms are quiet or have a tensor
recipe (`TermR`), whose forms have recipes (`FormR`, FV-1) and whose written-out entries (single
entries and runs, at any place) have an entry recipe (`RowR`), the batched row's `c` reads as
`batchRecipeE χ` of the rows' recipes. **`reads_closeE`**: the closing. **`NonQuietRecipe`**:
both together, the statement K12-6d cites. The old theorems are corollaries:
`reads_batch_of'` (= `FormRecipe.reads_batch`), `reads_close_of'` (= `FormRecipe.reads_close`).
No row needs to be quiet: `RowQuiet` is replaced by `RowR`; for door, entry and other rows the
read recipe `readRecipe` (`rowR_read`) reads the row's own public coefficients; it says nothing
about which history inputs produced them (that is the producers' recipe, Enc-SW/Prox).

**The sample row** (section 4): `sampleRow_R` (member not kept) and `sampleRow_R_kept`: the row of
`Send.form` has the recipe `sampleRecipe`, a function of the read seed and public data only.

**Inputs the extended recipe reads** (for Enc-SW's history width):
- per closing (as FV-1): χ (the BAT draw), ε, γ (`Closing`): 3 · (2 + k) cells;
- per sampled oracle message `o` of the group that is a member and not kept, per answer `i`:
  the seed `z_i` (the first `bits` coordinates of the round's `z`, `bits` = the max over the
  round's oracles of `(Send.cube codes s).bits`; the recipe reads `z.take mainBits`,
  `z.getD (bits - 1)` and `(z.take (bits - 1)).drop mainBits`, so at most `bits` elements) and
  `β_i`: `bits + 1` elements of E = `3 (bits + 1)` cells; one SEND round's seeds are shared by all
  its oracles (`seedsOf`), so count them once per round and answer, not per oracle;
- public (no history cells): the codes, the oracles' shapes, `Send.pad`'s places with their bases
  `thetaE t`, the answer index, the group layout (`find`, `kept`, `mainFirst`, `k`), `rowBits`;
- for other rows that are not quiet (door, entry, initial rows): the rows' own coefficients, read
  (`readRecipe`: the tensors' scalars and pairs, the single entries' and runs' coefficients at
  their public places). Their history inputs are those of the rows' producers, not covered here;
- K2's carried row (`swCarried`): its runs are on main tables (`K10Seq.swRows_req_maskFree`) and
  add into `c` or the kept forms, with coefficients from `old.d[0]`. So **`d[0]` (the carried blob,
  `MaskCarry.d0Bytes`) is an input leaf**: `rowR_leaf`/`keptR_leaf` take the runs' coefficients
  as `leaf` under the named hypothesis `RunsFrom` (the tie of `leaf` to `d0Bytes` is not proved
  here).

**The kept forms** (section 5): `reads_kept_batch` (by upstream's `combine_kept`, any rows under
`RowFits`), `reads_kept_close`; recipes `keptR_read` (any row) and `sampleRow_keptR` (from the seed).

Not here: the mask table `d`, the exact
structural replay of option A (Prox: `RFE`'s entry indices are upstream's indices, `groupIndex`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.FormRecipeEq

open OnBytes
open OnBytes.Model (Reading)
open FlashVerify.Lane.Batch.FormRecipe

/-! ## 1. Recipes with single entries -/

section Ring

variable {K : Type} [CommRing K]

/-- Entry `j` of a list of single entries. -/
def entK (es : List (Nat × K)) (j : Nat) : K := (es.map fun e => if e.1 = j then e.2 else 0).sum

theorem entK_nil (j : Nat) : entK ([] : List (Nat × K)) j = 0 := by simp [entK]

theorem entK_cons (e : Nat × K) (es : List (Nat × K)) (j : Nat) :
    entK (e :: es) j = (if e.1 = j then e.2 else 0) + entK es j := by simp [entK]

theorem entK_append (a b : List (Nat × K)) (j : Nat) : entK (a ++ b) j = entK a j + entK b j := by
  simp [entK, List.map_append, List.sum_append]

theorem entK_scale (w : K) (j : Nat) : ∀ es : List (Nat × K),
    entK (es.map fun e => (e.1, w * e.2)) j = w * entK es j
  | [] => by simp [entK]
  | e :: es => by
    rw [List.map_cons, entK_cons, entK_cons, entK_scale w j es]
    dsimp only
    split_ifs <;> ring

theorem entK_flatMap {α : Type} (f : α → List (Nat × K)) (j : Nat) : ∀ l : List α,
    entK (l.flatMap f) j = (l.map fun a => entK (f a) j).sum
  | [] => by simp [entK]
  | a :: l => by
    rw [List.flatMap_cons, entK_append, entK_flatMap f j l, List.map_cons, List.sum_cons]

theorem eqK_mod (g : List K) (b : Nat) : eqK g (b % 2 ^ g.length) = eqK g b := by
  unfold eqK
  have h := wVal_mod (g.map fun x => (1 - x, x)) b
  rw [List.length_map] at h
  exact h

/-- One single entry, summed over the low bits (upstream's `lowSum_single`, in `K`). -/
theorem lowK_single (g : List K) (p idx : Nat) (c : K) :
    lowK g p (fun j => if idx = j then c else 0) =
      if idx / 2 ^ g.length = p then eqK g idx * c else 0 := by
  unfold lowK
  have hp := Nat.two_pow_pos g.length
  have term : ∀ b ∈ List.range (2 ^ g.length),
      eqK g b * (if idx = b + 2 ^ g.length * p then c else 0) =
      if b = idx % 2 ^ g.length then
        (if idx / 2 ^ g.length = p then eqK g b * c else 0) else 0 := by
    intro b hb
    have hb' := List.mem_range.1 hb
    have d := Nat.mod_add_div idx (2 ^ g.length)
    by_cases h : idx = b + 2 ^ g.length * p
    · have e1 : idx % 2 ^ g.length = b := by
        rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
      have e2 : idx / 2 ^ g.length = p := by
        rw [h, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb', Nat.zero_add]
      rw [if_pos h, if_pos e1.symm, if_pos e2]
    · rw [if_neg h, mul_zero]
      by_cases e1 : b = idx % 2 ^ g.length
      · rw [if_pos e1]
        have e2 : ¬ idx / 2 ^ g.length = p := by
          intro e2
          apply h
          rw [e1, ← e2]
          exact d.symm
        rw [if_neg e2]
      · rw [if_neg e1]
  rw [List.map_congr_left term, sum_range_single, if_pos (Nat.mod_lt _ hp), eqK_mod]

/-- **A recipe with single entries**: FV-1's tensor recipe `t` and the entries `es`. -/
structure RFE (K : Type) where
  t : RF K := {}
  es : List (Nat × K) := []

namespace RFE

/-- Entry `j`. -/
def val (Q : RFE K) (j : Nat) : K := Q.t.val j + entK Q.es j

/-- The tensors have `n` variables (entries have no shape). -/
def Vars (Q : RFE K) (n : Nat) : Prop := Q.t.Vars n

/-- A recipe without single entries. -/
def ofRF (R : RF K) : RFE K := ⟨R, []⟩

/-- Fixes the lowest `|g|` variables at `g` with the factor `times`; an entry moves to the index of
its higher bits, with the weight `eqK g` of its low bits (as upstream's `Form.fixLow`). -/
def fixLow (Q : RFE K) (g : List K) (times : K) : RFE K :=
  ⟨Q.t.fixLow g times, Q.es.map fun e => (e.1 / 2 ^ g.length, eqK g e.1 * e.2 * times)⟩

/-- Inserts choice variables (as upstream's `Form.insertChoice`). -/
def insertChoice (Q : RFE K) (pos count value : Nat) : RFE K :=
  ⟨Q.t.insertChoice pos count value, Q.es.map fun e => (shiftIn pos count value e.1, e.2)⟩

/-- Upstream's `switchLift` on the recipe. -/
def switchLift (Q : RFE K) (vars : Nat) (cut : RowCut) (trb tb : Nat) : RFE K :=
  (Q.insertChoice cut.bits (trb - cut.bits) (cut.firstRow / 2 ^ cut.bits)).insertChoice
    (vars + (trb - cut.bits)) (tb - (vars + (trb - cut.bits))) 0

theorem val_ofRF (R : RF K) (j : Nat) : (ofRF R).val j = R.val j := by
  simp [val, ofRF, entK_nil]

theorem entK_fixLow (g : List K) (times : K) (p : Nat) : ∀ es : List (Nat × K),
    entK (es.map fun e => (e.1 / 2 ^ g.length, eqK g e.1 * e.2 * times)) p =
      lowK g p (entK es) * times
  | [] => by
    have e : entK ([] : List (Nat × K)) = fun _ => 0 := funext entK_nil
    rw [List.map_nil, e, lowK_zero]
    simp
  | e :: es => by
    have h1 : entK (e :: es) = fun j => (if e.1 = j then e.2 else 0) + entK es j :=
      funext (entK_cons e es)
    rw [List.map_cons, entK_cons, entK_fixLow g times p es, h1, lowK_add, lowK_single]
    dsimp only
    split_ifs <;> ring

/-- **Fixing the lowest variables of a recipe with entries.** -/
theorem val_fixLow (Q : RFE K) (g : List K) (times : K) (h : ∀ r ∈ Q.t.tensors, g.length ≤ r.vars)
    (p : Nat) : (Q.fixLow g times).val p = lowK g p Q.val * times := by
  have e : Q.val = fun j => Q.t.val j + entK Q.es j := rfl
  rw [e, lowK_add]
  unfold val fixLow
  dsimp only
  rw [RF.val_fixLow _ _ _ h, entK_fixLow]
  ring

theorem entK_insert (pos count value J : Nat) : ∀ es : List (Nat × K),
    entK (es.map fun e => (shiftIn pos count value e.1, e.2)) J =
      (if J / 2 ^ pos % 2 ^ count = value % 2 ^ count then 1 else 0) *
        entK es (unshift pos count J)
  | [] => by simp [entK]
  | e :: es => by
    rw [List.map_cons, entK_cons, entK_cons, entK_insert pos count value J es]
    dsimp only
    have hs := shiftIn_eq_iff pos count value e.1 J
    by_cases h1 : J / 2 ^ pos % 2 ^ count = value % 2 ^ count
    · by_cases h2 : e.1 = unshift pos count J
      · rw [if_pos (hs.2 ⟨h1, h2.symm⟩), if_pos h1, if_pos h2]
        ring
      · rw [if_neg (fun x => h2 (hs.1 x).2.symm), if_pos h1, if_neg h2]
        ring
    · rw [if_neg (fun x => h1 (hs.1 x).1), if_neg h1]
      ring

theorem val_insertChoice (Q : RFE K) (pos count value J : Nat)
    (h : ∀ r ∈ Q.t.tensors, pos ≤ r.vars) :
    (Q.insertChoice pos count value).val J =
      (if J / 2 ^ pos % 2 ^ count = value % 2 ^ count then 1 else 0) *
        Q.val (unshift pos count J) := by
  unfold val insertChoice
  dsimp only
  rw [RF.val_insertChoice _ _ _ _ _ h, entK_insert]
  ring

theorem vars_insertChoice {Q : RFE K} {n : Nat} (h : Q.Vars n) {pos : Nat} (hp : pos ≤ n)
    (count value : Nat) : (Q.insertChoice pos count value).Vars (n + count) :=
  RF.vars_insertChoice h hp count value

theorem vars_fixLow {Q : RFE K} {n : Nat} (h : Q.Vars n) (g : List K) (times : K) :
    (Q.fixLow g times).Vars (n - g.length) := RF.vars_fixLow h g times

end RFE

end Ring

/-! ### The tie -/

section Tie

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- **The tie with entries**: every entry of the recipe is what upstream's entry reads as. -/
def ReadsE (Q : RFE K) (f : Form) : Prop := ∀ j, Q.val j = ρ.val (f.entry j)

theorem readsE_ofRF_iff (R : RF K) (f : Form) : ReadsE ρ (RFE.ofRF R) f ↔ Reads ρ R f := by
  unfold ReadsE Reads
  simp only [RFE.val_ofRF]

theorem readsE_fixLow {Q : RFE K} {f : Form} (hQ : ReadsE ρ Q f) (g : List E) (times : E)
    (hf : ∀ v ∈ f.tensors, g.length ≤ v.vars ∧ v.InOrder)
    (hr : ∀ r ∈ Q.t.tensors, g.length ≤ r.vars) :
    ReadsE ρ (Q.fixLow (g.map ρ.val) (ρ.val times)) (f.fixLow g times) := fun p => by
  rw [Form.fixLow_val ρ f g times hf p, RFE.val_fixLow _ _ _ (by simpa using hr) p, lowSum_eq]
  have e : Q.val = fun j => ρ.val (f.entry j) := funext hQ
  rw [e]

theorem readsE_insertChoice {Q : RFE K} {f : Form} (hQ : ReadsE ρ Q f) (pos count value : Nat)
    (hf : ∀ v ∈ f.tensors, pos ≤ v.vars) (hr : ∀ r ∈ Q.t.tensors, pos ≤ r.vars) :
    ReadsE ρ (Q.insertChoice pos count value) (f.insertChoice pos count value) := fun J => by
  rw [RFE.val_insertChoice Q pos count value J hr, Form.entry_insertChoice ρ f pos count value J hf,
    hQ]

/-- The carried claim's move to the new group keeps the tie with entries. -/
theorem readsE_switchLift {Q : RFE K} {c : Form} {n : Nat} (hQ : ReadsE ρ Q c) (hc : Plain c n)
    (hr : Q.Vars n) (vars : Nat) (cut : RowCut) (trb tb : Nat) (hb : cut.bits ≤ n)
    (hv : vars ≤ n) :
    ReadsE ρ (Q.switchLift vars cut trb tb) (switchLift c vars cut trb tb) := by
  unfold RFE.switchLift switchLift
  dsimp only
  have h1 := readsE_insertChoice ρ hQ cut.bits (trb - cut.bits) (cut.firstRow / 2 ^ cut.bits)
    (fun v hv => by rw [(hc v hv).1]; exact hb) (fun r hr' => by rw [hr r hr']; exact hb)
  have hc1 := plain_insertChoice hc hb (trb - cut.bits) (cut.firstRow / 2 ^ cut.bits)
  have hr1 := RFE.vars_insertChoice hr hb (trb - cut.bits) (cut.firstRow / 2 ^ cut.bits)
  exact readsE_insertChoice ρ h1 _ _ _ (fun v hv => by rw [(hc1 v hv).1]; omega)
    (fun r hr' => by rw [hr1 r hr']; omega)

/-- Upstream's inner product reads as the recipe's (by `Form.dot_val`, which counts entries). -/
theorem dot_of_readsE {Q : RFE K} {f : Form} {n : Nat} (hQ : ReadsE ρ Q f) (hp : Plain f n)
    (a : Array E) :
    ρ.val (f.dot n a) = ∑ j ∈ Finset.range (2 ^ n), Q.val j * ρ.val (a.getD j zeroE) := by
  rw [Form.dot_val ρ f n (fun v hv => (hp v hv).1) a]
  exact Finset.sum_congr rfl fun j _ => by rw [hQ j]

end Tie

/-! ## 2. Where a row lands in `c` -/

section Land

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- The first row of `o`'s block in the group's main table, if `o`'s rows on `part` are folded
into `c` (a main table of a member that is not kept and has a block); else none. Public. -/
def mainAt (L : GroupLayout) (o : Nat) : Part → Option Nat
  | .mask => none
  | .main => match L.find o with
    | none => none
    | some i => if L.kept.getD i false then none else L.mainFirst.getD i none

/-- The index in `c` that entry `index` of `o`'s table `part` goes to, if it goes to `c`. -/
def loudAt (S : Statement) (L : GroupLayout) (o : Nat) (part : Part) (index : Nat) : Option Nat :=
  (mainAt L o part).map fun first => groupIndex index (S.rowBits o .main) first L.k

/-- `v` at the place `o`, if it is `j`. -/
def hit (o : Option Nat) (j : Nat) (v : K) : K :=
  match o with
  | some i => if i = j then v else 0
  | none => 0

theorem mainAt_main {L : GroupLayout} {o i : Nat} (hi : L.find o = some i)
    (hk : L.kept.getD i false = false) : mainAt L o .main = L.mainFirst.getD i none := by
  simp [mainAt, hi, hk]

theorem mainAt_quiet {L : GroupLayout} {o : Nat} {part : Part} (h : Quiet L o part) :
    mainAt L o part = none := by
  rcases h with rfl | ⟨rfl, i, hi, hk⟩
  · rfl
  · simp [mainAt, hi, hk]

theorem loudAt_quiet {S : Statement} {L : GroupLayout} {o : Nat} {part : Part} {index : Nat}
    (h : Quiet L o part) : loudAt S L o part index = none := by
  simp [loudAt, mainAt_quiet h]

/-- **Every single entry, quiet or not, adds `x · coeff` at its `loudAt` place**, and no tensor. -/
theorem addEntryTo_loud {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow} {o : Nat}
    {part : Part} {index : Nat} {coeff : E} (h : addEntryTo S L x acc o part index coeff = some acc') :
    acc'.c.tensors = acc.c.tensors ∧ ∀ j, ρ.val (acc'.c.entry j) =
      ρ.val (acc.c.entry j) + ρ.val x * hit (loudAt S L o part index) j (ρ.val coeff) := by
  unfold addEntryTo at h
  cases part with
  | mask =>
    cases hf : L.find o with
    | none => simp only [hf] at h; cases h
    | some i =>
      simp only [hf] at h
      cases hm : L.maskFirst.getD i none with
      | none => simp only [hm] at h; cases h
      | some first =>
        simp only [hm] at h
        split at h
        · cases h
          exact ⟨rfl, fun j => by simp [loudAt, mainAt, hit]⟩
        · cases h
  | main =>
    cases hf : L.find o with
    | none => simp only [hf] at h; cases h
    | some i =>
      simp only [hf] at h
      cases hk : L.kept.getD i false with
      | true =>
        simp only [hk, if_true] at h
        cases h
        exact ⟨rfl, fun j => by simp [loudAt, mainAt, hf, hk, hit]⟩
      | false =>
        simp only [hk, Bool.false_eq_true, if_false] at h
        cases hm : L.mainFirst.getD i none with
        | none => simp only [hm] at h; cases h
        | some first =>
          simp only [hm] at h
          cases h
          refine ⟨rfl, fun j => ?_⟩
          have e : loudAt S L o .main index = some (groupIndex index (S.rowBits o .main) first L.k) :=
            by simp [loudAt, mainAt_main hf hk, hm]
          rw [e]
          dsimp only
          rw [Form.entry_addEntry ρ, ρ.mul]
          simp only [hit]
          split_ifs <;> ring

/-- What the single entries add to `c` at `j`, at weight 1. -/
def unitsVal (S : Statement) (L : GroupLayout) (us : List Single) (j : Nat) : K :=
  (us.map fun u => hit (loudAt S L u.oracle u.part u.index) j (ρ.val u.coeff)).sum

/-- What a run adds to `c` at `j`, at weight 1. -/
def runVal (S : Statement) (L : GroupLayout) (w : Run) (j : Nat) : K :=
  ((List.range w.coeffs.size).map fun k =>
    hit (loudAt S L w.oracle w.part (w.first + w.step * k)) j (ρ.val (w.coeffs.get k))).sum

/-- What the runs add to `c` at `j`, at weight 1. -/
def runsVal (S : Statement) (L : GroupLayout) (ws : List Run) (j : Nat) : K :=
  (ws.map fun w => runVal ρ S L w j).sum

/-- A fold of single entries (any list of places and coefficients). -/
theorem entries_fold {S : Statement} {L : GroupLayout} (x : E) {α : Type} (o : α → Nat)
    (part : α → Part) (idx : α → Nat) (cf : α → E) : ∀ (l : List α) (acc acc' : GroupRow),
    l.foldlM (fun acc a => addEntryTo S L x acc (o a) (part a) (idx a) (cf a)) acc = some acc' →
    acc'.c.tensors = acc.c.tensors ∧ ∀ j, ρ.val (acc'.c.entry j) = ρ.val (acc.c.entry j) +
      ρ.val x * (l.map fun a => hit (loudAt S L (o a) (part a) (idx a)) j (ρ.val (cf a))).sum
  | [], acc, acc', h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun j => by simp⟩
  | a :: l, acc, acc', h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, h2⟩ := h
    obtain ⟨t1, e1⟩ := addEntryTo_loud ρ h1
    obtain ⟨t2, e2⟩ := entries_fold x o part idx cf l b acc' h2
    refine ⟨t2.trans t1, fun j => ?_⟩
    rw [e2, e1, List.map_cons, List.sum_cons]
    ring

theorem units_foldE {S : Statement} {L : GroupLayout} (x : E) (us : List Single)
    (acc acc' : GroupRow)
    (h : us.foldlM (fun acc u => addEntryTo S L x acc u.oracle u.part u.index u.coeff) acc =
      some acc') :
    acc'.c.tensors = acc.c.tensors ∧
      ∀ j, ρ.val (acc'.c.entry j) = ρ.val (acc.c.entry j) + ρ.val x * unitsVal ρ S L us j :=
  entries_fold ρ (S := S) (L := L) x (fun u : Single => u.oracle) (fun u : Single => u.part)
    (fun u : Single => u.index) (fun u : Single => u.coeff) us acc acc' h

/-- **A run, quiet or not, adds `x` times its `runVal`**. -/
theorem addRunTo_loud {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow} {w : Run}
    (h : addRunTo S L x acc w = some acc') :
    acc'.c.tensors = acc.c.tensors ∧
      ∀ j, ρ.val (acc'.c.entry j) = ρ.val (acc.c.entry j) + ρ.val x * runVal ρ S L w j := by
  unfold addRunTo at h
  exact entries_fold ρ x (fun _ => w.oracle) (fun _ => w.part) (fun k => w.first + w.step * k)
    (fun k => w.coeffs.get k) _ acc acc' h

theorem runs_foldE {S : Statement} {L : GroupLayout} (x : E) : ∀ (ws : List Run) (acc acc' : GroupRow),
    ws.foldlM (addRunTo S L x) acc = some acc' →
    acc'.c.tensors = acc.c.tensors ∧
      ∀ j, ρ.val (acc'.c.entry j) = ρ.val (acc.c.entry j) + ρ.val x * runsVal ρ S L ws j
  | [], acc, acc', h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun j => by simp [runsVal]⟩
  | w :: ws, acc, acc', h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, h2⟩ := h
    obtain ⟨t1, e1⟩ := addRunTo_loud ρ h1
    obtain ⟨t2, e2⟩ := runs_foldE x ws b acc' h2
    refine ⟨t2.trans t1, fun j => ?_⟩
    rw [e2, e1]
    simp only [runsVal, List.map_cons, List.sum_cons]
    ring

/-! ### Runs merged by the batch -/

theorem runVal_scaled (S : Statement) (L : GroupLayout) (w : Run) (x : E) (j : Nat) :
    runVal ρ S L (w.scaled x) j = runVal ρ S L w j * ρ.val x := by
  unfold runVal
  rw [Run.size_scaled, ← List.sum_map_mul_right]
  have e1 : (w.scaled x).first = w.first := rfl
  have e2 : (w.scaled x).step = w.step := rfl
  have e3 : (w.scaled x).oracle = w.oracle := rfl
  have e4 : (w.scaled x).part = w.part := rfl
  rw [e1, e2, e3, e4]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  rw [Run.get_scaled]
  cases loudAt S L w.oracle w.part (w.first + w.step * k) with
  | none => simp [hit]
  | some i => simp only [hit]; split_ifs <;> ring

theorem runVal_addScaled (S : Statement) (L : GroupLayout) (r w : Run) (x : E) (j : Nat)
    (hl : r.liesAs w = true) :
    runVal ρ S L (r.addScaled w x) j = runVal ρ S L r j + runVal ρ S L w j * ρ.val x := by
  have hl' := hl
  unfold Run.liesAs at hl'
  simp only [Bool.and_eq_true, beq_iff_eq] at hl'
  obtain ⟨⟨⟨⟨ho, hp⟩, hf⟩, hs⟩, hn⟩ := hl'
  unfold runVal
  rw [Run.size_addScaled, ← hn, ← List.sum_map_mul_right, ← List.sum_map_add]
  have e1 : (r.addScaled w x).first = r.first := rfl
  have e2 : (r.addScaled w x).step = r.step := rfl
  have e3 : (r.addScaled w x).oracle = r.oracle := rfl
  have e4 : (r.addScaled w x).part = r.part := rfl
  rw [e1, e2, e3, e4, ← ho, ← hp, ← hf, ← hs]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  rw [Run.get_addScaled ρ r w x k (List.mem_range.1 hk)]
  cases loudAt S L r.oracle r.part (r.first + r.step * k) with
  | none => simp [hit]
  | some i => simp only [hit]; split_ifs <;> ring

/-- One merge step of the batch (`mergeRun`, = a step of `Row.addRunsScaled`), for any value of
runs that merging and scaling move linearly (as upstream's `runsSum_step`). -/
theorem merge_step (g : Run → K) (hs : ∀ w x, g (w.scaled x) = g w * ρ.val x)
    (ha : ∀ r w x, r.liesAs w = true → g (r.addScaled w x) = g r + g w * ρ.val x)
    (runs : Array Run) (w : Run) (x : E) :
    ((mergeRun x runs w).toList.map g).sum = (runs.toList.map g).sum + g w * ρ.val x := by
  unfold mergeRun
  cases hf : runs.findIdx? (fun r : Run => r.liesAs w) with
  | none =>
    simp only [Array.toList_push, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hs]
  | some i =>
    obtain ⟨hi, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
    simp only [Array.toList_modify]
    apply sum_modify
    · simpa using hi
    · intro a ha'
      have ea : a = runs[i] := by
        have : runs.toList[i]? = some runs[i] := by simp [hi]
        rw [this] at ha'
        exact (Option.some.inj ha').symm
      subst ea
      have hl : runs[i].liesAs w = true := hp
      exact ha _ _ _ hl

theorem merge_fold (g : Run → K) (hs : ∀ w x, g (w.scaled x) = g w * ρ.val x)
    (ha : ∀ r w x, r.liesAs w = true → g (r.addScaled w x) = g r + g w * ρ.val x) (x : E) :
    ∀ (others : List Run) (runs : Array Run),
      ((others.foldl (mergeRun x) runs).toList.map g).sum =
        (runs.toList.map g).sum + (others.map g).sum * ρ.val x
  | [], runs => by simp
  | w :: others, runs => by
    rw [List.foldl_cons, merge_fold g hs ha x others, merge_step ρ g hs ha]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- **The batch's gathering of runs adds `x` times the other row's runs' value.** -/
theorem runsVal_addScaled (S : Statement) (L : GroupLayout) (r other : Row) (x : E) (j : Nat) :
    runsVal ρ S L (r.addScaled other x).runs.toList j =
      runsVal ρ S L r.runs.toList j + runsVal ρ S L other.runs.toList j * ρ.val x := by
  have hm : (r.addScaled other x).runs = other.runs.foldl (mergeRun x) r.runs := rfl
  rw [hm, ← Array.foldl_toList]
  exact merge_fold ρ (fun w => runVal ρ S L w j) (fun w x => runVal_scaled ρ S L w x j)
    (fun r w x hl => runVal_addScaled ρ S L r w x j hl) x _ _

theorem unitsVal_addScaled (S : Statement) (L : GroupLayout) (r other : Row) (x : E) (j : Nat) :
    unitsVal ρ S L (r.addScaled other x).units.toList j =
      unitsVal ρ S L r.units.toList j + unitsVal ρ S L other.units.toList j * ρ.val x := by
  have hm : (r.addScaled other x).units =
      r.units ++ other.units.map fun u => { u with coeff := mulE u.coeff x } := rfl
  rw [hm]
  simp only [unitsVal, Array.toList_append, Array.toList_map, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, ρ.mul, ← List.sum_map_mul_right]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  cases loudAt S L u.oracle u.part u.index with
  | none => simp [hit]
  | some i => simp only [hit]; split_ifs <;> ring

/-- A recipe's entries, built from a list of places: `entK` of it is the sum of the hits. -/
theorem entK_filterMap {α : Type} (loc : α → Option Nat) (v : α → K) (j : Nat) :
    ∀ l : List α,
      entK (l.filterMap fun a => (loc a).map fun i => (i, v a)) j =
        (l.map fun a => hit (loc a) j (v a)).sum
  | [] => by simp [entK]
  | a :: l => by
    have ih := entK_filterMap loc v j l
    cases h : loc a with
    | none => simp [h, hit, ih]
    | some i => simp [h, hit, entK_cons, ih]

end Land

/-! ## 3. The batch, for rows that are not quiet -/

section Batch

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- What a term adds to `c`, as a recipe: nothing if it does not land in `c` (`mainAt` none); else
a tensor recipe of the term, moved to the group's table as `addTermTo` moves it. -/
def TermR (S : Statement) (L : GroupLayout) (n : Nat) (t : Term) (Q : RF K) : Prop :=
  (mainAt L t.oracle t.part = none ∧ Q = {}) ∨
  ∃ (first : Nat) (r : RT K), mainAt L t.oracle t.part = some first ∧
    S.rowBits t.oracle .main ≤ t.v.vars ∧ t.v.vars + (L.k - S.rowBits t.oracle .main) = n ∧
    t.v.denseVars = [] ∧ ReadsT ρ r t.v ∧ r.vars = t.v.vars ∧
    Q = RF.ofTensor (r.insertChoice (S.rowBits t.oracle .main) (L.k - S.rowBits t.oracle .main)
      (first / 2 ^ S.rowBits t.oracle .main))

theorem addTermTo_none {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow} {t : Term}
    (hq : mainAt L t.oracle t.part = none) (h : addTermTo S L x acc t = some acc') :
    acc'.c = acc.c := by
  unfold addTermTo at h
  cases hf : L.find t.oracle with
  | none => simp only [hf] at h; cases h
  | some i =>
    simp only [hf] at h
    cases hp : t.part with
    | mask =>
      simp only [hp] at h
      cases hm : L.maskFirst.getD i none with
      | none => simp only [hm] at h; cases h
      | some first =>
        simp only [hm] at h
        split at h
        · cases h
        · cases h; rfl
    | main =>
      simp only [hp] at h
      cases hk : L.kept.getD i false with
      | true => simp only [hk, if_true] at h; cases h; rfl
      | false =>
        rw [hp, mainAt_main hf hk] at hq
        simp only [hk, hq, Bool.false_eq_true, if_false] at h <;> cases h

theorem addTermTo_some {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow} {t : Term}
    {first : Nat} (hq : mainAt L t.oracle t.part = some first)
    (h : addTermTo S L x acc t = some acc') :
    acc'.c = acc.c.add ((t.v.scale x).insertChoice (S.rowBits t.oracle .main)
      (L.k - S.rowBits t.oracle .main) (first / 2 ^ S.rowBits t.oracle .main)) := by
  unfold addTermTo at h
  cases hp : t.part with
  | mask => rw [hp] at hq; simp [mainAt] at hq
  | main =>
    rw [hp] at hq
    cases hf : L.find t.oracle with
    | none => simp [mainAt, hf] at hq
    | some i =>
      cases hk : L.kept.getD i false with
      | true => simp [mainAt, hf, hk] at hq
      | false =>
        rw [mainAt_main hf hk] at hq
        simp only [hf, hp, hk, hq, Bool.false_eq_true, if_false] at h
        split at h
        · cases h
        · cases h; rfl

/-- **The terms of a row, at the weight `w`**, add `w` times the sum of their recipes, quiet or not. -/
theorem terms_foldE {S : Statement} {L : GroupLayout} {n : Nat} (w : E) :
    ∀ (ts : List Term) (Qts : List (RF K)) (acc acc' : GroupRow) (A : Nat → K),
      List.Forall₂ (TermR ρ S L n) ts Qts → (∀ j, ρ.val (acc.c.entry j) = A j) → Plain acc.c n →
      ts.foldlM (addTermTo S L w) acc = some acc' →
      (∀ j, ρ.val (acc'.c.entry j) = A j + ρ.val w * (sumR Qts).val j) ∧ Plain acc'.c n
  | [], [], acc, acc', A, _, hA, hp, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨fun j => by rw [hA, sumR, RF.val_empty]; ring, hp⟩
  | [], _ :: _, _, _, _, h2, _, _, _ => by cases h2
  | _ :: _, [], _, _, _, h2, _, _, _ => by cases h2
  | t :: ts, Qt :: Qts, acc, acc', A, h2, hA, hp, h => by
    obtain ⟨ht, hts⟩ := List.forall₂_cons.1 h2
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, hb⟩ := h
    have step : (∀ j, ρ.val (b.c.entry j) = A j + ρ.val w * Qt.val j) ∧ Plain b.c n := by
      rcases ht with ⟨hq, rfl⟩ | ⟨first, r, hq, hav, hn, hd, hr, hrv, rfl⟩
      · rw [addTermTo_none hq h1]
        exact ⟨fun j => by rw [hA, RF.val_empty]; ring, hp⟩
      · rw [addTermTo_some hq h1]
        refine ⟨fun j => ?_, ?_⟩
        · have hT := readsT_insertChoice ρ (readsT_scale ρ hr w) (S.rowBits t.oracle .main)
            (L.k - S.rowBits t.oracle .main) (first / 2 ^ S.rowBits t.oracle .main)
            (by rw [Tensor.vars_scale]; exact hav) (by rw [RT.vars_scale, hrv]; exact hav)
          rw [Form.entry_add ρ, hA, ← hT j, RF.val_ofTensor]
          simp only [RT.val, RT.scale, RT.insertChoice]
          ring
        · refine plain_add hp ?_ ?_
          · simp only [Tensor.insertChoice, Tensor.vars, List.length_append, List.length_take,
              List.length_drop, choicePairs_length, Tensor.pairs_scale]
            unfold Tensor.vars at hav hn
            omega
          · simp [Tensor.insertChoice, Tensor.denseVars_scale, hd]
    obtain ⟨r1, r2⟩ := terms_foldE w ts Qts b acc' _ hts step.1 step.2 hb
    refine ⟨fun j => ?_, r2⟩
    rw [r1 j]
    simp only [sumR, RF.val_plus]
    ring

/-- `FormRecipe.forms_fold` with the group row read by values (any function `A`). -/
theorem forms_foldE {S : Statement} {L : GroupLayout} {n : Nat} (w : E) :
    ∀ (fs : List MainForm) (Qfs : List (RF K)) (acc acc' : GroupRow) (A : Nat → K),
      List.Forall₂ (FormR ρ S L n) fs Qfs → (∀ j, ρ.val (acc.c.entry j) = A j) → Plain acc.c n →
      fs.foldlM (addFormTo S L w) acc = some acc' →
      (∀ j, ρ.val (acc'.c.entry j) = A j + ρ.val w * (sumR Qfs).val j) ∧ Plain acc'.c n
  | [], [], acc, acc', A, _, hA, hp, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨fun j => by rw [hA, sumR, RF.val_empty]; ring, hp⟩
  | [], _ :: _, _, _, _, h2, _, _, _ => by cases h2
  | _ :: _, [], _, _, _, h2, _, _, _ => by cases h2
  | f :: fs, Qf :: Qfs, acc, acc', A, h2, hA, hp, h => by
    obtain ⟨hf, hfs⟩ := List.forall₂_cons.1 h2
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, hb⟩ := h
    have step : (∀ j, ρ.val (b.c.entry j) = A j + ρ.val w * Qf.val j) ∧ Plain b.c n := by
      rcases hf with ⟨i, hi, hk, rfl⟩ | ⟨i, first, m, Q, hi, hk, hm, ha, ham, hn, hQ, hpf, hq, rfl⟩
      · rw [FormRecipe.addFormTo_kept S L w acc f i hi hk] at h1
        cases h1
        exact ⟨fun j => by rw [← hA j, RF.val_empty]; ring, hp⟩
      · rw [FormRecipe.addFormTo_main S L w acc f i first hi hk hm ha] at h1
        cases h1
        refine ⟨fun j => ?_, ?_⟩
        · have hI := reads_insertChoice ρ hQ (S.rowBits f.oracle .main)
            (L.k - S.rowBits f.oracle .main) (first / 2 ^ S.rowBits f.oracle .main)
            (fun v hv => by rw [(hpf v hv).1]; exact ham) (fun r hr => by rw [hq r hr]; exact ham)
          dsimp only
          rw [Form.entry_addForm ρ, hA, ← hI j]
          unfold onGroup
          ring
        · have hpi := plain_insertChoice hpf ham (L.k - S.rowBits f.oracle .main)
            (first / 2 ^ S.rowBits f.oracle .main)
          rw [hn] at hpi
          exact plain_addForm hp hpi w
    obtain ⟨r1, r2⟩ := forms_foldE w fs Qfs b acc' _ hfs step.1 step.2 hb
    refine ⟨fun j => ?_, r2⟩
    rw [r1 j]
    simp only [sumR, RF.val_plus]
    ring

theorem plain_of_tensors {f g : Form} {n : Nat} (h : g.tensors = f.tensors) (hp : Plain f n) :
    Plain g n := fun v hv => hp v (h ▸ hv)

/-- **One row into the group, quiet or not** (`addToGroupRow`): it adds `w` times its terms'
recipes, its single entries' and runs' values and its forms' recipes. -/
theorem addToGroupRowE {S : Statement} {L : GroupLayout} {n : Nat} {row : Row}
    {Qts Qfs : List (RF K)} (ht : List.Forall₂ (TermR ρ S L n) row.terms.toList Qts)
    (hf : List.Forall₂ (FormR ρ S L n) row.forms.toList Qfs) {w : E} {acc acc' : GroupRow}
    {A : Nat → K} (hA : ∀ j, ρ.val (acc.c.entry j) = A j) (hp : Plain acc.c n)
    (h : addToGroupRow S L row w acc = some acc') :
    (∀ j, ρ.val (acc'.c.entry j) = A j + ρ.val w * ((sumR Qts).val j +
      unitsVal ρ S L row.units.toList j + runsVal ρ S L row.runs.toList j + (sumR Qfs).val j)) ∧
      Plain acc'.c n := by
  unfold addToGroupRow at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, rfl⟩ := h
  rw [← Array.foldlM_toList] at h1 h2 h3 h4
  have hA0 : ∀ j, ρ.val ((acc.ready L).c.entry j) = A j := by rw [ready_c]; exact hA
  have hp0 : Plain (acc.ready L).c n := by rw [ready_c]; exact hp
  obtain ⟨e1, p1⟩ := terms_foldE ρ w _ _ _ _ _ ht hA0 hp0 h1
  obtain ⟨t2, e2⟩ := units_foldE ρ w _ _ _ h2
  obtain ⟨t3, e3⟩ := runs_foldE ρ w _ _ _ h3
  have hA3 : ∀ j, ρ.val (a3.c.entry j) = A j + ρ.val w * (sumR Qts).val j +
      ρ.val w * unitsVal ρ S L row.units.toList j + ρ.val w * runsVal ρ S L row.runs.toList j :=
    fun j => by rw [e3, e2, e1]
  have hp3 : Plain a3.c n := plain_of_tensors t3 (plain_of_tensors t2 p1)
  obtain ⟨f1, f2⟩ := forms_foldE ρ w _ _ _ _ _ hf hA3 hp3 h4
  refine ⟨fun j => ?_, f2⟩
  show ρ.val (a4.c.entry j) = _
  rw [f1 j]
  ring

/-! ### The row recipe and the batch's recipe -/

/-- **A row's recipe** `Q`: its terms' recipes (`TermR`, quiet or not) and forms' recipes (`FormR`)
sum to `Q.t`, and `Q.es` reads as what its single entries and runs add to `c`. No quiet place is
asked for. -/
def RowR (S : Statement) (L : GroupLayout) (n : Nat) (r : Row) (Q : RFE K) : Prop :=
  ∃ Qts Qfs : List (RF K), List.Forall₂ (TermR ρ S L n) r.terms.toList Qts ∧
    List.Forall₂ (FormR ρ S L n) r.forms.toList Qfs ∧
    (∀ j, Q.t.val j = (sumR Qts).val j + (sumR Qfs).val j) ∧ Q.Vars n ∧
    ∀ j, entK Q.es j = unitsVal ρ S L r.units.toList j + runsVal ρ S L r.runs.toList j

/-- The batch's entries: row `i`'s entries at the weight `w χ^i`. -/
def batchEnt (chi : K) : List (List (Nat × K)) → K → List (Nat × K)
  | [], _ => []
  | es :: ess, w => es.map (fun e => (e.1, w * e.2)) ++ batchEnt chi ess (w * chi)

/-- **The batch's recipe with entries**: FV-1's `batchRecipe` of the tensor parts, and the entries
at the weights `χ^i`. -/
def batchRecipeE (chi : K) (Rs : List (RFE K)) : RFE K :=
  ⟨batchRecipe chi (Rs.map RFE.t), batchEnt chi (Rs.map RFE.es) 1⟩

theorem batchEnt_nil {α : Type} (chi : K) : ∀ (l : List α) (w : K),
    batchEnt chi (l.map fun _ => ([] : List (Nat × K))) w = []
  | [], _ => rfl
  | _ :: l, w => by
    simp only [List.map_cons, batchEnt, List.map_nil, List.nil_append]
    exact batchEnt_nil chi l _

theorem batchRecipeE_ofRF (chi : K) (Qs : List (RF K)) :
    batchRecipeE chi (Qs.map RFE.ofRF) = RFE.ofRF (batchRecipe chi Qs) := by
  have e1 : ∀ l : List (RF K), (l.map RFE.ofRF).map RFE.t = l := by
    intro l
    induction l with
    | nil => rfl
    | cons Q Qs ih => simp only [List.map_cons]; rw [ih]; rfl
  have e2 : ∀ l : List (RF K), (l.map RFE.ofRF).map RFE.es = l.map fun _ => ([] : List (Nat × K)) := by
    intro l
    induction l with
    | nil => rfl
    | cons Q Qs ih => simp only [List.map_cons]; rw [ih]; rfl
  unfold batchRecipeE
  rw [e1, e2, batchEnt_nil]
  rfl

theorem vars_batchRecipeE (chi : K) {n : Nat} (Rs : List (RFE K)) (hq : ∀ Q ∈ Rs, Q.Vars n) :
    (batchRecipeE chi Rs).Vars n :=
  vars_batchRecipe chi _ fun Q hQ => by
    obtain ⟨Q', hQ', rfl⟩ := List.mem_map.1 hQ
    exact hq Q' hQ'

/-- The row in which the batch gathers the single entries and runs: no term, no form. -/
abbrev LastOkE (r : Row) : Prop := r.terms = #[] ∧ r.forms = #[]

/-- The batch's loop over the rows, at the weights `1, x, x^2, …`, rows not quiet. -/
theorem combine_loopE {S : Statement} {L : GroupLayout} {n : Nat} (x : E)
    (F : GroupRow × Row × E → Row → Option (GroupRow × Row × E))
    (hF : ∀ s r s', F s r = some s' →
      addToGroupRow S L { r with units := #[], runs := #[] } s.2.2 s.1 = some s'.1 ∧
      s'.2.1 = s.2.1.addScaled { units := r.units, runs := r.runs } s.2.2 ∧
      s'.2.2 = mulE s.2.2 x) :
    ∀ (rows : List Row) (Rs : List (RFE K)) (s s' : GroupRow × Row × E) (R : RF K) (c : K)
      (U : Nat → K),
      List.Forall₂ (RowR ρ S L n) rows Rs →
      Reads ρ R s.1.c → Plain s.1.c n → ρ.val s.2.2 = c → LastOkE s.2.1 →
      (∀ j, unitsVal ρ S L s.2.1.units.toList j + runsVal ρ S L s.2.1.runs.toList j = U j) →
      rows.foldlM F s = some s' →
      Reads ρ (batchLoop (ρ.val x) (Rs.map RFE.t) (R, c)).1 s'.1.c ∧ Plain s'.1.c n ∧
        LastOkE s'.2.1 ∧
        ∀ j, unitsVal ρ S L s'.2.1.units.toList j + runsVal ρ S L s'.2.1.runs.toList j =
          U j + entK (batchEnt (ρ.val x) (Rs.map RFE.es) c) j
  | [], [], s, s', R, c, U, _, hR, hp, _, hl, hU, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨hR, hp, hl, fun j => by rw [hU]; simp [batchEnt, entK]⟩
  | [], _ :: _, _, _, _, _, _, h2, _, _, _, _, _, _ => by cases h2
  | _ :: _, [], _, _, _, _, _, h2, _, _, _, _, _, _ => by cases h2
  | r :: rows, Q :: Rs, s, s', R, c, U, h2, hR, hp, hc, hl, hU, h => by
    obtain ⟨hq, hqs⟩ := List.forall₂_cons.1 h2
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, hb⟩ := h
    obtain ⟨e1, e2, e3⟩ := hF s r b h1
    obtain ⟨Qts, Qfs, ht, hf, hv, -, hes⟩ := hq
    obtain ⟨r1, r2⟩ := addToGroupRowE ρ (row := { r with units := #[], runs := #[] }) ht hf
      (fun j => (hR j).symm) hp e1
    have hR' : Reads ρ (R.addForm Q.t c) b.1.c := fun j => by
      rw [r1 j, RF.val_addForm, hv j, hc]
      simp only [unitsVal, runsVal, List.map_nil, List.sum_nil, add_zero]
      ring
    have hl' : LastOkE b.2.1 := by
      rw [e2]
      obtain ⟨l1, l2⟩ := hl
      refine ⟨?_, ?_⟩
      · show s.2.1.terms ++ (#[] : Array Term).map _ = #[]
        simp [l1]
      · show s.2.1.forms ++ (#[] : Array MainForm).map _ = #[]
        simp [l2]
    have hU' : ∀ j, unitsVal ρ S L b.2.1.units.toList j + runsVal ρ S L b.2.1.runs.toList j =
        U j + c * entK Q.es j := fun j => by
      rw [e2, unitsVal_addScaled, runsVal_addScaled]
      dsimp only
      rw [← hU j, hes j, hc]
      ring
    have hc' : ρ.val b.2.2 = c * ρ.val x := by rw [e3, ρ.mul, hc]
    obtain ⟨i1, i2, i3, i4⟩ := combine_loopE x F hF rows Rs b s' _ _ _ hqs hR' r2 hc' hl' hU' hb
    refine ⟨?_, i2, i3, fun j => ?_⟩
    · simp only [List.map_cons, batchLoop]
      exact i1
    · rw [i4 j]
      simp only [List.map_cons, batchEnt, entK_append, entK_scale]
      ring

/-- **The batch builds `c` as the recipe's batch, rows not quiet** (`Bat.combine`). -/
theorem reads_combineE {S : Statement} {g : Nat} {input : RunInput} {x : E} {out : GroupRow}
    {n : Nat} (Rs : List (RFE K)) (h : Bat.combine S g input x = some out)
    (hr : List.Forall₂ (RowR ρ S input.layout n) input.rows.toList Rs) :
    ReadsE ρ (batchRecipeE (ρ.val x) Rs) out.c ∧ Plain out.c n := by
  unfold Bat.combine at h
  dsimp only at h
  rw [← Array.foldlM_toList] at h
  obtain ⟨s, hs, hlast⟩ := Option.bind_eq_some_iff.1 h
  have hF : ∀ (s : GroupRow × Row × E) (r : Row) s',
      (do
        let acc ← addToGroupRow S input.layout { r with units := #[], runs := #[] } s.2.2 s.1
        pure (acc, s.2.1.addScaled { units := r.units, runs := r.runs } s.2.2, mulE s.2.2 x) :
        Option (GroupRow × Row × E)) = some s' →
      addToGroupRow S input.layout { r with units := #[], runs := #[] } s.2.2 s.1 = some s'.1 ∧
      s'.2.1 = s.2.1.addScaled { units := r.units, runs := r.runs } s.2.2 ∧
      s'.2.2 = mulE s.2.2 x := by
    intro s r s' h'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h'
    obtain ⟨acc, h1, rfl⟩ := h'
    exact ⟨h1, rfl, rfl⟩
  have h0 : LastOkE ({} : Row) := ⟨rfl, rfl⟩
  obtain ⟨r1, r2, ⟨l1, l2⟩, r4⟩ := combine_loopE ρ x _ hF input.rows.toList Rs _ s {} 1
    (fun _ => 0) hr (reads_empty ρ) (plain_empty n) ρ.one h0
    (fun j => by simp [unitsVal, runsVal]) hs
  have ht : List.Forall₂ (TermR ρ S input.layout n) s.2.1.terms.toList [] := by
    rw [l1]; exact List.Forall₂.nil
  have hf : List.Forall₂ (FormR ρ S input.layout n) s.2.1.forms.toList [] := by
    rw [l2]; exact List.Forall₂.nil
  obtain ⟨f1, f2⟩ := addToGroupRowE ρ ht hf (fun j => (r1 j).symm) r2 hlast
  refine ⟨fun j => ?_, f2⟩
  rw [f1 j, ρ.one]
  have e4 := r4 j
  simp only [batchRecipeE, RFE.val, batchRecipe, sumR, RF.val_empty]
  linear_combination (-1 : K) * e4

/-- **`reads_batch'`**: `reads_combineE` for upstream's own text of the batching (`Own.batch`). -/
theorem reads_batch' {S : Statement} {g : Nat} {input : RunInput} {x : E} {out : GroupRow}
    {n : Nat} (Rs : List (RFE K))
    (h : VerifiableInference.Desc.Own.batch S g input x = some out)
    (hr : List.Forall₂ (RowR ρ S input.layout n) input.rows.toList Rs) :
    ReadsE ρ (batchRecipeE (ρ.val x) Rs) out.c ∧ Plain out.c n :=
  reads_combineE ρ Rs (by rw [VerifiableInference.Desc.Own.batch_agrees]; exact h) hr

/-- The recipe's closing step with entries: the batch at χ, then fixed at γ with ε. -/
def closeRecipeE (h : Closing K) (Rs : List (RFE K)) : RFE K :=
  (batchRecipeE h.chi Rs).fixLow h.gamma h.eps

/-- **`reads_closeE`**: the closing's `c` is the recipe's, entries included. -/
theorem reads_closeE {Rs : List (RFE K)} {row : GroupRow} {n : Nat} (x : E)
    (hR : ReadsE ρ (batchRecipeE (ρ.val x) Rs) row.c) (hp : Plain row.c n)
    (hq : ∀ Q ∈ Rs, Q.Vars n) (S : Statement) (Fs : FoldShape) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) (hg : gamma.length ≤ n) :
    ReadsE ρ (closeRecipeE (Closing.read ρ x eps gamma) Rs)
      (foldOutput S Fs row fresh eps gamma claim).c := by
  rw [foldOutput_c]
  have hv := vars_batchRecipeE (ρ.val x) Rs hq
  exact readsE_fixLow ρ hR gamma eps (hp.le hg) (fun r hr' => by rw [hv r hr']; exact hg)

theorem RowR.vars {S : Statement} {L : GroupLayout} {n : Nat} {r : Row} {Q : RFE K}
    (h : RowR ρ S L n r Q) : Q.Vars n := by
  obtain ⟨_, _, _, _, _, hv, _⟩ := h
  exact hv

theorem forall₂_vars {S : Statement} {L : GroupLayout} {n : Nat} :
    ∀ {rows : List Row} {Rs : List (RFE K)}, List.Forall₂ (RowR ρ S L n) rows Rs →
      ∀ Q ∈ Rs, Q.Vars n
  | [], [], _ => fun Q hQ => by cases hQ
  | _ :: _, _ :: _, h => fun Q hQ => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact RowR.vars ρ h1
    · exact forall₂_vars h2 Q hQ

/-! ### The old theorems as corollaries -/

theorem forall₂_termR_quiet {S : Statement} {L : GroupLayout} {n : Nat} :
    ∀ ts : List Term, (∀ t ∈ ts, Quiet L t.oracle t.part) →
      List.Forall₂ (TermR ρ S L n) ts (ts.map fun _ => {})
  | [], _ => List.Forall₂.nil
  | t :: ts, h => List.Forall₂.cons (Or.inl ⟨mainAt_quiet (h t (by simp)), rfl⟩)
      (forall₂_termR_quiet ts fun t' h' => h t' (by simp [h']))

theorem val_sumR_empty {α : Type} (j : Nat) : ∀ l : List α,
    (sumR (l.map fun _ => ({} : RF K))).val j = 0
  | [] => by simp [sumR, RF.val_empty]
  | _ :: l => by
    rw [List.map_cons, sumR, RF.val_plus, val_sumR_empty j l, RF.val_empty]
    ring

theorem forall₂_formR_vars {S : Statement} {L : GroupLayout} {n : Nat} :
    ∀ {fs : List MainForm} {Qfs : List (RF K)}, List.Forall₂ (FormR ρ S L n) fs Qfs →
      ∀ Q ∈ Qfs, Q.Vars n
  | [], [], _ => fun Q hQ => by cases hQ
  | _ :: _, _ :: _, h => fun Q hQ => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact FormRecipe.FormR.vars ρ h1
    · exact forall₂_formR_vars h2 Q hQ

theorem unitsVal_quiet {S : Statement} {L : GroupLayout} (j : Nat) :
    ∀ us : List Single, (∀ u ∈ us, Quiet L u.oracle u.part) → unitsVal ρ S L us j = 0
  | [], _ => by simp [unitsVal]
  | u :: us, h => by
    have ih := unitsVal_quiet (S := S) j us fun u' h' => h u' (by simp [h'])
    have hu := loudAt_quiet (S := S) (index := u.index) (h u (by simp))
    unfold unitsVal at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih, hu]
    simp [hit]

theorem runVal_quiet {S : Statement} {L : GroupLayout} (j : Nat) (w : Run)
    (h : Quiet L w.oracle w.part) : runVal ρ S L w j = 0 := by
  unfold runVal loudAt
  rw [mainAt_quiet h]
  simp [hit]

theorem runsVal_quiet {S : Statement} {L : GroupLayout} (j : Nat) :
    ∀ ws : List Run, (∀ w ∈ ws, Quiet L w.oracle w.part) → runsVal ρ S L ws j = 0
  | [], _ => by simp [runsVal]
  | w :: ws, h => by
    have ih := runsVal_quiet (S := S) j ws fun w' h' => h w' (by simp [h'])
    unfold runsVal at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih, runVal_quiet ρ j w (h w (by simp)), add_zero]

/-- A quiet row (FV-1's premise) has the recipe of its forms and no entry. -/
theorem rowR_of_quiet {S : Statement} {L : GroupLayout} {n : Nat} {r : Row} {Qf : List (RF K)}
    (hq : RowQuiet L r) (hf : List.Forall₂ (FormR ρ S L n) r.forms.toList Qf) :
    RowR ρ S L n r (RFE.ofRF (sumR Qf)) := by
  obtain ⟨ht, hu, hw⟩ := hq
  unfold RowR
  refine ⟨r.terms.toList.map fun _ => {}, Qf, forall₂_termR_quiet ρ _ ht, hf, fun j => ?_,
    vars_sumR Qf (forall₂_formR_vars ρ hf), fun j => ?_⟩
  · show (sumR Qf).val j = _
    rw [val_sumR_empty]
    ring
  · show entK [] j = _
    rw [unitsVal_quiet ρ j _ hu, runsVal_quiet ρ j _ hw, entK_nil]
    ring

theorem rowsR_of_quiet {S : Statement} {L : GroupLayout} {n : Nat} :
    ∀ (rows : List Row) (Qfs : List (List (RF K))), (∀ r ∈ rows, RowQuiet L r) →
      RowsR ρ S L n rows Qfs →
      List.Forall₂ (RowR ρ S L n) rows (Qfs.map fun Qf => RFE.ofRF (sumR Qf))
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, _, h => by unfold RowsR at h; cases h
  | _ :: _, [], _, h => by unfold RowsR at h; cases h
  | r :: rows, Qf :: Qfs, hq, h => by
    unfold RowsR at h
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    exact List.Forall₂.cons (rowR_of_quiet ρ (hq r (by simp)) h1)
      (rowsR_of_quiet rows Qfs (fun r' h' => hq r' (by simp [h'])) h2)

/-- **FV-1's `reads_batch`, as a corollary of `reads_batch'`.** -/
theorem reads_batch_of' {S : Statement} {g : Nat} {input : RunInput} {x : E} {out : GroupRow}
    {n : Nat} (Qfs : List (List (RF K)))
    (h : VerifiableInference.Desc.Own.batch S g input x = some out)
    (hq : ∀ r ∈ input.rows.toList, RowQuiet input.layout r)
    (hf : RowsR ρ S input.layout n input.rows.toList Qfs) :
    Reads ρ (batchRecipe (ρ.val x) (Qfs.map sumR)) out.c ∧ Plain out.c n := by
  obtain ⟨r1, r2⟩ := reads_batch' ρ _ h (rowsR_of_quiet ρ _ _ hq hf)
  have e : (Qfs.map fun Qf => RFE.ofRF (sumR Qf)) = (Qfs.map sumR).map RFE.ofRF := by
    rw [List.map_map]; rfl
  rw [e, batchRecipeE_ofRF, readsE_ofRF_iff] at r1
  exact ⟨r1, r2⟩

/-- **FV-1's `reads_close`, as a corollary of `reads_closeE`.** -/
theorem reads_close_of' {Qs : List (RF K)} {row : GroupRow} {n : Nat} (x : E)
    (hR : Reads ρ (batchRecipe (ρ.val x) Qs) row.c) (hp : Plain row.c n)
    (hq : ∀ Q ∈ Qs, Q.Vars n) (S : Statement) (Fs : FoldShape) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) (hg : gamma.length ≤ n) :
    Reads ρ (closeRecipe (Closing.read ρ x eps gamma) Qs)
      (foldOutput S Fs row fresh eps gamma claim).c := by
  have hR' : ReadsE ρ (batchRecipeE (ρ.val x) (Qs.map RFE.ofRF)) row.c := by
    rw [batchRecipeE_ofRF, readsE_ofRF_iff]; exact hR
  have hq' : ∀ Q ∈ Qs.map RFE.ofRF, Q.Vars n := fun Q hQ => by
    obtain ⟨Q', hQ', rfl⟩ := List.mem_map.1 hQ
    exact hq Q' hQ'
  have h := reads_closeE ρ x hR' hp hq' S Fs fresh eps gamma claim hg
  have e : closeRecipeE (Closing.read ρ x eps gamma) (Qs.map RFE.ofRF) =
      RFE.ofRF (closeRecipe (Closing.read ρ x eps gamma) Qs) := by
    unfold closeRecipeE closeRecipe
    rw [batchRecipeE_ofRF]
    rfl
  rw [e, readsE_ofRF_iff] at h
  exact h

/-! ### Any row: the recipe read from the row's own coefficients -/

/-- A term's recipe read from the term itself (its tensor's scalar and pairs), moved to `c`. -/
def readTermR (S : Statement) (L : GroupLayout) (t : Term) : RF K :=
  match mainAt L t.oracle t.part with
  | none => {}
  | some first => RF.ofTensor ((readT ρ t.v).insertChoice (S.rowBits t.oracle .main)
      (L.k - S.rowBits t.oracle .main) (first / 2 ^ S.rowBits t.oracle .main))

/-- The entries read from a row's single entries and runs, at their places in `c`. -/
def writtenE (S : Statement) (L : GroupLayout) (us : List Single) (ws : List Run) :
    List (Nat × K) :=
  us.filterMap (fun u => (loudAt S L u.oracle u.part u.index).map fun i => (i, ρ.val u.coeff)) ++
  ws.flatMap fun w => (List.range w.coeffs.size).filterMap fun k =>
    (loudAt S L w.oracle w.part (w.first + w.step * k)).map fun i => (i, ρ.val (w.coeffs.get k))

/-- **The read recipe of any row** (door, entry, initial rows): the row's own public data, read. -/
def readRecipe (S : Statement) (L : GroupLayout) (r : Row) (Qf : List (RF K)) : RFE K :=
  ⟨(sumR (r.terms.toList.map (readTermR ρ S L))).plus (sumR Qf),
    writtenE ρ S L r.units.toList r.runs.toList⟩

theorem entK_writtenE (S : Statement) (L : GroupLayout) (us : List Single) (ws : List Run)
    (j : Nat) : entK (writtenE ρ S L us ws) j = unitsVal ρ S L us j + runsVal ρ S L ws j := by
  unfold writtenE
  rw [entK_append, entK_filterMap, entK_flatMap]
  unfold unitsVal runsVal runVal
  congr 1
  exact congrArg List.sum (List.map_congr_left fun w _ => entK_filterMap _ _ j _)

/-- The terms that land in `c` have the group's shape: no written-out factor, and the table's row
bits plus the inserted bits are `n`. -/
def TermsFit (S : Statement) (L : GroupLayout) (n : Nat) (r : Row) : Prop :=
  ∀ t ∈ r.terms.toList, ∀ first, mainAt L t.oracle t.part = some first →
    S.rowBits t.oracle .main ≤ t.v.vars ∧ t.v.vars + (L.k - S.rowBits t.oracle .main) = n ∧
      t.v.denseVars = []

theorem forall₂_readTermR {S : Statement} {L : GroupLayout} {n : Nat} :
    ∀ ts : List Term, (∀ t ∈ ts, ∀ first, mainAt L t.oracle t.part = some first →
      S.rowBits t.oracle .main ≤ t.v.vars ∧ t.v.vars + (L.k - S.rowBits t.oracle .main) = n ∧
        t.v.denseVars = []) →
      List.Forall₂ (TermR ρ S L n) ts (ts.map (readTermR ρ S L))
  | [], _ => List.Forall₂.nil
  | t :: ts, h => by
    refine List.Forall₂.cons ?_ (forall₂_readTermR ts fun t' h' => h t' (by simp [h']))
    cases hm : mainAt L t.oracle t.part with
    | none => exact Or.inl ⟨hm, by simp [readTermR, hm]⟩
    | some first =>
      obtain ⟨h1, h2, h3⟩ := h t (by simp) first hm
      exact Or.inr ⟨first, readT ρ t.v, hm, h1, h2, h3, readsT_read ρ t.v h3,
        by simp [readT, RT.vars, Tensor.vars], by simp [readTermR, hm]⟩

/-- **`rowR_read`**: every row whose terms fit has its read recipe (no quiet place asked for). -/
theorem rowR_read {S : Statement} {L : GroupLayout} {n : Nat} {r : Row} {Qf : List (RF K)}
    (ht : TermsFit S L n r) (hf : List.Forall₂ (FormR ρ S L n) r.forms.toList Qf) :
    RowR ρ S L n r (readRecipe ρ S L r Qf) := by
  have h2 := forall₂_readTermR ρ r.terms.toList ht
  unfold RowR
  refine ⟨_, Qf, h2, hf, fun j => RF.val_plus _ _ j, ?_, fun j => entK_writtenE ρ S L _ _ j⟩
  · have hv : ∀ Q ∈ r.terms.toList.map (readTermR ρ S L), Q.Vars n := by
      intro Q hQ
      obtain ⟨t, htm, rfl⟩ := List.mem_map.1 hQ
      cases hm : mainAt L t.oracle t.part with
      | none => simp only [readTermR, hm]; exact fun u hu => by cases hu
      | some first =>
        obtain ⟨h1, h2, _⟩ := ht t htm first hm
        simp only [readTermR, hm]
        intro u hu
        simp only [RF.ofTensor, List.mem_cons, List.not_mem_nil, or_false] at hu
        subst hu
        have hrv : (readT ρ t.v).vars = t.v.vars := by simp [readT, RT.vars, Tensor.vars]
        rw [RT.vars_insertChoice _ _ _ _ (by rw [hrv]; exact h1), hrv, h2]
    exact RF.vars_plus (vars_sumR _ hv) (vars_sumR Qf (forall₂_formR_vars ρ hf))

end Batch

/-! ## 4. The sample row of `Send.form`: a recipe of the seed -/

section Sample

/-- `Send.form`'s main term: the equality tensor at the seed's first `mainBits` coordinates. -/
def onMainE (codes : Codes) (s : OracleShape) (seed : SampleSeed) : Tensor :=
  Tensor.eq (seed.z.take (Send.cube codes s).mainBits)
    (Send.front seed.z (Send.cube codes s) (Send.cube codes s).mainBits false)

/-- `Send.form`'s mask term. -/
def onMaskE (codes : Codes) (s : OracleShape) (seed : SampleSeed) : Tensor :=
  Tensor.eq (seed.z.take (Send.cube codes s).maskBits)
    (Send.front seed.z (Send.cube codes s) (Send.cube codes s).maskBits true)

/-- `Send.form`'s coefficient on a pad place: `β θ_t` on the answer's own pad, 0 on the others,
minus the eq tensor there. -/
def padE (codes : Codes) (s : OracleShape) (seed : SampleSeed) (answer : Nat) (p : PadPlace) : E :=
  subE (if p.answer == answer then mulE seed.beta p.basis else zeroE)
    ((if p.part == .main then onMainE codes s seed else onMaskE codes s seed).entry p.index)

/-- The pad's single entries. -/
def padRow0 (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed) (answer : Nat)
    (places : List PadPlace) : Row :=
  places.foldl (fun (r : Row) p => r.addUnit o p.part p.index (padE codes s seed answer p))
    { kind := .sample }

/-- `Send.form`'s row, written out. -/
def sampleRowE (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed) (answer : Nat)
    (places : List PadPlace) : Row :=
  if (Send.cube codes s).hasMask then
    (if (Send.cube codes s).hasMain then
      (padRow0 codes s o seed answer places).add o .main (onMainE codes s seed)
    else padRow0 codes s o seed answer places).add o .mask (onMaskE codes s seed)
  else if (Send.cube codes s).hasMain then
    (padRow0 codes s o seed answer places).add o .main (onMainE codes s seed)
  else padRow0 codes s o seed answer places

theorem form_eq {codes : Codes} {s : OracleShape} {o : Nat} {seed : SampleSeed} {answer : Nat}
    {row : Row} (h : Send.form codes s o seed answer = some row) :
    ∃ places, Send.pad codes s = some places ∧ row = sampleRowE codes s o seed answer places := by
  unfold Send.form at h
  cases hp : Send.pad codes s with
  | none => rw [hp] at h; cases h
  | some places =>
    rw [hp] at h
    exact ⟨places, rfl, (Option.some.inj h).symm⟩

theorem units_foldl (o : Nat) (f : PadPlace → E) : ∀ (l : List PadPlace) (r : Row),
    (l.foldl (fun (r : Row) p => r.addUnit o p.part p.index (f p)) r).terms = r.terms ∧
    (l.foldl (fun (r : Row) p => r.addUnit o p.part p.index (f p)) r).runs = r.runs ∧
    (l.foldl (fun (r : Row) p => r.addUnit o p.part p.index (f p)) r).forms = r.forms ∧
    (l.foldl (fun (r : Row) p => r.addUnit o p.part p.index (f p)) r).units.toList =
      r.units.toList ++ l.map fun p => (⟨o, p.part, p.index, f p⟩ : Single)
  | [], r => by simp
  | p :: l, r => by
    obtain ⟨h1, h2, h3, h4⟩ := units_foldl o f l (r.addUnit o p.part p.index (f p))
    rw [List.foldl_cons]
    refine ⟨h1, h2, h3, ?_⟩
    rw [h4]
    simp [Row.addUnit]

/-- **The parts of the sample row**: the main and mask eq terms (if the tables are there), one
single entry per pad place, no run, no form. -/
theorem sampleRowE_parts (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed)
    (answer : Nat) (places : List PadPlace) :
    (sampleRowE codes s o seed answer places).terms.toList =
      (if (Send.cube codes s).hasMain then [(⟨o, .main, onMainE codes s seed⟩ : Term)] else []) ++
        (if (Send.cube codes s).hasMask then [(⟨o, .mask, onMaskE codes s seed⟩ : Term)] else []) ∧
    (sampleRowE codes s o seed answer places).units.toList =
      places.map (fun p => (⟨o, p.part, p.index, padE codes s seed answer p⟩ : Single)) ∧
    (sampleRowE codes s o seed answer places).runs = #[] ∧
    (sampleRowE codes s o seed answer places).forms = #[] := by
  obtain ⟨h1, h2, h3, h4⟩ := units_foldl o (padE codes s seed answer) places { kind := .sample }
  have e1 : (padRow0 codes s o seed answer places).terms = #[] := h1
  have e2 : (padRow0 codes s o seed answer places).runs = #[] := h2
  have e3 : (padRow0 codes s o seed answer places).forms = #[] := h3
  have e4 : (padRow0 codes s o seed answer places).units.toList =
      places.map (fun p => (⟨o, p.part, p.index, padE codes s seed answer p⟩ : Single)) := by
    rw [padRow0, h4]; rfl
  unfold sampleRowE
  cases (Send.cube codes s).hasMask <;> cases (Send.cube codes s).hasMain <;>
    simp [Row.add, e1, e2, e3, e4]

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- The equality tensor's recipe: pairs `(1 − z_t, z_t)`, scalar `s`. -/
def eqRT (z : List K) (sc : K) : RT K := ⟨sc, z.map fun x => (1 - x, x)⟩

/-- Upstream's `Send.front`, in `K`: it fixes the cube's bits above the table. -/
def frontK (z : List K) (c : SampleCube) (tb : Nat) (mask : Bool) : K :=
  if !(c.hasMain && c.hasMask) then 1
  else (if mask then z.getD (c.bits - 1) 0 else 1 - z.getD (c.bits - 1) 0) *
    (((z.take (c.bits - 1)).drop tb).map fun x => 1 - x).prod

/-- The recipe of the main eq term, from the read seed point `z`. -/
def onMainK (z : List K) (c : SampleCube) : RT K := eqRT (z.take c.mainBits) (frontK z c c.mainBits false)

/-- The recipe of the mask eq term. -/
def onMaskK (z : List K) (c : SampleCube) : RT K := eqRT (z.take c.maskBits) (frontK z c c.maskBits true)

/-- The pad coefficient's recipe, from the read seed (`z`, `β`) and the public place. -/
def padK (z : List K) (beta : K) (c : SampleCube) (answer : Nat) (p : PadPlace) : K :=
  (if p.answer = answer then beta * ρ.val p.basis else 0) -
    (if p.part = .main then onMainK z c else onMaskK z c).val p.index

/-- **The sample row's recipe** (member `o` not kept, its block at `first`): the main eq term's
recipe moved to the group's table, and the pad entries that land in `c`. Inputs: the read seed
`z`, `β`, and public data. -/
def sampleRecipe (S : Statement) (L : GroupLayout) (codes : Codes) (s : OracleShape) (o : Nat)
    (z : List K) (beta : K) (answer : Nat) (places : List PadPlace) (first : Nat) : RFE K :=
  ⟨if (Send.cube codes s).hasMain then
      RF.ofTensor ((onMainK z (Send.cube codes s)).insertChoice (S.rowBits o .main)
        (L.k - S.rowBits o .main) (first / 2 ^ S.rowBits o .main))
    else {},
    places.filterMap fun p =>
      (loudAt S L o p.part p.index).map fun j => (j, padK ρ z beta (Send.cube codes s) answer p)⟩

theorem foldl_one_minus (l : List E) : ∀ init : E,
    ρ.val (l.foldl (fun f x => mulE f (subE oneE x)) init) =
      ρ.val init * (l.map fun x => 1 - ρ.val x).prod := by
  induction l with
  | nil => intro init; simp
  | cons x l ih =>
    intro init
    rw [List.foldl_cons, ih, ρ.mul, ρ.sub, ρ.one, List.map_cons, List.prod_cons]
    ring

theorem getD_read (z : List E) (k : Nat) : ρ.val (z.getD k zeroE) = (z.map ρ.val).getD k 0 := by
  induction z generalizing k with
  | nil => simp only [List.getD_nil, List.map_nil, ρ.zero]
  | cons a z ih => cases k with
    | zero => simp only [List.getD_cons_zero, List.map_cons]
    | succ k => simp only [List.getD_cons_succ, List.map_cons, ih]

theorem front_read (z : List E) (c : SampleCube) (tb : Nat) (mask : Bool) :
    ρ.val (Send.front z c tb mask) = frontK (z.map ρ.val) c tb mask := by
  unfold Send.front frontK
  by_cases hb : (!(c.hasMain && c.hasMask)) = true
  · rw [if_pos hb, if_pos hb, ρ.one]
  · rw [if_neg hb, if_neg hb]
    dsimp only
    rw [foldl_one_minus]
    have hprod : ((((z.map ρ.val).take (c.bits - 1)).drop tb).map fun x => 1 - x).prod =
        (((z.take (c.bits - 1)).drop tb).map fun x => 1 - ρ.val x).prod := by
      simp [List.map_map, Function.comp_def]
    rw [hprod]
    congr 1
    cases mask
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, ρ.sub, ρ.one, getD_read]
    · rw [if_pos rfl, if_pos rfl, getD_read]

theorem readT_eq (z : List E) (sc : E) :
    readT ρ (Tensor.eq z sc) = eqRT (z.map ρ.val) (ρ.val sc) := by
  simp [readT, Tensor.eq, eqRT, readP, List.map_map, Function.comp_def, ρ.sub, ρ.one]

theorem readT_onMain (codes : Codes) (s : OracleShape) (seed : SampleSeed) :
    readT ρ (onMainE codes s seed) = onMainK (seed.z.map ρ.val) (Send.cube codes s) := by
  unfold onMainE onMainK
  rw [readT_eq, front_read, List.map_take]

theorem readT_onMask (codes : Codes) (s : OracleShape) (seed : SampleSeed) :
    readT ρ (onMaskE codes s seed) = onMaskK (seed.z.map ρ.val) (Send.cube codes s) := by
  unfold onMaskE onMaskK
  rw [readT_eq, front_read, List.map_take]

theorem readsT_onMain (codes : Codes) (s : OracleShape) (seed : SampleSeed) :
    ReadsT ρ (onMainK (seed.z.map ρ.val) (Send.cube codes s)) (onMainE codes s seed) := by
  rw [← readT_onMain]
  exact readsT_read ρ _ rfl

theorem readsT_onMask (codes : Codes) (s : OracleShape) (seed : SampleSeed) :
    ReadsT ρ (onMaskK (seed.z.map ρ.val) (Send.cube codes s)) (onMaskE codes s seed) := by
  rw [← readT_onMask]
  exact readsT_read ρ _ rfl

/-- **The pad coefficient is a function of the seed**: its recipe reads as upstream's. -/
theorem padK_read (codes : Codes) (s : OracleShape) (seed : SampleSeed) (answer : Nat)
    (p : PadPlace) :
    padK ρ (seed.z.map ρ.val) (ρ.val seed.beta) (Send.cube codes s) answer p =
      ρ.val (padE codes s seed answer p) := by
  unfold padK padE
  rw [ρ.sub]
  congr 1
  · by_cases h : p.answer = answer
    · rw [if_pos h, if_pos (by simp [h] : (p.answer == answer) = true), ρ.mul]
    · rw [if_neg h, if_neg (by simp [h] : ¬ (p.answer == answer) = true), ρ.zero]
  · by_cases h : p.part = .main
    · rw [if_pos h, if_pos (by simp [h] : (p.part == Part.main) = true)]
      exact readsT_onMain ρ codes s seed p.index
    · rw [if_neg h, if_neg (by simp [h] : ¬ (p.part == Part.main) = true)]
      exact readsT_onMask ρ codes s seed p.index

theorem vars_onMainE (codes : Codes) (s : OracleShape) (seed : SampleSeed) :
    (onMainE codes s seed).vars = (seed.z.take (Send.cube codes s).mainBits).length := by
  simp only [onMainE, Tensor.eq, Tensor.vars, List.length_map]

/-- **The sample row's recipe** (`Send.form`, member `o` not kept): the row of `Send.form` has the
recipe `sampleRecipe` at the read seed. Its eq term is moved to `c` as a tensor recipe; its pad
entries that land in `c` (no mask rows) are entries of the seed's recipe `padK`. -/
theorem sampleRow_R {S : Statement} {L : GroupLayout} {n : Nat} {codes : Codes} {s : OracleShape}
    {o : Nat} {seed : SampleSeed} {answer : Nat} {row : Row} {i first : Nat}
    (h : Send.form codes s o seed answer = some row) (hi : L.find o = some i)
    (hk : L.kept.getD i false = false) (hm : L.mainFirst.getD i none = some first)
    (hz : S.rowBits o .main ≤ (seed.z.take (Send.cube codes s).mainBits).length)
    (hn : (seed.z.take (Send.cube codes s).mainBits).length + (L.k - S.rowBits o .main) = n) :
    ∃ places, Send.pad codes s = some places ∧
      RowR ρ S L n row (sampleRecipe ρ S L codes s o (seed.z.map ρ.val) (ρ.val seed.beta) answer
        places first) := by
  obtain ⟨places, hp, rfl⟩ := form_eq h
  obtain ⟨ht, hu, hr, hf⟩ := sampleRowE_parts codes s o seed answer places
  refine ⟨places, hp, ?_⟩
  have hmain : mainAt L o .main = some first := by rw [mainAt_main hi hk, hm]
  have hrv : (onMainK (seed.z.map ρ.val) (Send.cube codes s)).vars = (onMainE codes s seed).vars := by
    rw [← readT_onMain]; simp [readT, RT.vars, Tensor.vars]
  have tmain : TermR ρ S L n (⟨o, .main, onMainE codes s seed⟩ : Term)
      (RF.ofTensor ((onMainK (seed.z.map ρ.val) (Send.cube codes s)).insertChoice (S.rowBits o .main)
        (L.k - S.rowBits o .main) (first / 2 ^ S.rowBits o .main))) :=
    Or.inr ⟨first, _, hmain, by rw [vars_onMainE]; exact hz, by rw [vars_onMainE]; exact hn, rfl,
      readsT_onMain ρ codes s seed, hrv, rfl⟩
  have tmask : TermR ρ S L n (⟨o, .mask, onMaskE codes s seed⟩ : Term) {} := Or.inl ⟨rfl, rfl⟩
  have hX : (RF.ofTensor ((onMainK (seed.z.map ρ.val) (Send.cube codes s)).insertChoice
      (S.rowBits o .main) (L.k - S.rowBits o .main) (first / 2 ^ S.rowBits o .main))).Vars n := by
    intro u hu
    simp only [RF.ofTensor, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    rw [RT.vars_insertChoice _ _ _ _ (by rw [hrv, vars_onMainE]; exact hz), hrv, vars_onMainE, hn]
  have hes : ∀ j, entK (sampleRecipe ρ S L codes s o (seed.z.map ρ.val) (ρ.val seed.beta) answer
      places first).es j =
      unitsVal ρ S L (sampleRowE codes s o seed answer places).units.toList j +
        runsVal ρ S L (sampleRowE codes s o seed answer places).runs.toList j := by
    intro j
    rw [hu, hr]
    simp only [sampleRecipe, entK_filterMap, unitsVal, List.map_map, Function.comp_def, runsVal,
      Array.toList_empty, List.map_nil, List.sum_nil, add_zero, padK_read]
  have hfs : List.Forall₂ (FormR ρ S L n) (sampleRowE codes s o seed answer places).forms.toList
      [] := by rw [hf]; exact List.Forall₂.nil
  unfold RowR
  cases hM : (Send.cube codes s).hasMain <;> cases hK : (Send.cube codes s).hasMask
  · refine ⟨[], [], ?_, hfs, fun j => ?_, ?_, hes⟩
    · rw [ht, hM, hK, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      exact List.Forall₂.nil
    · simp [sampleRecipe, hM, sumR, RF.val_empty]
    · intro u hu
      simp [sampleRecipe, hM] at hu
  · refine ⟨[{}], [], ?_, hfs, fun j => ?_, ?_, hes⟩
    · rw [ht, hM, hK, if_neg Bool.false_ne_true, if_pos rfl]
      exact List.Forall₂.cons tmask List.Forall₂.nil
    · simp [sampleRecipe, hM, sumR, RF.val_empty, RF.val_plus]
    · intro u hu
      simp [sampleRecipe, hM] at hu
  · refine ⟨[(RF.ofTensor ((onMainK (seed.z.map ρ.val) (Send.cube codes s)).insertChoice (S.rowBits o .main)
        (L.k - S.rowBits o .main) (first / 2 ^ S.rowBits o .main)))], [], ?_, hfs, fun j => ?_, ?_, hes⟩
    · rw [ht, hM, hK, if_pos rfl, if_neg Bool.false_ne_true]
      exact List.Forall₂.cons tmain List.Forall₂.nil
    · simp [sampleRecipe, hM, sumR, RF.val_empty, RF.val_plus]
    · simpa [sampleRecipe, hM, RFE.Vars] using hX
  · refine ⟨[(RF.ofTensor ((onMainK (seed.z.map ρ.val) (Send.cube codes s)).insertChoice (S.rowBits o .main)
        (L.k - S.rowBits o .main) (first / 2 ^ S.rowBits o .main))), {}], [], ?_, hfs, fun j => ?_, ?_, hes⟩
    · rw [ht, hM, hK, if_pos rfl, if_pos rfl]
      exact List.Forall₂.cons tmain (List.Forall₂.cons tmask List.Forall₂.nil)
    · simp [sampleRecipe, hM, sumR, RF.val_empty, RF.val_plus]
    · simpa [sampleRecipe, hM, RFE.Vars] using hX

/-- **The sample row of a kept member** is quiet: no recipe at all. -/
theorem sampleRow_R_kept {S : Statement} {L : GroupLayout} {n : Nat} {codes : Codes}
    {s : OracleShape} {o : Nat} {seed : SampleSeed} {answer : Nat} {row : Row} {i : Nat}
    (h : Send.form codes s o seed answer = some row) (hi : L.find o = some i)
    (hk : L.kept.getD i false = true) : RowR ρ S L n row (RFE.ofRF (sumR [])) := by
  obtain ⟨places, _, rfl⟩ := form_eq h
  obtain ⟨ht, hu, hr, hf⟩ := sampleRowE_parts codes s o seed answer places
  have hq : ∀ part, Quiet L o part := fun part => by
    cases part
    · exact Or.inr ⟨rfl, i, hi, hk⟩
    · exact Or.inl rfl
  have key : ∀ (b : Bool) (x t : Term), t ∈ (if b = true then [x] else []) → t = x := by
    intro b x t hm
    cases b <;> simp at hm
    exact hm
  have hRQ : RowQuiet L (sampleRowE codes s o seed answer places) := by
    unfold RowQuiet
    refine ⟨fun t htm => ?_, fun u hum => ?_, fun w hw => ?_⟩
    · rw [ht] at htm
      rcases List.mem_append.1 htm with h1 | h1
      · rw [key _ _ _ h1]; exact hq _
      · rw [key _ _ _ h1]; exact hq _
    · rw [hu] at hum
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hum
      exact hq _
    · rw [hr] at hw; simp at hw
  exact rowR_of_quiet ρ hRQ (by rw [hf]; exact .nil)

end Sample

/-! ## 5. The kept members' forms -/

section Kept

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- **A row's recipe on the kept member `o`'s main table**: it reads as the row's whole
coefficient there (terms, single entries, runs and forms, `Row.coefficient`), entry by entry. -/
def KeptR (o : Nat) (r : Row) (Q : RFE K) : Prop :=
  ∀ idx, Q.val idx = ρ.val (r.coefficient o .main idx)

/-- The batch's recipe, read: `hornerSum χ` of the rows' recipes' entries. -/
theorem batchLoop_horner (chi : K) (j : Nat) : ∀ (Qs : List (RFE K)) (R : RF K) (c : K),
    (batchLoop chi (Qs.map RFE.t) (R, c)).1.val j + entK (batchEnt chi (Qs.map RFE.es) c) j =
      R.val j + c * hornerSum chi (Qs.map fun Q => Q.val j)
  | [], R, c => by simp [batchLoop, batchEnt, entK, hornerSum]
  | Q :: Qs, R, c => by
    have ih := batchLoop_horner chi j Qs (R.addForm Q.t c) (c * chi)
    simp only [List.map_cons, batchLoop, batchEnt, entK_append, entK_scale, hornerSum]
    rw [RF.val_addForm] at ih
    have hq : Q.val j = Q.t.val j + entK Q.es j := rfl
    rw [hq]
    linear_combination ih

theorem val_batchRecipeE (chi : K) (Qs : List (RFE K)) (j : Nat) :
    (batchRecipeE chi Qs).val j = hornerSum chi (Qs.map fun Q => Q.val j) := by
  have h := batchLoop_horner chi j Qs {} 1
  rw [RF.val_empty] at h
  show (batchLoop chi (Qs.map RFE.t) ({}, 1)).1.val j + entK (batchEnt chi (Qs.map RFE.es) 1) j = _
  linear_combination h

theorem map_of_forall₂ {α β : Type} {P : α → β → Prop} (f : α → K) (g : β → K)
    (hfg : ∀ a b, P a b → g b = f a) : ∀ {l : List α} {m : List β}, List.Forall₂ P l m →
      l.map f = m.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    rw [List.map_cons, List.map_cons, hfg _ _ h1, map_of_forall₂ f g hfg h2]

/-- **The kept forms of the batch** (by upstream's `combine_kept`): on the main table of a kept
member `o`, the batched row reads as `batchRecipeE χ` of the rows' kept recipes. Every row, quiet
or not; `RowFits` is upstream's (each run's step ≥ 1; `rowFits_form` for `Send.form`'s rows,
`rowFits_of_checked` for open rows). -/
theorem reads_kept_batch {S : Statement} {g : Nat} {input : RunInput} {x : E} {out : GroupRow}
    (h : VerifiableInference.Desc.Own.batch S g input x = some out)
    (hfit : ∀ r ∈ input.rows.toList, RowFits S r) (o : Nat)
    (hk : keptWeight (K := K) input.layout o = 1) (Qs : List (RFE K))
    (hq : List.Forall₂ (KeptR ρ o) input.rows.toList Qs) (idx : Nat) :
    keptSum ρ o idx out.kept.toList = (batchRecipeE (ρ.val x) Qs).val idx := by
  rw [combine_kept ρ S g input x out
    (by rw [VerifiableInference.Desc.Own.batch_agrees]; exact h) hfit o idx hk,
    val_batchRecipeE, map_of_forall₂ _ (fun Q => Q.val idx) (fun r Q h' => h' idx) hq]

theorem keptSum_scale (o idx : Nat) (y : E) : ∀ l : List KeptForm,
    keptSum ρ o idx (l.map fun f => { f with c := f.c.scale y }) = keptSum ρ o idx l * ρ.val y
  | [] => by simp [keptSum]
  | f :: l => by
    have ih := keptSum_scale o idx y l
    unfold keptSum at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih, Form.entry_scale]
    split_ifs <;> ring

/-- **The kept forms after the closing**: scaled by `ε ∏ (1 − γ_t)` (`foldOutput`). -/
theorem reads_kept_close {Qs : List (RFE K)} {row : GroupRow} {o : Nat} (x : E)
    (hR : ∀ idx, keptSum ρ o idx row.kept.toList = (batchRecipeE (ρ.val x) Qs).val idx)
    (S : Statement) (Fs : FoldShape) (fresh : Nat) (eps : E) (gamma : List E) (claim : E)
    (idx : Nat) :
    keptSum ρ o idx (foldOutput S Fs row fresh eps gamma claim).kept.toList =
      (batchRecipeE (ρ.val x) Qs).val idx * (ρ.val eps * (gamma.map fun x => 1 - ρ.val x).prod) := by
  rw [foldOutput_kept, Array.toList_map, keptSum_scale, hR, keptFactor_val]

/-- Where an entry of a row lands on the kept member `o`'s own main table (its own index). -/
def keptLoc (o o' : Nat) (part : Part) (index : Nat) : Option Nat :=
  if o' = o ∧ part = .main then some index else none

/-- **The kept recipe read from any row**: its terms, single entries, runs and forms on `o`'s
main table, unmoved (a kept member's rows are not folded). -/
def keptReadRecipe (o : Nat) (r : Row) (Qf : List (RF K)) : RFE K :=
  ⟨(sumR (r.terms.toList.map fun t =>
      if t.oracle = o ∧ t.part = .main then RF.ofTensor (readT ρ t.v) else {})).plus (sumR Qf),
    r.units.toList.filterMap (fun u =>
      (keptLoc o u.oracle u.part u.index).map fun i => (i, ρ.val u.coeff)) ++
    r.runs.toList.flatMap fun w => (List.range w.coeffs.size).filterMap fun k =>
      (keptLoc o w.oracle w.part (w.first + w.step * k)).map fun i => (i, ρ.val (w.coeffs.get k))⟩

/-- The forms' recipes on `o`: a recipe for the forms on `o`, nothing for the others. -/
def KeptFormsR (o : Nat) (f : MainForm) (Q : RF K) : Prop :=
  (f.oracle = o → Reads ρ Q f.c) ∧ (f.oracle ≠ o → Q = {})

theorem hit_keptLoc (o o' : Nat) (part : Part) (index j : Nat) (v : K) :
    hit (keptLoc o o' part index) j v = if o' = o ∧ part = .main then (if index = j then v else 0)
      else 0 := by
  unfold keptLoc
  by_cases hc : o' = o ∧ part = .main
  · rw [if_pos hc, if_pos hc]; rfl
  · rw [if_neg hc, if_neg hc]; rfl

theorem sumR_terms (o j : Nat) (ts : List Term) (ht : ∀ t ∈ ts, t.oracle = o ∧ t.part = .main →
    t.v.denseVars = []) :
    (sumR (ts.map fun t =>
      if t.oracle = o ∧ t.part = .main then RF.ofTensor (readT ρ t.v) else ({} : RF K))).val j =
      (ts.map fun t => if t.oracle = o ∧ t.part = .main then ρ.val (t.v.entry j) else 0).sum := by
  rw [val_sumR, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t htm => ?_)
  dsimp only [Function.comp_def]
  split_ifs with hc
  · rw [RF.val_ofTensor]
    exact readsT_read ρ t.v (ht t htm hc) j
  · exact RF.val_empty j

theorem sumR_forms (o j : Nat) : ∀ {fs : List MainForm} {Qf : List (RF K)},
    List.Forall₂ (KeptFormsR ρ o) fs Qf →
    (sumR Qf).val j = (fs.map fun f => if f.oracle = o ∧ Part.main = .main then
      ρ.val (f.c.entry j) else 0).sum
  | [], [], _ => by simp [sumR, RF.val_empty]
  | f :: fs, Q :: Qf, h => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall₂_cons.1 h
    rw [sumR, RF.val_plus, sumR_forms o j h3, List.map_cons, List.sum_cons]
    by_cases hc : f.oracle = o
    · rw [if_pos ⟨hc, rfl⟩, h1 hc j]
      ring
    · rw [if_neg (fun x => hc x.1), h2 hc, RF.val_empty]
      ring

/-- **`keptR_read`**: every row has its kept recipe read from itself (no quiet place asked for):
terms on `o` without a written-out factor, runs with step ≥ 1, forms on `o` with recipes. -/
theorem keptR_read {o : Nat} {r : Row} {Qf : List (RF K)}
    (ht : ∀ t ∈ r.terms.toList, t.oracle = o ∧ t.part = .main → t.v.denseVars = [])
    (hw : ∀ w ∈ r.runs.toList, 0 < w.step) (hf : List.Forall₂ (KeptFormsR ρ o) r.forms.toList Qf) :
    KeptR ρ o r (keptReadRecipe ρ o r Qf) := by
  intro idx
  rw [Row.coefficient_val]
  unfold keptReadRecipe RFE.val
  dsimp only
  rw [RF.val_plus, sumR_terms ρ o idx _ ht, sumR_forms ρ o idx hf, entK_append, entK_filterMap,
    entK_flatMap]
  have hu : (r.units.toList.map fun u => hit (keptLoc o u.oracle u.part u.index) idx
      (ρ.val u.coeff)) = r.units.toList.map fun u => if u.oracle = o ∧ u.part = .main then
        (if u.index = idx then ρ.val u.coeff else 0) else 0 :=
    List.map_congr_left fun u _ => hit_keptLoc o _ _ _ _ _
  have hr : (r.runs.toList.map fun w => entK ((List.range w.coeffs.size).filterMap fun k =>
      (keptLoc o w.oracle w.part (w.first + w.step * k)).map fun i =>
        (i, ρ.val (w.coeffs.get k))) idx) =
      r.runs.toList.map fun w => if w.oracle = o ∧ w.part = .main then w.val ρ idx else 0 := by
    refine List.map_congr_left fun w hwm => ?_
    rw [entK_filterMap]
    by_cases hc : w.oracle = o ∧ w.part = .main
    · rw [if_pos hc, ← Run.sum_val ρ w (hw w hwm) idx]
      exact congrArg List.sum (List.map_congr_left fun k _ => by rw [hit_keptLoc, if_pos hc])
    · rw [if_neg hc]
      simp [hit_keptLoc, hc]
  rw [hu, hr]
  ring

/-! ### Runs whose coefficients are history leaves (K2's carried row: `old.d[0]`) -/

/-- The run coefficients of row `r` read as `leaf`. For K2's carried row (`swCarried`, its runs
built by `switchAddRestE` from `old.d[0]`; every request target is on a main table,
`K10Seq.swRows_req_maskFree`), `leaf` is read from the carried blob (`MaskCarry.d0Bytes`): a
history input of the recipe. This file does not prove that tie (named hypothesis). -/
def RunsFrom (r : Row) (leaf : Run → Nat → K) : Prop :=
  ∀ w ∈ r.runs.toList, ∀ k < w.coeffs.size, ρ.val (w.coeffs.get k) = leaf w k

theorem flatMap_congr' {α β : Type} (f g : α → List β) : ∀ l : List α,
    (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_congr' f g l fun b hb => h b (by simp [hb])]

theorem filterMap_congr' {α β : Type} (f g : α → Option β) : ∀ l : List α,
    (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
      filterMap_congr' f g l fun b hb => h b (by simp [hb])]

/-- Run entries with the coefficients taken from `leaf`, at the places `loc`. -/
def runsLeafE (loc : Run → Nat → Option Nat) (leaf : Run → Nat → K) (ws : List Run) :
    List (Nat × K) :=
  ws.flatMap fun w => (List.range w.coeffs.size).filterMap fun k =>
    (loc w k).map fun i => (i, leaf w k)

theorem runsLeafE_read {r : Row} {leaf : Run → Nat → K} (loc : Run → Nat → Option Nat)
    (h : RunsFrom ρ r leaf) :
    runsLeafE loc leaf r.runs.toList = r.runs.toList.flatMap fun w =>
      (List.range w.coeffs.size).filterMap fun k =>
        (loc w k).map fun i => (i, ρ.val (w.coeffs.get k)) := by
  unfold runsLeafE
  exact flatMap_congr' _ _ _ fun w hw => filterMap_congr' _ _ _ fun k hk => by
    rw [h w hw k (List.mem_range.1 hk)]

/-- **The recipe of `c` with the runs' coefficients as leaves.** -/
def leafRecipe (S : Statement) (L : GroupLayout) (r : Row) (Qf : List (RF K))
    (leaf : Run → Nat → K) : RFE K :=
  ⟨(readRecipe ρ S L r Qf).t,
    r.units.toList.filterMap (fun u =>
      (loudAt S L u.oracle u.part u.index).map fun i => (i, ρ.val u.coeff)) ++
    runsLeafE (fun w k => loudAt S L w.oracle w.part (w.first + w.step * k)) leaf r.runs.toList⟩

theorem rowR_leaf {S : Statement} {L : GroupLayout} {n : Nat} {r : Row} {Qf : List (RF K)}
    {leaf : Run → Nat → K} (ht : TermsFit S L n r)
    (hf : List.Forall₂ (FormR ρ S L n) r.forms.toList Qf) (h : RunsFrom ρ r leaf) :
    RowR ρ S L n r (leafRecipe ρ S L r Qf leaf) := by
  have e : leafRecipe ρ S L r Qf leaf = readRecipe ρ S L r Qf := by
    unfold leafRecipe
    rw [runsLeafE_read ρ _ h]
    rfl
  rw [e]
  exact rowR_read ρ ht hf

/-- **The kept recipe with the runs' coefficients as leaves.** -/
def keptLeafRecipe (o : Nat) (r : Row) (Qf : List (RF K)) (leaf : Run → Nat → K) : RFE K :=
  ⟨(keptReadRecipe ρ o r Qf).t,
    r.units.toList.filterMap (fun u =>
      (keptLoc o u.oracle u.part u.index).map fun i => (i, ρ.val u.coeff)) ++
    runsLeafE (fun w k => keptLoc o w.oracle w.part (w.first + w.step * k)) leaf r.runs.toList⟩

theorem keptR_leaf {o : Nat} {r : Row} {Qf : List (RF K)} {leaf : Run → Nat → K}
    (ht : ∀ t ∈ r.terms.toList, t.oracle = o ∧ t.part = .main → t.v.denseVars = [])
    (hw : ∀ w ∈ r.runs.toList, 0 < w.step) (hf : List.Forall₂ (KeptFormsR ρ o) r.forms.toList Qf)
    (h : RunsFrom ρ r leaf) : KeptR ρ o r (keptLeafRecipe ρ o r Qf leaf) := by
  have e : keptLeafRecipe ρ o r Qf leaf = keptReadRecipe ρ o r Qf := by
    unfold keptLeafRecipe
    rw [runsLeafE_read ρ _ h]
    rfl
  rw [e]
  exact keptR_read ρ ht hw hf

/-- **The kept recipe of a sample row** (`Send.form` on the kept member `o`): the main eq term's
recipe unmoved and the pad entries on the main table, from the read seed. -/
def sampleKeptRecipe (codes : Codes) (s : OracleShape) (o : Nat) (z : List K) (beta : K)
    (answer : Nat) (places : List PadPlace) : RFE K :=
  ⟨if (Send.cube codes s).hasMain then RF.ofTensor (onMainK z (Send.cube codes s)) else {},
    places.filterMap fun p =>
      (keptLoc o o p.part p.index).map fun i => (i, padK ρ z beta (Send.cube codes s) answer p)⟩

theorem sampleRow_keptR {codes : Codes} {s : OracleShape} {o : Nat} {seed : SampleSeed}
    {answer : Nat} {row : Row} (h : Send.form codes s o seed answer = some row) :
    ∃ places, Send.pad codes s = some places ∧
      KeptR ρ o row (sampleKeptRecipe ρ codes s o (seed.z.map ρ.val) (ρ.val seed.beta) answer
        places) := by
  obtain ⟨places, hp, rfl⟩ := form_eq h
  refine ⟨places, hp, fun idx => ?_⟩
  obtain ⟨ht, hu, hr, hf⟩ := sampleRowE_parts codes s o seed answer places
  rw [Row.coefficient_val, ht, hu, hr, hf]
  unfold sampleKeptRecipe RFE.val
  dsimp only
  rw [entK_filterMap]
  have hpads : (places.map fun p => hit (keptLoc o o p.part p.index) idx
      (padK ρ (seed.z.map ρ.val) (ρ.val seed.beta) (Send.cube codes s) answer p)) =
      ((places.map fun p => (⟨o, p.part, p.index, padE codes s seed answer p⟩ : Single)).map
        fun u => if u.oracle = o ∧ u.part = .main then
          (if u.index = idx then ρ.val u.coeff else 0) else 0) := by
    rw [List.map_map]
    exact List.map_congr_left fun p _ => by
      rw [hit_keptLoc, padK_read]; rfl
  rw [hpads]
  have hm := readsT_onMain ρ codes s seed idx
  cases (Send.cube codes s).hasMain <;> cases (Send.cube codes s).hasMask <;>
    simp [RF.val_ofTensor, RF.val_empty, hm]

end Kept

/-! ## 6. `NonQuietRecipe`: the statement K12-6d cites -/

section Cite

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- **`NonQuietRecipe`** (FV-1b, cited by Prox's K12-6d). For any rows that feed `Own.batch`
(quiet or not), given
- for `c`: a recipe per row (`RowR`: terms quiet or with a tensor recipe, forms with FV-1 recipes,
  single entries and runs at any place with an entry recipe), and
- for each kept member `o`: a recipe per row on `o`'s main table (`KeptR`), and upstream's
  `RowFits` (runs' steps ≥ 1),
the batched row's `c` reads as `batchRecipeE χ` of the `c` recipes and has the shape `Plain n`;
the closing's new `c` reads as `closeRecipeE` of the read closing (χ, ε, γ); and on each kept
member the batched row's kept form reads as `batchRecipeE χ` of its kept recipes, and after the
closing as that times `ε ∏ (1 − γ_t)`. Recipes for every row: `rowR_read`/`keptR_read` (read from
the row), `rowR_leaf`/`keptR_leaf` (runs' coefficients as history leaves, `RunsFrom`: K2's
carried row and `old.d[0]`), `sampleRow_R`/`sampleRow_R_kept`/`sampleRow_keptR` (`Send.form`, from the seed),
`rowR_of_quiet` (FV-1's quiet rows). -/
theorem NonQuietRecipe {S : Statement} {g : Nat} {input : RunInput} {x : E} {out : GroupRow}
    {n : Nat} (Rs : List (RFE K))
    (h : VerifiableInference.Desc.Own.batch S g input x = some out)
    (hr : List.Forall₂ (RowR ρ S input.layout n) input.rows.toList Rs)
    (hfit : ∀ r ∈ input.rows.toList, RowFits S r) (Ks : Nat → List (RFE K))
    (hk : ∀ o, keptWeight (K := K) input.layout o = 1 →
      List.Forall₂ (KeptR ρ o) input.rows.toList (Ks o))
    (Fs : FoldShape) (fresh : Nat) (eps : E) (gamma : List E) (claim : E)
    (hg : gamma.length ≤ n) :
    ReadsE ρ (batchRecipeE (ρ.val x) Rs) out.c ∧ Plain out.c n ∧
      ReadsE ρ (closeRecipeE (Closing.read ρ x eps gamma) Rs)
        (foldOutput S Fs out fresh eps gamma claim).c ∧
      ∀ o, keptWeight (K := K) input.layout o = 1 → ∀ idx,
        keptSum ρ o idx out.kept.toList = (batchRecipeE (ρ.val x) (Ks o)).val idx ∧
        keptSum ρ o idx (foldOutput S Fs out fresh eps gamma claim).kept.toList =
          (batchRecipeE (ρ.val x) (Ks o)).val idx *
            (ρ.val eps * (gamma.map fun x => 1 - ρ.val x).prod) := by
  obtain ⟨r1, r2⟩ := reads_batch' ρ Rs h hr
  refine ⟨r1, r2, reads_closeE ρ x r1 r2 (forall₂_vars ρ hr) S Fs fresh eps gamma claim hg,
    fun o ho idx => ⟨reads_kept_batch ρ h hfit o ho (Ks o) (hk o ho) idx, ?_⟩⟩
  exact reads_kept_close ρ x (reads_kept_batch ρ h hfit o ho (Ks o) (hk o ho)) S Fs fresh eps
    gamma claim idx

end Cite

end FlashVerify.Lane.Batch.FormRecipeEq
