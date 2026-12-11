import FlashVerify.Serial.ValueLaw
import FlashVerify.Lane.Batch.FormRecipeEq

/-!
# Batch's `recipeV` for the value law (value law r2 §2, `docs/lane-notes/value-law-r2.md`)

The value law (`Serial/ValueLaw.lean`, 4.4's) takes the value operations (`ValOps`) and the
recipe parts (`Parts`) as parameters. This file gives Batch's.

**Section 1, the value operations** (`opsOf ρ`, one per reading `ρ : Reading K`): a value is the
entry function `Nat → K` of a form read under `ρ` (`formVal`). `lowV` is `Form.fixLow_val`'s right
side (`lowSum ρ γ p v · ρ ε`), `scaleV x v = v · ρ x` (`Form.entry_scale`), `foldKeptFactor` is
upstream's (`foldOutput`'s kept factor), `deltaV d = formVal ρ d.toForm`.

**Section 2, `recipeV`.** The χ-batch (`hornerSum` at `ρ χ`, upstream's batch order: row `i` at
weight `χ^i`) of one summand per row of link `n`'s group in `beginRun`'s order (`RecSrc`, from the
plan, `SrcVals.layout`). A summand is the row's recipe part only, main value and one value per kept
index: the carried row through the switch (`switchLift`/`switchAddKept`), old samples, generator
rows at `l.pos`, sample rows at `l.seeds`, public rows; a door row's recipe part is zero. The door
rows' forms, the carried row's `d[0]` runs and prover units are not summands: they are the rows'
non-recipe parts and enter the carried value only through `deltaV l.delta`. The per-source values
are parameters (`SrcVals`): the switch and the sample/generator cases are Enc-SW's (`switchV`,
`oldSampleV`, `genV`, `sampleV`), the public rows' values are plan data (`pubV`). They see the blobs
before `n` only (`pastOf`), so **`recipeV_local`** (`Parts.RecipeLocal`) holds by construction.

**Section 3, the tie to upstream's closing** (`Own.batch`, then `foldOutput`), at the blob's coins
(`x = l.chi`, `ε = l.eps`, `γ = l.gamma`):
- `horner_split`, **`batch_split_val`**: if each input row's recipe (`RowR`, FV-1b) reads as its
  summand plus a non-recipe part `d_i`, the batched row's `c` reads as `recipeV`'s main value plus
  the door form `D` (`D` reads as the `χ`-batch of the `d_i`): Batch's `CSplit` by value.
  **`batch_split_kept`**: the same for kept index `k` (`KeptR`, upstream's `combine_kept`), when the
  batched row's kept form `k` is the only one of its oracle.
- **`close_val_of_split`**, **`close_kept_of_split`**: from the split, `DeltaSpec`/`DeltaKeptSpec` by
  value and `l.delta = δ.raw` / `l.deltaKept.lookup k = δ.kept[k]?`, the closing's new `c` and kept
  form `k` read as `carriedOf … (n + 1)` (what `carriedOf_close` unfolds to).
- **`recipeV_close_val`**, **`recipeV_close_val_kept`**: both steps together, from the rows.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.RecipeV

open OnBytes
open OnBytes.Model (Reading)
open FlashVerify.Serial.ValueLaw
open FlashVerify.Lane.Batch.FormRecipe (Plain foldOutput_kept)
open FlashVerify.Lane.Batch.FormRecipeEq (RFE RowR KeptR reads_batch' reads_kept_batch
  val_batchRecipeE)
open FlashVerify.Lane.Batch.K10Delta (DeltaRaw DeltaI DeltaSpec DeltaKeptSpec FixOk
  forall₂_get?_right)

/-! ## 1. The value operations -/

section Ops

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- A form's values: its entries read under `ρ`. -/
def formVal (c : Form) : Nat → K := fun j => ρ.val (c.entry j)

/-- `Form.fixLow_val`'s right side: the fold at `γ` with factor `ε`, by value. -/
def lowVal (g : List E) (eps : E) (v : Nat → K) : Nat → K := fun p => lowSum ρ g p v * ρ.val eps

/-- **Batch's value operations** under the reading `ρ`. -/
def opsOf : ValOps where
  V := Nat → K
  zero := fun _ => 0
  add := fun a b j => a j + b j
  lowV := lowVal ρ
  scaleV := fun x v j => v j * ρ.val x
  foldKeptFactor := foldKeptFactor
  deltaV := fun d => formVal ρ d.toForm

theorem lowV_formVal (c : Form) (g : List E) (eps : E) (hc : FixOk g c) :
    (opsOf ρ).lowV g eps (formVal ρ c) = formVal ρ (c.fixLow g eps) := by
  funext p
  exact (Form.fixLow_val ρ c g eps hc p).symm

end Ops

/-! ## 2. `recipeV` -/

/-- **Where a summand of link `n`'s batch comes from** (one per row of the group, `beginRun`'s
order; the plan's `SrcVals.layout`). -/
inductive RecSrc
  /-- the carried row, through the switch (`switchLift`/`switchAddKept`) -/
  | carried
  /-- sample row `r` of oracle `o`, sampled at an earlier link -/
  | oldSample (o r : Nat)
  /-- generator row `r` of group `g`, at the blob's positions `l.pos` -/
  | gen (g r : Nat)
  /-- sample row `r` of oracle `o`, at the blob's seeds `l.seeds` -/
  | sample (o r : Nat)
  /-- a row with public terms/units only (plan data) -/
  | pub (i : Nat)
  /-- a door row: no recipe part (its form enters through `deltaV l.delta`) -/
  | door
  deriving DecidableEq, Repr

/-- The blobs before link `n` (what `recipeV` may read). -/
def pastOf {NL : Nat} {StageH : Type} (h : Hist NL StageH) (n : Nat) : Nat → Option LinkH :=
  fun m => if m < n then h.closedAt m else none

/-- **The per-source summand values** (parameters; owners in brackets). A summand is a main value
and one value per kept index (`V × (Nat → V)`, `V = Nat → K`), the row's recipe part only.
`past` is `pastOf h n`. -/
structure SrcVals (Pl : Type) (K : Type) where
  /-- link `n`'s group rows in `beginRun`'s order [plan; Enc-SW/Batch] -/
  layout : Pl → Nat → List RecSrc
  /-- the carried row's recipe part from the carried value, through the switch [Enc-SW] -/
  switchV : Pl → (Nat → Option LinkH) → Nat → LinkH → (Nat → K) × (Nat → Nat → K) →
    (Nat → K) × (Nat → Nat → K)
  /-- an old sample row [Enc-SW, `sampleRowV`'s value] -/
  oldSampleV : Pl → (Nat → Option LinkH) → Nat → Nat → Nat → (Nat → K) × (Nat → Nat → K)
  /-- a generator row at `l.pos` [Enc-SW, `openRowV`'s value] -/
  genV : Pl → (Nat → Option LinkH) → Nat → LinkH → Nat → Nat → (Nat → K) × (Nat → Nat → K)
  /-- a sample row at `l.seeds` [Enc-SW; FV-1b's `sampleRecipe`] -/
  sampleV : Pl → (Nat → Option LinkH) → Nat → LinkH → Nat → Nat → (Nat → K) × (Nat → Nat → K)
  /-- a public row [plan] -/
  pubV : Pl → Nat → Nat → (Nat → K) × (Nat → Nat → K)

section Recipe

variable {K : Type} [CommRing K] (ρ : Reading K)
variable {Pl : Type} {NL : Nat} {StageH : Type}

/-- One summand's value. -/
def SrcVals.srcV (A : SrcVals Pl K) (pl : Pl) (past : Nat → Option LinkH) (n : Nat) (l : LinkH)
    (c : (Nat → K) × (Nat → Nat → K)) : RecSrc → (Nat → K) × (Nat → Nat → K)
  | .carried => A.switchV pl past n l c
  | .oldSample o r => A.oldSampleV pl past n o r
  | .gen g r => A.genV pl past n l g r
  | .sample o r => A.sampleV pl past n l o r
  | .pub i => A.pubV pl n i
  | .door => (fun _ => 0, fun _ _ => 0)

/-- Link `n`'s summands, in `beginRun`'s order. -/
def summands (A : SrcVals Pl K) (pl : Pl) (h : Hist NL StageH) (n : Nat) (l : LinkH)
    (c : (Nat → K) × (Nat → Nat → K)) : List ((Nat → K) × (Nat → Nat → K)) :=
  (A.layout pl n).map (A.srcV pl (pastOf h n) n l c)

/-- **The χ-batch** of summands (upstream's batch: row `i` at `χ^i`). -/
def batchV (chi : K) (ss : List ((Nat → K) × (Nat → Nat → K))) : (Nat → K) × (Nat → Nat → K) :=
  (fun j => hornerSum chi (ss.map fun s => s.1 j), fun k j => hornerSum chi (ss.map fun s => s.2 k j))

/-- **Batch's `recipeV`**: the χ-batch of link `n`'s summands at the blob's `χ`. -/
def recipeV (A : SrcVals Pl K) (pl : Pl) (h : Hist NL StageH) (n : Nat) (l : LinkH)
    (c : (opsOf ρ).V × (Nat → (opsOf ρ).V)) : (opsOf ρ).V × (Nat → (opsOf ρ).V) :=
  batchV (ρ.val l.chi) (summands A pl h n l c)

/-- **Batch's `Parts`**, with Enc-SW's `openRowV`/`sampleRowV` as parameters. -/
def partsOf (A : SrcVals Pl K) (openRowV sampleRowV : Pl → Hist NL StageH → Nat → Nat → Nat → Nat → K) :
    Parts Pl NL StageH (opsOf ρ) :=
  ⟨recipeV ρ A, openRowV, sampleRowV⟩

theorem pastOf_congr {h h' : Hist NL StageH} {n : Nat}
    (he : ∀ m, m < n → h.closedAt m = h'.closedAt m) : pastOf h n = pastOf h' n := by
  funext m
  unfold pastOf
  split
  · exact he m (by assumption)
  · rfl

/-- **`recipeV_local`**: Batch's `recipeV` reads only the blobs before its link. -/
theorem recipeV_local (A : SrcVals Pl K)
    (openRowV sampleRowV : Pl → Hist NL StageH → Nat → Nat → Nat → Nat → K) :
    (partsOf ρ A openRowV sampleRowV).RecipeLocal := by
  intro pl h h' n l c he
  show batchV _ ((A.layout pl n).map (A.srcV pl (pastOf h n) n l c)) =
    batchV _ ((A.layout pl n).map (A.srcV pl (pastOf h' n) n l c))
  rw [pastOf_congr he]

end Recipe

/-! ## 3. The tie to upstream's closing -/

section Tie

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- `hornerSum` splits along a row-wise sum. -/
theorem horner_split (y : K) {α : Type} (a : α → K) : ∀ (Rs : List (Nat → K)) (ss : List α)
    (ds : List K), ss.length = ds.length →
    List.Forall₂ (fun (r : Nat → K) (sd : α × K) => r 0 = a sd.1 + sd.2) Rs (ss.zip ds) →
    hornerSum y (Rs.map fun r => r 0) = hornerSum y (ss.map a) + hornerSum y ds
  | [], [], [], _, _ => by simp [hornerSum]
  | r :: Rs, s :: ss, d :: ds, hl, h => by
    simp only [List.zip_cons_cons] at h
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    have ih := horner_split y a Rs ss ds (by simpa using hl) h2
    simp only [List.map_cons, hornerSum]
    rw [ih, h1]
    ring
  | [], s :: ss, d :: ds, _, h => by simp at h
  | r :: Rs, [], [], _, h => by simp at h
  | _, [], _ :: _, hl, _ => by simp at hl
  | _, _ :: _, [], hl, _ => by simp at hl

/-- `horner_split` at one index `j`. -/
theorem horner_split_at (y : K) {α : Type} (a : α → Nat → K) (j : Nat) (Qs : List (RFE K))
    (ss : List α) (ds : List (Nat → K)) (hl : ss.length = ds.length)
    (h : List.Forall₂ (fun (Q : RFE K) (sd : α × (Nat → K)) => ∀ j, Q.val j = a sd.1 j + sd.2 j)
      Qs (ss.zip ds)) :
    hornerSum y (Qs.map fun Q => Q.val j) =
      hornerSum y (ss.map fun s => a s j) + hornerSum y (ds.map fun d => d j) := by
  have h' : List.Forall₂ (fun (r : Nat → K) (sd : α × K) => r 0 = (fun s => a s j) sd.1 + sd.2)
      (Qs.map fun Q _ => Q.val j) (ss.zip (ds.map fun d => d j)) := by
    rw [List.zip_map_right, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.imp fun Q sd hq => hq j
  have := horner_split y (fun s => a s j) (Qs.map fun Q _ => Q.val j) ss (ds.map fun d => d j)
    (by rw [List.length_map]; exact hl) h'
  simpa [List.map_map] using this

theorem keptSum_zero (o j : Nat) (l : List KeptForm) (h : ∀ f ∈ l, f.oracle ≠ o) :
    keptSum ρ o j l = 0 := by
  unfold keptSum
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  rw [if_neg (h f hf)]

theorem keptSum_only_list (o j : Nat) : ∀ (l : List KeptForm) (k : Nat) (f : KeptForm),
    l[k]? = some f → f.oracle = o →
    (∀ i (f' : KeptForm), l[i]? = some f' → f'.oracle = o → i = k) →
    keptSum ρ o j l = ρ.val (f.c.entry j)
  | [], _, _, hf, _, _ => by simp at hf
  | a :: l, 0, f, hf, ho, hu => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
    subst hf
    have hz : keptSum ρ o j l = 0 := keptSum_zero ρ o j l fun f' hf' ho' => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf'
      have := hu (i + 1) f' (by simpa using hi) ho'
      omega
    have e : keptSum ρ o j (a :: l) = (if a.oracle = o then ρ.val (a.c.entry j) else 0) +
        keptSum ρ o j l := by simp [keptSum]
    rw [e, hz, if_pos ho, add_zero]
  | a :: l, k + 1, f, hf, ho, hu => by
    have ha : a.oracle ≠ o := fun e => by have := hu 0 a (by simp) e; omega
    have e : keptSum ρ o j (a :: l) = (if a.oracle = o then ρ.val (a.c.entry j) else 0) +
        keptSum ρ o j l := by simp [keptSum]
    rw [e, if_neg ha, zero_add]
    exact keptSum_only_list o j l k f (by simpa using hf) ho fun i f' hi ho' => by
      have := hu (i + 1) f' (by simpa using hi) ho'
      omega

/-- The kept sum of oracle `o` is form `k`'s entry when `k` is the only kept form of `o`. -/
theorem keptSum_only {kept : Array KeptForm} {k : Nat} {f : KeptForm} (hf : kept[k]? = some f)
    (honly : ∀ i (f' : KeptForm), kept[i]? = some f' → f'.oracle = f.oracle → i = k) (j : Nat) :
    keptSum ρ f.oracle j kept.toList = ρ.val (f.c.entry j) :=
  keptSum_only_list ρ f.oracle j kept.toList k f (by simpa using hf) rfl
    fun i f' hi ho => honly i f' (by simpa using hi) ho

variable {Pl : Type} {NL : Nat} {StageH : Type}

/-- **`batch_split_val`** (Batch's `CSplit` by value): under `Own.batch` at `x = l.chi`, if each
input row's recipe (`RowR`) reads as its summand's main value plus a non-recipe part `d_i`, and the
door form `D` reads as the `χ`-batch of the `d_i`, the batched row's `c` reads as `recipeV`'s main
value plus `D`. Also its shape (`Plain`). -/
theorem batch_split_val (A : SrcVals Pl K) (pl : Pl) (h : Hist NL StageH) (n : Nat) (l : LinkH)
    (c : (Nat → K) × (Nat → Nat → K)) {S : Statement} {g : Nat} {input : RunInput} {out : GroupRow}
    {nv : Nat} (hb : VerifiableInference.Desc.Own.batch S g input l.chi = some out)
    (Rs : List (RFE K)) (hr : List.Forall₂ (RowR ρ S input.layout nv) input.rows.toList Rs)
    (ds : List (Nat → K)) (hl : (summands A pl h n l c).length = ds.length)
    (hsplit : List.Forall₂ (fun (Q : RFE K) (sd : ((Nat → K) × (Nat → Nat → K)) × (Nat → K)) =>
      ∀ j, Q.val j = sd.1.1 j + sd.2 j) Rs ((summands A pl h n l c).zip ds))
    (D : Form) (hD : ∀ j, ρ.val (D.entry j) = hornerSum (ρ.val l.chi) (ds.map fun d => d j)) :
    (∀ j, ρ.val (out.c.entry j) = (recipeV ρ A pl h n l c).1 j + ρ.val (D.entry j)) ∧
      Plain out.c nv := by
  obtain ⟨r1, r2⟩ := reads_batch' ρ Rs hb hr
  refine ⟨fun j => ?_, r2⟩
  rw [← r1 j, val_batchRecipeE, horner_split_at (ρ.val l.chi) (fun s => s.1) j Rs _ ds hl hsplit,
    hD j]
  rfl

/-- **`batch_split_kept`**: the same for kept index `k`: the batched row's kept form `k` (oracle
`o`, the only kept form of `o`), when each row's recipe on `o`'s main table (`KeptR`) reads as its
summand's kept-`k` value plus `d_i`. -/
theorem batch_split_kept (A : SrcVals Pl K) (pl : Pl) (h : Hist NL StageH) (n : Nat) (l : LinkH)
    (c : (Nat → K) × (Nat → Nat → K)) {S : Statement} {g : Nat} {input : RunInput} {out : GroupRow}
    (hb : VerifiableInference.Desc.Own.batch S g input l.chi = some out)
    (hfit : ∀ r ∈ input.rows.toList, RowFits S r) (k : Nat) (f : KeptForm)
    (hf : out.kept[k]? = some f) (honly : ∀ i (f' : KeptForm), out.kept[i]? = some f' →
      f'.oracle = f.oracle → i = k)
    (hk : keptWeight (K := K) input.layout f.oracle = 1)
    (Qs : List (RFE K)) (hq : List.Forall₂ (KeptR ρ f.oracle) input.rows.toList Qs)
    (ds : List (Nat → K)) (hl : (summands A pl h n l c).length = ds.length)
    (hsplit : List.Forall₂ (fun (Q : RFE K) (sd : ((Nat → K) × (Nat → Nat → K)) × (Nat → K)) =>
      ∀ j, Q.val j = sd.1.2 k j + sd.2 j) Qs ((summands A pl h n l c).zip ds))
    (D : Form) (hD : ∀ j, ρ.val (D.entry j) = hornerSum (ρ.val l.chi) (ds.map fun d => d j)) :
    ∀ j, ρ.val (f.c.entry j) = (recipeV ρ A pl h n l c).2 k j + ρ.val (D.entry j) := by
  intro j
  have hs := reads_kept_batch ρ hb hfit f.oracle hk Qs hq j
  rw [val_batchRecipeE, horner_split_at (ρ.val l.chi) (fun s => s.2 k) j Qs _ ds hl hsplit,
    ← hD j] at hs
  rw [← keptSum_only ρ hf honly j]
  exact hs

/-- **The carried row after closing `n`, for Batch's parts** (`carriedOf_close` unfolded to values). -/
theorem carriedOf_close_val (A : SrcVals Pl K)
    (oR sR : Pl → Hist NL StageH → Nat → Nat → Nat → Nat → K) (pl : Pl) (h : Hist NL StageH)
    (n : Fin NL) (l : LinkH) :
    (carriedOf (partsOf ρ A oR sR) pl (h.close n l) (n.val + 1)).1 = (fun p =>
      lowSum ρ l.gamma p (recipeV ρ A pl (h.close n l) n l
        (carriedOf (partsOf ρ A oR sR) pl (h.close n l) n)).1 * ρ.val l.eps +
        ρ.val (l.delta.toForm.entry p)) ∧
    ∀ k, (carriedOf (partsOf ρ A oR sR) pl (h.close n l) (n.val + 1)).2 k = (fun p =>
      (recipeV ρ A pl (h.close n l) n l (carriedOf (partsOf ρ A oR sR) pl (h.close n l) n)).2 k p *
        ρ.val (foldKeptFactor l.eps l.gamma) + deltaKeptV (opsOf ρ) l k p) := by
  rw [carriedOf_close]
  exact ⟨rfl, fun _ => rfl⟩

/-- **`close_val_of_split`**: if the batched row's `c` reads as `recipeV`'s main value (at the
closed hist) plus the door form `D`, and `l.delta` is a Δ meeting `DeltaSpec` for `D` at the blob's
`γ`/`ε`, the closing's new `c` reads as `carriedOf … (n + 1)`'s main value. -/
theorem close_val_of_split (A : SrcVals Pl K)
    (oR sR : Pl → Hist NL StageH → Nat → Nat → Nat → Nat → K) (pl : Pl) (h : Hist NL StageH)
    (n : Fin NL) (l : LinkH) (S : Statement) (Fs : FoldShape) (fresh : Nat) (claim : E)
    (out : GroupRow) (D : Form) (hc : FixOk l.gamma out.c) (hDok : FixOk l.gamma D)
    (hsplit : ∀ j, ρ.val (out.c.entry j) = (recipeV ρ A pl (h.close n l) n l
      (carriedOf (partsOf ρ A oR sR) pl (h.close n l) n)).1 j + ρ.val (D.entry j))
    (δ : DeltaI) (hδ : DeltaSpec δ D l.gamma l.eps) (hld : l.delta = δ.raw) (p : Nat) :
    ρ.val ((foldOutput S Fs out fresh l.eps l.gamma claim).c.entry p) =
      (carriedOf (partsOf ρ A oR sR) pl (h.close n l) (n.val + 1)).1 p := by
  rw [(carriedOf_close_val ρ A oR sR pl h n l).1, hld]
  have e1 : ρ.val ((foldOutput S Fs out fresh l.eps l.gamma claim).c.entry p) =
      lowSum ρ l.gamma p (fun j => ρ.val (out.c.entry j)) * ρ.val l.eps :=
    Form.fixLow_val ρ out.c l.gamma l.eps hc p
  rw [e1, funext hsplit, lowSum_add, add_mul, ← Form.fixLow_val ρ D l.gamma l.eps hDok p,
    ← hδ K ρ p]

/-- **`close_kept_of_split`**: if the batched row's kept form `k` reads as `recipeV`'s kept-`k`
value plus the kept door form `Dk[k]`, and `l.deltaKept` holds a Δ's kept sections meeting
`DeltaKeptSpec` at the blob's kept factor, the closing's kept form `k` (same oracle) reads as
`carriedOf … (n + 1)`'s kept-`k` value. -/
theorem close_kept_of_split (A : SrcVals Pl K)
    (oR sR : Pl → Hist NL StageH → Nat → Nat → Nat → Nat → K) (pl : Pl) (h : Hist NL StageH)
    (n : Fin NL) (l : LinkH) (S : Statement) (Fs : FoldShape) (fresh : Nat) (claim : E)
    (out : GroupRow) (k : Nat) (f : KeptForm) (hf : out.kept[k]? = some f) (Dk : List Form)
    (Dkk : Form) (hDk : Dk[k]? = some Dkk)
    (hsplit : ∀ j, ρ.val (f.c.entry j) = (recipeV ρ A pl (h.close n l) n l
      (carriedOf (partsOf ρ A oR sR) pl (h.close n l) n)).2 k j + ρ.val (Dkk.entry j))
    (δ : DeltaI) (hδ : DeltaKeptSpec δ Dk (foldKeptFactor l.eps l.gamma))
    (hlk : l.deltaKept.lookup k = δ.kept[k]?) :
    ∃ f', (foldOutput S Fs out fresh l.eps l.gamma claim).kept[k]? = some f' ∧
      f'.oracle = f.oracle ∧ ∀ p, ρ.val (f'.c.entry p) =
        (carriedOf (partsOf ρ A oR sR) pl (h.close n l) (n.val + 1)).2 k p := by
  have hx : (foldOutput S Fs out fresh l.eps l.gamma claim).kept[k]? =
      some { f with c := f.c.scale (foldKeptFactor l.eps l.gamma) } := by
    rw [foldOutput_kept, Array.getElem?_map, hf, Option.map_some]
  obtain ⟨d, hd, hdv⟩ := forall₂_get?_right hδ k hDk
  refine ⟨_, hx, rfl, fun p => ?_⟩
  rw [(carriedOf_close_val ρ A oR sR pl h n l).2 k]
  show ρ.val ((f.c.scale (foldKeptFactor l.eps l.gamma)).entry p) = _ + deltaKeptV (opsOf ρ) l k p
  have e : deltaKeptV (opsOf ρ) l k p = ρ.val (d.toForm.entry p) := by
    unfold deltaKeptV
    rw [hlk, hd]
    rfl
  rw [e, hdv K ρ p, Form.entry_scale ρ, Form.entry_scale ρ, hsplit p]
  ring

/-- **`recipeV_close_val`** (the value tie of the closing of link `n`, main form). Under upstream's
closing at the blob's coins (`Own.batch` at `l.chi`, then `foldOutput` at `l.eps`, `l.gamma`):
(1) the batched row's `c` reads as `recipeV` (at the closed hist and `carriedOf … n`) plus the door
form `D` (the χ-batch upstream computes is `recipeV`'s), and (2) the closing's new `c` reads as
`carriedOf … (n + 1)`'s main value (what `carriedOf_close` unfolds to). Premises: the rows'
recipes (`RowR`), each the row's summand plus a non-recipe part `d_i`; `D` reads as the χ-batch of
the `d_i` and is `FixOk`; Δ meets `DeltaSpec` for `D` and is `l.delta`; `|γ| ≤ nv`. -/
theorem recipeV_close_val (A : SrcVals Pl K)
    (oR sR : Pl → Hist NL StageH → Nat → Nat → Nat → Nat → K) (pl : Pl) (h : Hist NL StageH)
    (n : Fin NL) (l : LinkH) {S : Statement} {g : Nat} {input : RunInput} {out : GroupRow}
    {nv : Nat} (hb : VerifiableInference.Desc.Own.batch S g input l.chi = some out)
    (Rs : List (RFE K)) (hr : List.Forall₂ (RowR ρ S input.layout nv) input.rows.toList Rs)
    (ds : List (Nat → K))
    (hl : (summands A pl (h.close n l) n l
      (carriedOf (partsOf ρ A oR sR) pl (h.close n l) n)).length = ds.length)
    (hsplit : List.Forall₂ (fun (Q : RFE K) (sd : ((Nat → K) × (Nat → Nat → K)) × (Nat → K)) =>
      ∀ j, Q.val j = sd.1.1 j + sd.2 j) Rs ((summands A pl (h.close n l) n l
        (carriedOf (partsOf ρ A oR sR) pl (h.close n l) n)).zip ds))
    (D : Form) (hD : ∀ j, ρ.val (D.entry j) = hornerSum (ρ.val l.chi) (ds.map fun d => d j))
    (hDok : FixOk l.gamma D) (hg : l.gamma.length ≤ nv)
    (δ : DeltaI) (hδ : DeltaSpec δ D l.gamma l.eps) (hld : l.delta = δ.raw)
    (Fs : FoldShape) (fresh : Nat) (claim : E) :
    (∀ j, ρ.val (out.c.entry j) = (recipeV ρ A pl (h.close n l) n l
      (carriedOf (partsOf ρ A oR sR) pl (h.close n l) n)).1 j + ρ.val (D.entry j)) ∧
    ∀ p, ρ.val ((foldOutput S Fs out fresh l.eps l.gamma claim).c.entry p) =
      (carriedOf (partsOf ρ A oR sR) pl (h.close n l) (n.val + 1)).1 p := by
  obtain ⟨s1, s2⟩ := batch_split_val ρ A pl (h.close n l) n l _ hb Rs hr ds hl hsplit D hD
  exact ⟨s1, close_val_of_split ρ A oR sR pl h n l S Fs fresh claim out D (s2.le hg) hDok s1 δ hδ
    hld⟩

/-- **`recipeV_close_val_kept`** (the same for kept form `k`): under the closing at the blob's
coins, the batched row's kept form `k` (the only kept form of its oracle) reads as `recipeV`'s
kept-`k` value plus the kept door form `Dk[k]`, and the closing's kept form `k` (same oracle) reads
as `carriedOf … (n + 1)`'s kept-`k` value. Premises: the rows' recipes on the oracle's main table
(`KeptR`), each the row's kept-`k` summand plus `d_i`; `Dk[k]` reads as the χ-batch of the `d_i`;
`l.deltaKept` holds Δ's kept sections, which meet `DeltaKeptSpec`; upstream's `RowFits`. -/
theorem recipeV_close_val_kept (A : SrcVals Pl K)
    (oR sR : Pl → Hist NL StageH → Nat → Nat → Nat → Nat → K) (pl : Pl) (h : Hist NL StageH)
    (n : Fin NL) (l : LinkH) {S : Statement} {g : Nat} {input : RunInput} {out : GroupRow}
    (hb : VerifiableInference.Desc.Own.batch S g input l.chi = some out)
    (hfit : ∀ r ∈ input.rows.toList, RowFits S r) (k : Nat) (f : KeptForm)
    (hf : out.kept[k]? = some f) (honly : ∀ i (f' : KeptForm), out.kept[i]? = some f' →
      f'.oracle = f.oracle → i = k)
    (hk : keptWeight (K := K) input.layout f.oracle = 1)
    (Qs : List (RFE K)) (hq : List.Forall₂ (KeptR ρ f.oracle) input.rows.toList Qs)
    (ds : List (Nat → K))
    (hl : (summands A pl (h.close n l) n l
      (carriedOf (partsOf ρ A oR sR) pl (h.close n l) n)).length = ds.length)
    (hsplit : List.Forall₂ (fun (Q : RFE K) (sd : ((Nat → K) × (Nat → Nat → K)) × (Nat → K)) =>
      ∀ j, Q.val j = sd.1.2 k j + sd.2 j) Qs ((summands A pl (h.close n l) n l
        (carriedOf (partsOf ρ A oR sR) pl (h.close n l) n)).zip ds))
    (Dk : List Form) (Dkk : Form) (hDk : Dk[k]? = some Dkk)
    (hD : ∀ j, ρ.val (Dkk.entry j) = hornerSum (ρ.val l.chi) (ds.map fun d => d j))
    (δ : DeltaI) (hδ : DeltaKeptSpec δ Dk (foldKeptFactor l.eps l.gamma))
    (hlk : l.deltaKept.lookup k = δ.kept[k]?) (Fs : FoldShape) (fresh : Nat) (claim : E) :
    (∀ j, ρ.val (f.c.entry j) = (recipeV ρ A pl (h.close n l) n l
      (carriedOf (partsOf ρ A oR sR) pl (h.close n l) n)).2 k j + ρ.val (Dkk.entry j)) ∧
    ∃ f', (foldOutput S Fs out fresh l.eps l.gamma claim).kept[k]? = some f' ∧
      f'.oracle = f.oracle ∧ ∀ p, ρ.val (f'.c.entry p) =
        (carriedOf (partsOf ρ A oR sR) pl (h.close n l) (n.val + 1)).2 k p := by
  have s1 := batch_split_kept ρ A pl (h.close n l) n l _ hb hfit k f hf honly hk Qs hq ds hl
    hsplit Dkk hD
  exact ⟨s1, close_kept_of_split ρ A oR sR pl h n l S Fs fresh claim out k f hf Dk Dkk hDk s1 δ
    hδ hlk⟩

end Tie

end FlashVerify.Lane.Batch.RecipeV
