import FlashVerify.Lane.Head.K6Step
import Johnson.Desc.Kinds.Law.SlotsFilled
import Johnson.Desc.Kinds.Law.ReadsAre

/-!
# K6-C2: `FormOK` of K6's 35 forms, split into the index/slot part and the count part

`K6Step.FormOK f` (taken by the `k6_fact_*_ofDec` hooks) is two things:

* the **count part** `FormCounts6 f`: `f.ents.size < P ∧ f.slots.size < P`. No lemma upstream or here
  bounds a form's sizes (the forms' arithmetic `Aff.addMul` adds them; a bound needs a new additive
  size measure). Carried as the named premise `FormCounts6`, label **(c?) unowned, needs additive
  size measure (lead/owner)**.
* the **index/slot part** `FormIdx6 f`: the const and every coefficient canonical, every entry's
  numbers and every slot number below `P`.

`formOK_of_parts` joins them. For the 35 forms (`Head.claims`: norm 29, policy 4, logits 2):

* §2 coefficients: `CoefC` (every entry and slot coefficient canonical) is upstream's `Law.Kept`
  (`kept_coefC`: `Aff.addMul` multiplies the second form's coefficients, `canonE_mulE`), so
  `Law.all35` gives it from the reads' entries and the heard forms.
* §3 the const: not `Kept` (a bare `Aff.ofConst v` keeps `v`), so a pass over the 35 forms' top
  shapes (`top35`): each is an `Aff.addMul` (const `addE …`, canonical) or a sumcheck's `left`
  (`left_const`: `rowForm`, an `addMul`, or `ofConst oneE`) or a heard variable `P[6]`.
* §4 numbers: slots from upstream `SlotsFilled.forms_slotsIn` (in `[F.next, G.next)`); entries'
  numbers a hypothesis here (see §5).
* §5 at the stored seat `seatAt h iU3`: the reads' entries are `Aff.ent iU3 (pos/K) (pos%K)`
  (upstream `ReadsAre.reads_are`), coefficient `oneE`, no slots.
-/

namespace FlashVerify.Lane.Head.K6FormOK

open VerifiableInference.Desc
open VerifiableInference.Desc.Kinds
open VerifiableInference.Desc.Kinds.Head
open VerifiableInference.Desc.Kinds.Head.Law
open FlashVerify.Lane.Batch (canonEnt canonSlot canonE_addE canonE_mulE canonE_oneE canonE_zeroE)
open FlashVerify.Log (canonE)
open OnBytes.Model (Aff Ent)
open FlashVerify.Lane.Head.K6Step (FormOK IdxOK foldl_push_eq)

/-! ## 1. The split -/

/-- **The index/slot part** of `FormOK`: const and coefficients canonical, numbers below `P`. -/
def FormIdx6 (f : Aff) : Prop :=
  canonE f.const ∧ (∀ e ∈ f.ents.toList, canonEnt e) ∧ ∀ q ∈ f.slots.toList, canonSlot q

/-- **The count part** of `FormOK`. Named premise, label **(c?) unowned, needs additive size
measure (lead/owner)**: no lemma bounds `ents.size`/`slots.size` of a form (upstream or here). -/
def FormCounts6 (f : Aff) : Prop :=
  f.ents.size < FlashVerify.Contract.P ∧ f.slots.size < FlashVerify.Contract.P

/-- **`FormOK` from its two parts.** -/
theorem formOK_of_parts {f : Aff} (hc : FormCounts6 f) (hi : FormIdx6 f) : FormOK f :=
  ⟨hc.1, hc.2, hi.1, hi.2.1, hi.2.2⟩

theorem formOK_iff_parts {f : Aff} : FormOK f ↔ FormCounts6 f ∧ FormIdx6 f :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun h => formOK_of_parts h.1 h.2⟩

/-! ## 2. Coefficients: a `Kept` property -/

/-- Every coefficient of a form (entries and slots) canonical. -/
def CoefC (f : Aff) : Prop :=
  (∀ e ∈ f.ents.toList, canonE e.coef) ∧ ∀ q ∈ f.slots.toList, canonE q.2

theorem kept_coefC : Kept CoefC where
  addMul := by
    intro a b k ha _
    obtain ⟨a1, a2⟩ := ha
    unfold Aff.addMul
    simp only [foldl_push_eq]
    refine ⟨fun e he => ?_, fun q hq => ?_⟩
    · simp only [Array.toList_append, Array.toList_map, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨e0, _, rfl⟩
      · exact a1 e he
      · exact canonE_mulE _ _
    · simp only [Array.toList_append, Array.toList_map, List.mem_append, List.mem_map] at hq
      rcases hq with hq | ⟨q0, _, rfl⟩
      · exact a2 q hq
      · exact canonE_mulE _ _
  bare := fun f he hs => ⟨fun e h => by simp [he] at h, fun q h => by simp [hs] at h⟩

/-- An entry: coefficient `oneE`. -/
theorem coefC_ent (t r i : ℕ) : CoefC (Aff.ent t r i) :=
  ⟨fun e he => by simp [Aff.ent] at he; subst he; exact canonE_oneE,
    fun q hq => by simp [Aff.ent] at hq⟩

/-- A slot: coefficient `oneE`, const `zeroE`. -/
theorem coefC_slot (j : ℕ) : CoefC (Aff.slot j) :=
  ⟨fun e he => by simp [Aff.slot] at he,
    fun q hq => by simp [Aff.slot] at hq; subst hq; exact canonE_oneE⟩

/-! ## 3. The const: the 35 forms' top shapes -/

/-- An `addMul`'s const is canonical (`addE`). -/
theorem const_addMul (a b : Aff) (k : OnBytes.E) : canonE (Aff.addMul a b k).const :=
  canonE_addE _ _

theorem const_sub (a b : Form) : canonE (a - b).const := canonE_addE _ _
theorem const_add (a b : Form) : canonE (a + b).const := canonE_addE _ _
theorem const_subE (f : Form) (x : OnBytes.E) :
    canonE (HSub.hSub (α := Form) (β := OnBytes.E) (γ := Form) f x).const := canonE_addE _ _
theorem const_subN (f : Form) (n : ℕ) :
    canonE (HSub.hSub (α := Form) (β := ℕ) (γ := Form) f n).const := canonE_addE _ _
theorem const_addN (f : Form) (n : ℕ) :
    canonE (HAdd.hAdd (α := Form) (β := ℕ) (γ := Form) f n).const := canonE_addE _ _
theorem const_addE (f : Form) (x : OnBytes.E) :
    canonE (HAdd.hAdd (α := Form) (β := OnBytes.E) (γ := Form) f x).const := canonE_addE _ _

/-- A sumcheck's own form has a canonical const: `rowForm` ends in an `addMul`; no sumcheck: `1`. -/
theorem left_const (s : Sum) (S0 : OnBytes.E) : canonE (s.left S0).const := by
  unfold Sum.left
  cases s.psc with
  | none => exact canonE_oneE
  | some h =>
    show canonE (Part.MaskedSum.rowForm h S0 {}).const
    unfold Part.MaskedSum.rowForm
    exact const_addMul _ _ _

section Top
variable [Sizes] [Policy] [Request] [Token] [FinalNorm.In] [In] [Norm.Heard] [FinalNorm.Heard]
  [Heard] [FinalNorm.Reads] [Reads]

theorem norm29_const (hP : ∀ n, canonE (Norm.P.getD n {}).var.const) :
    ∀ f, f ∈ FinalNorm.forms → canonE f.const := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · rcases List.mem_append.mp hf with hf | hf
    · rcases List.mem_append.mp hf with hf | hf
      · rw [squareForms_eq] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact left_const _ _
        · exact const_sub _ _
        · exact const_sub _ _
      · rw [productForms_eq] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
        · exact const_sub _ _
        · exact left_const _ _
        · exact const_sub _ _
        · exact const_sub _ _
        · exact const_sub _ _
        · exact const_sub _ _
    · rw [rowForms_eq, List.mem_append] at hf
      rcases hf with hf | hf
      · rw [OnBytes.Desc.First.P6.carries_eq] at hf
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf
        exact const_sub _ _
      · rw [OnBytes.Desc.First.P6.lines, OnBytes.Desc.First.P6.root_eq,
          OnBytes.Desc.First.P6.reciprocal_eq] at hf
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact const_sub _ _
        · exact const_add _ _
        · exact const_sub _ _
        · exact const_sub _ _
        · exact const_sub _ _
        · exact hP _
        · exact const_sub _ _
        · exact const_add _ _
  · simp only [FinalNorm.normedForms, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact left_const _ _
    · exact const_sub _ _
    · exact const_sub _ _

theorem policy4_const : ∀ f, f ∈ policy → canonE f.const := by
  intro f hf
  unfold policy at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · unfold mean; exact const_subN _ _
  · unfold count; exact const_sub _ _
  · unfold clip; exact const_subE _ _
  · unfold table; exact const_subE _ _

theorem logits2_const : ∀ f, f ∈ logitForms → canonE f.const := by
  intro f hf
  unfold logitForms at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact left_const _ _
  · exact const_sub _ _

/-- **The const of each of the 35 forms is canonical**, given the heard `P` variables' consts. -/
theorem top35 (hP : ∀ n, canonE (Norm.P.getD n {}).var.const) :
    ∀ name fs, claims.lookup name = some fs → ∀ f, f ∈ fs → canonE f.const := by
  intro name fs hl f hf
  have hm : (name, fs) ∈ claims := by
    unfold claims at hl ⊢
    simp only [List.lookup_cons, List.lookup_nil] at hl
    split at hl
    · rename_i h1
      have : name = "norm" := by simpa using h1
      rw [this, ← Option.some.inj hl]
      simp
    · split at hl
      · rename_i _ h2
        have : name = "policy" := by simpa using h2
        rw [this, ← Option.some.inj hl]
        simp
      · split at hl
        · rename_i _ _ h3
          have : name = "logits" := by simpa using h3
          rw [this, ← Option.some.inj hl]
          simp
        · cases hl
  unfold claims at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact norm29_const hP f hf
  · exact policy4_const f hf
  · exact logits2_const f hf

end Top

/-! ## 4. The index/slot part of the 35, generically (at any letters) -/

/-- Every entry's numbers below `P`. -/
def EntsFit (f : Aff) : Prop :=
  ∀ e ∈ f.ents.toList, e.tree < FlashVerify.Contract.P ∧ e.row < FlashVerify.Contract.P ∧
    e.idx < FlashVerify.Contract.P

section Gen
variable [Sizes] [Policy] [Request] [Token] [FinalNorm.In] [In] [Norm.Heard] [FinalNorm.Heard]
  [Heard] [FinalNorm.Reads] [Reads]

theorem heardHas_mono {Q Q' : Form → Prop} (h : HeardHas Q) (hq : ∀ f, Q f → Q' f) :
    HeardHas Q' :=
  { W := fun s => hq _ (h.W s), Pr := fun n => hq _ (h.Pr n), sqLeft := fun S0 => hq _ (h.sqLeft S0),
    sqEnd := fun j => hq _ (h.sqEnd j), prLeft := fun S0 => hq _ (h.prLeft S0),
    prClaimed := hq _ h.prClaimed, prEnd := fun j => hq _ (h.prEnd j),
    nmLeft := fun S0 => hq _ (h.nmLeft S0), nmEnd := fun j => hq _ (h.nmEnd j),
    lgLeft := fun S0 => hq _ (h.lgLeft S0), lgEnd := fun j => hq _ (h.lgEnd j) }

/-- **The index/slot part of the 35 forms**: coefficients by `all35` (`kept_coefC`), the const by
`top35`, numbers given. -/
theorem formIdx35 (hR : ReadsHave CoefC) (hH : HeardHas fun f => CoefC f ∧ canonE f.const)
    (hN : ∀ name fs, claims.lookup name = some fs → ∀ f, f ∈ fs → IdxOK f) :
    ∀ name fs, claims.lookup name = some fs → ∀ f, f ∈ fs → FormIdx6 f := by
  intro name fs hl f hf
  have hC := all35 kept_coefC hR (heardHas_mono hH fun _ h => h.1) name fs hl f hf
  have hc := top35 (fun n => (hH.Pr n).2) name fs hl f hf
  obtain ⟨n1, n2⟩ := hN name fs hl f hf
  exact ⟨hc, fun e he => ⟨(n1 e he).1, (n1 e he).2.1, (n1 e he).2.2, hC.1 e he⟩,
    fun q hq => ⟨n2 q hq, hC.2 q hq⟩⟩

/-- **Numbers below `P`**: slots in a stretch below `P`, entries fit. -/
theorem idxOK_of {lo hi : ℕ} {f : Form} (hhi : hi ≤ FlashVerify.Contract.P) (hS : SlotsIn lo hi f)
    (hE : EntsFit f) : IdxOK f :=
  ⟨hE, fun q hq => lt_of_lt_of_le (hS q hq).2 hhi⟩

end Gen

/-- **At a hearing** (upstream `SlotsFilled.forms_slotsIn`): the slots of the 35 lie in
`[F.next, G.next)`, so below `P` when `G.next ≤ P`; with the entries fit and the heard forms'
coefficients canonical, each of the 35 has the index/slot part. -/
theorem formIdx35_hear [Sizes] [Policy] [Request] [Token] [FinalNorm.In] [In] [FinalNorm.Reads]
    [Reads] {F G : OnBytes.Model.Fork} {rs left : List Fmt.RoundView} {H : HeardAll}
    (hW : WellLaid F) (h : hear F rs = some (H, G, left)) (hG : G.next ≤ FlashVerify.Contract.P)
    (hN : ∀ r i, (FinalNorm.entry r i).slots = #[]) (hR' : ∀ r i, (entry r i).slots = #[]) :
    letI : Norm.Heard := H.1
    letI : FinalNorm.Heard := H.2.1
    letI : Heard := H.2.2
    ReadsHave CoefC → (HeardHas fun f => CoefC f ∧ canonE f.const) →
    (∀ name fs, claims.lookup name = some fs → ∀ f, f ∈ fs → EntsFit f) →
    ∀ name fs, claims.lookup name = some fs → ∀ f, f ∈ fs → FormIdx6 f := by
  letI : Norm.Heard := H.1
  letI : FinalNorm.Heard := H.2.1
  letI : Heard := H.2.2
  intro hR hH hE
  have hS := forms_slotsIn hW h hN hR'
  exact formIdx35 hR hH fun name fs hl f hf => idxOK_of hG (hS name fs hl f hf) (hE name fs hl f hf)


/-! ## 5. At the stored seat: the reads' entries (upstream `ReadsAre.reads_are`) -/

theorem entryAt_slots (iU3 K pos : ℕ) : (entryAt iU3 K pos).slots = #[] := rfl

/-- **The stored seat's reads**: every entry is `Aff.ent iU3 (pos/K) (pos%K)` (`reads_are`):
coefficient `oneE`, no slot. -/
theorem reads_stored (h : OnBytes.Model.Head.Shape) (iU3 : ℕ) (s : First.S)
    (x : FinalNorm.Reads × Reads) (hx : (seatAt h iU3).reads s = some x) :
    (∀ r i, CoefC (x.1.entry r i) ∧ (x.1.entry r i).slots = #[]) ∧
      ∀ r i, CoefC (x.2.entry r i) ∧ (x.2.entry r i).slots = #[] := by
  obtain ⟨_, _, _, tr, _, _, _, _, _, h1, _, h2⟩ := reads_are h iU3 s x hx
  exact ⟨fun r i => by rw [h1 r i]; exact ⟨coefC_ent _ _ _, rfl⟩,
    fun r i => by rw [h2 r i]; exact ⟨coefC_ent _ _ _, rfl⟩⟩

/-! ## 6. `FormOK` of the 35 at the stored seat, from named premises; the hooks without `FormOK`

The premises, at the letters `(g, bh, x)` of `lettersAt p (seatAt h iU3) s`:

* `Counts6`: `FormCounts6` of each of the 35. **(c?) unowned, needs additive size measure
  (lead/owner).**
* `HearAt6 g bh`: the heard letters `bh` are what `Head.hear` returned from a `WellLaid` ledger `F`
  to `G`, with `G.next ≤ P`. **(a)** K6's decision (`K6Step.k6_decide`: the hearing runs on the
  ledger, `setHeard` lays it, `lettersAt` reads it back; the seat's get/set tie not yet written) and
  **(c)** `G.next ≤ P` (upstream `HeadNsFits.head_ns_le`: `ns ≤ zk.ell` at the stored codes; the
  ledger's start `F.next` plus the head's slots ≤ `ns`, not tied here).
* `HeardCoef6`: the heard forms' coefficients and consts canonical. **(a)** K6's hearing: a hearing
  lays `Aff.slot` variables (coefficient `oneE`) and sumcheck forms `rowForm` (`addMul`, `onSlots`
  by `addMul`), so it holds where `hear` returns; the lemma (the chain of
  `SlotsFilled.heard_slotsIn` with `CoefC`) is not written.
* `EntsFit6`: every entry of the 35 has its numbers below `P`. **(c)** upstream
  `CoveredAt.covered_all` / `CoveredNormAt.coveredN_all` (each entry is a read's `entry r i`,
  `i < readLen r`) + `ReadsAre.reads_are` (`Aff.ent iU3 (pos/K) (pos%K)`, `pos = firstOf + i`) +
  `ReadsAre.reads_within` (`readLen ≤` the table's length), and the record's table of tables ending
  below `P` with `iU3 < P` (layout; table-of-tables first entries, XL=5, StreamFits upstream-open).

No `AtMgA`: the upstream lemmas used (`all35`, `forms_slotsIn`, `reads_are`) take no honest-run
premise. -/

open First (S)

theorem lettersAt_reads {p : Par} {L : Seat S} {s : S} {g : Given} {bh : Behind} {x : Places}
    (h : lettersAt p L s = .ok (g, bh, x)) :
    ∃ x', L.reads s = some x' ∧ x = ⟨x'.1, x'.2⟩ := by
  unfold lettersAt at h
  obtain ⟨_, _, h⟩ := K6Step.ex_bind_ok.mp h
  obtain ⟨_, _, h⟩ := K6Step.ex_bind_ok.mp h
  obtain ⟨x', hx, h⟩ := K6Step.ex_bind_ok.mp h
  rw [K6Step.named_ok] at hx
  rw [K6Step.ex_pure_ok] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨x', hx, h.2.2.symm⟩

/-- **(a)+(c)** The heard letters are a hearing's return, its ledger end below `P`. -/
def HearAt6 (g : Given) (bh : Behind) : Prop :=
  ∃ (F G : OnBytes.Model.Fork) (rs left : List Fmt.RoundView) (H : HeardAll), WellLaid F ∧
    hear F rs = some (H, G, left) ∧ bh = ⟨H.1, H.2.1, H.2.2⟩ ∧ G.next ≤ FlashVerify.Contract.P

/-- **(a)** The heard forms' coefficients and consts canonical. -/
def HeardCoef6 (g : Given) (bh : Behind) (x : Places) : Prop :=
  HeardHas fun f => CoefC f ∧ canonE f.const

/-- **(c)** Every entry of the 35 has its numbers below `P`. -/
def EntsFit6 (g : Given) (bh : Behind) (x : Places) : Prop :=
  ∀ name fs, claims.lookup name = some fs → ∀ f, f ∈ fs → EntsFit f

/-- **(c?) unowned, needs additive size measure (lead/owner).** -/
def Counts6 (g : Given) (bh : Behind) (x : Places) : Prop :=
  ∀ name fs, claims.lookup name = some fs → ∀ f, f ∈ fs → FormCounts6 f

/-- **`FormOK` of the 35 at the stored seat**: the reads' part proved (`reads_are`), the slots
proved (`forms_slotsIn`), coefficients and consts proved (`all35`, `top35`) from the named
premises. -/
theorem formOK35_stored (h : OnBytes.Model.Head.Shape) (iU3 : ℕ) (p : Par) (s : S) (g : Given)
    (bh : Behind) (x : Places) (hlt : lettersAt p (seatAt h iU3) s = .ok (g, bh, x))
    (HA : HearAt6 g bh) (HC : HeardCoef6 g bh x) (HE : EntsFit6 g bh x) (HN : Counts6 g bh x) :
    ∀ name fs, claims.lookup name = some fs → ∀ f, f ∈ fs → FormOK f := by
  obtain ⟨x', hx, rfl⟩ := lettersAt_reads hlt
  obtain ⟨R1, R2⟩ := reads_stored h iU3 s x' hx
  obtain ⟨F, G, rs, left, H, hW, hh, rfl, hG⟩ := HA
  letI : FinalNorm.Reads := x'.1
  letI : Reads := x'.2
  have hI := formIdx35_hear hW hh hG (fun r i => (R1 r i).2) (fun r i => (R2 r i).2)
    ⟨fun r i => (R1 r i).1, fun r i => (R2 r i).1⟩ HC HE
  exact fun name fs hl f hf => formOK_of_parts (HN name fs hl f hf) (hI name fs hl f hf)

/-- The named premises of `formOK35_stored`, together. -/
def Forms6 (g : Given) (bh : Behind) (x : Places) : Prop :=
  HearAt6 g bh ∧ HeardCoef6 g bh x ∧ EntsFit6 g bh x ∧ Counts6 g bh x

section Hooks
open FlashVerify.Lane.Batch (ClaimAppend)
open K6Step (k6Msg K6Block)
local notation "Cl" => VerifiableInference.Desc.Claim
variable {Pre : S → Prop} {B : Block S Cl}

/-- **norm, by decoding, at the stored seat**: `FormOK` replaced by the named premises `Forms6`. -/
theorem k6_fact_norm_stored (h : OnBytes.Model.Head.Shape) (iU3 : ℕ) (b : Bool)
    (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s : S) (g : Given) (bh : Behind) (x : Places)
    (ho : order[run]? = some (j, "norm")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look (seatAt h iU3) link piece p)
    (hlt : lettersAt p (seatAt h iU3) s = .ok (g, bh, x)) (hcl : look.claim = K6Step.asClaim)
    (hF : b = true → Forms6 g bh x) :
    let ys := FinalNorm.forms.map look.claim
    let s' := (seatAt h iU3).setKeyForms s (g.calls.map fun c => keyVector key c.1 c.2)
    each (j, "norm") ys s' = .ok () → (k6Msg run base ys).FactB b each bs order s ys s' :=
  K6Step.k6_fact_norm_ofDec b each bs order look _ link piece p run base j s g bh x ho hb hB hlt hcl
    fun hb' f hf => let ⟨a, c, e, n⟩ := hF hb'
      formOK35_stored h iU3 p s g bh x hlt a c e n "norm" _ rfl f hf

/-- **policy, by decoding, at the stored seat.** -/
theorem k6_fact_policy_stored (h : OnBytes.Model.Head.Shape) (iU3 : ℕ) (b : Bool)
    (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s : S) (g : Given) (bh : Behind) (x : Places)
    (ho : order[run]? = some (j, "policy")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look (seatAt h iU3) link piece p)
    (hlt : lettersAt p (seatAt h iU3) s = .ok (g, bh, x)) (hcl : look.claim = K6Step.asClaim)
    (hF : b = true → Forms6 g bh x) :
    let ys := policy.map look.claim
    each (j, "policy") ys s = .ok () → (k6Msg run base ys).FactB b each bs order s ys s :=
  K6Step.k6_fact_policy_ofDec b each bs order look _ link piece p run base j s g bh x ho hb hB hlt
    hcl fun hb' f hf => let ⟨a, c, e, n⟩ := hF hb'
      formOK35_stored h iU3 p s g bh x hlt a c e n "policy" _ rfl f hf

/-- **logits, by decoding, at the stored seat.** -/
theorem k6_fact_logits_stored (h : OnBytes.Model.Head.Shape) (iU3 : ℕ) (b : Bool)
    (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (look : K3.Seat S Cl)
    (link piece : ℕ) (p : Par) (run base j : ℕ) (s : S) (g : Given) (bh : Behind) (x : Places)
    (ho : order[run]? = some (j, "logits")) (hb : bs[j]? = some B)
    (hB : K6Block Pre B look (seatAt h iU3) link piece p)
    (hlt : lettersAt p (seatAt h iU3) s = .ok (g, bh, x)) (hcl : look.claim = K6Step.asClaim)
    (hF : b = true → Forms6 g bh x) :
    let ys := logitForms.map look.claim
    each (j, "logits") ys s = .ok () → (k6Msg run base ys).FactB b each bs order s ys s :=
  K6Step.k6_fact_logits_ofDec b each bs order look _ link piece p run base j s g bh x ho hb hB hlt
    hcl fun hb' f hf => let ⟨a, c, e, n⟩ := hF hb'
      formOK35_stored h iU3 p s g bh x hlt a c e n "logits" _ rfl f hf

end Hooks

end FlashVerify.Lane.Head.K6FormOK
