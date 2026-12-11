import FlashVerify.Lane.Head.K6FormOK
import Johnson.Desc.Kinds.Law.HeardBack

/-!
# K6-C2: the heard forms' coefficients and consts are canonical (`HeardCoef6`, class (a))

Where `Head.hear` returns from a `WellLaid` ledger, every heard form (the 11 fields of upstream
`Law.HeardHas`) has every coefficient canonical (`CoefC`) and a canonical const. The chain is upstream
`SlotsFilled.heard_slotsIn`'s (`hide_slots`, `hiddenFrom_slots`, `heardBy_slots`, `sumcheck_slots`,
`level_slots`, `batch_slots`), with `CoefC ∧ canonE ·.const` in place of `SlotsIn`:

* a hearing's variables are `Aff.slot j` (coefficient `oneE`, const `zeroE`) or the empty form;
* a sumcheck's own form is `rowForm`, an `Aff.addMul` (const `addE …`), its coefficients by
  `kept_coefC` from the start form's (`C c`, or the squares' start over `W`).

No honest-run premise: the upstream lemmas used (`norm_parts`, `Came.hear_parts`, `hear_spec`,
`readAll_spec`, `hide_some`, `hide_unfold`, the `Sum2b` binds) take only the ledger and the hearing.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

namespace FlashVerify.Lane.Head.K6HeardCoef

open VerifiableInference.Desc
open VerifiableInference.Desc.Kinds
open VerifiableInference.Desc.Kinds.Head
open VerifiableInference.Desc.Kinds.Head.Law
open FlashVerify.Lane.Batch (canonE_oneE canonE_zeroE)
open FlashVerify.Log (canonE)
open OnBytes (E zeroE oneE)
open OnBytes.Model (Aff Fork)
open OnBytes.PscRun (Later Sized)
open FlashVerify.Lane.Head.K6FormOK (CoefC kept_coefC coefC_slot const_addMul)

/-- Coefficients and const canonical. -/
def QC (f : Aff) : Prop := CoefC f ∧ canonE f.const

theorem qc_slot (j : ℕ) : QC (Aff.slot j) := ⟨coefC_slot j, canonE_zeroE⟩

theorem qc_empty : QC ({} : Form) := ⟨kept_coefC.bare _ rfl rfl, canonE_zeroE⟩

theorem coefC_onSlots : ∀ (u : List E) (first : ℕ) (f : Form), CoefC f →
    CoefC (Part.MaskedSum.onSlots f first u) := by
  intro u
  induction u with
  | nil => intro first f hf; exact hf
  | cons x xs ih =>
    intro first f hf
    exact ih (first + 1) _ (kept_coefC.addMul _ hf (coefC_slot _))

theorem qc_getD (arr : Array Hid) (h : ∀ y, y ∈ arr.toList → QC y.var) (j : ℕ) :
    QC (arr.getD j {}).var := by
  by_cases hj : j < arr.size
  · have : arr.getD j {} = arr[j]'hj := by simp [Array.getD, hj]
    rw [this]
    exact h _ (Array.getElem_mem_toList hj)
  · have : arr.getD j {} = {} := by simp [Array.getD, hj]
    rw [this]
    exact qc_empty

theorem hide_qc {v : List E} {F G : Fork} {rs left : List Fmt.RoundView} {c : Array Hid}
    (h : hide v F rs = some (c, G, left)) (j : ℕ) : QC (c.getD j {}).var := by
  obtain ⟨_, h'⟩ := hide_some h
  obtain ⟨_, rfl⟩ := hide_unfold h'
  refine qc_getD _ (fun y hy => ?_) j
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  simp only [Array.getElem_toList, Array.getElem_mapIdx]
  exact qc_slot _

theorem hiddenFrom_qc {first n : ℕ} {F G : Fork} {rs left : List Fmt.RoundView} {c : Array Hid}
    (h : hiddenFrom first n F rs = some (c, G, left)) (j : ℕ) : QC (c.getD j {}).var := by
  unfold hiddenFrom at h
  cases hr : ((List.range n).mapM fun j => (F.shown (first + j)).map fun x =>
      ({ var := Aff.slot (first + j), shown := x } : Hid)) with
  | none => rw [hr] at h; simp at h
  | some X =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    refine qc_getD _ (fun y hy => ?_) j
    obtain ⟨i, _, e⟩ := mapM_mem _ _ _ hr y (by simpa using hy)
    cases hs : F.shown (first + i) with
    | none => simp [hs] at e
    | some x =>
      simp [hs] at e
      subst e
      exact qc_slot _

/-- **Where the part's hearing of a sumcheck returns** (`heardBy_slots`'s chain). -/
theorem heardBy_qc {lead : ℕ} {C : Array Hid → Form} {z : Point} {ends : ℕ} {F0 F1 : Fork}
    {t left : List Fmt.RoundView} {c : Array Hid} {s : Sum}
    (h : heardBy lead C z ends F0 t = some ((c, s), F1, left)) :
    (∀ j, QC (c.getD j {}).var) ∧ (∀ j, QC (s.end_ j).var) ∧
      (CoefC (C c) → ∀ S0, QC (s.left S0)) := by
  unfold heardBy at h
  obtain ⟨rs, Fx, l0, h1, k1⟩ := bind_some h
  obtain ⟨ld, Fy, l1, h2, k2⟩ := bind_some k1
  obtain ⟨e2, rfl, rfl⟩ := need_some h2
  obtain ⟨c', Fa, l2, h3, k3⟩ := bind_some k2
  obtain ⟨Fl, Fz, l3, h4, k4⟩ := bind_some k3
  obtain ⟨rfl, rfl, rfl⟩ := ledger_some h4
  obtain ⟨hG, Fw, l4, h5, k5⟩ := bind_some k4
  obtain ⟨e5, rfl, rfl⟩ := need_some h5
  obtain ⟨hd, G⟩ := hG
  dsimp only at k5
  obtain ⟨_, _, _, _, _, hhd, _⟩ := Part.MaskedSum.hear_spec e5
  obtain ⟨Fr, Fv, l5, h6, k6⟩ := bind_some k5
  obtain ⟨u, Fu, l6, h7, k7⟩ := bind_some k6
  obtain ⟨es, Ft, l7, h8, k8⟩ := bind_some k7
  obtain ⟨e9, _, _⟩ := pure_some k8
  simp only [Prod.mk.injEq] at e9
  obtain ⟨rfl, rfl⟩ := e9
  refine ⟨fun j => hide_qc h3 j, fun j => hiddenFrom_qc h8 j, fun hC S0 => ?_⟩
  show QC (Part.MaskedSum.rowForm hd S0 {})
  unfold Part.MaskedSum.rowForm
  have hst : hd.start = C c' := by rw [hhd]
  refine ⟨kept_coefC.addMul _ (kept_coefC.addMul _ (coefC_onSlots _ _ _ (kept_coefC.const _))
    (kept_coefC.sub (kept_coefC.const _) (by rw [hst]; exact hC))) qc_empty.1, const_addMul _ _ _⟩

theorem sumcheck_qc {z : Point} {n : ℕ} {F0 F1 : Fork} {t left : List Fmt.RoundView} {s : Sum}
    (h : sumcheck z n F0 t = some (s, F1, left)) :
    QC s.claimed.var ∧ (∀ j, QC (s.end_ j).var) ∧ ∀ S0, QC (s.left S0) := by
  unfold sumcheck at h
  obtain ⟨⟨c, s0⟩, G, l, h1, k1⟩ := bind_some h
  obtain ⟨rfl, rfl, _⟩ := pure_some k1
  obtain ⟨a, b, e⟩ := heardBy_qc h1
  exact ⟨a 0, b, e (a 0).1⟩

theorem level_qc {z : Point} {start : Form} {F0 F1 : Fork} {t left : List Fmt.RoundView} {s : Sum}
    (h : level z start F0 t = some (s, F1, left)) :
    (∀ j, QC (s.end_ j).var) ∧ (CoefC start → ∀ S0, QC (s.left S0)) := by
  unfold level at h
  obtain ⟨⟨c, s0⟩, G1, l1, h1, k1⟩ := bind_some h
  dsimp only at k1
  obtain ⟨⟨a, g⟩, G2, l2, h2, k2⟩ := bind_some k1
  obtain ⟨rfl, _, _⟩ := takes_round h2
  dsimp only at k2
  obtain ⟨x, G3, l3, h3, k3⟩ := bind_some k2
  obtain ⟨_, rfl, _⟩ := need_some h3
  obtain ⟨rfl, rfl, _⟩ := pure_some k3
  obtain ⟨_, b, e⟩ := heardBy_qc h1
  exact ⟨b, e⟩

theorem batch_qc {n rows : ℕ} {F G : Fork} {rs left : List Fmt.RoundView} {W : Array Hid} {g : E}
    (h : sendThenBatch n rows F rs = some ((W, g), G, left)) (j : ℕ) : QC (W.getD j {}).var := by
  unfold sendThenBatch at h
  obtain ⟨⟨v, gs⟩, G1, l1, h1, k1⟩ := bind_some h
  obtain ⟨rfl, hv, _⟩ := takes_round h1
  dsimp only at k1 hv
  obtain ⟨W', G2, l2, h2, k2⟩ := bind_some k1
  obtain ⟨g', G3, l3, _, k3⟩ := bind_some k2
  obtain ⟨e4, _, _⟩ := pure_some k3
  simp only [Prod.mk.injEq] at e4
  obtain ⟨rfl, _⟩ := e4
  exact hide_qc h2 j

section Whole
variable [Sizes] [Policy] [Request] [Token] [FinalNorm.In] [In]

/-- **`HeardCoef6`'s content, proved**: where `Head.hear` returns from a `WellLaid` ledger, every heard
form has canonical coefficients and const. -/
theorem heard_qc {F G : Fork} {rs left : List Fmt.RoundView} {H : HeardAll} (hW : WellLaid F)
    (h : hear F rs = some (H, G, left)) :
    letI : Norm.Heard := H.1
    letI : FinalNorm.Heard := H.2.1
    letI : Heard := H.2.2
    HeardHas QC := by
  letI : Norm.Heard := H.1
  letI : FinalNorm.Heard := H.2.1
  letI : Heard := H.2.2
  obtain ⟨G1, G2, l1, hNorm, wG1, wG2, hsN, hsL, _⟩ := Came.hear_parts hW h
  obtain ⟨p0, p1, tS, p2, tP, Fa, Fb, Fc, _, _, h1, _, h3, h4, h5, wa, wb, wc⟩ :=
    norm_parts hW hNorm
  have sW := batch_qc h1
  have sP := batch_qc h4
  obtain ⟨qE, qL⟩ := level_qc h3
  obtain ⟨pC, pE, pL⟩ := sumcheck_qc h5
  obtain ⟨_, nE, nL⟩ := sumcheck_qc hsN
  obtain ⟨_, lE, lL⟩ := sumcheck_qc hsL
  have K := kept_coefC
  have hstart : CoefC (Norm.squaresStart H.1.W H.1.gam #[]) := by
    unfold Norm.squaresStart
    exact K.smulE _ (K.sums _ _ fun i => K.sums _ _ fun s => K.smulE _ (sW _).1)
  exact
    { W := sW
      Pr := sP
      sqLeft := qL hstart
      sqEnd := qE
      prLeft := pL
      prClaimed := pC
      prEnd := pE
      nmLeft := nL
      nmEnd := nE
      lgLeft := lL
      lgEnd := lE }

end Whole

/-! ## `HeardCoef6` from `HearAt6`; `HearAt6`'s (a) part from K6's decision -/

open First (S)
open FlashVerify.Lane.Head.K6FormOK (HearAt6 HeardCoef6 EntsFit6 Counts6 Forms6)

/-- **`HeardCoef6` is not a premise**: it follows from `HearAt6` (`heard_qc`). -/
theorem heardCoef6_of_hearAt {g : Given} {bh : Behind} {x : Places} (HA : HearAt6 g bh) :
    HeardCoef6 g bh x := by
  obtain ⟨F, G, rs, left, H, hW, hh, rfl, _⟩ := HA
  exact heard_qc hW hh

/-- **`Forms6` rests on `HearAt6`, `EntsFit6`, `Counts6`** (`HeardCoef6` proved). -/
theorem forms6_of {g : Given} {bh : Behind} {x : Places} (HA : HearAt6 g bh)
    (HE : EntsFit6 g bh x) (HN : Counts6 g bh x) : Forms6 g bh x :=
  ⟨HA, heardCoef6_of_hearAt HA, HE, HN⟩

theorem lettersAt_heard {p : Par} {L : Seat S} {s : S} {g : Given} {bh : Behind} {x : Places}
    (h : lettersAt p L s = .ok (g, bh, x)) :
    given p L s = .ok g ∧ ∃ H, L.heard s = some H ∧ bh = ⟨H.1, H.2.1, H.2.2⟩ := by
  unfold lettersAt at h
  obtain ⟨g', hg, h⟩ := K6Step.ex_bind_ok.mp h
  obtain ⟨H, hH, h⟩ := K6Step.ex_bind_ok.mp h
  obtain ⟨x', _, h⟩ := K6Step.ex_bind_ok.mp h
  rw [K6Step.named_ok] at hH
  rw [K6Step.ex_pure_ok] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  exact ⟨hg, H, hH, rfl⟩

section Decide
local notation "Cl" => VerifiableInference.Desc.Claim

/-- **`HearAt6` at K6's decision, at the stored seat** (part (a) closed): where K6's decision at
`seatAt h iU3` (plan `parOf h work`) accepts from a record whose ledger is `WellLaid`, on `Canonical`
rounds, the letters read at the record it returns are the hearing's: upstream
`HeardBack.seatBack_at` (the seat reads back the ledger `F` and the heard `H` to the letter, and the
same `given`). Left: `hW`, `hc` (the decision's entry record and tape) and **(c)** `hG`, the returned
ledger's end below `P` (upstream `HeadNsFits.head_ns_le` bounds the proof file's `ns`, not this
ledger: not tied). -/
theorem hearAt6_decide (h : OnBytes.Model.Head.Shape) (iU3 work link piece : ℕ) (look : K3.Seat S Cl)
    {s0 s : S} {rs : List Fmt.RoundView} {g : Given} {bh : Behind} {x : Places}
    (hd : (kindWithJoin look (seatAt h iU3) link piece (parOf h work)).decide s0 rs [] = .ok s)
    (hW : WellLaid ((seatAt h iU3).ledger s0)) (hc : Canonical rs)
    (hlt : lettersAt (parOf h work) (seatAt h iU3) s = .ok (g, bh, x))
    (hG : ((seatAt h iU3).ledger s).next ≤ FlashVerify.Contract.P) : HearAt6 g bh := by
  obtain ⟨g', y, H, F, left, s1, s2, hg, -, hh, -, e1, e2, he⟩ :=
    (K6Step.k6_decide look (seatAt h iU3) link piece (parOf h work) s0 s rs).mp hd
  obtain ⟨hL, hH, hgv, -⟩ := seatBack_at h iU3 work s0 g' rs left F H _ s1 s2 hg hW hc hh e1 e2
  rw [← he] at hL hH hgv
  obtain ⟨hg2, H', hH', rfl⟩ := lettersAt_heard hlt
  rw [hgv, hg] at hg2
  cases hg2
  rw [hH] at hH'
  cases hH'
  exact ⟨_, F, rs, left, H, hW, hh, rfl, hL ▸ hG⟩

/-- **`Forms6` at the letters K6's decision returns, at the stored seat**: `HearAt6` by
`hearAt6_decide`, `HeardCoef6` by `heard_qc`. Left: `hW`, `hc`, (c) `hG`, (c) `EntsFit6`,
(c?) `Counts6`. -/
theorem forms6_decide (h : OnBytes.Model.Head.Shape) (iU3 work link piece : ℕ) (look : K3.Seat S Cl)
    {s0 s : S} {rs : List Fmt.RoundView} {g : Given} {bh : Behind} {x : Places}
    (hd : (kindWithJoin look (seatAt h iU3) link piece (parOf h work)).decide s0 rs [] = .ok s)
    (hW : WellLaid ((seatAt h iU3).ledger s0)) (hc : Canonical rs)
    (hlt : lettersAt (parOf h work) (seatAt h iU3) s = .ok (g, bh, x))
    (hG : ((seatAt h iU3).ledger s).next ≤ FlashVerify.Contract.P)
    (HE : EntsFit6 g bh x) (HN : Counts6 g bh x) : Forms6 g bh x :=
  forms6_of (hearAt6_decide h iU3 work link piece look hd hW hc hlt hG) HE HN

end Decide

end FlashVerify.Lane.Head.K6HeardCoef
