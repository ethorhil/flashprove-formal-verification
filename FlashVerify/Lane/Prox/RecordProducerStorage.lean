import FlashVerify.Lane.Prox.RecordStorage
import OnBytes.Slice.BlkTensCut
import Johnson.Desc.K14.Text

/-! Bounds on actual maker outputs, including value-dependent omission in
`tensorBelow`. These lemmas do not use successful rowL/formFits tests. -/
namespace FlashVerify.Lane.Prox.PartState
open OnBytes
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- A partial cut contributes at most one tensor per bit, and either shortcut
contributes at most one. All backing arrays are preserved for a plain cut. -/
theorem tensorBelow_plain_storage (t : Tensor) (plain : t.denseVars = [])
    (start count len : Nat) (out : List Tensor)
    (h : tensorBelow t start count len = some out) :
    out.length ≤ max 1 count ∧ ∀ v ∈ out,
      v.pairs.length = t.pairs.length ∧ v.denseVars = [] ∧ v.values = t.values := by
  rw [OnBytes.Slice.tensorBelow_plain_at t plain] at h
  split at h
  · cases h
  · split at h
    · cases h
      exact ⟨by simp, by intro v hv; rw [List.mem_singleton.mp hv]; exact ⟨rfl, plain, rfl⟩⟩
    · split at h
      · cases h
        exact ⟨by simp, by intro v hv; rw [List.mem_singleton.mp hv]; exact ⟨rfl, plain, rfl⟩⟩
      · split at h
        · cases h
          exact ⟨by simp, by simp⟩
        · cases h
          constructor
          · simp only [List.length_map]
            exact (List.length_filter_le _ _).trans (by simp)
          · intro v hv
            obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
            exact ⟨by simp [OnBytes.Slice.cutFrom], plain, rfl⟩

theorem tensorStorage_insertChoice {p d v : Nat} {t : Tensor}
    (h : TensorStorage p d v t) (pos count value : Nat) :
    TensorStorage (p + count) d v (t.insertChoice pos count value) := by
  constructor
  · simp only [Tensor.insertChoice, List.length_append, List.length_take, List.length_drop]
    have hc : (choicePairs count value).length = count := by
      induction count generalizing value with
      | zero => rfl
      | succ n ih => simp only [choicePairs, List.length_cons, ih]
    rw [hc]
    have hp := h.pairCount
    omega
  · simpa only [Tensor.insertChoice, List.length_map] using h.denseCount
  · exact h.valueCount

theorem tensorStorage_onTable {p d v : Nat} {t : Tensor}
    (h : TensorStorage p d v t) (lay : VectorLay) :
    TensorStorage (max p lay.bits) d v (lay.onTable t) := by
  have hi := tensorStorage_insertChoice h t.vars (lay.bits - t.vars) 0
  have hp : (t.insertChoice t.vars (lay.bits - t.vars) 0).pairs.length =
      max t.vars lay.bits := by
    simp only [Tensor.insertChoice, List.length_append, List.length_take, List.length_drop,
      Tensor.vars]
    have hc : (choicePairs (lay.bits - t.pairs.length) 0).length = lay.bits - t.pairs.length := by
      generalize lay.bits - t.pairs.length = n
      have aux : ∀ (n value : Nat), (choicePairs n value).length = n := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih => intro value; simp only [choicePairs, List.length_cons, ih]
      exact aux n 0
    rw [hc]
    omega
  have hb : max t.vars lay.bits ≤ max p lay.bits := max_le_max h.pairCount le_rfl
  unfold VectorLay.onTable
  split
  · constructor
    · simp only [Tensor.rotate, List.length_append, List.length_drop, List.length_take]
      have hp' := hp
      omega
    · simpa only [List.length_map] using hi.denseCount
    · exact hi.valueCount
  · exact ⟨by rw [hp]; exact hb, hi.denseCount, hi.valueCount⟩

theorem formStorage_empty (w : RowSize) : FormStorage w ({} : Form) :=
  ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => nomatch h⟩

theorem rowStorage_empty (w : RowSize) : RowStorage w ({} : Row) :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Adding units changes no tensor, run, or form storage. The count budget is
charged even for a zero coefficient: upstream does not remove zero units. -/
theorem rowStorage_addUnit {w : RowSize} {r : Row} (h : RowStorage w r)
    (o : Nat) (part : Part) (index : Nat) (coeff : E) :
    RowStorage { w with singles := w.singles + 1 } (r.addUnit o part index coeff) := by
  exact ⟨h.termCount, by simpa only [Row.addUnit, Array.size_push] using Nat.add_le_add_right h.singleCount 1,
    h.runCount, h.formCount, h.term, h.run, h.form⟩

theorem rowStorage_add {w : RowSize} {r : Row} (h : RowStorage w r)
    (o : Nat) (part : Part) (t : Tensor)
    (ht : TensorStorage w.pairs w.dense w.values t) :
    RowStorage { w with terms := w.terms + 1 } (r.add o part t) := by
  refine ⟨?_, h.singleCount, h.runCount, h.formCount, ?_, h.run, h.form⟩
  · simpa only [Row.add, Array.size_push] using Nat.add_le_add_right h.termCount 1
  · intro v hv
    simp only [Row.add, Array.mem_push] at hv
    rcases hv with hv | rfl
    · exact h.term v hv
    · exact ht

theorem rowStorage_counts {w : RowSize} {r : Row} (h : RowStorage w r)
    (terms singles : Nat) (ht : w.terms ≤ terms) (hs : w.singles ≤ singles) :
    RowStorage { w with terms := terms, singles := singles } r :=
  ⟨h.termCount.trans ht, h.singleCount.trans hs, h.runCount, h.formCount,
    h.term, h.run, h.form⟩

theorem rowStorage_optionalAdd {w : RowSize} {r : Row} (h : RowStorage w r)
    (enabled : Bool) (o : Nat) (part : Part) (t : Tensor)
    (ht : TensorStorage w.pairs w.dense w.values t) :
    RowStorage { w with terms := w.terms + 1 }
      (if enabled then r.add o part t else r) := by
  cases enabled
  · exact rowStorage_counts h _ _ (Nat.le_succ _) le_rfl
  · exact rowStorage_add h o part t ht

/-- Count every pad unit, independently of whether its computed coefficient
vanishes. The fold's functions need no value/canonicality assumptions. -/
theorem rowStorage_foldUnits {α : Type} (w : RowSize) (o : Nat)
    (part : α → Part) (index : α → Nat) (coeff : α → E) :
    ∀ (ps : List α) (r : Row), RowStorage w r →
      RowStorage { w with singles := w.singles + ps.length }
        (ps.foldl (fun r p => r.addUnit o (part p) (index p) (coeff p)) r) := by
  intro ps
  induction ps generalizing w with
  | nil => intro r hr; exact hr
  | cons p ps ih =>
    intro r hr
    have h := ih { w with singles := w.singles + 1 } _
      (rowStorage_addUnit hr o (part p) (index p) (coeff p))
    simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h

/-- A fixed layout for all samples of one oracle shape, at every challenge.
SEND has no dense buffer, run, or nested form. -/
def sendStorageSize (codes : Codes) (shape : OracleShape) : RowSize where
  terms := 2
  singles := 3 * shape.answers
  runs := 0
  forms := 0
  tensors := 0
  entries := 0
  pairs := max (Send.cube codes shape).mainBits (Send.cube codes shape).maskBits
  dense := 0
  values := 0
  own := 0
  stretch := 0

theorem send_pad_storage (codes : Codes) (shape : OracleShape) (ps : List PadPlace)
    (h : Send.pad codes shape = some ps) : ps.length ≤ 3 * shape.answers := by
  let c := Send.cube codes shape
  let len := if c.hasMask then (codes.mask.getD shape.maskCode default).ell
    else (codes.base.getD shape.code default).ell
  let each := if c.hasMask || shape.mainDeg == 3 then 1 else 3
  unfold Send.pad at h
  dsimp only at h
  by_cases bad : len < each * shape.answers
  · rw [if_pos bad] at h
    cases h
  · rw [if_neg bad] at h
    have hps := Option.some.inj h
    have hlength : ps.length = shape.answers * each := by
      rw [← hps]
      simp [List.length_flatMap, each, c]
    have heach : each ≤ 3 := by unfold each; split <;> decide
    calc
      ps.length = shape.answers * each := hlength
      _ ≤ shape.answers * 3 := Nat.mul_le_mul_left _ heach
      _ = 3 * shape.answers := Nat.mul_comm _ _

theorem send_tensor_storage (codes : Codes) (shape : OracleShape) (seed : SampleSeed)
    (mask : Bool) :
    TensorStorage (sendStorageSize codes shape).pairs 0 0
      (Tensor.eq (seed.z.take (if mask then (Send.cube codes shape).maskBits
        else (Send.cube codes shape).mainBits))
        (Send.front seed.z (Send.cube codes shape)
          (if mask then (Send.cube codes shape).maskBits else (Send.cube codes shape).mainBits) mask)) := by
  constructor
  · simp only [Tensor.eq, List.length_map, List.length_take, sendStorageSize]
    cases mask <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
    · exact (Nat.min_le_left _ _).trans (Nat.le_max_right _ _)
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Coverage of the actual SEND maker, with no seed values or row-validity
premises. This also covers empty or truncated seed points. -/
theorem send_row_storage (codes : Codes) (shape : OracleShape) (o : Nat)
    (seed : SampleSeed) (answer : Nat) (row : Row)
    (h : Send.form codes shape o seed answer = some row) :
    RowStorage (sendStorageSize codes shape) row := by
  unfold Send.form at h
  obtain ⟨ps, hps, he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  have hlen := send_pad_storage codes shape ps hps
  let w := sendStorageSize codes shape
  have hzero : RowStorage { w with terms := 0, singles := 0 } ({ kind := .sample } : Row) :=
    rowStorage_empty _
  have hunits := rowStorage_foldUnits { w with terms := 0, singles := 0 } o
    (fun p : PadPlace => p.part) (·.index)
    (fun p => subE (if p.answer == answer then mulE seed.beta p.basis else zeroE)
      ((if p.part == .main then
        Tensor.eq (seed.z.take (Send.cube codes shape).mainBits)
          (Send.front seed.z (Send.cube codes shape) (Send.cube codes shape).mainBits false)
      else Tensor.eq (seed.z.take (Send.cube codes shape).maskBits)
          (Send.front seed.z (Send.cube codes shape) (Send.cube codes shape).maskBits true)).entry p.index))
    ps _ hzero
  simp only [Nat.zero_add] at hunits
  have hm := send_tensor_storage codes shape seed false
  have hz := send_tensor_storage codes shape seed true
  have hs := rowStorage_optionalAdd
    (rowStorage_optionalAdd hunits (Send.cube codes shape).hasMain o .main _ hm)
    (Send.cube codes shape).hasMask o .mask _ hz
  exact rowStorage_counts hs 2 (3 * shape.answers) le_rfl hlen

theorem rowStorage_addLaid (w : RowSize) (o : Nat) (lay : VectorLay)
    (hb : lay.bits ≤ w.pairs) : ∀ (ts : List Tensor) (r : Row),
    RowStorage w r → (∀ t ∈ ts, TensorStorage w.pairs w.dense w.values t) →
    RowStorage { w with terms := w.terms + ts.length } (addLaid r o lay ts) := by
  intro ts
  induction ts generalizing w with
  | nil => intro r hr _; exact hr
  | cons t ts ih =>
    intro r hr ht
    have hv := tensorStorage_onTable (ht t List.mem_cons_self) lay
    rw [Nat.max_eq_left hb] at hv
    have h := ih { w with terms := w.terms + 1 } hb _
      (rowStorage_add hr o .main _ hv)
      (fun t hm => ht t (List.mem_cons_of_mem _ hm))
    simpa only [addLaid, List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h

/-- Public source dimensions suffice even though `tensorBelow` can omit
summands at different seed values. -/
def recGammaStorageSize (shape : Params.IndexShape) (lay : VectorLay) : RowSize where
  terms := max 1 shape.cubeBits
  singles := 3 * shape.answers
  runs := 0
  forms := 0
  tensors := 0
  entries := 0
  pairs := max shape.cubeBits lay.bits
  dense := 0
  values := 0
  own := 0
  stretch := 0

theorem recGamma_row_storage (shape : Params.IndexShape) (seed : SampleSeed)
    (hseed : seed.z.length ≤ shape.cubeBits) (answer : Nat) (weights targets : Array E)
    (u : FoldedRow) (row : Row)
    (h : _root_.Desc.K14.recGamma shape seed answer weights targets u = some row) :
    RowStorage (recGammaStorageSize shape u.lay) row := by
  unfold _root_.Desc.K14.recGamma at h
  obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sum, _, he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  have hcut := tensorBelow_plain_storage (Tensor.eq seed.z) rfl
    0 shape.cubeBits shape.code.ell ts hts
  let w := recGammaStorageSize shape u.lay
  have hb : u.lay.bits ≤ w.pairs := Nat.le_max_right _ _
  have ht : ∀ t ∈ ts, TensorStorage w.pairs w.dense w.values t := by
    intro t hm
    have hv := hcut.2 t hm
    refine ⟨?_, ?_, ?_⟩
    · rw [hv.1]
      change (seed.z.map _).length ≤ max shape.cubeBits u.lay.bits
      rw [List.length_map]
      exact hseed.trans (Nat.le_max_left _ _)
    · rw [hv.2.1]
      exact Nat.zero_le _
    · rw [hv.2.2]
      exact Nat.zero_le _
  have hs := rowStorage_addLaid { w with terms := 0, singles := 0 } u.oracle u.lay hb ts {}
    (rowStorage_empty _) ht
  simp only [Nat.zero_add] at hs
  have hu := rowStorage_foldUnits { w with terms := ts.length, singles := 0 } u.oracle
    (fun _ : Nat × Nat => .main) (fun pos => u.lay.index (shape.padPlace pos.1 pos.2))
    (fun pos => subE (if pos.1 == answer then mulE seed.beta (thetaE pos.2) else zeroE)
      ((Tensor.eq seed.z).entry (shape.padPlace pos.1 pos.2)))
    ((List.range shape.answers).flatMap fun a => (List.range 3).map fun t => (a, t)) _ hs
  have hlen : ((List.range shape.answers).flatMap fun a =>
      (List.range 3).map fun t => (a, t)).length = 3 * shape.answers := by
    simp [List.length_flatMap, Nat.mul_comm]
  simp only [Nat.zero_add] at hu
  rw [hlen] at hu
  exact rowStorage_counts hu _ _ hcut.1 le_rfl

def locXStorageSize (shape : Params.FoldeqShape) (lay : VectorLay) : RowSize where
  terms := max 1 shape.index.code.logEll + max 1 shape.index.code.logR
  singles := 0
  runs := 0
  forms := 0
  tensors := 0
  entries := 0
  pairs := shape.index.code.logEll + shape.index.code.logR + lay.bits
  dense := 0
  values := 0
  own := 0
  stretch := 0

/-- Every drawn location uses the same source storage budget. Neither the
location nor the length/value of the supplied column changes its row shape. -/
theorem locX_row_storage (shape : Params.FoldeqShape) (x : Nat) (weights : Array E)
    (column : Array OnBytes.F) (u : FoldedRow) (row : Row)
    (h : _root_.Desc.K14.locX shape x weights column u = some row) :
    RowStorage (locXStorageSize shape u.lay) row := by
  unfold _root_.Desc.K14.locX at h
  obtain ⟨message, hm, h⟩ := Option.bind_eq_some_iff.mp h
  generalize hgen : generatorAt shape.index.code x = gen at h hm
  let c := shape.index.code
  let g := gen
  let finish (tail : List Tensor) : Option Row := do
    let sum ← (List.range weights.size).foldlM (fun s r => do
      pure (maddS s (← column[r]?) (← weights[r]?))) zeroE
    pure { u.addAll (u.addAll {} message)
      (tail.map (·.insertChoice c.logR (u.lay.bits - c.logR)
        (shape.tailFirst / 2 ^ c.logR))) with kind := .generator, target := sum }
  have hf : ((if c.r == 0 then some [] else
      tensorBelow (Tensor.product (g.f.take c.logR) (ofF g.tailScale))
        0 c.logR c.r).bind finish) = some row := by
    by_cases hz : (c.r == 0) = true
    · simpa only [c, g, finish, show (shape.index.code.r == 0) = true from hz,
        Bool.false_eq_true, ↓reduceIte, pure, bind, Option.bind] using h
    · simpa only [c, g, finish, show ¬ (shape.index.code.r == 0) = true from hz,
        Bool.false_eq_true, ↓reduceIte, pure, bind, Option.bind] using h
  obtain ⟨tail, ht, hf⟩ := Option.bind_eq_some_iff.mp hf
  unfold finish at hf
  obtain ⟨sum, _, he⟩ := Option.bind_eq_some_iff.mp hf
  cases he
  let w := locXStorageSize shape u.lay
  have hmb := tensorBelow_plain_storage
    (Tensor.product (g.f.take c.logEll) (ofF g.messageScale)) rfl 0 c.logEll c.ell message hm
  have htb : tail.length ≤ max 1 c.logR ∧ ∀ t ∈ tail,
      t.pairs.length ≤ c.logR ∧ t.denseVars = [] ∧ t.values = #[] := by
    by_cases hz : (c.r == 0) = true
    · rw [if_pos hz] at ht
      cases ht
      exact ⟨by simp, by simp⟩
    · rw [if_neg hz] at ht
      have hb := tensorBelow_plain_storage
        (Tensor.product (g.f.take c.logR) (ofF g.tailScale)) rfl 0 c.logR c.r tail ht
      refine ⟨hb.1, ?_⟩
      intro t hmem
      have h := hb.2 t hmem
      refine ⟨?_, h.2.1, h.2.2⟩
      rw [h.1]
      simp only [Tensor.product, List.length_map, List.length_take]
      exact Nat.min_le_left _ _
  have hb : u.lay.bits ≤ w.pairs := Nat.le_add_left _ _
  have hmessage : ∀ t ∈ message, TensorStorage w.pairs w.dense w.values t := by
    intro t hmem
    have h := hmb.2 t hmem
    refine ⟨?_, ?_, ?_⟩
    · rw [h.1]
      simp only [Tensor.product, List.length_map, List.length_take]
      exact (Nat.min_le_left _ _).trans (by dsimp [w, locXStorageSize, c]; omega)
    · rw [h.2.1]; exact Nat.zero_le _
    · rw [h.2.2]; exact Nat.zero_le _
  have htail : ∀ t ∈ tail.map (·.insertChoice c.logR (u.lay.bits - c.logR)
      (shape.tailFirst / 2 ^ c.logR)), TensorStorage w.pairs w.dense w.values t := by
    intro t hmem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
    have h := htb.2 v hv
    have hi := tensorStorage_insertChoice
      (⟨h.1, by rw [h.2.1]; exact Nat.zero_le _, by rw [h.2.2]; exact Nat.zero_le _⟩ :
        TensorStorage c.logR 0 0 v) c.logR (u.lay.bits - c.logR)
      (shape.tailFirst / 2 ^ c.logR)
    refine ⟨hi.pairCount.trans ?_, hi.denseCount, hi.valueCount⟩
    dsimp [w, locXStorageSize, c]
    omega
  have hs := rowStorage_addLaid { w with terms := 0 } u.oracle u.lay hb message {}
    (rowStorage_empty _) hmessage
  simp only [Nat.zero_add] at hs
  have hs' := rowStorage_addLaid { w with terms := message.length } u.oracle u.lay hb _ _ hs htail
  have hcount : message.length +
      (tail.map (·.insertChoice c.logR (u.lay.bits - c.logR)
        (shape.tailFirst / 2 ^ c.logR))).length ≤ w.terms := by
    rw [List.length_map]
    exact Nat.add_le_add hmb.1 htb.1
  exact rowStorage_counts hs' _ _ hcount le_rfl

/-- Splitting a row by membership cannot enlarge any source buffer. -/
theorem rowStorage_part {w : RowSize} {row : Row} (h : RowStorage w row)
    (members : Array Nat) (mine : Bool) :
    RowStorage w (_root_.Desc.K14.part row members mine) := by
  constructor
  · exact Array.size_filter_le.trans h.termCount
  · exact Array.size_filter_le.trans h.singleCount
  · exact Array.size_filter_le.trans h.runCount
  · exact Array.size_filter_le.trans h.formCount
  · intro t ht; exact h.term t (Array.mem_of_mem_filter ht)
  · intro r hr; exact h.run r (Array.mem_of_mem_filter hr)
  · intro f hf; exact h.form f (Array.mem_of_mem_filter hf)

theorem storage_mapM {α : Type} (w : RowSize) (maker : α → Option Row) :
    ∀ (xs : List α) (rows : List Row), xs.mapM maker = some rows →
      (∀ x ∈ xs, ∀ r, maker x = some r → RowStorage w r) →
      ∀ r ∈ rows, RowStorage w r := by
  intro xs
  induction xs with
  | nil => intro rows h _; cases h; simp
  | cons x xs ih =>
    intro rows h hm
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨r, hr, rest, hrest, rfl⟩ := h
    intro out hout
    rcases List.mem_cons.mp hout with heq | hout
    · subst out
      exact hm x List.mem_cons_self r hr
    · exact ih rest hrest (fun x hx => hm x (List.mem_cons_of_mem _ hx)) out hout

/-- Attach the seed bound at the actual checked producer call. It is derived
from the executed key-size guard, rather than added to a front consumer.
This conclusion names the exact rows handed to addRowsP. -/
theorem laysRec_produced_storage (p : _root_.Desc.Plain.Par)
    (d out : _root_.Desc.K14.St) (rs : List Fmt.RoundView)
    (h : _root_.Desc.K14.laysRec p d rs = some out) :
    ∃ joined rows,
      VerifiableInference.Desc.Ground.joinP d d.loc.gU d.loc.oU.oracle false = some joined ∧
      (d.loc.key.seeds.zipIdx.mapM fun x => _root_.Desc.K14.recGamma p.S.fold.index
        x.1 x.2 (_root_.Desc.K14.weights p.S d.loc) d.loc.key.record d.loc.oU) = some rows ∧
      (∀ r ∈ rows, RowStorage (recGammaStorageSize p.S.fold.index d.loc.oU.lay) r) ∧
      VerifiableInference.Desc.Ground.addRowsP joined d.loc.gU rows = some out := by
  unfold _root_.Desc.K14.laysRec at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u0, hg, joined, hj, rows, hm, ha⟩ := h
  have hok : VerifiableInference.Desc.Ground.ok (_root_.Desc.K14.laysRecL p d.loc) = true := by
    by_contra hn
    simp [guard, hn] at hg
  simp only [VerifiableInference.Desc.Ground.ok, _root_.Desc.K14.laysRecL,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
  have hseeds := (VerifiableInference.Desc.Own.keyFits_iff d.loc.key p.S.fold.index).mp hok.1
  refine ⟨joined, rows, hj, hm, ?_, ha⟩
  apply storage_mapM _ _ _ rows hm
  intro x hx r hr
  apply recGamma_row_storage _ x.1 _ x.2 _ _ _ r hr
  exact (hseeds.2.2 x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx))).le

end FlashVerify.Lane.Prox.PartState
