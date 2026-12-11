import FlashVerify.Round.Psc
import Johnson.Desc.First.Close.Kind
import Johnson.Desc.First.Close.Law.CloseMeans
import Johnson.Desc.First.Close.Law.StBehind
import Johnson.Desc.First.Close.Law.BatVector
import Johnson.Desc.First.Close.Law.KindDecide
import Johnson.Desc.First.Close.Law.RoundsOfPar
import Johnson.Desc.Own.BatchAgree

/-!
# K10-1: the closing of a link (K10), lane level (D-L)

Upstream (read-only, pinned `9e2bdd8f`): `Johnson/Desc/First/Close/Kind.lean` (`kind`, `entries`:
"BAT", "FOLD epsilon", then k "FOLD round"; 2 + k rounds), `Close/Closing.lean` (`bat`, `rounds`,
`fold`, `closing`, `closeFrame`), `Own/Batch.lean` (`Own.batch`), `OnBytes/Iop/Fold.lean`
(`foldClaimRound`, `foldOutput`, `foldMaskForm`). Upstream's own laws used, not re-proved:
`closeFrame_iff` (Law/CloseMeans.lean: a yes of the closing ⇔ a conjunct per named guard),
`closeFrame_st`/`behind_group` (Law/StBehind.lean), `combine_mask_sum` (Law/BatVector.lean),
`addToGroupRow_target`/`maddE_val` (OnBytes/Iop/RowLaws.lean), `Model.Reading.gl` (the field reading; it
is `Round.tw`, by `rfl`).

**What K10 does** (job 3, docs/lane-packs/mask-rows.md): it consumes the open rows of its link's
group (the carried row laid by the switch, the generator and sample rows, and K9's dense door row)
and empties the group (`closeFrame_clears`); the rows become one row by the powers of the BAT draw
x (`Own.batch`); the fold turns that row into the next `SingleRows`. **No guard reads a sent or
drawn element** (upstream's own note on `closeFrame`): every refusal is about shapes, the plan or the
statement's book-keeping. So the rows' arithmetic below never refuses, and the guards are carried as
one proposition, `Guards`.

**Layout assumed (CS-0, contract 16.2 rule 4, chunk D; landed in contract.md 16).** K10 is chunk D
of its link, never cut inside (rule 0: not inside `Own.batch`, not inside the fold): blobs in
(`d[0]` of the previous closing, the door row), BAT, FOLD, the new `d[0]` out as a blob. `d[1]` is a
recipe from γ (`foldMaskWeights`), `c` and `kept` are FV-1/FV-2's recipe; neither is in the rows
here. Every written link group has `h = 0` (`MaskRows.written_link_mask_shape`), so the new `d[0]`
is the batched mask vector times one scalar `s = eps · g_1 ⋯ g_k` (`foldMaskForm_zero`); the
theorems on `d[0]` assume `h = 0` as a hypothesis.

**The rows** (one gadget each; every spec is in `Cb.Gl.E`, tied to upstream's words by `tw`):
* **BAT, one row per batched row** (`BatStep`, 6 cells): `acc' = acc + w · t`, `w' = w · x`, with
  `t` the row's target. From `acc = 0`, `w = 1` the last `acc` reads as the batched row's target
  (`bat_chain`, `batch_target`). The batched mask vector reads as upstream's `combine_mask_sum`
  (`batch_mask`); its per-entry update is `MAdd` (`entryInto_mask`).
* **FOLD epsilon** (`MAdd`, 3 cells): the start claim `sum + eps · target`.
* **FOLD round, k rows** (`PscRound 2 1` at the plain weight of degree 2, 12 cells, reused from
  `Round/Psc.lean`, plus `Mul` for `s`, 3 cells): `foldClaimRound_tie` is the bridge from
  `foldClaimRound` to `roundM` that the pack asks for (docs/lane-packs/K10.md).
* **d[0] out** (`Mul` per entry, h = 0): `d0[J] = d[J] · s`.

**Theorems.**
* `closeFrame_ok_iff`: upstream's closing says yes with `(f', S')` **iff** `Guards` hold and `f'`,
  `S'` are `closeOut`, `d2.st`: the claim is `foldChain` of the k rounds, the challenges are the
  rounds' draws.
* `closeFrame_clears`: the link's group is left marked and without open rows.
* `kind_ok_iff`: the same for the block `(kind P).decide` (2 + k rounds, `kind_rounds`).
* **`k10_sound`** (the lane theorem): rows whose gadget specs hold, at cells that read as upstream's
  values, give: upstream's `closeFrame` returns `closeOut`, and the output cells read as its new
  claim (`rows.target`), its challenges and `s`; **`k10_mask`**: at h = 0, every entry of its new
  `d[0]`, from per-index BAT chains over the batched rows.
* Completeness: a yes of upstream gives `Guards` and the values (`closeFrame_ok_iff`, forward), and
  every gadget is complete under `True` (`bat_completeness`, `MAdd`, `Mul`, `PscRound`).
* Cells: BAT row 6 (`bat_localLength`), FOLD epsilon 3, FOLD round 12 + 3, a mask entry 3 per
  batched row, a `d[0]` entry 3.

Not here: the chunk kind (K10-C: cuts, blobs, `ChunkSoundR`), the 25 instances (K10-2), `c`/`kept`
as recipes (FV-1/FV-2), a G2 table for the per-entry mask updates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_zero tw_one)

/- `rfl` on terms with upstream's field operations unfolds them into word arithmetic and times out
(lean-pitfalls). -/
attribute [local irreducible] foldClaimRound maddE mulE

/-! ## 1. Upstream's closing, with its arithmetic written out -/

/-- The fold's running claim behind the rounds `(c0, c2, g)`. -/
def foldChain (claim : E) (ms : List (E × E × E)) : E :=
  ms.foldl (fun c m => foldClaimRound c m.1 m.2.1 m.2.2) claim

theorem foldChain_nil (claim : E) : foldChain claim [] = claim := rfl

theorem foldChain_cons (claim c0 c2 g : E) (ms : List (E × E × E)) :
    foldChain claim ((c0, c2, g) :: ms) = foldChain (foldClaimRound claim c0 c2 g) ms := by
  simp only [foldChain, List.foldl_cons]

/-- Each "FOLD round" view holds two coefficients `c0, c2` and draws `g`, as `heard` reads it. -/
def HeardRounds : List Fmt.Entry → List Fmt.RoundView → List (E × E × E) → Prop
  | [], [], [] => True
  | e :: es, r :: rs, (c0, c2, g) :: ms =>
    HeardMeans "FOLD round" 2 e r 0 [c0, c2] g ∧ HeardRounds es rs ms
  | _, _, _ => False

theorem roundsMeans_iff : ∀ (es : List Fmt.Entry) (rs : List Fmt.RoundView) (claim : E)
    (gs : List E) (cl : E),
    RoundsMeans es rs claim gs cl ↔
      ∃ ms, HeardRounds es rs ms ∧ gs = ms.map (·.2.2) ∧ cl = foldChain claim ms
  | [], [], claim, gs, cl => by
    simp only [RoundsMeans]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], trivial, rfl, rfl⟩
    · rintro ⟨ms, hm, rfl, rfl⟩
      cases ms with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => exact absurd hm (by simp [HeardRounds])
  | e :: es, r :: rs, claim, gs, cl => by
    simp only [RoundsMeans]
    constructor
    · rintro ⟨c0, c2, g, gs', h1, h2, rfl⟩
      obtain ⟨ms, hm, e1, e2⟩ := (roundsMeans_iff es rs _ gs' cl).1 h2
      refine ⟨(c0, c2, g) :: ms, ⟨h1, hm⟩, ?_, ?_⟩
      · rw [e1, List.map_cons]
      · rw [e2, foldChain_cons]
    · rintro ⟨ms, hm, e1, e2⟩
      match ms, hm with
      | (c0, c2, g) :: ms, ⟨h1, hm⟩ =>
        refine ⟨c0, c2, g, ms.map (·.2.2), h1,
          (roundsMeans_iff es rs _ _ _).2 ⟨ms, hm, rfl, ?_⟩, ?_⟩
        · rw [e2, foldChain_cons]
        · rw [e1, List.map_cons]
  | [], _ :: _, _, _, _ => by simp [RoundsMeans, HeardRounds]
  | _ :: _, [], _, _, _ => by simp [RoundsMeans, HeardRounds]

/-- The fold's shape at a link's closing (`closing`'s call of `fold`). -/
def shapeOf (f : ReqFrame) (G : ReqGroup) (lay : GroupLayout) : FoldShape :=
  ioppFoldShape { code := f.shape.code, maskCode := f.shape.maskCode, k := G.k, h := G.h } lay

/-- **The frame behind a closing**: the new single rows (`foldOutput` at the running claim of the
rounds), no mask, the next link. -/
def closeOut (f : ReqFrame) (G : ReqGroup) (lay : GroupLayout) (row : GroupRow) (m : Nat)
    (S2 : Statement) (sum eps : E) (ms : List (E × E × E)) : ReqFrame :=
  let rows := foldOutput S2 (shapeOf f G lay) row m eps (ms.map (·.2.2))
    (foldChain (maddE sum eps row.target) ms)
  { f with rows := rows, mask := none, link := f.link + 1, next := .first }

/-- **K10's guards**, each upstream's named guard (CloseMeans.lean), at the values the rows compute
with: the group `G`, the batched row `row` and its layout `lay`, the fresh mask `m`, the statement
`d2` behind, the sum and `eps` of "FOLD epsilon", the k rounds `ms`. None compares an element. -/
def Guards (owed : Option Nat) (f : ReqFrame) (S : Statement) (es : List Fmt.Entry)
    (rs : List Fmt.RoundView) (G : ReqGroup) (lay : GroupLayout) (row : GroupRow) (m : Nat)
    (d2 : _root_.Desc.Plain.DState Unit) (sum eps : E) (ms : List (E × E × E)) : Prop :=
  -- K10.owed
  owed = none ∧
  -- K10.link, K10.due
  (∃ L, f.shape.link[f.link]? = some L ∧ f.next = .laterOrClose ∧ f.moment = reqMoments L) ∧
  -- K10.group
  f.groups[f.link]? = some G ∧
  -- K10.mask
  f.mask = some m ∧
  -- K10.stretch (2 + k entries and rounds)
  ∃ eB eE eR rB rE rR S1, es = eB :: eE :: eR ∧ rs = rB :: rE :: rR ∧
  -- the batching: beginRun's four, K10.layout, the round "BAT", K10.rows, K10.combine
  BatMeans S f.group eB rB row lay S1 ∧
  -- K10.kh
  (lay.k = G.k ∧ lay.h = G.h) ∧
  -- K10.stretch (the fold's side)
  (eR.length = (shapeOf f G lay).layout.k ∧ rR.length = (shapeOf f G lay).layout.k) ∧
  -- K10.norows
  (∀ e ∈ eE :: eR, e.rows = 0) ∧
  -- K10.shape, K10.maskfits
  Own.foldShapeFits S1 (shapeOf f G lay) = true ∧ Own.foldMaskFits S1 (shapeOf f G lay) m = true ∧
  -- spendAsMask's four, and its effect
  (∀ c ∈ Ground.spendAsMaskL S1 m, c.2 = true) ∧ Ground.spendAsMaskP (onSt S1) m = some d2 ∧
  -- the round "FOLD epsilon"
  HeardMeans "FOLD epsilon" 1 eE rE 0 [sum] eps ∧
  -- K10.rowfits
  Own.foldRowFits d2.st (shapeOf f G lay) row = true ∧
  -- the k rounds "FOLD round"
  HeardRounds eR rR ms

/-- **Upstream's closing of a link says yes just if K10's guards hold**, and then the frame behind
is `closeOut` (claim `foldChain`, challenges the rounds' draws) and the statement behind is `d2`'s. -/
theorem closeFrame_ok_iff (owed : Option Nat) (f : ReqFrame) (S : Statement) (es : List Fmt.Entry)
    (rs : List Fmt.RoundView) (f' : ReqFrame) (S' : Statement) :
    closeFrame owed f S es rs = .ok (f', S') ↔
      ∃ G lay row m d2 sum eps ms, Guards owed f S es rs G lay row m d2 sum eps ms ∧
        f' = closeOut f G lay row m d2.st sum eps ms ∧ S' = d2.st := by
  rw [closeFrame_iff]
  constructor
  · rintro ⟨ho, L, hL, G, hG, ⟨hn, hmo⟩, rows, ⟨eB, es', rB, rs', he, hr, m, hm, row, lay, S1, hB,
      hkh, ⟨eE, eR, rE, rR, he', hr', hst, hno, hsh, hmf, hsp, d2, hd2, sum, eps, hE, hrf, gamma,
      claim, hR, hout, hS'⟩⟩, hf'⟩
    obtain ⟨ms, hms, rfl, rfl⟩ := (roundsMeans_iff _ _ _ _ _).1 hR
    subst he' hr'
    refine ⟨G, lay, row, m, d2, sum, eps, ms, ⟨ho, ⟨L, hL, hn, hmo⟩, hG, hm, eB, eE, eR, rB, rE, rR,
      S1, he, hr, hB, hkh, hst, hno, hsh, hmf, hsp, hd2, hE, hrf, hms⟩, ?_, hS'⟩
    rw [hf', hout]
    rfl
  · rintro ⟨G, lay, row, m, d2, sum, eps, ms, ⟨ho, ⟨L, hL, hn, hmo⟩, hG, hm, eB, eE, eR, rB, rE,
      rR, S1, he, hr, hB, hkh, hst, hno, hsh, hmf, hsp, hd2, hE, hrf, hms⟩, hf', hS'⟩
    refine ⟨ho, L, hL, G, hG, ⟨hn, hmo⟩, _, ⟨eB, eE :: eR, rB, rE :: rR, he, hr, m, hm, row, lay,
      S1, hB, hkh, ⟨eE, eR, rE, rR, rfl, rfl, hst, hno, hsh, hmf, hsp, d2, hd2, sum, eps, hE, hrf,
      _, _, (roundsMeans_iff _ _ _ _ _).2 ⟨ms, hms, rfl, rfl⟩, rfl, hS'⟩⟩, hf'⟩

/-- **The block's decision** (`(kind P).decide`, 2 + k rounds) says yes just if the closing does. -/
theorem kind_ok_iff {Cl : Type} (P : Par) (s s' : Rec) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) :
    ((kind (Cl := Cl)) P).decide s rs gs = .ok s' ↔
      ∃ G lay row m d2 sum eps ms, Guards s.owed s.frame s.st (entries P) rs G lay row m d2 sum eps ms ∧
        s' = ⟨none, closeOut s.frame G lay row m d2.st sum eps ms, d2.st⟩ := by
  rw [kind_decide_iff]
  constructor
  · rintro ⟨⟨f', S'⟩, h, rfl⟩
    obtain ⟨G, lay, row, m, d2, sum, eps, ms, hg, rfl, rfl⟩ := (closeFrame_ok_iff _ _ _ _ _ _ _).1 h
    exact ⟨G, lay, row, m, d2, sum, eps, ms, hg, rfl⟩
  · rintro ⟨G, lay, row, m, d2, sum, eps, ms, hg, rfl⟩
    exact ⟨_, (closeFrame_ok_iff _ _ _ _ _ _ _).2 ⟨G, lay, row, m, d2, sum, eps, ms, hg, rfl, rfl⟩,
      rfl⟩

/-- 2 + k rounds. -/
theorem kind_rounds {Cl : Type} (P : Par) : ((kind (Cl := Cl)) P).rounds.length = 2 + P.k :=
  kind_rounds_length P

/-- **K10 consumes its link's open rows**: a yes leaves the frame's group marked as in its test and
without open rows (job 3's `closeFrame_clears`, here on upstream's `closeFrame_st`). -/
theorem closeFrame_clears {owed : Option Nat} {f : ReqFrame} {S : Statement} {es : List Fmt.Entry}
    {rs : List Fmt.RoundView} {out : ReqFrame × Statement} (h : closeFrame owed f S es rs = .ok out) :
    ∃ G, S.groups[f.group]? = some G ∧
      out.2.groups[f.group]? = some { G with inRun := true, rows := #[] } := by
  obtain ⟨G, id, _, hG, hS⟩ := closeFrame_st h
  exact ⟨G, hG, by rw [hS]; exact behind_group S f.group G id hG⟩

/-! ## 2. The arithmetic, read in the field -/

/-- The field reading of upstream's laws is `Round.tw`. -/
theorem gl_val (a : E) : Model.Reading.gl.val a = tw a := rfl

theorem tw_madd (a s x : E) : tw (maddE a s x) = tw a + tw s * tw x := maddE_val Model.Reading.gl a s x

/-- **The bridge from the fold's round to the shared round gadget**: `foldClaimRound` is the plain
weight of degree 2 completed at the claim and evaluated at `g` (read in the field). -/
theorem foldClaimRound_tie (claim c0 c2 g : E) :
    tw (foldClaimRound claim c0 c2 g) =
      tw (Psc.polyAt ((Psc.Weight.plain 3).complete [c0, c2] claim) g) := by
  rw [FlashVerify.Round.tw_polyAt]
  simp only [foldClaimRound, Psc.Weight.complete, Psc.Weight.plain, tw_add, tw_sub, tw_mul]
  simp only [List.take, List.drop, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, tw_mul, tw_sub, tw_one, FlashVerify.Round.tw_dot, tw_add, tw_zero,
    FlashVerify.Round.polyM, FlashVerify.Round.dotM, List.replicate, List.foldr, List.zip_cons_cons,
    List.zip_nil_right, List.sum_cons, List.sum_nil]
  ring

theorem foldClaimRound_tw (claim c0 c2 g : E) :
    tw (foldClaimRound claim c0 c2 g) =
      FlashVerify.Round.roundM 1 ((Psc.Weight.plain 3).moment.map tw) [tw c0, tw c2] (tw claim)
        (tw g) := by
  rw [foldClaimRound_tie, FlashVerify.Round.round_tie _ rfl]
  rfl

/-- The batched row's target reads as the sum of `x^i` times row `i`'s target. No premise on the
rows: the target is touched only by `rowInto`'s last line. -/
theorem batch_target (S : Statement) (g : Nat) (input : RunInput) (x : E) (out : GroupRow)
    (h : Own.batch S g input x = some out) :
    tw out.target = hornerSum (tw x) (input.rows.toList.map fun r => tw r.target) := by
  rw [← Own.batch_agrees] at h
  unfold Bat.combine at h
  dsimp only at h
  rw [← Array.foldlM_toList] at h
  obtain ⟨s, hs, hlast⟩ := Option.bind_eq_some_iff.1 h
  have hl := addToGroupRow_target Model.Reading.gl S input.layout s.2.1 oneE s.1 out hlast
  have key : ∀ (l : List Row) (s0 s' : GroupRow × Row × E),
      l.foldlM (fun (s : GroupRow × Row × E) r => do
        let acc ← addToGroupRow S input.layout { r with units := #[], runs := #[] } s.2.2 s.1
        pure (acc, s.2.1.addScaled { units := r.units, runs := r.runs } s.2.2, mulE s.2.2 x))
        s0 = some s' →
      tw s'.1.target + tw s'.2.1.target =
        tw s0.1.target + tw s0.2.1.target + tw s0.2.2 * hornerSum (tw x) (l.map fun r => tw r.target) := by
    intro l
    induction l with
    | nil =>
      intro s0 s' h0
      simp only [List.foldlM_nil, pure, Option.some.injEq] at h0
      subst h0
      simp [hornerSum]
    | cons r l ih =>
      intro s0 s' h0
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h0
      obtain ⟨s1, h1, h2⟩ := h0
      obtain ⟨acc, ha, e⟩ := h1
      simp only [pure, Option.some.injEq] at e
      subst e
      have hacc := addToGroupRow_target Model.Reading.gl S input.layout _ s0.2.2 s0.1 acc ha
      have hrow := Row.target_addScaled Model.Reading.gl s0.2.1 { units := r.units, runs := r.runs } s0.2.2
      rw [ih _ _ h2]
      simp only [gl_val] at hacc hrow
      simp only [hacc, hrow, tw_mul, List.map_cons, hornerSum]
      have : tw ({ units := r.units, runs := r.runs } : Row).target = 0 := tw_zero
      rw [this]
      ring
  have k := key _ _ _ hs
  simp only [gl_val] at hl
  rw [hl, tw_one, mul_one, k]
  simp [tw_zero, tw_one]

/-- The batched mask vector, at every index of the group's mask table, reads as the sum of `x^i`
times what row `i` adds there (upstream's `combine_mask_sum`, under its premises on the layout and
the rows). -/
theorem batch_mask (S : Statement) (g : Nat) (input : RunInput) (x : E) (out : GroupRow)
    (h : Own.batch S g input x = some out) (hL : MaskBlocksOk S input.layout)
    (hr : ∀ r ∈ input.rows.toList, RowFits S r ∧ MaskFits S input.layout r) (J : Nat)
    (hJ : J < 2 ^ (input.layout.h + input.layout.logEllZk)) :
    tw (out.d.getD J zeroE) = hornerSum (tw x) (input.rows.toList.map fun r =>
      r.maskSum Model.Reading.gl S input.layout oneE J) :=
  combine_mask_sum Model.Reading.gl S g input x out (by rw [Own.batch_agrees]; exact h) hL hr J hJ

/-- With no mask-row variable the new old-mask row is the batched mask vector times one scalar. -/
theorem foldMaskForm_zero (d : Array E) (eps : E) (gamma : List E) :
    foldMaskForm 0 d eps gamma = d.map (fun v => mulE v (gamma.foldl mulE eps)) := by
  simp [foldMaskForm, foldLow]

theorem tw_foldl_mul : ∀ (gamma : List E) (eps : E),
    tw (gamma.foldl mulE eps) = tw eps * (gamma.map tw).prod
  | [], eps => by simp
  | g :: gamma, eps => by
    rw [List.foldl_cons, tw_foldl_mul gamma, tw_mul, List.map_cons, List.prod_cons, mul_assoc]

/-- Each entry of `d.map (mulE · s)`, read in the field (at any index: beyond the end both sides
read 0). -/
theorem tw_map_mul_getD (d : Array E) (s : E) (J : Nat) :
    tw ((d.map fun v => mulE v s).getD J zeroE) = tw (d.getD J zeroE) * tw s := by
  by_cases hJ : J < d.size
  · simp [Array.getD, hJ, tw_mul]
  · simp [Array.getD, hJ, tw_zero]

/-- What the closing hands on, field by field. -/
theorem closeOut_target (f : ReqFrame) (G : ReqGroup) (lay : GroupLayout) (row : GroupRow) (m : Nat)
    (S2 : Statement) (sum eps : E) (ms : List (E × E × E)) :
    (closeOut f G lay row m S2 sum eps ms).rows.target = foldChain (maddE sum eps row.target) ms :=
  rfl

theorem closeOut_gamma (f : ReqFrame) (G : ReqGroup) (lay : GroupLayout) (row : GroupRow) (m : Nat)
    (S2 : Statement) (sum eps : E) (ms : List (E × E × E)) :
    (closeOut f G lay row m S2 sum eps ms).rows.gamma = ms.map (·.2.2) := rfl

theorem closeOut_d0 (f : ReqFrame) (G : ReqGroup) (lay : GroupLayout) (row : GroupRow) (m : Nat)
    (S2 : Statement) (sum eps : E) (ms : List (E × E × E)) :
    (closeOut f G lay row m S2 sum eps ms).rows.d[0]? =
      some (foldMaskForm G.h row.d eps (ms.map (·.2.2))) := rfl

theorem closeOut_link (f : ReqFrame) (G : ReqGroup) (lay : GroupLayout) (row : GroupRow) (m : Nat)
    (S2 : Statement) (sum eps : E) (ms : List (E × E × E)) :
    (closeOut f G lay row m S2 sum eps ms).link = f.link + 1 ∧
      (closeOut f G lay row m S2 sum eps ms).mask = none ∧
      (closeOut f G lay row m S2 sum eps ms).next = .first := ⟨rfl, rfl, rfl⟩

/-- The batching inside `Guards`, at the begun run `(input, d)` and the BAT draw `x`: the batched
row is `Own.batch d.st g input x`, its layout `input.layout`. -/
theorem guards_batch {owed : Option Nat} {f : ReqFrame} {S : Statement} {es : List Fmt.Entry}
    {rB : Fmt.RoundView} {rs : List Fmt.RoundView} {G : ReqGroup} {lay : GroupLayout}
    {row : GroupRow} {m : Nat} {d2 : _root_.Desc.Plain.DState Unit} {sum eps : E}
    {ms : List (E × E × E)} (hg : Guards owed f S es (rB :: rs) G lay row m d2 sum eps ms)
    {input : RunInput} {d : _root_.Desc.Plain.DState Unit} {x : E}
    (hb : Ground.beginRunP (onSt S) f.group = some (input, d))
    (hx : ∃ t, rB.drawn.elems = [t] ∧ x = E.ofTriple t) :
    Own.batch d.st f.group input x = some row ∧ lay = input.layout := by
  obtain ⟨-, -, -, -, eB, eE, eR, rB', rE, rR, S1, -, hr, hB, -⟩ := hg
  obtain ⟨-, input', d', hb', xs, x', hH, -, hc, hl, -⟩ := hB
  obtain ⟨rfl, -⟩ := List.cons.inj hr
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨-, -, -, -, -, -, t', ht', rfl⟩ := hH
  rw [ht] at ht'
  obtain ⟨rfl, -⟩ := List.cons.inj ht'
  exact ⟨hc, hl⟩

/-! ## 3. Chains of rows, read in the field

A chain of `n` rows is `n` uses of one gadget, row `i` reading cells `i` and writing cells `i + 1`;
the lemmas are generic in `n` (nothing is unrolled). -/

/-- **The BAT chain**: `A (i+1) = A i + W i · T i`, `W (i+1) = W i · y` over a list gives the sum of
`y^i` times the list's entries. -/
theorem horner_chain (y : Cb.Gl.E) : ∀ (ts : List Cb.Gl.E) (A W T : ℕ → Cb.Gl.E),
    (∀ i < ts.length, A (i + 1) = A i + W i * T i ∧ W (i + 1) = W i * y) →
    (∀ i (h : i < ts.length), T i = ts[i]) →
    A ts.length = A 0 + W 0 * hornerSum y ts
  | [], A, W, T, _, _ => by simp [hornerSum]
  | t :: ts, A, W, T, hs, hT => by
    have ih := horner_chain y ts (fun i => A (i + 1)) (fun i => W (i + 1)) (fun i => T (i + 1))
      (fun i hi => hs (i + 1) (by simp; omega)) (fun i hi => hT (i + 1) (by simp; omega))
    simp only [List.length_cons] at ih ⊢
    rw [ih, (hs 0 (by simp)).1, (hs 0 (by simp)).2, hT 0 (by simp)]
    simp only [List.getElem_cons_zero, hornerSum]
    ring

/-- **The fold chain**: rounds of the shared round gadget at the plain weight of degree 2 give
upstream's running claim `foldChain`. -/
theorem fold_chain : ∀ (ms : List (E × E × E)) (claim : E) (C : ℕ → Cb.Gl.E),
    C 0 = tw claim →
    (∀ i (h : i < ms.length), C (i + 1) = FlashVerify.Round.roundM 1
      ((Psc.Weight.plain 3).moment.map tw) [tw ms[i].1, tw ms[i].2.1] (C i) (tw ms[i].2.2)) →
    C ms.length = tw (foldChain claim ms)
  | [], claim, C, h0, _ => by simpa [foldChain_nil] using h0
  | (c0, c2, g) :: ms, claim, C, h0, hs => by
    have h1 : C 1 = tw (foldClaimRound claim c0 c2 g) := by
      rw [hs 0 (by simp), h0, foldClaimRound_tw]
      rfl
    have ih := fold_chain ms (foldClaimRound claim c0 c2 g) (fun i => C (i + 1)) h1
      (fun i hi => hs (i + 1) (by simp; omega))
    simp only [List.length_cons] at ih ⊢
    rw [ih, foldChain_cons]

/-- **The `s` chain**: `S (i+1) = S i · g_i` from `eps` gives `eps · g_1 ⋯ g_k`. -/
theorem s_chain : ∀ (gs : List E) (eps : E) (Sx : ℕ → Cb.Gl.E),
    Sx 0 = tw eps → (∀ i (h : i < gs.length), Sx (i + 1) = Sx i * tw gs[i]) →
    Sx gs.length = tw (gs.foldl mulE eps)
  | [], eps, Sx, h0, _ => by simpa using h0
  | g :: gs, eps, Sx, h0, hs => by
    have h1 : Sx 1 = tw (mulE eps g) := by rw [hs 0 (by simp), h0, tw_mul]; rfl
    have ih := s_chain gs (mulE eps g) (fun i => Sx (i + 1)) h1
      (fun i hi => hs (i + 1) (by simp; omega))
    simp only [List.length_cons] at ih ⊢
    rw [ih, List.foldl_cons]

/-! ## 4. The rows' gadgets

All specs are in `Cb.Gl.E` (`E3.toE` of three cells). FOLD epsilon is `E3.MAdd`, a FOLD round is
`Round.PscRound 2 1` with the plain weight's three moments as constant cells, the `s` update and the
`d[0]` entries are `E3.Mul`. BAT's row is the one new gadget. -/

section Gadgets
open FlashVerify.E3 (Ext toE P witnessEq addV mulExpr maddSpec mulSpec)

/-- A BAT row's input: the running sum, the weight `x^i`, row `i`'s target (or, for a mask entry,
what row `i` adds there), the draw `x`. -/
structure BatIn (F : Type) where
  acc : Ext F
  w : Ext F
  t : Ext F
  x : Ext F
deriving ProvableStruct

structure BatOut (F : Type) where
  acc : Ext F
  w : Ext F
deriving ProvableStruct

def batMain (i : Var BatIn (F P)) : Circuit (F P) (Var BatOut (F P)) := do
  let acc ← witnessEq (addV i.acc (mulExpr i.w i.t))
  let w ← witnessEq (mulExpr i.w i.x)
  return ⟨acc, w⟩

instance batElaborated : ElaboratedCircuit (F P) BatIn BatOut batMain := by
  elaborate_circuit

/-- **BAT's row**: `acc' = acc + w · t`, `w' = w · x`. -/
def batSpec (i : BatIn (F P)) (o : BatOut (F P)) : Prop :=
  toE o.acc = toE i.acc + toE i.w * toE i.t ∧ toE o.w = toE i.w * toE i.x

theorem bat_soundness : Soundness (F P) batMain (fun _ => True) batSpec := by
  circuit_proof_start [batMain, witnessEq, addV, mulExpr]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h_holds
  constructor
  · apply Code.Cubic.ext
    · simp only [toE, Code.Cubic.add_c0, Code.Cubic.mul_c0]; exact h0
    · simp only [toE, Code.Cubic.add_c1, Code.Cubic.mul_c1]; exact h1
    · simp only [toE, Code.Cubic.add_c2, Code.Cubic.mul_c2]; exact h2
  · apply Code.Cubic.ext
    · simp only [toE, Code.Cubic.mul_c0]; exact h3
    · simp only [toE, Code.Cubic.mul_c1]; exact h4
    · simp only [toE, Code.Cubic.mul_c2]; exact h5

theorem bat_completeness : Completeness (F P) batMain (fun _ => True) := by
  circuit_proof_start [batMain, witnessEq, addV, mulExpr]
  simp_all

def BatStep : FormalCircuit (F P) BatIn BatOut where
  main := batMain
  Spec := batSpec
  soundness := bat_soundness
  completeness := bat_completeness

/-- Six cells: two elements, each three witnessed coordinates. -/
theorem bat_localLength (i : Var BatIn (F P)) : BatStep.localLength i = 6 := by
  simp only [BatStep, circuit_norm]

/-! ## 5. The lane theorem -/

/-- **K10, lane level.** At K10's guards (upstream's named guards, none of which reads an element),
with the begun run `(input, d)` and the BAT draw `x`:
* BAT: `n = input.rows.size` rows of `BatStep`, from `acc = 0`, `w = 1`, row `i`'s target cell
  reading as row `i`'s target and the draw cell as `x`;
* FOLD epsilon: `MAdd` of the sum, `eps` and BAT's last `acc`;
* k FOLD rounds of `PscRound 2 1` (moments: the plain weight's; sent: `c0, c2`; challenge `g`),
  row `i` reading claim cell `i` and writing cell `i + 1`, and k `Mul` rows for `s`;

then **upstream's closing returns `closeOut`** (and the statement `d2`'s), and the cells read as
what it hands on: the new claim `rows.target`, the challenges `rows.gamma`, and `s` with
`d[0] = foldMaskForm h row.d eps γ` (at `h = 0`, `d[0][J] = row.d[J] · s`, `k10_mask`). -/
theorem k10_sound {owed : Option Nat} {f : ReqFrame} {S : Statement} {es : List Fmt.Entry}
    {rB : Fmt.RoundView} {rs : List Fmt.RoundView} {G : ReqGroup} {lay : GroupLayout}
    {row : GroupRow} {m : Nat} {d2 : _root_.Desc.Plain.DState Unit} {sum eps : E}
    {ms : List (E × E × E)} (hg : Guards owed f S es (rB :: rs) G lay row m d2 sum eps ms)
    {input : RunInput} {d : _root_.Desc.Plain.DState Unit} {x : E}
    (hb : Ground.beginRunP (onSt S) f.group = some (input, d))
    (hx : ∃ t, rB.drawn.elems = [t] ∧ x = E.ofTriple t)
    -- BAT
    (A W T : ℕ → Ext (F P)) (xc : Ext (F P))
    (hbat : ∀ i < input.rows.size, batSpec ⟨A i, W i, T i, xc⟩ ⟨A (i + 1), W (i + 1)⟩)
    (hA0 : toE (A 0) = 0) (hW0 : toE (W 0) = 1) (hxc : toE xc = tw x)
    (hT : ∀ i (h : i < input.rows.size), toE (T i) = tw input.rows[i].target)
    -- FOLD epsilon
    (sumc epsc : Ext (F P)) (C : ℕ → Ext (F P)) (hsum : toE sumc = tw sum) (heps : toE epsc = tw eps)
    (hstart : maddSpec ⟨sumc, epsc, A input.rows.size⟩ (C 0))
    -- the k FOLD rounds and the s chain
    (R : ℕ → FlashVerify.Round.RoundIn 2 3 (F P)) (Sx : ℕ → Ext (F P))
    (hround : ∀ i (h : i < ms.length), FlashVerify.Round.roundSpec 2 1 (R i) (C (i + 1)) ∧
      (R i).claim = C i ∧ (R i).mom.toList.map toE = (Psc.Weight.plain 3).moment.map tw ∧
      (R i).sent.toList.map toE = [tw ms[i].1, tw ms[i].2.1] ∧ toE (R i).r = tw ms[i].2.2)
    (hS0 : Sx 0 = epsc) (hs : ∀ i < ms.length, mulSpec ⟨Sx i, (R i).r⟩ (Sx (i + 1))) :
    closeFrame owed f S es (rB :: rs) =
        .ok (closeOut f G lay row m d2.st sum eps ms, d2.st) ∧
      toE (C ms.length) = tw (closeOut f G lay row m d2.st sum eps ms).rows.target ∧
      (closeOut f G lay row m d2.st sum eps ms).rows.gamma = ms.map (·.2.2) ∧
      toE (Sx ms.length) = tw ((ms.map (·.2.2)).foldl mulE eps) := by
  have hok := (closeFrame_ok_iff _ _ _ _ _ _ _).2 ⟨G, lay, row, m, d2, sum, eps, ms, hg, rfl, rfl⟩
  obtain ⟨hbatch, -⟩ := guards_batch hg hb hx
  -- BAT: the last acc reads as the batched row's target
  have hacc : toE (A input.rows.size) = tw row.target := by
    rw [batch_target _ _ _ _ _ hbatch]
    have e := horner_chain (tw x) (input.rows.toList.map fun r => tw r.target)
      (fun i => toE (A i)) (fun i => toE (W i)) (fun i => toE (T i))
      (fun i hi => by
        simp only [List.length_map, Array.length_toList] at hi
        obtain ⟨h1, h2⟩ := hbat i hi
        refine ⟨h1, ?_⟩
        show toE (W (i + 1)) = toE (W i) * tw x
        rw [← hxc]
        exact h2)
      (fun i hi => by
        simp only [List.length_map, Array.length_toList] at hi
        dsimp only
        rw [hT i hi]
        simp)
    simp only [List.length_map, Array.length_toList] at e
    rw [e, hA0, hW0, zero_add, one_mul]
  -- FOLD: the start claim, then the rounds
  have hC0 : toE (C 0) = tw (maddE sum eps row.target) := by
    rw [hstart, tw_madd, hsum, heps, hacc]
  have hC := fold_chain ms (maddE sum eps row.target) (fun i => toE (C i)) hC0 (fun i hi => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hround i hi
    dsimp only
    rw [h1, h2, h3, h4, h5])
  refine ⟨hok, ?_, rfl, ?_⟩
  · rw [closeOut_target]; exact hC
  · have e := s_chain (ms.map (·.2.2)) eps (fun i => toE (Sx i)) (by dsimp only; rw [hS0, heps])
      (fun i hi => ?_)
    · simpa only [List.length_map] using e
    simp only [List.length_map] at hi
    dsimp only
    rw [hs i hi]
    simp only [List.getElem_map]
    rw [(hround i hi).2.2.2.2]

/-- **The new `d[0]` at `h = 0`**: per index `J` of the group's mask table, a chain of `MAdd` rows
over the batched rows (`D J (i+1) = D J i + W i · M J i`, the same weights `W` as BAT's, `M J i`
reading as what row `i` adds at `J`: upstream's `Row.maskSum`), then one `Mul` by `s`, reads as
entry `J` of the closing's new `d[0]`. Premises on the layout and the rows: `combine_mask_sum`'s. -/
theorem k10_mask {owed : Option Nat} {f : ReqFrame} {S : Statement} {es : List Fmt.Entry}
    {rB : Fmt.RoundView} {rs : List Fmt.RoundView} {G : ReqGroup} {lay : GroupLayout}
    {row : GroupRow} {m : Nat} {d2 : _root_.Desc.Plain.DState Unit} {sum eps : E}
    {ms : List (E × E × E)} (hg : Guards owed f S es (rB :: rs) G lay row m d2 sum eps ms)
    {input : RunInput} {d : _root_.Desc.Plain.DState Unit} {x : E}
    (hb : Ground.beginRunP (onSt S) f.group = some (input, d))
    (hx : ∃ t, rB.drawn.elems = [t] ∧ x = E.ofTriple t)
    (hh : G.h = 0) (hL : MaskBlocksOk d.st input.layout)
    (hr : ∀ r ∈ input.rows.toList, RowFits d.st r ∧ MaskFits d.st input.layout r)
    (J : Nat) (hJ : J < 2 ^ (input.layout.h + input.layout.logEllZk))
    (W : ℕ → Ext (F P)) (xc : Ext (F P)) (hW0 : toE (W 0) = 1) (hxc : toE xc = tw x)
    (hW : ∀ i < input.rows.size, toE (W (i + 1)) = toE (W i) * toE xc)
    (D M : ℕ → Ext (F P)) (hD0 : toE (D 0) = 0)
    (hD : ∀ i < input.rows.size, maddSpec ⟨D i, W i, M i⟩ (D (i + 1)))
    (hM : ∀ i (h : i < input.rows.size),
      toE (M i) = input.rows[i].maskSum Model.Reading.gl d.st input.layout oneE J)
    (sc out : Ext (F P)) (hsc : toE sc = tw ((ms.map (·.2.2)).foldl mulE eps))
    (hout : mulSpec ⟨D input.rows.size, sc⟩ out) :
    ∃ v, (closeOut f G lay row m d2.st sum eps ms).rows.d[0]? = some v ∧
      toE out = tw (v.getD J zeroE) := by
  obtain ⟨hbatch, -⟩ := guards_batch hg hb hx
  refine ⟨_, closeOut_d0 _ _ _ _ _ _ _ _ _, ?_⟩
  rw [hh, foldMaskForm_zero, tw_map_mul_getD, batch_mask _ _ _ _ _ hbatch hL hr J hJ, hout, hsc]
  congr 1
  have e := horner_chain (tw x) (input.rows.toList.map fun r =>
      r.maskSum Model.Reading.gl d.st input.layout oneE J)
    (fun i => toE (D i)) (fun i => toE (W i)) (fun i => toE (M i))
    (fun i hi => by
      simp only [List.length_map, Array.length_toList] at hi
      refine ⟨hD i hi, ?_⟩
      show toE (W (i + 1)) = toE (W i) * tw x
      rw [hW i hi, hxc])
    (fun i hi => by
      simp only [List.length_map, Array.length_toList] at hi
      dsimp only
      rw [hM i hi]
      simp)
  simp only [List.length_map, Array.length_toList] at e
  rw [e, hD0, hW0, zero_add, one_mul]

end Gadgets

end FlashVerify.Lane.Batch.K10
