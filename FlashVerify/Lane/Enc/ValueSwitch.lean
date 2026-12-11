import FlashVerify.Serial.ValueLawRel
import Johnson.Desc.Own.SwitchRows

/-!
# Enc-SW: the value law's switch and sample parts (`openRowV`, `sampleRowV`, `formTie_switch`)

Design: `docs/lane-notes/value-law-r2.md` §2, §9; survey and open premises:
`docs/lane-notes/SW-VL.md`.

- **Where the forms come from (upstream).** The K2 block (`First.K2.decideWith`, three arms) pushes
  an empty group (`newGroupP`), sends the new messages (`sendP`: their `sampleRows` have no forms),
  and adds `Own.swRows … = carried :: oldSamples ++ gens.flatten` to it (`switchBehind`,
  `Tw/K2/Switch.lean:253-255`). The carried row's forms are `switchLift old.c` then the old kept
  forms unchanged (`swCarried_forms`, proved here); `old` is the frame copy's `rows`.
- **`rowSrc`** splits a group's rows by plan counts: row 0 carried, then the old sample rows, then
  `nDraw × nGen` generator rows (draw `i`, row `j`), then door rows (Batch's).
- **`openRowV`** reads the carried value through `carriedOf` (only `recipeV` matters:
  `carriedOf_eq_R`), lifted by `liftV` (the needed `ValOps` extension mirroring `switchLift`); a
  generator row reads `h.cur.pos`; an old sample row reads the closed blobs; door rows are `doorV`.
- **`sampleRowV` is zero**: every writer of `sampleRows` (`admitP` via `Own.formMade`) writes rows
  with no forms, so no `.sample` position holds a form; old forms at `.sample` positions move with
  zero value on both sides.

`formTie_switch`: the tie moves over the switch, the hist moving by `Hist.setCur (some pos) seeds`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Enc.ValueSwitch

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open FlashVerify.Serial
open FlashVerify.Serial.ValueLaw

/-! ## 1. Row forms of the switch (structure only) -/

theorem foldl_forms {β : Type} (F : Row → β → Row) (hF : ∀ r b, (F r b).forms = r.forms) :
    ∀ (l : List β) (a : Row), (l.foldl F a).forms = a.forms
  | [], _ => rfl
  | b :: l, a => by rw [List.foldl_cons, foldl_forms F hF l, hF]

theorem addKept_forms (W : SwitchFrame) (r : Row) (k : KeptPlace) (c : Form) :
    (W.addKept r k c).forms = r.forms.push ⟨k.anew, c⟩ := by
  unfold SwitchFrame.addKept switchAddKept
  refine (foldl_forms _ ?_ _ _).trans rfl
  intro _ _; rfl

theorem restE_forms (r : Row) (g : Nat) (part : Part) (ps : List SwitchPiece) (d : Array E) :
    (switchAddRestE r g part ps d).forms = r.forms := by
  unfold switchAddRestE
  refine foldl_forms _ ?_ ps r
  intro _ _; rfl

theorem foldlM_kept_forms (W : SwitchFrame) :
    ∀ (ks : List KeptForm) (a b : Row),
      ks.foldlM (fun (r : Row) (f : KeptForm) =>
        (W.kept.find? (fun (kp : KeptPlace) => kp.old == f.oracle)).bind
          fun k => some (W.addKept r k f.c)) a = some b →
      b.forms.toList.map (·.c) = a.forms.toList.map (·.c) ++ ks.map (·.c)
  | [], a, b, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | x :: ks, a, b, h => by
    rw [List.foldlM_cons] at h
    simp only [Option.bind_eq_bind] at h
    cases hk : W.kept.find? (fun (kp : KeptPlace) => kp.old == x.oracle) with
    | none => rw [hk] at h; cases h
    | some kp =>
      rw [hk] at h
      simp only [Option.bind_some] at h
      rw [foldlM_kept_forms W ks _ b h, addKept_forms]
      simp

/-- **The carried row's forms**: `switchLift old.c`, then the old kept forms unchanged. -/
theorem swCarried_forms (W : SwitchFrame) (old : SingleRows) {r : Row}
    (h : Own.swCarried W old = some r) :
    r.forms.toList.map (·.c) =
      switchLift old.c W.code.logEll W.mainCut W.rowBits W.tableBits :: old.kept.toList.map (·.c) := by
  unfold Own.swCarried at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  generalize hb : Array.foldlM (m := Option) _ _ old.kept = ob at h
  cases ob with
  | none => simp at h
  | some b =>
    simp only [Option.bind_some, Option.some.injEq] at h
    subst h
    rw [← Array.foldlM_toList] at hb
    have e := foldlM_kept_forms W _ _ _ hb
    show ((List.range old.masks).foldl _ b).forms.toList.map (·.c) = _
    rw [foldl_forms _ (fun _ _ => restE_forms _ _ _ _ _) _ b, e]
    rfl

/-! ## 2. The carried value depends on `recipeV` only -/

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}

/-- Batch's `recipeV` type. -/
abbrev RecipeV (Pl : Type) (NL : Nat) (StageH : Type) (ops : ValOps) :=
  Pl → Hist NL StageH → Nat → LinkH → ops.V × (Nat → ops.V) → ops.V × (Nat → ops.V)

/-- Parts with only `recipeV` (the others zero): enough for `carriedOf`. -/
def partsOfRecipe (recipeV : RecipeV Pl NL StageH ops) : Parts Pl NL StageH ops :=
  ⟨recipeV, fun _ _ _ _ _ => ops.zero, fun _ _ _ _ _ => ops.zero⟩

/-- `carriedOf` from `recipeV` alone. -/
def carriedOfR (recipeV : RecipeV Pl NL StageH ops) (pl : Pl) (h : Hist NL StageH) (n : Nat) :
    ops.V × (Nat → ops.V) :=
  carriedOf (partsOfRecipe recipeV) pl h n

theorem carriedOf_eq_R (P : Parts Pl NL StageH ops) (pl : Pl) (h : Hist NL StageH) :
    ∀ n, carriedOf P pl h n = carriedOfR P.recipeV pl h n
  | 0 => rfl
  | n + 1 => by
    have ih := carriedOf_eq_R P pl h n
    unfold carriedOfR at ih ⊢
    simp only [carriedOf, ih]
    try rfl

/-! ## 3. `rowSrc`, `openRowV`, `sampleRowV` -/

/-- Where row `r` of a switched group comes from. `oldSample t`: the `t`-th old sample row of the
kept members (in `swOldSamples` order); `gen i j`: row `j` of `switchGenerators` at draw `i`;
`door d`: the `d`-th row added after the switch (Batch's door). -/
inductive RowSrc
  | carried
  | oldSample (t : Nat)
  | gen (i j : Nat)
  | door (d : Nat)
  deriving DecidableEq, Repr

/-- **The plan's counts for group `g`** (parameters; plan-derived): the link whose carried claim the
group lifts (its switch reads the frame copy with `link = linkOf g`), the old sample rows, the
position draws and the rows per draw. -/
structure SwPlan (Pl : Type) where
  linkOf : Pl → Nat → Nat
  nOld : Pl → Nat → Nat
  nDraw : Pl → Nat → Nat
  nGen : Pl → Nat → Nat

/-- **`rowSrc pl g r`**, plan-derived. -/
def rowSrc (SP : SwPlan Pl) (pl : Pl) (g r : Nat) : RowSrc :=
  if r = 0 then .carried
  else if r - 1 < SP.nOld pl g then .oldSample (r - 1)
  else if r - 1 - SP.nOld pl g < SP.nDraw pl g * SP.nGen pl g then
    .gen ((r - 1 - SP.nOld pl g) / SP.nGen pl g) ((r - 1 - SP.nOld pl g) % SP.nGen pl g)
  else .door (r - 1 - SP.nOld pl g - SP.nDraw pl g * SP.nGen pl g)

/-- **The switch's value pieces** (parameters). `liftV pl g` is `switchLift` under group `g`'s plan
frame on values (the `ValOps` extension); `oldSampleV pl g t cl` the `t`-th old sample row's form
from the closed blobs `cl` (their seeds); `genV pl g x j m` form `m` of generator row `j` at
position `x` (public: plan frame and `x`); `doorV` Batch's door rows. -/
structure SwVals (Pl : Type) (NL : Nat) (StageH : Type) (ops : ValOps) where
  liftV : Pl → Nat → ops.V → ops.V
  oldSampleV : Pl → Nat → Nat → (Nat → Option LinkH) → ops.V
  genV : Pl → Nat → Nat → Nat → Nat → ops.V
  doorV : Pl → Hist NL StageH → Nat → Nat → Nat → ops.V

/-- **`openRowV`**: form `m` of row `r` of group `g`, by `rowSrc`. -/
def openRowV (recipeV : RecipeV Pl NL StageH ops) (SP : SwPlan Pl) (SV : SwVals Pl NL StageH ops)
    (pl : Pl) (h : Hist NL StageH) (g r m : Nat) : ops.V :=
  match rowSrc SP pl g r with
  | .carried =>
    match m with
    | 0 => SV.liftV pl g (carriedOfR recipeV pl h (SP.linkOf pl g)).1
    | k + 1 => (carriedOfR recipeV pl h (SP.linkOf pl g)).2 k
  | .oldSample t =>
    match m with
    | 0 => SV.oldSampleV pl g t h.closedAt
    | _ + 1 => ops.zero
  | .gen i j =>
    match h.cur.pos.bind (fun p => p.draws[i]?) with
    | some x => SV.genV pl g x j m
    | none => ops.zero
  | .door d => SV.doorV pl h g d m

/-- **`sampleRowV`**: zero (sample rows hold no forms). -/
def sampleRowV : Pl → Hist NL StageH → Nat → Nat → Nat → ops.V := fun _ _ _ _ _ => ops.zero

/-- The parts with Enc-SW's open and sample rows. -/
def parts (recipeV : RecipeV Pl NL StageH ops) (SP : SwPlan Pl) (SV : SwVals Pl NL StageH ops) :
    Parts Pl NL StageH ops :=
  ⟨recipeV, openRowV recipeV SP SV, sampleRowV⟩

/-! ## 4. Helpers -/

theorem getElem?_flatten_uniform {α : Type} (n : Nat) :
    ∀ (gs : List (List α)), (∀ b ∈ gs, b.length = n) → ∀ r, r < gs.length * n →
      gs.flatten[r]? = (gs[r / n]?).bind (·[r % n]?)
  | [], _, r, hr => by simp at hr
  | b :: gs, hb, r, hr => by
    have hbl : b.length = n := hb b (by simp)
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hr
      · exact h0
    rw [List.flatten_cons]
    by_cases hrn : r < n
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hrn, Nat.mod_eq_of_lt hrn]
      try rfl
    · have hl : (b :: gs).length * n = gs.length * n + n := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [List.getElem?_append_right (by omega), hbl,
        getElem?_flatten_uniform n gs (fun b' hb' => hb b' (by simp [hb'])) (r - n) (by omega),
        Nat.div_eq_sub_div (a := r) hn (by omega), Nat.mod_eq_sub_mod (a := r) (by omega),
        List.getElem?_cons_succ]
      try rfl

theorem slotOf_eq_openRow {e : S} {q : FPos} {g r m : Nat} (h : slotOf e q = .openRow g r m) :
    q = .open g r m := by
  cases q with
  | sample o r' m' => simp [slotOf] at h
  | «open» g' r' m' => simp only [slotOf, FSlot.openRow.injEq] at h; rw [h.1, h.2.1, h.2.2]
  | rowsC cp => simp only [slotOf] at h; split at h <;> cases h
  | rowsKept cp k => simp only [slotOf] at h; split at h <;> cases h
  | finRowC => simp [slotOf] at h
  | finRowKept k => simp [slotOf] at h

/-- **Off the open rows, a slot's value does not read `h.cur`, when `sampleRowV` does not.**
The sample-row premise `hS` is needed: `Parts.RecipeLocal` constrains only `recipeV`, so a general
`P`'s `sampleRowV` may read `h.cur`. (A premise-free version was tried first and is false for that
reason; `docs/lane-notes/SW-VL.md`. For our `parts`, `sampleRowV` is constant zero, so `hS` is
`fun _ _ _ => rfl`.) -/
theorem valueOf_setCur_of (P : Parts Pl NL StageH ops) (hR : P.RecipeLocal) (pl : Pl)
    (h : Hist NL StageH) (pos : Option Positions) (seeds : List E)
    (hS : ∀ o r m, P.sampleRowV pl (h.setCur pos seeds) o r m = P.sampleRowV pl h o r m) :
    ∀ σ : FSlot, (∀ g r m, σ ≠ .openRow g r m) →
      valueOf P pl σ (h.setCur pos seeds) = valueOf P pl σ h
  | .closingC n, _ => by
    show (carriedOf P pl _ n).1 = (carriedOf P pl h n).1
    rw [carriedOf_congr P hR pl (h := h.setCur pos seeds) (h' := h) n (fun _ _ => rfl)]
  | .closingKept n k, _ => by
    show (carriedOf P pl _ n).2 k = (carriedOf P pl h n).2 k
    rw [carriedOf_congr P hR pl (h := h.setCur pos seeds) (h' := h) n (fun _ _ => rfl)]
  | .openRow g r m, hn => absurd rfl (hn g r m)
  | .sampleRow o r m, _ => hS o r m
  | .blank, _ => rfl

/-! ## 4b. `rowSrc` and `openRowV` by cases -/

section Eqns

variable (recipeV : RecipeV Pl NL StageH ops) (SP : SwPlan Pl) (SV : SwVals Pl NL StageH ops)
  (pl : Pl) (hi : Hist NL StageH) {g : Nat}

theorem rowSrc_zero : rowSrc SP pl g 0 = .carried := by simp [rowSrc]

theorem rowSrc_old {t : Nat} (ht : t < SP.nOld pl g) : rowSrc SP pl g (t + 1) = .oldSample t := by
  simp [rowSrc, ht]

theorem rowSrc_gen {t : Nat} (h1 : ¬ t < SP.nOld pl g)
    (h2 : t - SP.nOld pl g < SP.nDraw pl g * SP.nGen pl g) :
    rowSrc SP pl g (t + 1) =
      .gen ((t - SP.nOld pl g) / SP.nGen pl g) ((t - SP.nOld pl g) % SP.nGen pl g) := by
  simp [rowSrc, h1, h2]

theorem openRowV_carried_zero {r : Nat} (hs : rowSrc SP pl g r = .carried) :
    openRowV recipeV SP SV pl hi g r 0 = SV.liftV pl g (carriedOfR recipeV pl hi (SP.linkOf pl g)).1 := by
  unfold openRowV; simp only [hs]

theorem openRowV_carried_succ {r k : Nat} (hs : rowSrc SP pl g r = .carried) :
    openRowV recipeV SP SV pl hi g r (k + 1) = (carriedOfR recipeV pl hi (SP.linkOf pl g)).2 k := by
  unfold openRowV; simp only [hs]

theorem openRowV_old {r t : Nat} (hs : rowSrc SP pl g r = .oldSample t) :
    openRowV recipeV SP SV pl hi g r 0 = SV.oldSampleV pl g t hi.closedAt := by
  unfold openRowV; simp only [hs]

theorem openRowV_gen {r i j m x : Nat} (hs : rowSrc SP pl g r = .gen i j)
    (hx : hi.cur.pos.bind (fun p => p.draws[i]?) = some x) :
    openRowV recipeV SP SV pl hi g r m = SV.genV pl g x j m := by
  unfold openRowV; simp only [hs, hx]

end Eqns

/-! ## 5. `formTie_switch` -/

section Switch

variable (formVals : OnBytes.Form → ops.V) (recipeV : RecipeV Pl NL StageH ops) (SP : SwPlan Pl)
  (SV : SwVals Pl NL StageH ops) (pl : Pl)

/-- **The switch keeps the tie.** `s → s'` is the K2 block; the hist moves by `setCur (some pos)
seeds`. Premises (see `docs/lane-notes/SW-VL.md` for producers):
- step facts (a, from unfolding `First.K2.decideWith`): `hf`, `hcar`, `hrows`, `hother`,
  `hdraws`, `hblk`;
- `hOpenKeep` (b): old open-row forms keep their value (vacuous: no open-row forms at a K2 start);
- `hlink`, `hnO`, `hnD` (b/c): the frame's link and the row counts are the plan's;
- `hR`, `hlift`, `hgenV` (value laws of the ops instance), `hsamV` (b: old sample rows tie to the
  closed blobs' seeds). -/
theorem formTie_switch (hR : (parts recipeV SP SV).RecipeLocal)
    {h : Hist NL StageH} {s s' : S} {g : Nat} {cp : Copy} {f : ReqFrame} {W : SwitchFrame}
    {pos : Positions} {seeds : List E} {carried : Row} {samples : List Row}
    {gens : List (List Row)}
    (hf : frameAt s cp = some f)
    (hcar : Own.swCarried W f.rows = some carried)
    (hrows : (s'.st.groups[g]?).map (·.rows) = some (carried :: samples ++ gens.flatten).toArray)
    (hother : ∀ p c, formAt s' p = some c → (∀ r m, p ≠ .open g r m) →
      ∃ q, formAt s q = some c ∧ slotOf (eraseForms s) q = slotOf (eraseForms s') p)
    (hOpenKeep : ∀ g' r m c, formAt s (.open g' r m) = some c →
      openRowV recipeV SP SV pl (h.setCur (some pos) seeds) g' r m =
        openRowV recipeV SP SV pl h g' r m)
    (hlink : f.link = SP.linkOf pl g)
    (hlift : formVals (switchLift f.rows.c W.code.logEll W.mainCut W.rowBits W.tableBits) =
      SV.liftV pl g (formVals f.rows.c))
    (hnO : samples.length = SP.nOld pl g)
    (hnD : gens.length = SP.nDraw pl g)
    (hdraws : gens.length = pos.draws.size)
    (hblk : ∀ b ∈ gens, b.length = SP.nGen pl g)
    (hsamV : ∀ t row m c, samples[t]? = some row → (row.forms[m]?).map (·.c) = some c →
      m = 0 ∧ formVals c = SV.oldSampleV pl g t h.closedAt)
    (hgenV : ∀ (i j x : Nat) (blk : List Row) (row : Row) (m : Nat) (c : OnBytes.Form),
      gens[i]? = some blk → blk[j]? = some row →
      pos.draws[i]? = some x → (row.forms[m]?).map (·.c) = some c → formVals c = SV.genV pl g x j m)
    (ht : FormTie formVals (parts recipeV SP SV) pl h s) :
    FormTie formVals (parts recipeV SP SV) pl (h.setCur (some pos) seeds) s' := by
  refine formTie_mono_new (formVals := formVals) (Pt := parts recipeV SP SV) (pl := pl)
    (h := h) (s := s) ?_ ht
  · intro p c hc
    by_cases hp : ∃ r m, p = .open g r m
    · obtain ⟨r, m, rfl⟩ := hp
      right
      show formVals c = openRowV recipeV SP SV pl (h.setCur (some pos) seeds) g r m
      -- the new group's row `r`
      have hc' : ((carried :: samples ++ gens.flatten)[r]?.bind fun x => x.forms[m]?).map (·.c)
          = some c := by
        change (s'.st.groups[g]?).bind (fun x => rowFormAt x.rows r m) = some c at hc
        cases hG : s'.st.groups[g]? with
        | none => rw [hG] at hrows; cases hrows
        | some G =>
          rw [hG] at hrows hc
          have hGr : G.rows = (carried :: samples ++ gens.flatten).toArray := Option.some.inj hrows
          simp only [Option.bind_some, rowFormAt, hGr, List.getElem?_toArray] at hc
          exact hc
      have hcarV : ∀ n, carriedOfR recipeV pl (h.setCur (some pos) seeds) n =
          carriedOf (parts recipeV SP SV) pl h n := fun n =>
        (carriedOf_eq_R (parts recipeV SP SV) pl (h.setCur (some pos) seeds) n).symm.trans
          (carriedOf_congr _ hR pl (h := h.setCur (some pos) seeds) (h' := h) n (fun _ _ => rfl))
      have hfe : frameAt (eraseForms s) cp = some (eraseFrame f) := by
        rw [frameAt_eraseForms, hf]; rfl
      rcases r with _ | t
      · -- the carried row
        simp only [List.cons_append, List.getElem?_cons_zero, Option.bind_some] at hc'
        have hcm : (carried.forms.toList.map (·.c))[m]? = some c := by
          rw [List.getElem?_map, Array.getElem?_toList]; exact hc'
        rw [swCarried_forms W f.rows hcar] at hcm
        cases m with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hcm
          subst hcm
          have h0 := ht (.rowsC cp) f.rows.c (by simp [formAt, hf])
          simp only [slotOf, hfe] at h0
          rw [openRowV_carried_zero _ _ _ _ _ (rowSrc_zero SP pl), hlift, h0, hcarV, ← hlink]
          try rfl
        | succ k =>
          simp only [List.getElem?_cons_succ, List.getElem?_map, Array.getElem?_toList] at hcm
          have hk := ht (.rowsKept cp k) c (by
            simp only [formAt, hf, Option.bind_some]
            simpa using hcm)
          simp only [slotOf, hfe] at hk
          rw [openRowV_carried_succ _ _ _ _ _ (rowSrc_zero SP pl), hk, hcarV, ← hlink]
          try rfl
      · simp only [List.cons_append, List.getElem?_cons_succ] at hc'
        by_cases hrO : t < SP.nOld pl g
        · -- an old sample row
          rw [List.getElem?_append_left (by omega)] at hc'
          cases hrow : samples[t]? with
          | none => rw [hrow] at hc'; simp at hc'
          | some row =>
            rw [hrow, Option.bind_some] at hc'
            obtain ⟨rfl, hv⟩ := hsamV t row m c hrow hc'
            rw [openRowV_old _ _ _ _ _ (rowSrc_old SP pl hrO)]
            exact hv
        · rw [List.getElem?_append_right (by omega), hnO] at hc'
          by_cases hrG : t - SP.nOld pl g < SP.nDraw pl g * SP.nGen pl g
          · rw [getElem?_flatten_uniform (SP.nGen pl g) gens hblk (t - SP.nOld pl g)
              (by rw [hnD]; exact hrG)] at hc'
            have hi : (t - SP.nOld pl g) / SP.nGen pl g < pos.draws.size := by
              rw [← hdraws, hnD]
              exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrG)
            obtain ⟨x, hx⟩ : ∃ x, pos.draws[(t - SP.nOld pl g) / SP.nGen pl g]? = some x :=
              ⟨_, Array.getElem?_eq_getElem hi⟩
            rw [openRowV_gen _ _ _ _ _ (rowSrc_gen SP pl hrO hrG) (x := x) (by
              simp only [Hist.setCur, Option.bind_some, hx])]
            cases hb : gens[(t - SP.nOld pl g) / SP.nGen pl g]? with
            | none => rw [hb] at hc'; simp at hc'
            | some blk =>
              rw [hb, Option.bind_some] at hc'
              cases hrow : blk[(t - SP.nOld pl g) % SP.nGen pl g]? with
              | none => rw [hrow] at hc'; simp at hc'
              | some row =>
                rw [hrow, Option.bind_some] at hc'
                exact hgenV _ _ x blk row m c hb hrow hx hc'
          · exfalso
            have hlen : gens.flatten.length = SP.nDraw pl g * SP.nGen pl g := by
              rw [← hnD]
              clear hc' hgenV hdraws hnD hcar hrows hsamV
              induction gens with
              | nil => simp
              | cons b gs ih =>
                rw [List.flatten_cons, List.length_append,
                  ih (fun b' hb' => hblk b' (by simp [hb'])), hblk b (by simp), List.length_cons,
                  Nat.add_mul, Nat.one_mul]
                omega
            rw [List.getElem?_eq_none (by omega)] at hc'
            cases hc'
    · left
      have hp' : ∀ r m, p ≠ .open g r m := fun r m he => hp ⟨r, m, he⟩
      obtain ⟨q, hq, hs⟩ := hother p c hc hp'
      refine ⟨q, hq, ?_⟩
      rw [← hs]
      by_cases hqo : ∃ g' r m, slotOf (eraseForms s) q = .openRow g' r m
      · obtain ⟨g', r, m, he⟩ := hqo
        have hq' := slotOf_eq_openRow he
        subst hq'
        rw [he]
        exact (hOpenKeep g' r m c hq).symm
      · exact (valueOf_setCur_of (parts recipeV SP SV) hR pl h (some pos) seeds
          (fun _ _ _ => rfl) _ (fun g' r m he => hqo ⟨g', r, m, he⟩)).symm

end Switch

end FlashVerify.Lane.Enc.ValueSwitch
