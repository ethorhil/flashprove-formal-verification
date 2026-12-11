import Johnson.Desc.First.K4.Returns.RunShape
import FlashVerify.Lane.Layers.K4Claims
import FlashVerify.Lane.Batch.ClaimSplit
import FlashVerify.Lane.Batch.K4FrontP
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K4-front skeleton law (CL-1e, Layers' part)

Lead decision (option 2, 13 Nov): `SkelLaw` with `Inv := PlanEnv` alone is false (counterexample:
`docs/lane-notes/K4-skel-cx.lean`). Two facts on the plan `chainSh s` enter at the K4-front run:
(i) the ledger's shape is sized (`sizedB`); (ii) the owner's two late sumchecks (`H.tV.p`,
`H.fo.leaves`) have all degrees ≥ 1. Both are Batch's `K4FrontP.FrontP` (accessors `.sized`, `.degV`,
`.degL`).

* `openB_of_ownClaim`: a sumcheck's own claim that returns, at a sized ledger shape, with degrees
  ≥ 1, passes `openB` (then `open_of_B` gives `Open`).
* `frontG_of_forms`: the converse of upstream `formsFront_sh` (listing returns ⇒ shapes return).
* `frontRun_strong`: `frontRun` ok ∧ `PlanEnv` ∧ `FrontP (chainSh s)` ⇒ `k4RunG (frontG ..)` ok at
  `chainSh s` with the claims' shapes and `chainSh s'`.
* `k4front_skelLawP`: the law in the form of Batch's planned `SkelLawP` (`Inv := PlanEnv p.P`,
  plan predicate `FrontP`); `k4front_pres`: `FrontP` is kept by `frontSkG` (Batch's `keeps_front`).

No `Honest` lemma, no `RunLaw.follows`, no hypothesis on the shape run's success.
-/

namespace FlashVerify.Lane.Layers.K4Skel
open OnBytes OnBytes.K.Kc D6.Ret
open OnBytes.Model hiding layerObject stackRounds wsForkLin
open OnBytes.Model.Layer (Pub HPlan2 Own)
open OnBytes.Flat (All2 OptRel)
open OnBytes.PscRun (Sized Filled)
open VerifiableInference.Desc.First.Shape
open OnBytes.Desc.First.K4 (ownClaim formsFrontWith rowsSummand)
open OnBytes.Desc.First.K4.Rt

/-! ## 1. A sumcheck's own claim that returns, at a sized ledger, with degrees ≥ 1, is open -/

theorem walk_len {p : Psc} (hsz : p.r.size = p.vars.size) (hne : p.vars.toList ≠ [])
    (hpos : ∀ w ∈ p.vars.toList, 1 ≤ w.d) : p.walk.1.length = taken p := by
  have hl : p.vars.toList.length = p.r.toList.length := by
    rw [Array.length_toList, Array.length_toList, hsz]
  have hz : (p.vars.toList.zip p.r.toList).map Prod.fst = p.vars.toList :=
    List.map_fst_zip (Nat.le_of_eq hl)
  have hne' : p.vars.toList.zip p.r.toList ≠ [] := by
    intro h0
    rw [h0] at hz
    exact hne hz.symm
  unfold Psc.walk taken
  rw [zipT_eq, OnBytes.G4.hidingWalk_length _ hne' (fun x hx => hpos x.1 (by
    rw [← hz]
    exact List.mem_map_of_mem hx))]
  have e2 : (p.vars.toList.zip p.r.toList).map (fun x => x.1.d - 1) =
      ((p.vars.toList.zip p.r.toList).map Prod.fst).map fun w => w.d - 1 := by
    rw [List.map_map]
    rfl
  rw [e2, hz]

theorem ownClaim_open {p : Psc} {S0 : E} {kept : Aff} {F H : Fork} {a : Aff}
    (h : ownClaim p S0 kept F = some (a, H)) (hs : Sized F)
    (hpos : ∀ w ∈ p.vars.toList, 1 ≤ w.d) : D6.Ret.Open p F ∧ Sized H := by
  unfold ownClaim at h
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.1 h
  have hb : (!p.rowMade && p.started && !p.vars.isEmpty && p.r.size == p.vars.size) = true := by
    by_contra hb
    have e : Fl.pscRow p S0 kept F [] = none := by
      unfold Fl.pscRow
      show Fl.andThen (Fl.must _) _ F [] = none
      unfold Fl.andThen Fl.must
      rw [if_neg hb]
    rw [e] at hx
    cases hx
  obtain ⟨H', hH'⟩ : ∃ H', F.hideRun p.first (Array.replicate p.walk.1.length zeroE)
      (subE zeroE oneE) = some H' := by
    cases hc : F.hideRun p.first (Array.replicate p.walk.1.length zeroE) (subE zeroE oneE) with
    | some H' => exact ⟨H', rfl⟩
    | none =>
      have e : Fl.pscRow p S0 kept F [] = none := by
        unfold Fl.pscRow
        refine bindR (mustR hb _ _) ?_
        show Fl.andThen (Fl.change _) _ F [] = none
        unfold Fl.andThen Fl.change
        dsimp only
        rw [hc]
        rfl
      rw [e] at hx
      cases hx
  have e : Fl.pscRow p S0 kept F [] =
      some ((p.rowForm S0 kept, { p with rowMade := true }), H', []) := by
    unfold Fl.pscRow
    exact bindR (mustR hb _ _) (bindR (changeR hH' _) rfl)
  rw [e] at hx
  obtain rfl := Option.some.inj hx
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨-, rfl⟩ := hxe
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
  have hne : p.vars.toList ≠ [] := by
    intro e0
    have e := (Array.toArray_toList : p.vars.toList.toArray = p.vars)
    rw [e0] at e
    rw [← e] at h3
    exact absurd h3 (by decide)
  have hlen := walk_len h4 hne hpos
  obtain ⟨-, a2, a3, -⟩ := OnBytes.PscRun.hideRun_ok F H' p.first _ _ hs hH'
  have hsz : (Array.replicate p.walk.1.length zeroE : Array E).size = taken p := by
    rw [Array.size_replicate, hlen]
  have ht : 1 ≤ taken p := by
    unfold taken
    omega
  refine ⟨⟨h1, h2, h4, hne, hpos, hs, ?_, ?_⟩, a2⟩
  · have := (a3 (taken p - 1) (by rw [hsz]; omega)).1
    omega
  · intro j j1 j2
    have := (a3 (j - p.first) (by rw [hsz]; omega)).2.1
    rwa [show p.first + (j - p.first) = j by omega] at this

/-! ## 2. Open, on the shapes -/

theorem sizedB_of {F : Fork} (h : Sized F) : sizedB (ledSh F) = true := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [sizedB, ledSh, LedSh.mk, LedSh.shown, LedSh.ns, LedSh.factors, LedSh.got,
    Bool.and_eq_true, beq_iff_eq, Array.length_toList]
  exact ⟨⟨h1, h2⟩, h3⟩

theorem openB_of_open {p : Psc} {G : Fork} (h : D6.Ret.Open p G) :
    openB (pscSh p) (ledSh G) = true := by
  have e1 : (pscSh p).rowMade = false := h.noRow
  have e2 : (pscSh p).started = true := h.started
  have e3 : (pscSh p).degrees.isEmpty = false := by
    show (p.vars.toList.map (·.d)).isEmpty = false
    cases hq : p.vars.toList with
    | nil => exact absurd hq h.some
    | cons a l => rfl
  have e4 : ((pscSh p).challenges == (pscSh p).degrees.length) = true := by
    show (p.r.size == (p.vars.toList.map (·.d)).length) = true
    rw [List.length_map, Array.length_toList, h.sizes]
    exact beq_self_eq_true _
  have e5 : (pscSh p).degrees.all (fun d => decide (1 ≤ d)) = true := by
    show (p.vars.toList.map (·.d)).all _ = true
    rw [List.all_eq_true]
    intro d hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd
    exact decide_eq_true (h.pos w hw)
  have e6 : sizedB (ledSh G) = true := sizedB_of h.sized
  have e7 : decide ((pscSh p).first + takenSh (pscSh p).degrees ≤ (ledSh G).ns) = true := by
    rw [taken_sh]
    exact decide_eq_true h.fits
  have e8 : (((ledSh G).got.drop (pscSh p).first).take (takenSh (pscSh p).degrees)).all (!·)
      = true := by
    rw [taken_sh, List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.length_take, List.length_drop] at hi
    have hown := h.own (p.first + i) (by omega) (by
      have : (pscSh p).first = p.first := rfl
      omega)
    have hsz := h.sized.2.2
    have hfit := h.fits
    have hj : p.first + i < G.gotF.size := by
      have : (pscSh p).first = p.first := rfl
      have : (ledSh G).got.length = G.gotF.size := Array.length_toList
      omega
    simp only [List.getElem_take, List.getElem_drop]
    show (!G.gotF.toList[(pscSh p).first + i]) = true
    unfold Filled at hown
    have : (pscSh p).first = p.first := rfl
    simp only [this, Array.getElem_toList]
    simp only [Array.getD, hj, dite_true] at hown
    simpa using hown
  unfold openB freeB
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  rfl

/-- **Key lemma**: a sumcheck's own claim that returns, at a ledger whose shape is sized and with
all degrees ≥ 1, passes `openB` on the shapes. -/
theorem openB_of_ownClaim {p : Psc} {S0 : E} {kept : Aff} {F H : Fork} {a : Aff}
    (h : ownClaim p S0 kept F = some (a, H)) (hs : sizedB (ledSh F) = true)
    (hd : ∀ d ∈ (pscSh p).degrees, 1 ≤ d) : openB (pscSh p) (ledSh F) = true := by
  refine openB_of_open (ownClaim_open h (sized_of_B hs) fun w hw => hd w.d ?_).1
  exact List.mem_map.2 ⟨w, hw, rfl⟩

theorem shownB_of {F : Fork} {j : Nat} {x : E} (h : F.shown j = some x) :
    shownB (ledSh F) j = true := by
  unfold Fork.shown at h
  unfold shownB
  split at h
  · rename_i hb
    rw [Bool.and_eq_true] at hb
    have e : (ledSh F).got.getD j false = F.gotF.getD j false := by
      show F.gotF.toList.getD j false = _
      simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
    rw [e, hb.2, Bool.and_true]
    exact hb.1
  · cases h

/-! ## 3. The converse: a "front" listing that returns gives "front" on shapes -/

/-- Where the first is there, so is the second (local copy of `RtPub.OptRel.of_left`). -/
theorem optRel_of_left {α : Type} {R : α → α → Prop} {x y : Option α} {a : α} (h : OptRel R x y)
    (hx : x = Option.some a) : ∃ b, y = Option.some b ∧ R a b := by
  subst hx
  cases y
  · exact False.elim h
  · exact ⟨_, rfl, h⟩

theorem mapM_some_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → ∀ a ∈ l, ∃ y, f a = some y
  | [], _, _, a, ha => absurd ha List.not_mem_nil
  | x :: l, ys, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hl : l.mapM f with
      | none => simp [hx, hl] at h
      | some zs =>
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨y, hx⟩
        · exact mapM_some_mem f l zs hl a ha

/-- **The converse of `formsFront_sh`**: where the listing returns, at a sized ledger, with the
plan's layout and scales and all degrees of the two sumchecks ≥ 1, "front" on shapes returns the
listing's claims' shapes and the ledger's shape behind. -/
theorem frontG_of_forms {P : Pub} {g : Nat} {o : Own} {F G : Fork} {fs : Array Aff}
    (hy : o.v.y = P.y) (hsc : o.v.sc = P.sc) (hsz : sizedB (ledSh F) = true)
    (hd1 : ∀ w ∈ o.H.tV.p.vars.toList, 1 ≤ w.d) (hd2 : ∀ w ∈ o.H.fo.leaves.vars.toList, 1 ≤ w.d)
    (h : formsFrontWith false P g o F = some (fs, G)) :
    frontG P g (ownSh o) (ledSh F) = some (fs.toList.map affSh, ledSh G) := by
  have hA : OwnAlike o ((ownSh o).blank P.y P.sc []) :=
    ⟨(ownSh_blank _ _ _ _).symm, hy, hsc⟩
  unfold formsFrontWith at h
  simp only [Option.bind_eq_bind, Option.pure_def, Bool.false_eq_true, if_false] at h
  obtain ⟨sh, hsh, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨rowV, F1⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  obtain ⟨pp, hpp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨rowL, F2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  obtain ⟨fs', hfs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  -- the shown values
  have b1 : (List.range (4 * P.y.NI)).all
      (fun i => shownB (ledSh F) ((ownSh o).H.tV.sEnd + i)) = true := by
    rw [List.all_eq_true]
    intro i hi
    have hsh' : (List.range (4 * P.y.NI)).mapM (fun i => F.shown (o.H.tV.sEnd + i)) =
        some sh.toList := by
      rw [Array.mapM_eq_mapM_toList, Array.toList_range] at hsh
      cases hm : (List.range (4 * P.y.NI)).mapM (fun i => F.shown (o.H.tV.sEnd + i)) with
      | none => simp [hm] at hsh
      | some l =>
        simp only [hm] at hsh
        rw [← Option.some.inj hsh]
        all_goals rfl
    obtain ⟨y, hy'⟩ := mapM_some_mem _ _ _ hsh' i hi
    exact shownB_of hy'
  -- the two late claims
  have b2 : openB (ownSh o).H.tV.p (ledSh F) = true :=
    openB_of_ownClaim e1 hsz fun d hd => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd
      exact hd1 w hw
  have hO1 : D6.Ret.Open o.H.tV.p F := open_of_B b2
  have hF1 : Sized F1 := (ownClaim_open e1 (sized_of_B hsz) hd1).2
  obtain ⟨H1, e1', hL1⟩ := ownClaim_sh hO1 (rowsSummand P.y o.H sh) {}
  rw [e1] at e1'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e1')
  have hL1' : ledSh F1 = filledBy (ownSh o).H.tV.p (ledSh F) := by
    rw [hL1, ← taken_sh]
    rfl
  have b3 : openB (ownSh o).H.fo.leaves (filledBy (ownSh o).H.tV.p (ledSh F)) = true := by
    rw [← hL1']
    exact openB_of_ownClaim e2 (sizedB_of hF1) fun d hd => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd
      exact hd2 w hw
  have hO2 : D6.Ret.Open o.H.fo.leaves F1 := open_of_B (by rw [hL1']; exact b3)
  obtain ⟨H2, e2', hL2⟩ := ownClaim_sh hO2 oneE pp.1
  rw [e2] at e2'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2')
  -- the planes' parts, at the blank
  obtain ⟨pp₀, hpp₀, rpp⟩ := optRel_of_left (planesParts_rel hA.keys
    (congrArg HeardAll.shape hA.fo) (congrArg HeardAll.sBit hA.fo)) hpp
  have hV : SameSh (o.H.tV.p.rowForm (rowsSummand P.y o.H sh) {})
      (rowOfSh (ownSh o).H.tV.p (AffSh.mk [] [])).blank := by
    unfold SameSh
    rw [affSh_blank, rowForm_sh hO1]
    rfl
  have hLr : SameSh (o.H.fo.leaves.rowForm oneE pp.1)
      (rowOfSh (ownSh o).H.fo.leaves (affSh pp₀.1)).blank := by
    unfold SameSh
    rw [affSh_blank, rowForm_sh hO2, rpp.1]
    rfl
  obtain ⟨fs₀, hfs₀, rfs⟩ := optRel_of_left (front_rel P g hA hV hLr) hfs
  unfold frontG
  rw [if_pos (by simp only [Bool.and_eq_true]; exact ⟨⟨b1, b2⟩, b3⟩), hpp₀, Option.bind_some,
    hfs₀, Option.map_some]
  refine congrArg some (Prod.ext ?_ ?_)
  · exact (shapes_eq rfs).symm
  · show _ = ledSh (F2.paid o.H.fo.owedPlanes)
    rw [ledSh_paid, hL2, hL1', ← taken_sh]
    rfl

/-! ## 4. The run "front" at the state -/

open VerifiableInference.Desc (Claim)
open FlashVerify.Lane.Batch.ClaimSplit (SkelLawP)
open FlashVerify.Lane.Batch.K4FrontP (FrontP keeps_front)
open VerifiableInference.Desc.First (S)
open OnBytes.Desc.First.K4 (Par part? setPart frontOf claimOf)

theorem frontOf_eq {p : Par} (hk : p.k3Runs = true) : frontOf p = formsFrontWith false p.P p.g := by
  unfold frontOf
  rw [hk]
  rfl

theorem part_lay {s : S} {q : OnBytes.Desc.First.K4.Part} (hq : part? s = some q) :
    ∃ a, s.here = .lay a ∧ q = (a, (if s.noneWaits = true then none else s.rowsOwed), s.tokv) := by
  unfold part? at hq
  split at hq
  · rename_i a hh
    exact ⟨a, hh, (Option.some.inj hq).symm⟩
  · cases hq

/-- What was heard stays: "front" lays back the part with only the ledger turned. -/
theorem frontRun_own {p : Par} {n : Nat} {s s' : S} {cs : List Claim}
    (h : FlashVerify.Lane.Layers.K4.frontRun p n s = .ok (cs, s')) : s'.own? = s.own? := by
  obtain ⟨q, o, fs, F, hq, -, -, -, rfl⟩ := (FlashVerify.Lane.Layers.K4.front_ok p n s cs s').1 h
  obtain ⟨a, hh, rfl⟩ := part_lay hq
  unfold S.own? setPart
  rw [hh]

/-- **The strong law of "front"**: a successful run, at a state with the plan's layout and scales,
and the start facts (i), (ii) on its shape, is "front" on shapes at the state's shape, returning the
claims' shapes and the shape behind. -/
theorem frontRun_strong (p : Par) (hk : p.k3Runs = true) (n : Nat) (s s' : S) (cs : List Claim)
    (henv : PlanEnv p.P s) (hpre : FrontP (chainSh s))
    (h : FlashVerify.Lane.Layers.K4.frontRun p n s = .ok (cs, s')) :
    k4RunG (frontG p.P p.g) (chainSh s) = .ok (cs.map claimSh, chainSh s') := by
  obtain ⟨q, o, fs, F, hq, ho, hf, rfl, rfl⟩ :=
    (FlashVerify.Lane.Layers.K4.front_ok p n s cs s').1 h
  rw [frontOf_eq hk] at hf
  obtain ⟨a, hh, rfl⟩ := part_lay hq
  have hown : s.own? = some o := by
    unfold S.own?
    rw [hh]
    exact ho
  obtain ⟨hy, hsc⟩ := henv o hown
  have hled : (chainSh s).led = some (ledSh a.F) := by
    show s.fork?.map ledSh = _
    unfold S.fork?
    rw [hh]
    rfl
  have hco : (chainSh s).own = some (ownSh o) := by
    show s.own?.map ownSh = _
    rw [hown]
    rfl
  have hz := frontG_of_forms hy hsc (hpre.sized hled)
    (fun w hw => hpre.degV hco w.d (by exact List.mem_map_of_mem (f := (·.d)) hw))
    (fun w hw => hpre.degL hco w.d (by exact List.mem_map_of_mem (f := (·.d)) hw))
    (show formsFrontWith false p.P p.g o a.F = some (fs, F) from hf)
  have hhere : (chainSh s).here = 1 := by
    show hereNo s.here = 1
    rw [hh]
    rfl
  unfold k4RunG
  simp only [hhere, hco, hled, hz, bne_self_eq_false, Bool.false_eq_true, if_false]
  show Except.ok _ = Except.ok (_, chainSh { s with here := .lay { a with F := F }, rowsOwed := (if s.noneWaits = true then none else s.rowsOwed) })
  rw [chainSh_k4Fork s a hh, owedNorm_eq]
  refine congrArg Except.ok (Prod.ext ?_ rfl)
  show (fs.toList.map affSh).map claimOfSh = (fs.toList.map claimOf).map claimSh
  rw [List.map_map, List.map_map]
  rfl

/-! ## 5. The K4-front skeleton law, and `FrontP` kept by the run on shapes -/

/-- The K4-front run on skeletons (Batch's `SkRun ChainSh`). -/
def frontSkG (p : Par) : Nat → ChainSh → Option (List ClaimSh × ChainSh) :=
  fun _ a => (k4RunG (frontG p.P p.g) a).toOption

/-- **The K4-front skeleton law** (Batch's `SkelLawP`, `Inv := PlanEnv p.P`, plan-level
`P := FrontP`, `plan := chainSh`, `skel = claimSh`): from a state with the plan's layout and
scales whose shape passes (i) and (ii), a return of "front" keeps `PlanEnv`, and its claims'
shapes and the shape behind are what `frontSkG` computes from `chainSh s` alone. -/
theorem k4front_skelLawP (p : Par) (hk : p.k3Runs = true) :
    SkelLawP chainSh (PlanEnv p.P) FrontP (FlashVerify.Lane.Layers.K4.frontRun p)
      (frontSkG p) := by
  intro n s cs s' henv hpre hr
  have hown := frontRun_own hr
  refine ⟨fun o ho => henv o (by rw [← hown]; exact ho), ?_⟩
  show (k4RunG (frontG p.P p.g) (chainSh s)).toOption = some (cs.map claimSh, chainSh s')
  rw [frontRun_strong p hk n s s' cs henv hpre hr]
  rfl

/-- **`FrontP` kept by the K4-front `G`** (Batch's `hpres` shape): Batch's `keeps_front` at
`frontSkG p` (which is `fun _ a => (k4RunG (frontG p.P p.g) a).toOption`). -/
theorem k4front_pres (p : Par) (n : Nat) (a a' : ChainSh) (ys : List ClaimSh)
    (hP : FrontP a) (h : frontSkG p n a = some (ys, a')) : FrontP a' :=
  keeps_front p.P p.g n a ys a' hP h

end FlashVerify.Lane.Layers.K4Skel
