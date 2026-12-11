import FlashVerify.Lane.Enc.K2Instances
import Johnson.AtFull.Desc.Lots.K2HeadOk
import Johnson.AtFull.Head.OwnerK
import AtFullSide.Layout.Size
import Johnson.Goal.Meaning.RecWalk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000000

/-!
# K2-6b: plan data at the 25 written switches

Project individual targets out of the request recurrence, without normalizing `reqGroups`.
The record's frame/shape and code-table ties are explicit at the application boundary;
an arbitrary runtime record need not have the stored plan's fields.
-/

namespace FlashVerify.Lane.Enc.K2Plan
open OnBytes
open VerifiableInference.PlanWritten (proofSizedFull)
open K2Instances (rows rowOf made)

/-- Messages alive after `i` steps from an arbitrary request position. -/
def aliveFrom (s : Params.ReqShape) (l : Nat) (a : List ReqAlive) : Nat → List ReqAlive
  | 0 => a
  | i + 1 => aliveFrom s (l + 1) (reqGroupAt s l a).2 i

/-- A single request group, retaining only the recurrence needed to reach it. -/
theorem group_get (s : Params.ReqShape) : ∀ (count l : Nat) (a : List ReqAlive) (i : Nat),
    i < count → (reqGroupsFrom s count l a)[i]? =
      some (reqGroupAt s (l + i) (aliveFrom s l a i)).1
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _ => by simp only [reqGroupsFrom, List.getElem?_cons_zero, aliveFrom, Nat.add_zero]
  | count + 1, l, a, i + 1, h => by
    simpa only [reqGroupsFrom, List.getElem?_cons_succ, aliveFrom, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using
      group_get s count (l + 1) (reqGroupAt s l a).2 i (by omega)

/-- The actual target at group `n`, not a substitute with its kept members erased. -/
def target (n : Nat) : SwitchTarget :=
  (reqGroupAt proofSizedFull.request n (aliveFrom proofSizedFull.request 0 [] n)).1.target

theorem links_length : proofSizedFull.request.link.length = 25 := by decide

/-- Tie the projected target to the full request-group array. -/
theorem target_eq (n : Nat) (hn : n ≤ 25) :
    ((reqGroups proofSizedFull.request).getD n {}).target = target n := by
  rw [reqGroups_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    group_get proofSizedFull.request _ 0 [] n (by rw [links_length]; omega)]
  simp only [Nat.zero_add, Option.getD_some, target]

/-- Every written row is one of the groups 1 through 25. -/
theorem row_groups : ∀ r ∈ rows, 1 ≤ r.grp ∧ r.grp ≤ 25 := by decide

theorem target_made {x : ProofFile.Spot × P1K2.Nums} (hx : x ∈ made) :
    ((reqGroups proofSizedFull.request).getD x.2.grp {}).target = target (rowOf x.1.name).grp := by
  have hg : x.2.grp = (rowOf x.1.name).grp := congrArg (·.grp) (K2Instances.p2_made hx)
  rw [hg]
  exact target_eq _ (row_groups _ (K2Instances.rowOf_made hx)).2

/-- The link's moment-zero notices; at group 25 there is no link and this is empty. -/
def ownNotices (n : Nat) : Array OracleNotice :=
  ReqFrame.notices (({ shape := proofSizedFull.request, groups := #[], link := n } : ReqFrame).atMoment 0)

/-- The notices used by `plan1`, with the zero-answer fresh mask omitted. -/
def notices (n : Nat) : Array OracleNotice := Tw.K2.switchNotices (target n) (ownNotices n)

/-- `AddFits.restMain`: no target calculation, valid for every living-message list. -/
theorem restMain (n : Nat) : (target n).rest.part = .main := rfl

/-- The kept members all have a positive number of main rows, at all 25 switches. -/
theorem keptPos_all : ∀ i ∈ List.range 25,
    ∀ k ∈ (target (i + 1)).kept.toList, 0 < k.shape.mainRows := by decide +kernel

/-- The sending's maximum number of answers, at all 25 switches. -/
theorem answersMax_all : ∀ i ∈ List.range 25,
    Desc.Plain.answersMax (notices (i + 1)) = 1 := by decide +kernel

theorem answersMax_row {r : K2Instances.Row} (hr : r ∈ rows) :
    Desc.Plain.answersMax (notices r.grp) = 1 := by
  obtain ⟨lo, hi⟩ := row_groups _ hr
  have h := answersMax_all (r.grp - 1) (List.mem_range.2 (by omega))
  simpa only [Nat.sub_add_cancel lo] using h

/-- The precise `plan1` test used by K2-3..5, at each written instance. -/
theorem plan1_row {r : K2Instances.Row} (hr : r ∈ rows) :
    VerifiableInference.Desc.First.Send.planOk1 none (notices r.grp)
      (VerifiableInference.Desc.First.K2.par9 r.p2).eSeed = true :=
  (K2Instances.plan1_row hr _).2 (answersMax_row hr)

/-- Adding the fresh fold-mask notice leaves the maximum unchanged. -/
theorem answersMax_mask_row {r : K2Instances.Row} (hr : r ∈ rows) (F : FoldShape) :
    Desc.Plain.answersMax
      (Tw.K2.switchNotices (target r.grp) (ownNotices r.grp ++ #[foldMaskNotice F])) = 1 := by
  rw [K2Common.answersMax_switch_mask]
  exact answersMax_row hr

theorem keptPos_row {r : K2Instances.Row} (hr : r ∈ rows) :
    ∀ k ∈ (target r.grp).kept.toList, 0 < k.shape.mainRows := by
  obtain ⟨lo, hi⟩ := row_groups _ hr
  have h := keptPos_all (r.grp - 1) (List.mem_range.2 (by omega))
  simpa only [Nat.sub_add_cancel lo] using h

/-- The record's moment-zero notices depend only on its request shape and link. -/
theorem ownNotices_record {f : ReqFrame} {n : Nat}
    (hs : f.shape = proofSizedFull.request) (hl : f.link = n) :
    ReqFrame.notices (f.atMoment 0) = ownNotices n := by
  simp only [ReqFrame.atMoment, hs, hl, ownNotices]

/-- Apply the notice maximum to the actual frame, retaining its plan ties explicitly. -/
theorem answersMax_record {f : ReqFrame} {r : K2Instances.Row} (hr : r ∈ rows)
    (hs : f.shape = proofSizedFull.request) (hg : f.groups = reqGroups proofSizedFull.request)
    (hl : f.link = r.grp) (F : FoldShape) :
    Desc.Plain.answersMax (Tw.K2.switchNotices (f.groups.getD f.link {}).target
      (ReqFrame.notices (f.atMoment 0) ++ #[foldMaskNotice F])) = 1 := by
  rw [ownNotices_record hs hl, hg, hl, target_eq _ (row_groups _ hr).2]
  exact answersMax_mask_row hr F

/-- Both remaining target-only `AddFits` fields at a frame's actual target. -/
theorem addFits_target_record {f : ReqFrame} {r : K2Instances.Row} (hr : r ∈ rows)
    (hg : f.groups = reqGroups proofSizedFull.request) (hl : f.link = r.grp) :
    (f.groups.getD f.link {}).target.rest.part = .main ∧
      ∀ k ∈ (f.groups.getD f.link {}).target.kept.toList, 0 < k.shape.mainRows := by
  rw [hg, hl, target_eq _ (row_groups _ hr).2]
  exact ⟨restMain _, keptPos_row hr⟩

/-- The old request code's logarithm is the LOC entry's 23. -/
theorem old_logN :
    (proofSizedFull.codes.base.getD proofSizedFull.request.code default).logN = 23 := by decide +kernel

/-- Apply the static old-code calculation to a record carrying the request's codes. -/
theorem hcode {S : Statement} {old : SingleRows} {r : K2Instances.Row} (hr : r ∈ rows)
    (hc : S.codes = proofSizedFull.codes) (ho : old.code = proofSizedFull.request.code) :
    (S.codes.base.getD old.code default).logN = r.p2.logN := by
  rw [hc, ho, old_logN]
  exact (K2Instances.rows_logN _ hr).symm

/-- The initial first-chain statement carries exactly the supplied written codes. -/
theorem firstRecord_codes (layout : Params.ReqLayout) :
    (VerifiableInference.Desc.First.S.firstRecord proofSizedFull.codes
      proofSizedFull.request layout).st.codes = proofSizedFull.codes := rfl

/-- The code table in the plan's per-place record is inherited from its preparation. -/
theorem numsAt_codes {P : P1K2.Prep} {link : Option Nat} {n : P1K2.Nums}
    (h : P1K2.numsAt P link = some n) : n.codes = P.z.codes := by
  unfold P1K2.numsAt at h
  simp only [bind, Option.bind, pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        · dsimp only at h
          cases h
          rfl

theorem codes_made {x : ProofFile.Spot × P1K2.Nums} (hx : x ∈ made) :
    x.2.codes = proofSizedFull.codes := by
  obtain ⟨P, hp, -, hn⟩ := K2Instances.mem_madeW hx
  exact (numsAt_codes hn).trans (congrArg (·.codes) (K2Instances.prepW_z hp))

/-- Kept row counts: the alternating links carry 9 and 3, or just 3; the finish carries none. -/
def keptSizes (n : Nat) : List Nat :=
  if n = 25 then [] else if n % 2 = 1 then [9, 3] else [3]

theorem keptSizes_all : ∀ i ∈ List.range 25,
    ((target (i + 1)).kept.toList.map (·.shape.mainRows)) = keptSizes (i + 1) := by
  decide +kernel

/-- A shape-only statement for computing SW-4's constants; oracle IDs are consecutive here. -/
def viewStatement (n : Nat) : Statement :=
  { codes := proofSizedFull.codes,
    oracles := (target n).kept.map fun k => { shape := k.shape } }

/-- Only the code, mask and kept-layout fields are read by the target view. -/
def viewOld (n : Nat) : SingleRows :=
  { code := proofSizedFull.request.code, maskCode := proofSizedFull.request.maskCode, masks := 2,
    keptRows := (keptSizes n).sum,
    layout := { members := Array.range (keptSizes n).length,
                kept := (List.replicate (keptSizes n).length true).toArray } }

/-- The 24 SW-4 scalars. Rest lengths are 19675, 17701, and 17041 for the three layouts. -/
def scalarNumbers (n : Nat) : Target.TS Nat :=
  ⟨2, 0, 0, 17, 14, 0, 2, 3, 0, 0, 1, 4194304, 8192, 4194304, 4194304,
    0, 0, 1, 0, 1, 1,
    if n = 25 then 17041 else if n % 2 = 1 then 19675 else 17701,
    4194303, (keptSizes n).length⟩

/-- All eleven numbers of a kept member with `k` main rows. -/
def keptNumbers (k : Nat) : Target.KV Nat :=
  ⟨0, k, 1, 1, 4194304, 0, 0, k, 1, 1, 4194304⟩

deriving instance DecidableEq for Target.TS
deriving instance DecidableEq for Target.KV

/-- Scalar view constants, checked at all 25 targets including their kept members. -/
theorem scalarNumbers_all : ∀ i ∈ List.range 25,
    Target.scalView (viewStatement (i + 1)) (viewOld (i + 1)) (target (i + 1)) =
      scalarNumbers (i + 1) := by decide +kernel

/-- The per-kept-member view constants in the same order as the target. -/
theorem keptNumbers_all : ∀ i ∈ List.range 25,
    ((target (i + 1)).kept.toList.map fun k =>
      Target.keptView (viewStatement (i + 1)) k.shape k.shape) =
        (keptSizes (i + 1)).map keptNumbers := by decide +kernel

/-- The head's additional plan test at the stored public files. The ground and built-link
equalities identify the harness records; the owner-key clause is discharged by `hK_older`. -/
theorem headPlanOk_stored {G : ProofFile.Ground} {b}
    (hW : Model.Verify.publicOf VerifierAndGoals.storedPublicFiles.pol
      VerifierAndGoals.storedPublicFiles.KL (some VerifierAndGoals.storedPublicFiles.lay) = .ok G.W)
    (hb : G.built[24]? = some b) (hTp : b.Tp = G.W.H.Tp) (hFp : b.Fp = G.W.H.Fp) :
    (P1K2.pureLetters G 24).map VerifiableInference.Desc.First.K2.headPlanOk = some true :=
  Johnson.AtFull.Lots.K2.hH_of_public hW hb hTp hFp
    (AtFull.Head.hK_older Johnson.Unfolds.Layout.lay_size hW).2.2

/-- The head test at the stored public constructors, with the built-link ties discharged. -/
theorem headPlanOk_blank {Z : ProofFile.Pub} {G : ProofFile.Ground}
    (hZ : ProofFile.pubPlain OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles.pol
      VerifierAndGoals.storedPublicFiles.lay VerifierAndGoals.storedPublicFiles.KL = .ok Z)
    (hG : ProofFile.blankBy ProofFile.pureRoad.links Z = some G) :
    (P1K2.pureLetters G 24).map VerifiableInference.Desc.First.K2.headPlanOk = some true := by
  have hW := IM.ground_publicK hZ hG
  obtain ⟨pp, hR, -⟩ := VerifierAndGoals.filesRead.full.2
  obtain ⟨hq, hN, -, -⟩ := Meaning.scope_plans VerifierAndGoals.inScope_full hR hW
  obtain ⟨-, -, eW, -, -⟩ := IM.blank_ground hG
  obtain ⟨b, hb, hTp, hFp⟩ := Johnson.AtFull.Lots.K2.head_link_at_blank hZ hG
    (by rw [← eW]; exact hN) (by rw [← eW]; exact hq)
  exact headPlanOk_stored hW hb hTp hFp

/-- The old code's tie follows from the frame invariant behind the first link. -/
theorem hcode_frame {S : Statement} {f : ReqFrame} {r : K2Instances.Row} (hr : r ∈ rows)
    (hc : S.codes = proofSizedFull.codes) (hf : Meaning.K2.FramePub proofSizedFull.request f)
    (hl : f.link = r.grp) :
    (S.codes.base.getD f.rows.code default).logN = r.p2.logN := by
  have hn : f.link ≠ 0 := by have := (row_groups _ hr).1; omega
  exact hcode hr hc ((hf.rows.2.resolve_left hn).1)

theorem answersMax_carried {s : VerifiableInference.Desc.First.S} {r : K2Instances.Row}
    (hr : r ∈ rows) (R : Meaning.K2.RecAll proofSizedFull.codes proofSizedFull.request s)
    (hl : s.check.frame.link = r.grp) (F : FoldShape) :
    Desc.Plain.answersMax (Tw.K2.switchNotices
      (s.check.frame.groups.getD s.check.frame.link {}).target
      (ReqFrame.notices (s.check.frame.atMoment 0) ++ #[foldMaskNotice F])) = 1 :=
  answersMax_record hr R.walk.shape R.walk.groups hl F

theorem hcode_carried {s : VerifiableInference.Desc.First.S} {r : K2Instances.Row}
    (hr : r ∈ rows) (R : Meaning.K2.RecAll proofSizedFull.codes proofSizedFull.request s)
    (hl : s.check.frame.link = r.grp) :
    (s.st.codes.base.getD s.check.frame.rows.code default).logN = r.p2.logN :=
  hcode_frame hr R.codes R.walk hl

/-- The record code table is the stored table throughout a run preserving `RecAll`. -/
theorem codes_of_run {Cl : Type} {P : VerifiableInference.Desc.First.Par}
    {layout : Params.ReqLayout} {s₀ : VerifiableInference.Desc.First.S}
    (h0 : VerifiableInference.Desc.First.S.startP P proofSizedFull.codes proofSizedFull.request
      layout = some s₀) {ft : Nat} {bs : List (VerifiableInference.Desc.Block
      VerifiableInference.Desc.First.S Cl)}
    (hb : ∀ b ∈ bs, VerifiableInference.Desc.Keeps.Decides
      (Meaning.K2.RecRel proofSizedFull.codes proofSizedFull.request) b)
    {rs : List Fmt.RoundView} {cols : Meaning.K2.Cols}
    {out : VerifiableInference.Desc.First.S × List Fmt.RoundView × Meaning.K2.Cols}
    (h : VerifiableInference.Desc.foldBlocks ft bs s₀ rs cols = .ok out) :
    out.1.st.codes = proofSizedFull.codes :=
  (Meaning.K2.recAll_from_start h0 hb h).codes

/-- The precise first-round plan test, at a frame carrying the stored request. -/
theorem plan1_record {f : ReqFrame} {r : K2Instances.Row} (hr : r ∈ rows)
    (hs : f.shape = proofSizedFull.request) (hg : f.groups = reqGroups proofSizedFull.request)
    (hl : f.link = r.grp) (F : FoldShape) :
    VerifiableInference.Desc.First.Send.planOk1 none
      (Tw.K2.switchNotices (f.groups.getD f.link {}).target
        (ReqFrame.notices (f.atMoment 0) ++ #[foldMaskNotice F]))
      (VerifiableInference.Desc.First.K2.par9 r.p2).eSeed = true :=
  (K2Instances.plan1_row hr _).2 (answersMax_record hr hs hg hl F)

/-! ## Transport the view to statements with arbitrary oracle IDs -/

def keptShapes (S : Statement) (old : SingleRows) : List OracleShape :=
  (switchKept old).toList.map fun o => (S.oracles.getD o default).shape

theorem padFold (S : Statement) : ∀ (xs : List Nat) (a : Array Nat) (n : Nat),
    (xs.foldl (fun (s : Array Nat × Nat) o =>
      (s.1.push s.2, s.2 + (padOf S o).length)) (a, n)).2 =
      n + (xs.map fun o => (padOf S o).length).sum
  | [], a, n => by simp
  | x :: xs, a, n => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [padFold S]
    omega

theorem switchParts_length (S : Statement) (old : SingleRows) :
    (switchParts S old).length =
      old.masks * (S.codes.mask.getD old.maskCode default).ell +
      (S.codes.base.getD old.code default).r +
      old.keptRows * (S.codes.base.getD old.code default).r +
      old.masks * (S.codes.mask.getD old.maskCode default).r +
      ((keptShapes S old).map fun sh => (padPlaces S.codes sh).length).sum := by
  unfold switchParts
  dsimp only
  rw [← Array.foldl_toList, padFold]
  simp only [keptShapes, List.map_map, padOf]
  rfl

theorem scalView_congr {S S' : Statement} {old old' : SingleRows} (T : SwitchTarget)
    (hc : S.codes = S'.codes) (hm : old.masks = old'.masks)
    (ho : old.code = old'.code) (hz : old.maskCode = old'.maskCode)
    (hk : old.keptRows = old'.keptRows) (hs : keptShapes S old = keptShapes S' old') :
    Target.scalView S old T = Target.scalView S' old' T := by
  simp only [Target.scalView, switchParts_length, hc, hm, ho, hz, hk, hs]

theorem keptShapes_all : ∀ i ∈ List.range 25,
    keptShapes (viewStatement (i + 1)) (viewOld (i + 1)) =
      (target (i + 1)).kept.toList.map (·.shape) := by decide +kernel

theorem scalarNumbers_record {r : K2Instances.Row} (hr : r ∈ rows)
    {S : Statement} {old : SingleRows}
    (hc : S.codes = proofSizedFull.codes) (hm : old.masks = 2)
    (ho : old.code = proofSizedFull.request.code)
    (hz : old.maskCode = proofSizedFull.request.maskCode)
    (hk : old.keptRows = (keptSizes r.grp).sum)
    (hs : keptShapes S old = (target r.grp).kept.toList.map (·.shape)) :
    Target.scalView S old (target r.grp) = scalarNumbers r.grp := by
  obtain ⟨lo, hi⟩ := row_groups _ hr
  have hmemb : r.grp - 1 ∈ List.range 25 := List.mem_range.2 (by omega)
  have hs' := keptShapes_all _ hmemb
  have hn := scalarNumbers_all _ hmemb
  rw [Nat.sub_add_cancel lo] at hs' hn
  exact (scalView_congr _ hc hm ho hz hk (hs.trans hs'.symm)).trans hn

theorem keptNumbers_point_all : ∀ i ∈ List.range 25,
    ∀ k ∈ (target (i + 1)).kept.toList,
      Target.keptView (viewStatement (i + 1)) k.shape k.shape =
        keptNumbers k.shape.mainRows := by decide +kernel

def viewNumbers (n : Nat) : Target.TV (target n).kept.size Nat :=
  ⟨scalarNumbers n, Vector.ofFn fun i =>
    keptNumbers ((target n).kept.getD i.val default).shape.mainRows⟩

/-- All cells of the actual SW-4 view are plan numbers, given its carried shape ties. -/
theorem viewNumbers_record {r : K2Instances.Row} (hr : r ∈ rows)
    {S : Statement} {old : SingleRows}
    (hc : S.codes = proofSizedFull.codes) (hm : old.masks = 2)
    (ho : old.code = proofSizedFull.request.code)
    (hz : old.maskCode = proofSizedFull.request.maskCode)
    (hk : old.keptRows = (keptSizes r.grp).sum)
    (hs : keptShapes S old = (target r.grp).kept.toList.map (·.shape))
    (hp : ∀ i : Fin (target r.grp).kept.size,
      (S.oracles.getD ((switchKept old).getD i.val 0) default).shape =
        ((target r.grp).kept.getD i.val default).shape) :
    Target.view (target r.grp).kept.size S old (target r.grp) = viewNumbers r.grp := by
  unfold Target.view viewNumbers
  congr 1
  · exact scalarNumbers_record hr hc hm ho hz hk hs
  · apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn]
    rw [hp ⟨j, hj⟩]
    obtain ⟨lo, hi⟩ := row_groups _ hr
    have h := keptNumbers_point_all (r.grp - 1) (List.mem_range.2 (by omega))
    rw [Nat.sub_add_cancel lo] at h
    have hjm : (target r.grp).kept.getD j default ∈ (target r.grp).kept.toList := by
      simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj,
        Option.getD_some] using Array.getElem_mem_toList hj
    simpa only [Target.keptView, viewStatement, hc] using h _ hjm

end FlashVerify.Lane.Enc.K2Plan

