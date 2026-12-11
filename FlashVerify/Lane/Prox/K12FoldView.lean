import FlashVerify.Lane.Prox.K12NormalizedView

/-! The complete SingleRows maker under the normalized value observation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes VerifiableInference.Desc

noncomputable section

/-- The complete FOLD row guard after replacing its form tests by the
oracle-bound validity envelopes. Mask sizes and kept membership stay exact. -/
theorem foldRowFits_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (F : FoldShape) {r r' : GroupRow} (hr : claimObs r = claimObs r')
    (hm : K12Shape.FormOk (F.layout.k + ceilLog2 (S.codes.base.getD F.code default).ell)
      (K12Shape.shape r.c))
    (hm' : K12Shape.FormOk (F.layout.k + ceilLog2 (S'.codes.base.getD F.code default).ell)
      (K12Shape.shape r'.c))
    (hk : KeptShape S r.kept) (hk' : KeptShape S' r'.kept)
    (ho : K12Shape.Sh.OrderG r) (ho' : K12Shape.Sh.OrderG r') :
    Own.foldRowFits S F r = Own.foldRowFits S' F r' := by
  have hcodes := congrArg Statement.codes hS
  change S.codes = S'.codes at hcodes
  rw [K12Shape.foldRowFits_decided hm hk ho,
    K12Shape.foldRowFits_decided hm' hk' ho',
    (claimObs_iff.mp hr).2.1, hcodes]
  congr 1
  rw [← Array.all_toList, ← Array.all_toList]
  apply all_congr_rel (fun a b => keptObs a = keptObs b) _ _
    (list_rel_of_map_eq keptObs keptObs _ (congrArg (fun x => x.2.2) hr)
      (fun _ _ _ _ he => he))
  intro a b he
  rw [show a.oracle = b.oracle from congrArg Prod.fst he]

theorem kept_scale_view {ks ks' : Array KeptForm}
    (h : ks.toList.map keptObs = ks'.toList.map keptObs) (factor : E) :
    (ks.map fun k => { k with c := k.c.scale factor }).toList.map keptObs =
      (ks'.map fun k => { k with c := k.c.scale factor }).toList.map keptObs := by
  let scale := fun (x : Nat × (Nat → Cb.Gl.E)) =>
    (x.1, fun j => x.2 j * Model.Reading.gl.val factor)
  have he (k : KeptForm) : keptObs { k with c := k.c.scale factor } = scale (keptObs k) := by
    change (k.oracle, formObs (k.c.scale factor)) =
      (k.oracle, fun j => Model.Reading.gl.val (k.c.entry j) * Model.Reading.gl.val factor)
    apply Prod.ext
    · rfl
    · funext j
      exact Form.entry_scale Model.Reading.gl k.c factor j
  simpa only [Array.toList_map, List.map_map, Function.comp_def, he] using
    congrArg (List.map scale) h

theorem keptRows_view {S S' : Statement} (h : frontStatement S = frontStatement S')
    (L : GroupLayout) :
    (List.range L.members.size).foldl (fun n i =>
      if L.kept.getD i false then
        n + ((S.oracles[L.members.getD i noId]?).map (·.shape.mainRows)).getD 0
      else n) 0 =
    (List.range L.members.size).foldl (fun n i =>
      if L.kept.getD i false then
        n + ((S'.oracles[L.members.getD i noId]?).map (·.shape.mainRows)).getD 0
      else n) 0 := by
  have ho (i : Nat) : (S.oracles[i]?).map (·.shape.mainRows) =
      (S'.oracles[i]?).map (·.shape.mainRows) := by
    have he := congrArg (fun s => s.oracles[i]?.map (·.shape.mainRows)) h
    simpa only [frontStatement, Array.getElem?_map, Option.map_map,
      Function.comp_def] using he
  simp only [ho]

/-- FOLD's entire pending output, including kept forms and their metadata.
The normalized form envelopes supply precisely the fold dimension premise. -/
theorem foldOutput_view {S S' : Statement} (hS : frontStatement S = frontStatement S')
    (F : FoldShape) {r r' : GroupRow} (hr : claimObs r = claimObs r')
    {n : Nat} (hf : K12Shape.Safe n r.c) (hf' : K12Shape.Safe n r'.c)
    (fresh : Nat) (eps : E) (gamma : List E) (target : E) (hg : gamma.length ≤ n) :
    singleObs (foldOutput S F r fresh eps gamma target) =
      singleObs (foldOutput S' F r' fresh eps gamma target) := by
  have hv := boundedFormView_of_obs (congrArg (fun x => x.2.1) hr) hf hf'
  have hc := boundedFormView_fixLow hv gamma eps hg
  have hd : r.d = r'.d := (claimObs_iff.mp hr).2.1
  have hk := kept_scale_view (congrArg (fun x => x.2.2) hr) (foldKeptFactor eps gamma)
  have hcodes := congrArg Statement.codes hS
  change S.codes = S'.codes at hcodes
  refine Prod.ext ?_ (Prod.ext (funext hc.1.2.2) hk)
  dsimp only [singleObs, foldOutput]
  rw [hd, keptRows_view hS, hcodes]

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
