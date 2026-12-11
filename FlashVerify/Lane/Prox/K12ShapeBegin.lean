import FlashVerify.Lane.Prox.K12ShapeOkBatch
import Johnson.Desc.Means.Page

/-! Attach the omission-tolerant invariant to the actual beginRun/batch
pair. Input RowIn and GroupOk facts are obtained from the statement invariant,
then transported across the consuming beginRun. No output form guard is used.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means OnBytes.Slice VerifiableInference.Desc
open ProofFile.Honest.K10.RowFit

theorem beginRun_sources {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {g : Nat} {input : RunInput} (hi : InOrder d.st)
    (hb : Ground.beginRunP d g = some (input, d')) :
    ∃ G, d'.st.groups[g]? = some G ∧ d'.st.layout g = some input.layout ∧
      GroupOk d'.st G ∧ ∀ r ∈ input.rows.toList, RowIn d'.st G r := by
  obtain ⟨G, hG, he, hs⟩ := beginRunP_inv hb
  subst he
  rw [hs]
  let G' : Group := { G with inRun := true, rows := #[] }
  have hE := extends_begun d.st g G
  have hg := begun_group d.st g G hG
  have hok := hi.groups g G hG
  refine ⟨G', hg, ?_, hok.extends hE rfl rfl rfl rfl, ?_⟩
  · rw [layout_eq _ _ _ hg]
    congr 1
    exact layoutOf_extends hE hok rfl rfl rfl rfl
  · intro r hr
    exact RowIn.extends (G := G) hE (fun _ h => h) (hi.runRows g G hG r hr)

theorem beginRun_batch_safe {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {g : Nat} {input : RunInput} {chi : E} {row : GroupRow}
    (hi : InOrder d.st)
    (hb : Ground.beginRunP d g = some (input, d'))
    (ht : ∀ r ∈ input.rows.toList, ∀ t ∈ r.terms.toList,
      t.part = .main → t.v.ok = true)
    (hn : input.layout.k + input.layout.logEll ≤ 63)
    (hbatch : Own.batch d'.st g input chi = some row) :
    Safe (input.layout.k + input.layout.logEll) row.c ∧
      ∀ k ∈ row.kept.toList, Safe (d'.st.tableBits k.oracle .main) k.c := by
  obtain ⟨G, hG, hL, hOk, hr⟩ := beginRun_sources hi hb
  have hmain := batch_safe (S := d'.st) (G := G) (L := input.layout)
    (g := g) (rows := input.rows) (chi := chi) (out := row) hG hL hOk hr ht hn hbatch
  have hcomb : Bat.combine d'.st g input chi = some row :=
    (Own.batch_agrees _ _ _ _).trans hbatch
  have hterms : ∀ r ∈ input.rows.toList, ∀ t ∈ r.terms.toList,
      t.part = .main → Own.InOrder t.v :=
    fun r hr t ht' hp => own_of_ok (ht r hr t ht' hp)
  have hinv := combine_inv (S := d'.st) (G := G) (L := input.layout)
    (g := g) (rows := input.rows) (x := chi) (out := row) hG hL hOk hr hterms hcomb
  refine ⟨hmain, ?_⟩
  intro k hm
  obtain ⟨_, hcf, hord⟩ := hinv.1.2 k hm
  have hfit : Own.formFits k.c (d'.st.tableBits k.oracle .main) = true :=
    formFits_of hcf hord
  exact safe_of_fit hfit

/-- Source validity at beginRun discharges the complete fold guard, including
mask-vector size and kept membership. The remaining hypotheses are public
layout/code equalities and the preserved main-table widths. -/
theorem beginRun_fold_certificate {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {g : Nat} {input : RunInput} {chi : E} {row : GroupRow}
    (hi : InOrder d.st) (hb : Ground.beginRunP d g = some (input, d'))
    (ht : ∀ r ∈ input.rows.toList, ∀ t ∈ r.terms.toList,
      t.part = .main → t.v.ok = true)
    (hn : input.layout.k + input.layout.logEll ≤ 63)
    (hbatch : Own.batch d'.st g input chi = some row)
    (S : Statement) (hc : S.codes = d'.st.codes)
    (hbits : ∀ o, S.tableBits o .main = d'.st.tableBits o .main)
    (F : FoldShape) (fm : F.layout.members = input.layout.members)
    (fk : F.layout.kept = input.layout.kept) (fK : F.layout.k = input.layout.k)
    (fh : F.layout.h = input.layout.h)
    (he : ceilLog2 (d'.st.codes.base.getD F.code default).ell = input.layout.logEll)
    (hz : (d'.st.codes.mask.getD F.maskCode default).ell = 2 ^ input.layout.logEllZk) :
    Own.foldRowFits S F row = true := by
  obtain ⟨G, hG, hL, hOk, hr⟩ := beginRun_sources hi hb
  exact batch_rowfits hG hL hOk hr ht hbatch S hc
    (fun o _ => hbits o) F fm fk fK fh he hz hn

end FlashVerify.Lane.Prox.K12Shape
