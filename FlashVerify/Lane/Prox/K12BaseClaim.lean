import FlashVerify.Lane.Prox.K12SettleEnd

/-!
# K12-T: BASE reads the carried claim `T` (Δ-free claim design, lead 13 Nov)

The cut carries `T`, BASE's running dense claim. BASE does not sum settle partials any
more: its dense input cells `i.c.c` are `T`'s cells, read from the cut through 4.4's
`claimH` handle. This file replaces `K12BaseValue.SettleSpec` / `dense_of_spec` /
`claimAt_of_spec` for the new design (that file stays as is; other workers edit it).

The only value premise is `ClaimEnd`: at BASE nothing is left to come, so 4.4's
`ClaimTie` (with `FormTie`) says `T` reads, cell by cell, as upstream's dense claim
`K12.dense (row.c.fixLow [zeroE]) vars`. That is premise kind (b), owner 4.4
(`base_claim_of_tie`). Canonicality of the written-out words is not a premise: it is
proved (`K12Settle.writeOut_canonical`).
-/

namespace FlashVerify.Lane.Prox.K12BaseClaim

open FlashVerify.E3 VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-- **The end-of-chain claim premise** (kind (b), owner 4.4: `ClaimTie` at BASE with
nothing left to come, plus `FormTie`). `T` is the carried claim as BASE reads it.
`width` is a plan/shape fact (the dense vector has `2^vars = C.l` entries);
`value` is the content of `ClaimTie`. -/
structure ClaimEnd {l : Nat} (T : Vector (Ext (F P)) l) (row : OnBytes.GroupRow)
    (vars : Nat) : Prop where
  width : (K12.dense (row.c.fixLow [OnBytes.zeroE]) vars).size = l
  value : ∀ j : Fin l, toE T[j] = OnBytes.Slice.toE
    ((K12.dense (row.c.fixLow [OnBytes.zeroE]) vars).getD j.val Fmt.Fld.zeroE)

/-- `ClaimEnd` from the entry-level form that a Ψ-sum gives: each cell of `T` reads as the
entry of the final folded form. The shape premise is `InvF`/K12-6S's (all tensors of the
folded claim have `vars` variables); `hl` is the plan's width. -/
theorem ClaimEnd.of_entries {l : Nat} (T : Vector (Ext (F P)) l) (row : OnBytes.GroupRow)
    (vars : Nat)
    (shape : ∀ v ∈ (row.c.fixLow [OnBytes.zeroE]).tensors, v.vars = vars)
    (hl : l = 2 ^ vars)
    (value : ∀ j : Fin l, toE T[j] =
      K12Settle.readE ((row.c.fixLow [OnBytes.zeroE]).entry j.val)) :
    ClaimEnd T row vars := by
  refine ⟨?_, ?_⟩
  · have hw := OnBytes.Form.writeOut_val OnBytes.Model.Reading.gl
      (row.c.fixLow [OnBytes.zeroE]) vars shape 0 (Nat.two_pow_pos vars)
    simp only [K12.dense, Array.size_map]
    rw [hw.1, hl]
  · intro j
    rw [value j, K12Settle.dense_read _ vars j.val shape (by rw [← hl]; exact j.isLt)]

/-- Upstream's dense words are canonical (proved, no premise). -/
theorem dense_canonical (f : OnBytes.Form) (r j : Nat) (hj : j < (K12.dense f r).size) :
    Fmt.Fld.two.okE ((K12.dense f r)[j]) = true := by
  simp only [K12.dense, Array.getElem_map]
  apply K12Settle.triple_canonical
  exact K12Settle.writeOut_canonical _ _ j (by simpa only [K12.dense, Array.size_map] using hj)

/-- **BASE reads `T`**: the canonical words of `T` are upstream's dense claim. -/
theorem dense_of_claim {l : Nat} (T : Vector (Ext (F P)) l) (row : OnBytes.GroupRow)
    (vars : Nat) (h : ClaimEnd T row vars) :
    (T.map K12Base.words).toArray = K12.dense (row.c.fixLow [OnBytes.zeroE]) vars := by
  apply Array.ext
  · simpa using h.width.symm
  · intro j hj hj'
    have hjl : j < l := by simpa using hj
    simp only [Vector.getElem_toArray, Vector.getElem_map]
    apply K12Settle.words_eq_of_value T[j] _ (dense_canonical _ _ j hj')
    have hv := h.value ⟨j, hjl⟩
    simpa [Array.getD, hj'] using hv

/-- BASE's input claim, with its dense cells `T`. -/
theorem claim_c_of_claim {C Z : Fmt.M1.Code} {t : Nat} (i : K12Base.Base C Z t (F P))
    (row : OnBytes.GroupRow) (vars : Nat) (h : ClaimEnd i.c.c row vars) :
    (K12Base.claim i).c = K12.dense (row.c.fixLow [OnBytes.zeroE]) vars := by
  rw [← dense_of_claim i.c.c row vars h]
  apply Array.ext
  · simp [K12Base.claim]
  · intro k hk _
    simp [K12Base.claim]

/-- Mask vector and target: small record bindings, as in K12-BV (copied here so this file
does not depend on `K12BaseValue`). -/
structure Bindings {C Z : Fmt.M1.Code} {t : Nat}
    (i : K12Base.Base C Z t (F P)) (row : OnBytes.GroupRow) : Prop where
  mask : (K12Base.claim i).d = row.d.map (·.triple)
  target : (K12Base.claim i).tau = row.target.triple

/-- **`claimAt` from the carried claim.** Replaces `K12BaseValue.claimAt_of_spec`. -/
theorem claimAt_of_claim {C Z : Fmt.M1.Code} {t : Nat} (i : K12Base.Base C Z t (F P))
    (row : OnBytes.GroupRow) (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage)
    (code : OnBytes.Code) (hc : codes.base[stage.code]? = some code) (hk : stage.k = 0)
    (he : row.kept.isEmpty = true) (binding : Bindings i row)
    (tie : ClaimEnd i.c.c row (OnBytes.ceilLog2 code.ell)) :
    K12.claimAt codes stage row = some (K12Base.claim i) := by
  have hd := claim_c_of_claim i row _ tie
  simp [K12.claimAt, hc, hk, he, ← hd, ← binding.mask, ← binding.target]

/-- **BASE's guarded part from the circuit and the carried claim.** The value premise is
`tie` only (kind (b), 4.4); the shape premise `hform` is K12-6S's (`ShapeLemma`). -/
theorem guarded_base_of_claim (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (dL dB : Fmt.DeclaredRound) (t : K12.T12)
    (offset : Nat) (env : Environment (F P))
    (iv : Var (K12Base.Base cur.C cur.Z cur.t) (F P)) (i : K12Base.Base cur.C cur.Z cur.t (F P))
    (hi : eval env iv = i)
    (h : ConstraintsHold.Soundness env ((K12Base.baseMain cur.C cur.Z cur.t iv).operations offset))
    (rL rB : Fmt.RoundView) (g : List (Nat × List UInt64)) (xs : Vector Nat cur.t)
    (v : K12Base.ViewBindings (K12.basePar p cur) i rL rB g xs)
    (G : K12Base.Guards p j cur dL dB t rL rB g)
    (code : OnBytes.Code) (hc : t.st.codes.base[G.stage.code]? = some code)
    (hk : G.stage.k = 0) (he : G.r.kept.isEmpty = true) (binding : Bindings i G.r)
    (tie : ClaimEnd i.c.c G.r (OnBytes.ceilLog2 code.ell))
    (hform : Own.formFits (G.r.c.fixLow [OnBytes.zeroE]) (OnBytes.ceilLog2 code.ell) = true) :
    (K12.guardedProximityTestParts.base p j cur [dL, dB]).planOk = true ∧
    (K12.guardedProximityTestParts.base p j cur [dL, dB]).decide t [rL, rB] [g] =
      .ok (K12Base.finish t G.star G.tree) := by
  have hclaim := claimAt_of_claim i G.r t.st.codes G.stage code hc hk he binding tie
  have hf : ((t.st.codes.base[G.stage.code]?).any fun k =>
      Own.formFits (G.r.c.fixLow [OnBytes.zeroE]) (OnBytes.ceilLog2 k.ell)) = true := by
    rw [hc]; exact hform
  exact K12Base.guarded_base_of_circuit p j cur dL dB t offset env iv i hi h rL rB g xs v G
    hclaim hf

end FlashVerify.Lane.Prox.K12BaseClaim
