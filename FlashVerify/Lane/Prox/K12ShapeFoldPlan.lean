import FlashVerify.Lane.Prox.K12ShapeLoc
import FlashVerify.Lane.Prox.K12ShapeStages

/-! The full folded SingleSh, including mask provenance, is public shape
data. This closes the metadata needed by the next switch's shape maker. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open VerifiableInference.Desc.First.Shape
open H2K.FoldLaw (bind_ok)

/-- The full fold shape is independent of challenges and coefficients.
The fresh mask is either the supplied mask or the one new oracle. -/
theorem foldD_fresh {L : Type} (ft : Nat) (d d' : _root_.Desc.Plain.DState L)
    (F : FoldShape) (row : GroupRow) (mask : Option Nat)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView) (out : SingleRows)
    (h : First.Close.foldD ft d F row mask es rs = .ok (out, d')) :
    out.fresh = mask.getD d.st.oracles.size := by
  cases es with
  | nil => cases h
  | cons eE eR =>
    cases rs with
    | nil => cases h
    | cons rE rR =>
      unfold First.Close.foldD at h
      iterate 3 obtain ⟨_, _, h⟩ := First.Close.ok_bind h
      let finish (fresh : Nat) (d1 : _root_.Desc.Plain.DState L) := do
        First.Close.need "K10.maskfits" (Own.foldMaskFits d1.st F fresh)
        First.Close.named (Ground.spendAsMaskL d1.st fresh)
        let d2 ← First.Close.got "K10.maskfits" (Ground.spendAsMaskP d1 fresh)
        match ← First.Close.heard "FOLD epsilon" 1 eE rE (d1.roots - d.roots) with
        | ([sum], eps) => do
          First.Close.need "K10.rowfits" (Own.foldRowFits d2.st F row)
          let (gamma, claim) ← First.Close.rounds eR rR (maddE sum eps row.target)
          pure (foldOutput d2.st F row fresh eps gamma claim, d2)
        | _ => .error "K10.items"
      have hf : ∀ fresh d1, finish fresh d1 = .ok (out, d') → out.fresh = fresh := by
        intro fresh d1 hh
        unfold finish at hh
        iterate 4 obtain ⟨_, _, hh⟩ := First.Close.ok_bind hh
        split at hh
        · obtain ⟨_, _, hh⟩ := First.Close.ok_bind hh
          obtain ⟨_, _, hh⟩ := First.Close.ok_bind hh
          cases hh
          rfl
        · cases hh
      cases mask with
      | some id => exact hf id d h
      | none =>
        dsimp only at h
        obtain ⟨_, _, h⟩ := First.Close.ok_bind h
        obtain ⟨pair, hr, h⟩ := First.Close.ok_bind h
        rcases pair with ⟨ids, d1⟩
        change ((First.Close.got "K10.entered" ids[0]?) >>= fun id => finish id d1) =
          .ok (out, d') at h
        obtain ⟨id, hi, hh⟩ := First.Close.ok_bind h
        have hout := hf id d1 hh
        have hr := First.Close.got_ok hr
        have hi := First.Close.got_ok hi
        unfold Ground.recvP at hr
        split at hr
        · obtain ⟨lay, _, he⟩ := Option.map_eq_some_iff.mp hr
          cases he
          have heq : id = d.st.oracles.size := by simpa using hi.symm
          exact hout.trans heq
        · cases hr

/-- The complete SingleSh, not only c and kept forms, is obtained from
the final statement's shape and the planned fold count. -/
theorem foldD_full_shape (ft : Nat) (d d' : _root_.Desc.Plain.DState Unit)
    (F : FoldShape) (row : GroupRow) (mask : Option Nat)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView) (out : SingleRows)
    (h : First.Close.foldD ft d F row mask es rs = .ok (out, d')) :
    singleSh out = foldOutS
      (fun o => ((Ground.Sh.stSh d'.st).oracles[o]?).map (·.shape.mainRows))
      (d'.st.codes.mask.getD F.maskCode default).ell F (groupMk row)
      (mask.getD d.st.oracles.size) F.layout.k := by
  have hfresh := foldD_fresh ft d d' F row mask es rs out h
  obtain ⟨fresh, eps, gamma, claim, hlen, he⟩ := foldD_maker ft d d' F row mask es rs out h
  rw [he] at hfresh
  change fresh = _ at hfresh
  rw [he, foldOutput_mk, hlen, hfresh]
  congr 1
  funext o
  rw [Ground.Sh.orc_get]
  cases d'.st.oracles[o]? <;> rfl

end FlashVerify.Lane.Prox.K12Shape
