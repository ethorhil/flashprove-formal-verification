import FlashVerify.Lane.Prox.K12ShapeOkChecks
import Johnson.Desc.K10.Honest.RowFits

/-! Validity of the ACTUAL batch, including dense main forms and an arbitrary
number of tensorBelow summands. Only source-row/layout validity is required;
no output formFits/foldRowFits check is assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means VerifiableInference.Desc
open ProofFile.Honest.K10.RowFit

theorem batch_safe {S : Statement} {G : Group} {L : GroupLayout} {g : Nat}
    {rows : Array Row} {chi : E} {out : GroupRow}
    (hG : S.groups[g]? = some G) (hL : S.layout g = some L) (hOk : GroupOk S G)
    (hr : ∀ r ∈ rows.toList, RowIn S G r)
    (ho : ∀ r ∈ rows.toList, ∀ t ∈ r.terms.toList, t.part = .main → t.v.ok = true)
    (hn : L.k + L.logEll ≤ 63)
    (hb : Own.batch S g ⟨L, rows⟩ chi = some out) :
    Safe (L.k + L.logEll) out.c := by
  have hb' : Bat.combine S g ⟨L, rows⟩ chi = some out :=
    (Own.batch_agrees S g ⟨L, rows⟩ chi).trans hb
  have hc := combine_cfits hG hL hOk hr hb'
  have hi := (combine_inv hG hL hOk hr
    (fun r hrr t ht hp => own_of_ok (ho r hrr t ht hp)) hb').1.1
  apply safe_of_fit
  apply formFits_of hc
  intro t ht
  apply (hi t ht).own
  have hd := hc.1 t ht
  change t.pairs.length = _ at hd
  rw [hd]
  exact hn

/-- All challenges remain arbitrary; the plan fixes only their number. -/
theorem batch_closing_shapeOk {S : Statement} {G : Group} {L : GroupLayout} {g : Nat}
    {rows : Array Row} {chi : E} {out : GroupRow}
    (hG : S.groups[g]? = some G) (hL : S.layout g = some L) (hOk : GroupOk S G)
    (hr : ∀ r ∈ rows.toList, RowIn S G r)
    (ho : ∀ r ∈ rows.toList, ∀ t ∈ r.terms.toList, t.part = .main → t.v.ok = true)
    (hn : L.k + L.logEll ≤ 63)
    (hb : Own.batch S g ⟨L, rows⟩ chi = some out)
    (gamma : List E) (eps : E) (hk : gamma.length = L.k) :
    Safe L.logEll (out.c.fixLow gamma eps) := by
  have hs := safe_fixLow (batch_safe hG hL hOk hr ho hn hb) gamma eps (by omega)
  simpa only [hk, Nat.add_sub_cancel_left] using hs

end FlashVerify.Lane.Prox.K12Shape
