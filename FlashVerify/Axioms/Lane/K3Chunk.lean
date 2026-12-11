import FlashVerify.Lane.Lookup.K3ChunkView
import FlashVerify.Lane.Lookup.K3Lloc
import FlashVerify.Lane.Lookup.K3ChunkKey
import FlashVerify.Lane.Lookup.K3ChunkProof
import FlashVerify.Lane.Lookup.K3LayKind
import FlashVerify.Lane.Lookup.K3LayTie
import FlashVerify.Lane.Lookup.K3LayBeta
import FlashVerify.Lane.Lookup.K3LayDraws
import FlashVerify.Lane.Lookup.K3PutErase
import FlashVerify.Lane.Lookup.K3LayKindF

/-! Axiom audit for K3-C's place instances and the step row's view (step 4.6, Lookup lane).

A focused audit, like `Cut353.lean` and `ProxCapacity.lean`: its import closure is these three
modules', so the gate builds that closure only, not the whole `Axioms/Lane/Lookup.lean` (338
modules against the handful here). Not imported by `FlashVerify/Axioms.lean` (a shared file); the
integrator may add it there.

**Why this file exists at all, and it is not only for `K3ChunkView`.** A `#print axioms` line at a
source file's own foot is INVISIBLE to `branch-check` — "no `#print axioms` line anywhere" means
"none under `FlashVerify/Axioms/**`". `K3LaySpec.lean` and `FormTieDoor.lean:404-406` both set that
precedent and a lane following it gets its theorems reported unaudited while believing it audited
them (lead, 15 Nov; now a `CLAUDE.md` rule).

**And ten theorems here were never covered, which the gate reported only as a name collision.**
`Axioms/Lane/Lookup.lean` carries lines for `K3ChunkKey.ensemble_soundness` (`:481`) and
`K3ChunkProof.ensemble_soundness` (`:482`) and six for `K3ChunkHead` (`:836-841`) — and nothing for
Key's or Proof's `lab_lt`, `hm`, `hok`, `hR`, `hall`, which are each their own `by decide` /
`by norm_num` proof (`K3ChunkKey.lean:66-75`, `K3ChunkProof.lean:67-75`). They split two ways:

* **`K3ChunkProof`'s five are covered only transitively**, because `K3ChunkHead`'s bodies delegate
  (`K3ChunkHead.lean:58-63`, `hok := K3ChunkProof.hok` and so on), so printing Head's axioms
  traverses into Proof's. That is a coincidence of Head's implementation, not a property: if Head
  ever stops delegating, Proof's coverage vanishes with no line changed in Proof.
* **`K3ChunkKey`'s five were never printed by any route** — nothing delegates to them.

They are almost certainly the standard three axioms, being `decide`/`norm_num`; "almost certainly"
is not "printed", which is the point of the audit.
-/

-- K3-C's view of a step row (`Lane/Lookup/K3ChunkView.lean`), piece 4.
#print axioms FlashVerify.Lane.Lookup.K3ChunkView.viewOfRow_vals
#print axioms FlashVerify.Lane.Lookup.K3ChunkView.viewOfRow_drawn
#print axioms FlashVerify.Lane.Lookup.K3ChunkView.scalars_itemsOf_msg
#print axioms FlashVerify.Lane.Lookup.K3ChunkView.scalars_viewOfRow
#print axioms FlashVerify.Lane.Lookup.K3ChunkView.drawnOf_elems_length
#print axioms FlashVerify.Lane.Lookup.K3ChunkView.elementsAlone_viewOfRow
#print axioms FlashVerify.Lane.Lookup.K3ChunkView.roundOf_viewOfRow
#print axioms FlashVerify.Lane.Lookup.K3ChunkView.drawOk_of_row
#print axioms FlashVerify.Lane.Lookup.K3ChunkView.drawsOk_of_row

-- K3ChunkKey's side facts: own proofs, never audited before this file.
#print axioms FlashVerify.Lane.Lookup.K3ChunkKey.lab_lt
#print axioms FlashVerify.Lane.Lookup.K3ChunkKey.hm
#print axioms FlashVerify.Lane.Lookup.K3ChunkKey.hok
#print axioms FlashVerify.Lane.Lookup.K3ChunkKey.hR
#print axioms FlashVerify.Lane.Lookup.K3ChunkKey.hall

-- K3ChunkProof's side facts: own proofs, covered before this file only through K3ChunkHead's
-- delegation.
#print axioms FlashVerify.Lane.Lookup.K3ChunkProof.lab_lt
#print axioms FlashVerify.Lane.Lookup.K3ChunkProof.hm
#print axioms FlashVerify.Lane.Lookup.K3ChunkProof.hok
#print axioms FlashVerify.Lane.Lookup.K3ChunkProof.hR
#print axioms FlashVerify.Lane.Lookup.K3ChunkProof.hall

-- The chain step that keeps its round view (`Lane/Lookup/K3Lloc.lean`), piece 4.
#print axioms FlashVerify.Lane.Lookup.K3Lloc.roundStepV_fst
#print axioms FlashVerify.Lane.Lookup.K3Lloc.roundStepV_view
#print axioms FlashVerify.Lane.Lookup.K3Lloc.view_eq_of_roundOK
#print axioms FlashVerify.Lane.Lookup.K3Lloc.llocStep_lay
#print axioms FlashVerify.Lane.Lookup.K3Lloc.lloc_runFrom_lay
#print axioms FlashVerify.Lane.Lookup.K3Lloc.lloc_segment_lay
#print axioms FlashVerify.Lane.Lookup.K3Lloc.hdown_lloc
#print axioms FlashVerify.Lane.Lookup.K3Lloc.owes_lloc
#print axioms FlashVerify.Lane.Lookup.K3Lloc.k3LayOwes_lloc
#print axioms FlashVerify.Lane.Lookup.K3Lloc.roundStepV_eq
#print axioms FlashVerify.Lane.Lookup.K3Lloc.view_draws
#print axioms FlashVerify.Lane.Lookup.K3Lloc.lloc_run_views
#print axioms FlashVerify.Lane.Lookup.K3Lloc.decide_ok_of_rows

-- Row A steps 1-2 (K3-lay kind: sequence, draw rows, MKind), K3 piece 4 (3)
#print axioms FlashVerify.Lane.Lookup.K3LayC.Op.LC_mod
#print axioms FlashVerify.Lane.Lookup.K3LayC.stepAt3_of
#print axioms FlashVerify.Lane.Lookup.K3LayC.seg_of
#print axioms FlashVerify.Lane.Lookup.K3LayC.hstep3_draw
#print axioms FlashVerify.Lane.Lookup.K3LayC.compact3_inj
#print axioms FlashVerify.Lane.Lookup.K3LayC.rel_core
#print axioms FlashVerify.Lane.Lookup.K3LayC.compact_parts
#print axioms FlashVerify.Lane.Lookup.K3LayC.compact_of
#print axioms FlashVerify.Lane.Lookup.K3LayC.core_eq
#print axioms FlashVerify.Lane.Lookup.K3LayC.rel_step
#print axioms FlashVerify.Lane.Lookup.K3LayC.dL_mod
#print axioms FlashVerify.Lane.Lookup.K3LayC.dL_lt
#print axioms FlashVerify.Lane.Lookup.K3LayC.dSoundness
#print axioms FlashVerify.Lane.Lookup.K3LayC.dCompleteness
#print axioms FlashVerify.Lane.Lookup.K3LayC.dStep
#print axioms FlashVerify.Lane.Lookup.K3LayC.roundStepV_of
#print axioms FlashVerify.Lane.Lookup.K3LayC.drawn_elems
#print axioms FlashVerify.Lane.Lookup.K3LayC.dDuty
#print axioms FlashVerify.Lane.Lookup.K3LayC.dStep_guar
#print axioms FlashVerify.Lane.Lookup.K3LayC.dStep_req
#print axioms FlashVerify.Lane.Lookup.K3LayC.name_round
#print axioms FlashVerify.Lane.Lookup.K3LayC.name_logL
#print axioms FlashVerify.Lane.Lookup.K3LayC.dStep_names
#print axioms FlashVerify.Lane.Lookup.K3LayC.tab_guar
#print axioms FlashVerify.Lane.Lookup.K3LayC.hlo3
#print axioms FlashVerify.Lane.Lookup.K3LayC.kind3
#print axioms FlashVerify.Lane.Lookup.K3LayC.l3Cut_size
#print axioms FlashVerify.Lane.Lookup.K3LayC.hsb3
#print axioms FlashVerify.Lane.Lookup.K3LayC.plan0_get
#print axioms FlashVerify.Lane.Lookup.K3LayC.lloc_of_q3l
#print axioms FlashVerify.Lane.Lookup.K3LayC.beta_nz_of_view
#print axioms FlashVerify.Lane.Lookup.K3LayC.key_y
#print axioms FlashVerify.Lane.Lookup.K3LayC.proof_y
#print axioms FlashVerify.Lane.Lookup.K3LayC.y_present
#print axioms FlashVerify.Lane.Lookup.K3LayC.view_elems_len
#print axioms FlashVerify.Lane.Lookup.K3LayC.getElem?_mid
#print axioms FlashVerify.Lane.Lookup.K3LayC.at_of_split
#print axioms FlashVerify.Lane.Lookup.K3LayC.drawnAt_eq
#print axioms FlashVerify.Lane.Lookup.K3LayC.obl_of_rest
#print axioms FlashVerify.Lane.Lookup.K3LayC.decide_ok_of_rest
#print axioms FlashVerify.Lane.Lookup.K3LayC.decide_ok_of_q3l
#print axioms FlashVerify.Lane.Lookup.K3Rec.seat_put
#print axioms FlashVerify.Lane.Lookup.K3Rec.k3put_rest
#print axioms FlashVerify.Lane.Lookup.K3Rec.k3put_erase
#print axioms FlashVerify.Lane.Lookup.K3Rec.withCore_self
#print axioms FlashVerify.Lane.Lookup.K3Rec.k3put_core
#print axioms FlashVerify.Lane.Lookup.K3Rec.k3put_erased_core
#print axioms FlashVerify.Lane.Lookup.K3Rec.firstRelH_k3put
#print axioms FlashVerify.Lane.Lookup.K3LayC.run_one
#print axioms FlashVerify.Lane.Lookup.K3LayC.rest_at1
#print axioms FlashVerify.Lane.Lookup.K3LayC.rest_unshifted
#print axioms FlashVerify.Lane.Lookup.K3LayC.rest_at2
#print axioms FlashVerify.Lane.Lookup.K3LayC.rest_at5
#print axioms FlashVerify.Lane.Lookup.K3LayC.rest_at9
#print axioms FlashVerify.Lane.Lookup.K3Rec.firstCore_withCore

-- K3-lay send rows (`K3LaySeq.hstep3_send`, `K3LaySend`, `K3LayKindF`), piece 4 (5).
#print axioms FlashVerify.Lane.Lookup.K3LayC.hstep3_send
#print axioms FlashVerify.Lane.Lookup.K3LayC.sL_mod
#print axioms FlashVerify.Lane.Lookup.K3LayC.sL_lt
#print axioms FlashVerify.Lane.Lookup.K3LayC.sSoundness
#print axioms FlashVerify.Lane.Lookup.K3LayC.sCompleteness
#print axioms FlashVerify.Lane.Lookup.K3LayC.scalars_items
#print axioms FlashVerify.Lane.Lookup.K3LayC.roundStepV_shape
#print axioms FlashVerify.Lane.Lookup.K3LayC.sDuty
#print axioms FlashVerify.Lane.Lookup.K3LayC.sStep_guar
#print axioms FlashVerify.Lane.Lookup.K3LayC.sStep_req
#print axioms FlashVerify.Lane.Lookup.K3LayC.sStep_names
-- Ruling 297: the send guard's words < P (`K3LaySeq`, `K3LaySend`), piece 4 (5).
#print axioms FlashVerify.Lane.Lookup.K3LayC.Op.wordsOK_send
#print axioms FlashVerify.Lane.Lookup.K3LayC.stepAt3_wordsOK
#print axioms FlashVerify.Lane.Lookup.K3LayC.stepAt3_send_lt
#print axioms FlashVerify.Lane.Lookup.K3LayC.elemsW_words_lt
