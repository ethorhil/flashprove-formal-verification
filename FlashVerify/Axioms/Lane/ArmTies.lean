import FlashVerify.Arm.Parts
import FlashVerify.Arm.AtFull
import FlashVerify.Arm.Accept
import FlashVerify.Arm.Trace
import FlashVerify.Arm.Stretch
import FlashVerify.Arm.Step
import FlashVerify.Arm.StepRun
import FlashVerify.Arm.PiFile
import FlashVerify.Arm.Gates
import FlashVerify.Arm.Bind
import FlashVerify.Arm.View
import FlashVerify.Arm.Top
import FlashVerify.Arm.Chain
import FlashVerify.Arm.Coded
import FlashVerify.Arm.Seal
import FlashVerify.Arm.ReqSealed
import FlashVerify.Arm.SealTie
import FlashVerify.Arm.StepDuty
import FlashVerify.Arm.DutyTop
import FlashVerify.Arm.DutyArmB
import FlashVerify.Arm.Forest
import FlashVerify.Arm.ForestOwn
import FlashVerify.Arm.ForestOpens
import FlashVerify.Arm.StoredZip
import FlashVerify.Arm.PiLE
import FlashVerify.Arm.SpellAt
import FlashVerify.Arm.DutyBlake
import FlashVerify.Arm.OpenAt
import FlashVerify.Arm.ForestRoot
import FlashVerify.Arm.LinkArm
import FlashVerify.Arm.TreeLift
import FlashVerify.Arm.Stored
import FlashVerify.Arm.ForestFrom
import FlashVerify.Arm.OpenContent
import FlashVerify.Arm.Checks
import FlashVerify.Arm.OpensDuty
import FlashVerify.Arm.ForestBounds
import FlashVerify.Arm.OpensE
import FlashVerify.Arm.H4Duty
import FlashVerify.Arm.DutyFull
import FlashVerify.Contract.ReprWords

/-! Axiom audit, lane 4.7 arm ties (docs/lanes/arm-ties.md). -/

#print axioms FlashVerify.Arm.verifyBSX_of_parts
#print axioms LPFD.Full.armBAt_of
#print axioms PV.RunPure.Full.armBFullAllAt_eq
#print axioms VerifiableInference.OnPublicFiles.SlotsBehindCutD.armBET_eq_verifyBSX
#print axioms FlashVerify.Arm.accept_whole_iff
#print axioms FlashVerify.Arm.accept_whole_of
#print axioms LPFD.Full.armTAt_of
#print axioms PV.RunPure.Full.armTFullAllAt_eq
#print axioms VerifiableInference.OnPublicFiles.SlotsBehindCutD.armTET_eq_verifyBSX
#print axioms FlashVerify.Arm.readRounds_append
#print axioms FlashVerify.Arm.traceL_of_readRounds
#print axioms FlashVerify.Arm.stretch_of_readRounds
#print axioms FlashVerify.Arm.fits_whole
#print axioms FlashVerify.Arm.sealLast_whole
#print axioms FlashVerify.Arm.whole_line_whole
#print axioms FlashVerify.Arm.pathOKB_spec
#print axioms FlashVerify.Arm.opensOK_spec
#print axioms FlashVerify.Arm.armStepB_eq_some
#print axioms FlashVerify.Arm.readRounds_roots
#print axioms FlashVerify.Arm.slotPlan_append
#print axioms FlashVerify.Arm.armRun_parts
#print axioms FlashVerify.Arm.armRun_whole
#print axioms FlashVerify.Arm.pi_of_tail
#print axioms LPFD.Full.piBE_fileOf
#print axioms FlashVerify.Arm.ofGots_some
#print axioms FlashVerify.Arm.plainsSL_some
#print axioms FlashVerify.Arm.toBPrfW_some
#print axioms FlashVerify.Arm.pi_of_reads
#print axioms FlashVerify.Arm.toBPrfW_fields
#print axioms FlashVerify.Arm.printable_of_reads
#print axioms FlashVerify.Arm.rootsD_length
#print axioms FlashVerify.Arm.roots_count
#print axioms FlashVerify.Arm.opensT_salt
#print axioms FlashVerify.Arm.own_of_tabs
#print axioms FlashVerify.Arm.tabSalts_tabsOf
#print axioms FlashVerify.Arm.ext_of_leaves
#print axioms FlashVerify.Arm.pi_of_file
#print axioms FlashVerify.Arm.yes_of_gates
#print axioms FlashVerify.Arm.foldPath_bind
#print axioms FlashVerify.Arm.pathOK_bind
#print axioms FlashVerify.Arm.leaf_bind
#print axioms FlashVerify.Arm.slot_bind
#print axioms FlashVerify.Arm.roots_getElem?_of_readRounds
#print axioms FlashVerify.Arm.getElem?_roots_append
#print axioms FlashVerify.Arm.roundViewOf_eq
#print axioms FlashVerify.Arm.readRounds_views
#print axioms FlashVerify.Arm.views_outsOf
#print axioms FlashVerify.Arm.drawn_outsOf
#print axioms FlashVerify.Arm.rvT_lo
#print axioms FlashVerify.Arm.rvT_sh
#print axioms FlashVerify.Arm.groupsOf_append
#print axioms FlashVerify.Arm.cols_groups
#print axioms FlashVerify.Arm.wantsOf_keys
#print axioms FlashVerify.Arm.slotPlan_widths
#print axioms FlashVerify.Arm.widths_of_run
#print axioms FlashVerify.Arm.opened_eq
#print axioms FlashVerify.Arm.viewOf_eq
#print axioms FlashVerify.Arm.keys_of_steps
#print axioms FlashVerify.Arm.depth_eq
#print axioms FlashVerify.Arm.colOf_tree
#print axioms FlashVerify.Arm.colsAt_of
#print axioms FlashVerify.Arm.viewOf_chain
#print axioms FlashVerify.Arm.readsTabs_of
#print axioms FlashVerify.Arm.wantHolds_of
#print axioms FlashVerify.Arm.run_of_views
#print axioms FlashVerify.Arm.hsame_of_slots
#print axioms FlashVerify.Arm.or_collision_of
#print axioms FlashVerify.Arm.htab_of_slots
#print axioms FlashVerify.Arm.mem_slotPlan
#print axioms FlashVerify.Arm.wants_slots
#print axioms FlashVerify.Arm.accept_of_runs
#print axioms LPFD.Full.armBAt_of_verify
#print axioms LPFD.Full.armBAt_of_six
#print axioms FlashVerify.Arm.chainBX_of_recompute
#print axioms FlashVerify.Arm.mem_leavesAt
#print axioms FlashVerify.Arm.tabRow_treesOf
#print axioms FlashVerify.Arm.mem_wantsOf
#print axioms FlashVerify.Arm.Coded.nodeCoded_cutAll
#print axioms FlashVerify.Arm.Coded.leafCoded_cutAll
#print axioms FlashVerify.Arm.Coded.Exec.nodeCoded_famFQ
#print axioms FlashVerify.Arm.Coded.Exec.leafCoded_famFQ
#print axioms FlashVerify.Arm.Seal.slot_eq_seal₁
#print axioms FlashVerify.Arm.Seal.hseal_of_speaks
#print axioms FlashVerify.Arm.reqPart_of_file_speaks
#print axioms FlashVerify.Arm.reqPart_of_file_famFQ
#print axioms FlashVerify.Arm.Seal.sealG_half
#print axioms FlashVerify.Arm.Seal.closing_of_seal
#print axioms FlashVerify.Arm.Seal.sealDuty_of_tie
#print axioms FlashVerify.Arm.rho₁_whole
#print axioms FlashVerify.Arm.sealDuty_whole
#print axioms FlashVerify.Arm.sealDuty_first
#print axioms FlashVerify.Arm.reqPart_of_file_first
#print axioms FlashVerify.Arm.armDuty_pi
#print axioms FlashVerify.Arm.armDuty_bridge
#print axioms FlashVerify.Arm.armDuty_accept
#print axioms LPFD.Full.armBAt_of_duties
#print axioms PV.RunPure.Full.armBFullAllAt_of
#print axioms FlashVerify.Contract.Ledger.theArmB_of_armBAt
#print axioms FlashVerify.Merkle.GridRowT.ForestMatch.congr
#print axioms FlashVerify.Arm.ForestOwn.forestMatch_of_fill
#print axioms FlashVerify.Arm.ForestOwn.forestsOfX_some
#print axioms FlashVerify.Arm.ForestOwn.forestsBX_from
#print axioms FlashVerify.Arm.ForestOwn.opensT_tabs_path
#print axioms FlashVerify.Arm.Forest.forestMatch_of_side
#print axioms FlashVerify.Arm.Forest.slotsFor_of_checks
#print axioms FlashVerify.Arm.ForestOwn.opensB_app
#print axioms FlashVerify.Arm.ForestOwn.opensB_silent
#print axioms FlashVerify.Arm.ForestOwn.opensT_rising
#print axioms FlashVerify.Arm.ForestOwn.opensB_lo
#print axioms FlashVerify.Arm.ForestOwn.opensB_sh
#print axioms FlashVerify.Arm.ForestOwn.opensT_isSome
#print axioms FlashVerify.Arm.ForestOwn.opensB_whole
#print axioms FlashVerify.Arm.ForestOwn.opensB_of_toBPrfW
#print axioms FlashVerify.Arm.ForestOwn.opensB_of_toBPrfAt
#print axioms FlashVerify.Arm.ForestOwn.stretchRows_of
#print axioms FlashVerify.Arm.ForestOwn.opensB_of_wants


/-! ## Added 13 Nov (session 4): the files that were outside the build closure.

`Arm/Stored.lean` was imported by NOTHING (`grep -rl 'Arm.Stored' FlashVerify/` matched only
itself), so no build checked it — including a full build — while `theArmB_of_duties` takes `hDP`,
`hFd`, `hc32` and `hR` from it. That is the `ClaimPlanShape` failure mode; importing it here is what
stops it hiding again. The rest were checked by their own worker and then edited, or never checked.
-/

-- Stored.lean  (10 theorems)
#print axioms FlashVerify.Arm.Stored.runP_eq
#print axioms FlashVerify.Arm.Stored.count_of_fitL
#print axioms FlashVerify.Arm.Stored.rootsFit_of_ok
#print axioms FlashVerify.Arm.Stored.dp_eq
#print axioms FlashVerify.Arm.Stored.data_stored
#print axioms FlashVerify.Arm.Stored.RStored_spec
#print axioms FlashVerify.Arm.Stored.hDP_stored
#print axioms FlashVerify.Arm.Stored.hFd_stored
#print axioms FlashVerify.Arm.Stored.hc32_stored
#print axioms FlashVerify.Arm.Stored.rootsFit_stored

-- OpenContent.lean  (8 theorems)
#print axioms FlashVerify.Arm.row_of_tabsOf
#print axioms FlashVerify.Arm.opensT_tabsOf
#print axioms FlashVerify.Arm.opensApp_sp
#print axioms FlashVerify.Arm.behind_sp
#print axioms FlashVerify.Arm.opens_tabsOf
#print axioms FlashVerify.Arm.ops_tabsOf
#print axioms FlashVerify.Arm.extOf_row
#print axioms FlashVerify.Arm.ext_tabsOf

-- Checks.lean  (9 theorems)
#print axioms FlashVerify.Arm.Checks.pathOKA_eq_pathOKB
#print axioms FlashVerify.Arm.Checks.leafHash_HO
#print axioms FlashVerify.Arm.Checks.leafDom_bounds
#print axioms FlashVerify.Arm.Checks.size_foldPath
#print axioms FlashVerify.Arm.Checks.hchk_leaf
#print axioms FlashVerify.Arm.Checks.hchk_of_align
#print axioms FlashVerify.Arm.Checks.slotOK_of_zip
#print axioms FlashVerify.Arm.Checks.slotOK_of_leavesAt
#print axioms LPFD.Full.h4_of_aligned

-- OpensDuty.lean  (4 theorems)
#print axioms FlashVerify.Arm.wantsAll_glue
#print axioms FlashVerify.Arm.rdW_eq
#print axioms FlashVerify.Arm.opensB_of_hw
#print axioms FlashVerify.Arm.opensB_of_duty

-- ForestBounds.lean  (31 theorems)
#print axioms FlashVerify.Arm.ForestBounds.fb_leavesLen_cons
#print axioms FlashVerify.Arm.ForestBounds.fb_leavesLen_append
#print axioms FlashVerify.Arm.ForestBounds.fb_checksCompL_len
#print axioms FlashVerify.Arm.ForestBounds.fb_checksTreesL_len
#print axioms FlashVerify.Arm.ForestBounds.fb_flatF_length
#print axioms FlashVerify.Arm.ForestBounds.fb_split_len
#print axioms FlashVerify.Arm.ForestBounds.fb_split_mem
#print axioms FlashVerify.Arm.ForestBounds.fb_forestsT_len
#print axioms FlashVerify.Arm.ForestBounds.fb_forestsT_depth
#print axioms FlashVerify.Arm.ForestBounds.fb_forestsBX_len
#print axioms FlashVerify.Arm.ForestBounds.fb_depthLeL_lessS
#print axioms FlashVerify.Arm.ForestBounds.fb_forestsBX_depth
#print axioms FlashVerify.Arm.ForestBounds.fb_checksExtL_len
#print axioms FlashVerify.Arm.ForestBounds.fb_forestExtL_len
#print axioms FlashVerify.Arm.ForestBounds.fb_forestsOfX_len
#print axioms FlashVerify.Arm.ForestBounds.fb_forestsOfX_depth
#print axioms FlashVerify.Arm.ForestBounds.fb_forestsOfX_wf
#print axioms FlashVerify.Arm.ForestBounds.wf_of_pathOK
#print axioms FlashVerify.Arm.ForestBounds.fb_risingOf_len
#print axioms FlashVerify.Arm.ForestBounds.fb_win_split
#print axioms FlashVerify.Arm.ForestBounds.fb_win_one
#print axioms FlashVerify.Arm.ForestBounds.fb_range_len
#print axioms FlashVerify.Arm.ForestBounds.fb_rdChain_len
#print axioms FlashVerify.Arm.ForestBounds.fb_wants_split
#print axioms FlashVerify.Arm.ForestBounds.fb_rdWhole_len
#print axioms FlashVerify.Arm.ForestBounds.fb_whole_len
#print axioms FlashVerify.Arm.ForestBounds.fb_lessWhole_depthLeL
#print axioms FlashVerify.Arm.ForestBounds.h3n_whole
#print axioms FlashVerify.Arm.ForestBounds.h3w_whole
#print axioms LPFD.Full.armB_h3n
#print axioms LPFD.Full.armB_h3w

-- OpensE.lean  (7 theorems)
#print axioms FlashVerify.Arm.ForestOwn.lookup_isSome_of_mem
#print axioms FlashVerify.Arm.ForestOwn.atT_isSome
#print axioms FlashVerify.Arm.ForestOwn.place_of_mem_rdEWhole
#print axioms FlashVerify.Arm.ForestOwn.opensE_extOf
#print axioms FlashVerify.Arm.ForestOwn.toBPrfW_ext
#print axioms FlashVerify.Arm.ForestOwn.opensE_of_toBPrfW
#print axioms FlashVerify.Arm.ForestOwn.opensE_of_toBPrfAt

-- H4Duty.lean  (10 theorems)
#print axioms FlashVerify.Arm.H4Duty.bytesToDig_digToBytesA
#print axioms FlashVerify.Arm.H4Duty.pairwise_risingOf
#print axioms FlashVerify.Arm.H4Duty.sorted_rdChain
#print axioms FlashVerify.Arm.H4Duty.sortedRd_rdWhole
#print axioms FlashVerify.Arm.H4Duty.rising_rdEWhole
#print axioms FlashVerify.Arm.H4Duty.slotsFor_of_dig
#print axioms FlashVerify.Merkle.ForestMatch.Exec.runForest_famFQ_matchAny
#print axioms FlashVerify.Merkle.ForestMatch.Exec.runForests_famFQ_matchAny
#print axioms LPFD.Full.h4_of_slotsAny
#print axioms LPFD.Full.h4_of_duties

-- DutyFull.lean  (2 theorems)
#print axioms LPFD.Full.hπw_of_file
#print axioms LPFD.Full.theArmB_of_duties

-- ForestFrom.lean  (4 theorems; single-module AWS check clean 13 Nov)
#print axioms FlashVerify.Arm.ForestOwn.forestsBX_fromAt
#print axioms FlashVerify.Arm.ForestOwn.checksExtL_from
#print axioms FlashVerify.Arm.ForestOwn.forestExtL_from
#print axioms FlashVerify.Arm.ForestOwn.forestExtL_from_tree0

-- LinkArm.lean  (seat L, A1-L/A2-L; single-module AWS check clean 13 Nov)
#print axioms FlashVerify.Arm.reqPart_none
#print axioms Johnson.RunOne.StrictW.assembleW_req
#print axioms Johnson.RunOne.StrictW.stagesWL_eq_verifyBSX
#print axioms Johnson.RunOne.StrictW.stagesWL_of_parts
#print axioms VerifiableInference.OnPublicFiles.SlotsBehindCutD.armLE_eq_verifyBSX
#print axioms LPFD.Full.armLAt_of
#print axioms PV.RunPure.Full.armLFullAllAt_eq
#print axioms PV.RunPure.Full.armLFullAllAt_of
#print axioms FlashVerify.Contract.Ledger.theArmL_of_armLAt

-- ForestFrom.lean (audit coverage, branch-check-4's unaudited list)
#print axioms FlashVerify.Arm.ForestOwn.checksCompL_fromAt
#print axioms FlashVerify.Arm.ForestOwn.checksTreesL_fromAt
#print axioms FlashVerify.Arm.ForestOwn.forestsT_fromAt

-- ForestOpens.lean (audit coverage, branch-check-4's unaudited list)
#print axioms FlashVerify.Arm.ForestOwn.exists_of_forall₂
#print axioms FlashVerify.Arm.ForestOwn.mem_leafWants
#print axioms FlashVerify.Arm.ForestOwn.mem_risingOf
#print axioms FlashVerify.Arm.ForestOwn.rdChain_length
#print axioms FlashVerify.Arm.ForestOwn.shapeAt_one
#print axioms FlashVerify.Arm.ForestOwn.shapeAt_three
#print axioms FlashVerify.Arm.ForestOwn.shapeAt_two
#print axioms FlashVerify.Arm.ForestOwn.uLT_length

-- Step.lean (audit coverage, branch-check-4's unaudited list)
#print axioms FlashVerify.Arm.opensOK_nil
#print axioms FlashVerify.Arm.opensOK_of_forall₂
#print axioms FlashVerify.Arm.slotPlan_plain
#print axioms FlashVerify.Arm.viewWordsBelowPrime_append

-- StepRun.lean (audit coverage, branch-check-4's unaudited list)
#print axioms FlashVerify.Arm.forall₂_append

-- TreeLift.lean  (W-HCHK-3, the tree-number lift; single-module AWS check clean 13 Nov)
#print axioms FlashVerify.Arm.TreeLift.ownPosAt_skip
#print axioms FlashVerify.Arm.TreeLift.ownPosAt_app
#print axioms FlashVerify.Arm.TreeLift.posAtOK_posAtT
#print axioms FlashVerify.Arm.TreeLift.posAtOK_none
#print axioms FlashVerify.Arm.TreeLift.wireT_lessLo
#print axioms FlashVerify.Arm.TreeLift.wireT_lessSh
#print axioms FlashVerify.Arm.TreeLift.ownPosAt_place
#print axioms FlashVerify.Arm.TreeLift.ownPosAt_lessWhole
#print axioms FlashVerify.Arm.TreeLift.forestsBX_whole

-- OpenAt.lean  (W-HCHK-4a, hchk pieces 1+2; single-module AWS check clean 13 Nov)
#print axioms FlashVerify.Arm.OpenAt.op₁_of_opens
#print axioms FlashVerify.Arm.OpenAt.op₂_of_opens
#print axioms FlashVerify.Arm.OpenAt.op₃_of_opens
#print axioms FlashVerify.Arm.OpenAt.openAt_of_opens
#print axioms FlashVerify.Arm.OpenAt.row_of_openRow
#print axioms FlashVerify.Arm.OpenAt.row_of_openAt
#print axioms FlashVerify.Arm.OpenAt.openAt_row
#print axioms FlashVerify.Arm.OpenAt.want_of_treesOf
#print axioms FlashVerify.Arm.OpenAt.armLeaf_of_opens
#print axioms FlashVerify.Arm.OpenAt.slotOK_of_opens
#print axioms FlashVerify.Arm.OpenAt.slotOK_of_opens_at
#print axioms FlashVerify.Arm.OpenAt.checks_open_at

-- ForestRoot.lean  (W-HCHK-4b, hchk piece 3; single-module AWS check clean 13 Nov)
#print axioms FlashVerify.Arm.ForestRoot.forestsBX_root
#print axioms FlashVerify.Arm.ForestRoot.ownAt_lessWhole

-- DutyBlake.lean  (hS discharged; Coll = Blake2bCollision; AWS check clean 14 Nov)
#print axioms LPFD.Full.h4_of_duties_blake2b
#print axioms LPFD.Full.h4_of_aligned_blake2b

-- SpellAt.lean  (W-HCHK-4c, hchk piece 4 both halves; AWS check clean 14 Nov)
#print axioms FlashVerify.Arm.SpellAt.checks_spell
#print axioms FlashVerify.Arm.SpellAt.checksE_spell
#print axioms FlashVerify.Arm.SpellAt.spell_of_openAt
#print axioms FlashVerify.Arm.SpellAt.leafDom_of_clauses
#print axioms FlashVerify.Arm.SpellAt.storedOK_of_clauses

-- PiLE.lean  (seat L piece 1, the piLE twin; compiles, axioms to be verified by the next gate run)
#print axioms Johnson.RunOne.StrictW.assembleW_eq
#print axioms Johnson.RunOne.StrictW.assembleW_some
#print axioms Johnson.RunOne.StrictW.assembleW_inv
#print axioms VerifiableInference.OnPublicFiles.SlotsBehindCutD.piLE_some
#print axioms VerifiableInference.OnPublicFiles.SlotsBehindCutD.piLE_inv
#print axioms VerifiableInference.OnPublicFiles.SlotsBehindCutD.piLE_of_read
#print axioms VerifiableInference.OnPublicFiles.SlotsBehindCutD.piLE_of_readE

-- StoredZip.lean  (W-HCHK-5; hst deleted by construction; build server check clean 14 Nov)
#print axioms FlashVerify.Arm.StoredZip.hst_of_storedOf
#print axioms FlashVerify.Arm.StoredZip.mem_storedOf
#print axioms FlashVerify.Arm.StoredZip.checksE_spell_storedOf
#print axioms FlashVerify.Arm.StoredZip.tableLeaf_some

-- ReprWords.lean  (the opened-column conjunct of upstream's `viewWordsBelowPrime`, from column-cell
-- well-formedness `ColOk`; consumed in K12's chunk soundness, NOT at `OpensTie` which is `forall
-- inputs` and so cannot have the cells. Proof uses only `IsFieldWord`'s `value < P` half.)
#print axioms FlashVerify.Contract.P_eq_fieldPrimeWord_toNat
#print axioms FlashVerify.Contract.wordOf_lt_fieldPrimeWord
#print axioms FlashVerify.Contract.colWords_belowPrime
#print axioms FlashVerify.Contract.colWords_belowPrime'
#print axioms FlashVerify.Contract.colsWords_belowPrime
#print axioms FlashVerify.Contract.colsWords_belowPrime'

-- The helper lemmas `branch-check` reported as UNAUDITED (gate runs 12-14). Adding their lines
-- because the integrator's all-constants audit on the composite tree is a COVERAGE OVERLAP, not a
-- discharge: overlap exists only while some other module delegates into them, so it can vanish with
-- no line changed here and nothing reported. Both files are already imported above, so these cost
-- no closure growth and no focused audit file.
--
-- NOTE ON THE COUNT: the gate reports 22; the true number is 21. Its 22nd, `SpellAt.takes`, is a
-- PHANTOM -- `SpellAt.lean:47` is docstring prose ("lemma takes the stored list `st` as an
-- arbitrary argument"), not a declaration. That is the known docstring-scanner bug in the gate's
-- changed-theorem scan, observed here rather than inferred.

-- ForestRoot.lean (8)
#print axioms FlashVerify.Arm.ForestRoot.checksTreesL_at
#print axioms FlashVerify.Arm.ForestRoot.forestsBX_at
#print axioms FlashVerify.Arm.ForestRoot.ownAt_app
#print axioms FlashVerify.Arm.ForestRoot.ownAt_place
#print axioms FlashVerify.Arm.ForestRoot.ownAt_skip
#print axioms FlashVerify.Arm.ForestRoot.treeShT_lt
#print axioms FlashVerify.Arm.ForestRoot.wireS_lessLo
#print axioms FlashVerify.Arm.ForestRoot.wireS_lessSh

-- SpellAt.lean (13)
#print axioms FlashVerify.Arm.SpellAt.close_case
#print axioms FlashVerify.Arm.SpellAt.embW_i₁
#print axioms FlashVerify.Arm.SpellAt.embW_i₂
#print axioms FlashVerify.Arm.SpellAt.embW_i₃
#print axioms FlashVerify.Arm.SpellAt.emb_left
#print axioms FlashVerify.Arm.SpellAt.emb_right
#print axioms FlashVerify.Arm.SpellAt.salt_of_slotOK
#print axioms FlashVerify.Arm.SpellAt.shapeAt₁
#print axioms FlashVerify.Arm.SpellAt.shapeAt₂
#print axioms FlashVerify.Arm.SpellAt.shapeAt₃
#print axioms FlashVerify.Arm.SpellAt.spell_of_row
#print axioms FlashVerify.Arm.SpellAt.treeShT_treeAt
#print axioms FlashVerify.Arm.SpellAt.two_pow_add_le

/-! ## front44 carry (composite 2): `Arm.wordsOK` from `Arm/Step.lean`, the one carry line the bridge
version of this file lacks (`opensOK_nil` is already above). -/
#print axioms FlashVerify.Arm.wordsOK
