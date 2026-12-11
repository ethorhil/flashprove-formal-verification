import FlashVerify.Lane.Prox.K12Base
import FlashVerify.Lane.Prox.K12FoldRound
import FlashVerify.Lane.Prox.K12Front
import FlashVerify.Lane.Prox.K12Fold
import FlashVerify.Lane.Prox.K14LinPoint
import FlashVerify.Lane.Prox.K14LinZeta
import FlashVerify.Lane.Prox.K12Bat
import FlashVerify.Lane.Prox.K12Group
import FlashVerify.Lane.Prox.K14Loc
import FlashVerify.Lane.Prox.K14LaysRec
import FlashVerify.Lane.Prox.K14Joins
import FlashVerify.Lane.Prox.K14Split
import FlashVerify.Lane.Prox.K14Second
import FlashVerify.Lane.Prox.K12Instances
import FlashVerify.Lane.Prox.K12BatRows
import FlashVerify.Lane.Batch.OwnBatch
import FlashVerify.Lane.Prox.K12Stages
import FlashVerify.Lane.Prox.PartState
import FlashVerify.Lane.Prox.PartStateBlob
import FlashVerify.Lane.Prox.Record
import FlashVerify.Lane.Prox.K12FormInputs
import FlashVerify.Lane.Prox.K12Replay
import FlashVerify.Lane.Prox.K12Kind
import FlashVerify.Lane.Prox.K12Adapters
import FlashVerify.Lane.Prox.K14Blocks
import FlashVerify.Lane.Prox.RecordSelect
import FlashVerify.Lane.Prox.RecordNat
import FlashVerify.Lane.Prox.RecordRow
import FlashVerify.Lane.Prox.RecordRun
import FlashVerify.Lane.Prox.RecordSum
import FlashVerify.Lane.Prox.RecordDivMod
import FlashVerify.Lane.Prox.K12Switch
import FlashVerify.Lane.Prox.K15Point
import FlashVerify.Lane.Prox.K15LaysRec
import FlashVerify.Lane.Prox.K15Link
import FlashVerify.Lane.Prox.K15Phi
import FlashVerify.Lane.Prox.K15Blocks
import FlashVerify.Lane.Prox.RecordTensor
import FlashVerify.Lane.Prox.RecordDense
import FlashVerify.Lane.Prox.RecordTensorEval
import FlashVerify.Lane.Prox.RecordRunPlacement
import FlashVerify.Lane.Prox.RecordContributions
import FlashVerify.Lane.Prox.RecordForm
import FlashVerify.Lane.Prox.RecordRowL
import FlashVerify.Lane.Prox.K12ReplayFull
import FlashVerify.Lane.Prox.K12ReplayStore
import FlashVerify.Lane.Prox.PartStateFront
import FlashVerify.Lane.Prox.RecordFront
import FlashVerify.Lane.Prox.RecordFrontContains
import FlashVerify.Lane.Prox.RecordFrontPad
import FlashVerify.Lane.Prox.RecordFrontPadCheck
import FlashVerify.Lane.Prox.PartStateLive
import FlashVerify.Lane.Prox.K14Exists
import FlashVerify.Lane.Prox.K12ReplayPath
import FlashVerify.Lane.Prox.K12ReplayProducers
import FlashVerify.Lane.Prox.K12ReplayK2
import FlashVerify.Lane.Prox.RecordQuery
import FlashVerify.Lane.Prox.RecordCoefficient
import FlashVerify.Lane.Prox.RecordShapeNat
import FlashVerify.Lane.Prox.RecordPlace
import FlashVerify.Lane.Prox.K12ReplayHandoff
import FlashVerify.Lane.Prox.K12Settle
import FlashVerify.Lane.Prox.K12BaseValue
import FlashVerify.Lane.Prox.K12Shape
import FlashVerify.Lane.Prox.RecordFrontCircuit
import FlashVerify.Lane.Prox.RecordQueryState
import FlashVerify.Lane.Prox.RecordAssert
import FlashVerify.Lane.Prox.RecordPadScan
import FlashVerify.Lane.Prox.RecordMemberScan
import FlashVerify.Lane.Prox.RecordMemberEntry
import FlashVerify.Lane.Prox.RecordRead
import FlashVerify.Lane.Prox.RecordGatedRange
import FlashVerify.Lane.Prox.RecordRowPad
import FlashVerify.Lane.Prox.RecordMemberRow
import FlashVerify.Lane.Prox.RecordDensePair
import FlashVerify.Lane.Prox.RecordDistinct
import FlashVerify.Lane.Prox.RecordContext
import FlashVerify.Lane.Prox.K12ShapeClosing
import FlashVerify.Lane.Prox.K12ShapeFold
import FlashVerify.Lane.Prox.K12ShapeInstances
import FlashVerify.Lane.Prox.K12ShapeSwitchPlan
import FlashVerify.Lane.Prox.K12ShapeWhole
import FlashVerify.Lane.Prox.K12DeltaRead
import FlashVerify.Lane.Prox.K12SettleEnd
import FlashVerify.Lane.Prox.K12DeltaWire
import FlashVerify.Lane.Prox.K12SettlePlan
import FlashVerify.Lane.Prox.RecordLock
import FlashVerify.Lane.Prox.RecordShapeLock
import FlashVerify.Lane.Prox.RecordTensorPairs
import FlashVerify.Lane.Prox.RecordAssembly
import FlashVerify.Lane.Prox.K12SliceFold
import FlashVerify.Lane.Prox.K12CoeffIndep
import FlashVerify.Lane.Prox.K12ShapeEntryObstruction
import FlashVerify.Lane.Prox.K12View
import FlashVerify.Lane.Prox.K12ViewObstruction
import FlashVerify.Lane.Prox.RecordFrontRows
import FlashVerify.Lane.Prox.K12SettleSingle
import FlashVerify.Lane.Prox.K12SettleSchedule
import FlashVerify.Lane.Prox.K12ViewShape
import FlashVerify.Lane.Prox.K12ViewShapeObstruction
import FlashVerify.Lane.Prox.K12ShapeBatchCert
import FlashVerify.Lane.Prox.K12ShapeSafeStages
import FlashVerify.Lane.Prox.K12ShapeBatchGuard
import FlashVerify.Lane.Prox.K12ShapeSwitchSafe
import FlashVerify.Lane.Prox.K12ShapeSwitchDimensions
import FlashVerify.Lane.Prox.K12ShapeFrame
import FlashVerify.Lane.Prox.K12ShapeBegin
import FlashVerify.Lane.Prox.K12ShapeCalls
import FlashVerify.Lane.Prox.K12ShapeFirstGuards
import FlashVerify.Lane.Prox.K12ShapeShared
import FlashVerify.Lane.Prox.K12ShapeOwn
import FlashVerify.Lane.Prox.K12ShapeOkBatch
import FlashVerify.Lane.Prox.K12ShapeOkViews
import FlashVerify.Lane.Prox.K12ShapeOkPlan
import FlashVerify.Lane.Prox.K12ViewRows
import FlashVerify.Lane.Prox.K12PlanBounds
import FlashVerify.Lane.Prox.K12MakerBounds
import FlashVerify.Lane.Prox.K12ViewBase
import FlashVerify.Lane.Prox.K12ViewRowsObstruction
import FlashVerify.Lane.Prox.RecordRowLGeneral
import FlashVerify.Lane.Prox.RecordFrontRowCircuit
import FlashVerify.Lane.Prox.RecordFrontStored
import FlashVerify.Lane.Prox.RecordBasePlan
import FlashVerify.Lane.Prox.RecordBaseClaim
import FlashVerify.Lane.Prox.RecordBaseTree
import FlashVerify.Lane.Prox.RecordFoldPlan
import FlashVerify.Lane.Prox.RecordBatView
import FlashVerify.Lane.Prox.RecordSpend
import FlashVerify.Lane.Prox.RecordGroup
import FlashVerify.Lane.Prox.RecordBasePair
import FlashVerify.Lane.Prox.K12ShapeRunBatch
import FlashVerify.Lane.Prox.K12ShapeRunCodes
import FlashVerify.Lane.Prox.K12ShapeRunFold
import FlashVerify.Lane.Prox.K12ShapeSwitchDid
import FlashVerify.Lane.Prox.K12ShapeRunSwitch
import FlashVerify.Lane.Prox.K12ShapeRun
import FlashVerify.Lane.Prox.K12ShapeRunEntry
import FlashVerify.Lane.Prox.K12SettleMixed
import FlashVerify.Lane.Prox.K12NormalizedView
import FlashVerify.Lane.Prox.K12BatchView
import FlashVerify.Lane.Prox.K12BeginView
import FlashVerify.Lane.Prox.K12FoldView
import FlashVerify.Lane.Prox.K12InsertView
import FlashVerify.Lane.Prox.K12CheckpointBounds
import FlashVerify.Lane.Prox.RecordStorage
import FlashVerify.Lane.Prox.RecordProducerStorage
import FlashVerify.Lane.Prox.RecordStorageObstruction
import FlashVerify.Lane.Prox.RecordStoredProducerStorage
import FlashVerify.Lane.Prox.RecordFoldView
import FlashVerify.Lane.Prox.RecordFoldArrival
import FlashVerify.Lane.Prox.RecordFoldShape
import FlashVerify.Lane.Prox.RecordFoldRow
import FlashVerify.Lane.Prox.RecordExecution
import FlashVerify.Lane.Prox.RecordFoldChecks
import FlashVerify.Lane.Prox.RecordBatBegin
import FlashVerify.Lane.Prox.RecordBatRows
import FlashVerify.Lane.Prox.RecordBatFrame
import FlashVerify.Lane.Prox.RecordBatChecks
import FlashVerify.Lane.Prox.RecordBatPost
import FlashVerify.Lane.Prox.RecordBatTrees
import FlashVerify.Lane.Prox.RecordBatchKept
import FlashVerify.Lane.Prox.RecordBatSource
import FlashVerify.Lane.Prox.K12ShapeSourcePrim
import FlashVerify.Lane.Prox.K12ShapeSourceQuiet
import FlashVerify.Lane.Prox.K12ShapeKeySamples
import FlashVerify.Lane.Prox.K12ShapeLinkSources
import FlashVerify.Lane.Prox.K12ShapeSeatPlans
import FlashVerify.Lane.Prox.K12ShapeLinkPrefix
import FlashVerify.Lane.Prox.K12ShapeSharedEnd
import FlashVerify.Lane.Prox.K12ShapeKeyFirst
import FlashVerify.Lane.Prox.K12ShapeKeySources
import FlashVerify.Lane.Prox.K12ShapeLinkEntry
import FlashVerify.Lane.Prox.K12ShapeKeyEntry
import FlashVerify.Lane.Prox.K12ShapeSharedEntries
import FlashVerify.Lane.Prox.K12ShapeNine
import FlashVerify.Lane.Prox.K12ShapeNineAttached
import FlashVerify.Lane.Prox.K12ShapeNoForm
import FlashVerify.Lane.Prox.K12ShapeNoFormParts
import FlashVerify.Lane.Prox.K12NormalizedBase
import FlashVerify.Lane.Prox.K12LiveBounds
import FlashVerify.Lane.Prox.K12BehindView
import FlashVerify.Lane.Prox.K12MetadataView
import FlashVerify.Lane.Prox.K12CloseBatView
import FlashVerify.Lane.Prox.K12BatTransport
import FlashVerify.Lane.Prox.K12PendingLayout
import FlashVerify.Lane.Prox.K12LiveParts
import FlashVerify.Lane.Prox.K12LiveGuards
import FlashVerify.Lane.Prox.K12StoreGrow
import FlashVerify.Lane.Prox.K12FoldEffect
import FlashVerify.Lane.Prox.K12FoldTransport
import FlashVerify.Lane.Prox.K12KindTransport
import FlashVerify.Lane.Prox.K12FrontPads
import FlashVerify.Lane.Prox.K12SwitchRows
import FlashVerify.Lane.Prox.K12SwitchView
/-! Axiom audit, lane Prox (step 4.6). The lane adds its own imports and `#print axioms` lines here;
no other file needs editing. -/

#print axioms FlashVerify.Lane.Prox.K12Base.base_soundness
#print axioms FlashVerify.Lane.Prox.K12Base.base_completeness
#print axioms FlashVerify.Lane.Prox.K12Base.baseDecide_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Base.guarded_base_of_circuit
#print axioms FlashVerify.Lane.Prox.K12FoldRound.soundness
#print axioms FlashVerify.Lane.Prox.K12FoldRound.completeness
#print axioms FlashVerify.Lane.Prox.K12FoldRound.spec_tie
#print axioms FlashVerify.Lane.Prox.K12FoldRound.soundness_rounds
#print axioms FlashVerify.Lane.Prox.K12FoldRound.rounds_cons_of_spec
#print axioms FlashVerify.Lane.Prox.K12Front.bit_eq_one
#print axioms FlashVerify.Lane.Prox.K12Front.nat_eq_of_cast_eq
#print axioms FlashVerify.Lane.Prox.K12Front.values_soundness
#print axioms FlashVerify.Lane.Prox.K12Front.values_completeness
#print axioms FlashVerify.Lane.Prox.K12Front.vector_all
#print axioms FlashVerify.Lane.Prox.K12Front.bits_all
#print axioms FlashVerify.Lane.Prox.K12Front.planOk_iff
#print axioms FlashVerify.Lane.Prox.K12Front.soundness
#print axioms FlashVerify.Lane.Prox.K12Front.completeness
#print axioms FlashVerify.Lane.Prox.K12Front.refuse_of_all
#print axioms FlashVerify.Lane.Prox.K12Front.rowL_of_checks
#print axioms FlashVerify.Lane.Prox.K12Front.openClaims_of_checks
#print axioms FlashVerify.Lane.Prox.K12Front.guarded_front_of_spec
#print axioms FlashVerify.Lane.Prox.K12Front.guarded_front_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Front.owed_soundness
#print axioms FlashVerify.Lane.Prox.K12Front.owed_completeness
#print axioms FlashVerify.Lane.Prox.K12Front.owed_witness
#print axioms FlashVerify.Lane.Prox.K12Front.askOwed_of_spec
#print axioms FlashVerify.Lane.Prox.K12Front.askOwed_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Front.fits_soundness
#print axioms FlashVerify.Lane.Prox.K12Front.fits_completeness
#print axioms FlashVerify.Lane.Prox.K12Front.fitsE_of_spec
#print axioms FlashVerify.Lane.Prox.K12Front.fitsE_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Fold.step_soundness
#print axioms FlashVerify.Lane.Prox.K12Fold.step_completeness
#print axioms FlashVerify.Lane.Prox.K12Fold.soundness
#print axioms FlashVerify.Lane.Prox.K12Fold.completeness
#print axioms FlashVerify.Lane.Prox.K12Fold.rounds_of_steps
#print axioms FlashVerify.Lane.Prox.K12Fold.rounds_of_spec
#print axioms FlashVerify.Lane.Prox.K12Fold.maskReady_run
#print axioms FlashVerify.Lane.Prox.K12Fold.tw_maddE
#print axioms FlashVerify.Lane.Prox.K12Fold.epsilon_heard_of_shape
#print axioms FlashVerify.Lane.Prox.K12Fold.foldD_of_spec
#print axioms FlashVerify.Lane.Prox.K12Fold.foldE_of_foldD
#print axioms FlashVerify.Lane.Prox.K12Fold.foldE_of_spec
#print axioms FlashVerify.Lane.Prox.K12Fold.foldE_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Fold.foldJ_of_foldE
#print axioms FlashVerify.Lane.Prox.K12Fold.guarded_fold_of_foldE
#print axioms FlashVerify.Lane.Prox.K12Fold.guarded_fold_of_circuit
#print axioms FlashVerify.Lane.Prox.K14LinPoint.linPoint_eq
#print axioms FlashVerify.Lane.Prox.K14LinPoint.next_groups_size
#print axioms FlashVerify.Lane.Prox.K14LinPoint.next_frame
#print axioms FlashVerify.Lane.Prox.K14LinPoint.soundness
#print axioms FlashVerify.Lane.Prox.K14LinPoint.completeness
#print axioms FlashVerify.Lane.Prox.K14LinPoint.localLength
#print axioms FlashVerify.Lane.Prox.K14LinPoint.spec_numbers
#print axioms FlashVerify.Lane.Prox.K14LinPoint.drawn_length
#print axioms FlashVerify.Lane.Prox.K14LinPoint.linPoint_of_spec
#print axioms FlashVerify.Lane.Prox.K14LinPoint.linPoint_of_circuit
#print axioms FlashVerify.Lane.Prox.K14LinZeta.soundness
#print axioms FlashVerify.Lane.Prox.K14LinZeta.completeness
#print axioms FlashVerify.Lane.Prox.K14LinZeta.localLength
#print axioms FlashVerify.Lane.Prox.K14LinZeta.represents_length
#print axioms FlashVerify.Lane.Prox.K14LinZeta.drawBinding_length
#print axioms FlashVerify.Lane.Prox.K14LinZeta.linZeta_one
#print axioms FlashVerify.Lane.Prox.K14LinZeta.linZeta_eq_some_iff
#print axioms FlashVerify.Lane.Prox.K14LinZeta.linZeta_of_spec
#print axioms FlashVerify.Lane.Prox.K14LinZeta.soundness_linZeta
#print axioms FlashVerify.Lane.Prox.K14LinZeta.linZeta_complete
#print axioms FlashVerify.Lane.Prox.K12Bat.batch_of_spec
#print axioms FlashVerify.Lane.Prox.K12Bat.heard_of_checks
#print axioms FlashVerify.Lane.Prox.K12Bat.beginRun_of_checks
#print axioms FlashVerify.Lane.Prox.K12Bat.close_bat_of_batch
#print axioms FlashVerify.Lane.Prox.K12Bat.batE_of_bat
#print axioms FlashVerify.Lane.Prox.K12Bat.batJ_of_bat
#print axioms FlashVerify.Lane.Prox.K12Bat.guarded_bat_of_spec
#print axioms FlashVerify.Lane.Prox.K12Bat.guarded_bat_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Group.new_soundness
#print axioms FlashVerify.Lane.Prox.K12Group.new_completeness
#print axioms FlashVerify.Lane.Prox.K12Group.newGroupE_of_checks
#print axioms FlashVerify.Lane.Prox.K12Group.newState_frame
#print axioms FlashVerify.Lane.Prox.K12Group.newGroupE_of_spec
#print axioms FlashVerify.Lane.Prox.K12Group.newGroupE_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Group.beginRunE_of_checks
#print axioms FlashVerify.Lane.Prox.K12Group.begin_checks_of_spec
#print axioms FlashVerify.Lane.Prox.K12Group.beginRunE_of_spec
#print axioms FlashVerify.Lane.Prox.K12Group.beginRunE_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Group.beginState_frame
#print axioms FlashVerify.Lane.Prox.K12Group.csTest_stub
#print axioms FlashVerify.Lane.Prox.K12Group.csTest_stub_of_parts
#print axioms FlashVerify.Lane.Prox.K12Group.behindJ_refuses_none
#print axioms FlashVerify.Lane.Prox.K12Group.behindJ_wrong_form
#print axioms FlashVerify.Lane.Prox.K12Group.guarded_batBehind_eq
#print axioms FlashVerify.Lane.Prox.K12Group.soundness
#print axioms FlashVerify.Lane.Prox.K12Group.completeness
#print axioms FlashVerify.Lane.Prox.K12Group.nextState_frame
#print axioms FlashVerify.Lane.Prox.K12Group.guarded_behind_of_spec
#print axioms FlashVerify.Lane.Prox.K12Group.guarded_behind_of_circuit
#print axioms FlashVerify.Lane.Prox.K14Loc.column_soundness
#print axioms FlashVerify.Lane.Prox.K14Loc.column_completeness
#print axioms FlashVerify.Lane.Prox.K14Loc.soundness
#print axioms FlashVerify.Lane.Prox.K14Loc.completeness
#print axioms FlashVerify.Lane.Prox.K14Loc.readsAtLoc_eq
#print axioms FlashVerify.Lane.Prox.K14Loc.readsAt_part
#print axioms FlashVerify.Lane.Prox.K14Loc.readsAtLoc_all
#print axioms FlashVerify.Lane.Prox.K14Loc.fold_read
#print axioms FlashVerify.Lane.Prox.K14Loc.locX_rowAt
#print axioms FlashVerify.Lane.Prox.K14Loc.rowAt_target
#print axioms FlashVerify.Lane.Prox.K14Loc.locX_of_spec
#print axioms FlashVerify.Lane.Prox.K14Loc.rows_length
#print axioms FlashVerify.Lane.Prox.K14Loc.bindings_lookup
#print axioms FlashVerify.Lane.Prox.K14Loc.mapM_some
#print axioms FlashVerify.Lane.Prox.K14Loc.loc_rows
#print axioms FlashVerify.Lane.Prox.K14Loc.targets_of_spec
#print axioms FlashVerify.Lane.Prox.K14Loc.addRowsFrom_eq
#print axioms FlashVerify.Lane.Prox.K14Loc.addRowsP_eq
#print axioms FlashVerify.Lane.Prox.K14Loc.appendRows_frame
#print axioms FlashVerify.Lane.Prox.K14Loc.loc_of_spec
#print axioms FlashVerify.Lane.Prox.K14Loc.loc_of_circuit
#print axioms FlashVerify.Lane.Prox.K14LaysRec.read_word
#print axioms FlashVerify.Lane.Prox.K14LaysRec.word_of_read
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eval_factor
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eq_soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eq_completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eq_result
#print axioms FlashVerify.Lane.Prox.K14LaysRec.point_binding_read
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eq_tensor
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eq_weight
#print axioms FlashVerify.Lane.Prox.K14LaysRec.pad_soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.padCore_soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.padCore_completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.pad_completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eval_at
#print axioms FlashVerify.Lane.Prox.K14LaysRec.soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.ok_madd
#print axioms FlashVerify.Lane.Prox.K14LaysRec.foldM_steps
#print axioms FlashVerify.Lane.Prox.K14LaysRec.record_sum
#print axioms FlashVerify.Lane.Prox.K14LaysRec.pad_result
#print axioms FlashVerify.Lane.Prox.K14LaysRec.recGamma_of_spec
#print axioms FlashVerify.Lane.Prox.K14LaysRec.soundness_recGamma
#print axioms FlashVerify.Lane.Prox.K14LaysRec.batch_soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.batchRaw_soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.batchRaw_completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.batch_completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.addRowsFrom_eq
#print axioms FlashVerify.Lane.Prox.K14LaysRec.mapM_eq_map
#print axioms FlashVerify.Lane.Prox.K14LaysRec.laysRec_of_spec
#print axioms FlashVerify.Lane.Prox.K14LaysRec.soundness_laysRec
#print axioms FlashVerify.Lane.Prox.K14LaysRec.toE_cells
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eval_product
#print axioms FlashVerify.Lane.Prox.K14LaysRec.circuit_requirements
#print axioms FlashVerify.Lane.Prox.K14LaysRec.circuit_guarantees
#print axioms FlashVerify.Lane.Prox.K14Joins.joinP_eq_if
#print axioms FlashVerify.Lane.Prox.K14Joins.clauses_length
#print axioms FlashVerify.Lane.Prox.K14Joins.joins_eq
#print axioms FlashVerify.Lane.Prox.K14Joins.joins_eq_some_iff
#print axioms FlashVerify.Lane.Prox.K14Joins.joined_frame
#print axioms FlashVerify.Lane.Prox.K14Joins.next_frame
#print axioms FlashVerify.Lane.Prox.K14Joins.bit_eq_one
#print axioms FlashVerify.Lane.Prox.K14Joins.soundness
#print axioms FlashVerify.Lane.Prox.K14Joins.completeness
#print axioms FlashVerify.Lane.Prox.K14Joins.localLength
#print axioms FlashVerify.Lane.Prox.K14Joins.bindings_length
#print axioms FlashVerify.Lane.Prox.K14Joins.spec_iff
#print axioms FlashVerify.Lane.Prox.K14Joins.joins_of_spec
#print axioms FlashVerify.Lane.Prox.K14Joins.joins_of_circuit
#print axioms FlashVerify.Lane.Prox.K14Joins.cells_binding
#print axioms FlashVerify.Lane.Prox.K14Joins.joins_complete
#print axioms FlashVerify.Lane.Prox.K14Split.tw_sub
#print axioms FlashVerify.Lane.Prox.K14Split.tw_zero
#print axioms FlashVerify.Lane.Prox.K14Split.soundness
#print axioms FlashVerify.Lane.Prox.K14Split.completeness
#print axioms FlashVerify.Lane.Prox.K14Split.localLength
#print axioms FlashVerify.Lane.Prox.K14Split.targets_sum
#print axioms FlashVerify.Lane.Prox.K14Split.fold_eq
#print axioms FlashVerify.Lane.Prox.K14Split.addLaid_target
#print axioms FlashVerify.Lane.Prox.K14Split.foldRow_target
#print axioms FlashVerify.Lane.Prox.K14Split.takeMask_eq
#print axioms FlashVerify.Lane.Prox.K14Split.split_eq
#print axioms FlashVerify.Lane.Prox.K14Split.next_frame
#print axioms FlashVerify.Lane.Prox.K14Split.split_round_count
#print axioms FlashVerify.Lane.Prox.K14Split.split_bad_message
#print axioms FlashVerify.Lane.Prox.K14Split.split_unsplit
#print axioms FlashVerify.Lane.Prox.K14Split.targets_of_spec
#print axioms FlashVerify.Lane.Prox.K14Split.split_of_spec
#print axioms FlashVerify.Lane.Prox.K14Split.split_of_circuit
#print axioms FlashVerify.Lane.Prox.K14Second.adoptP_eq
#print axioms FlashVerify.Lane.Prox.K14Second.elsewhereP_eq
#print axioms FlashVerify.Lane.Prox.K14Second.joinP_eq
#print axioms FlashVerify.Lane.Prox.K14Second.cuts_eq
#print axioms FlashVerify.Lane.Prox.K14Second.linDotRow_eq
#print axioms FlashVerify.Lane.Prox.K14Second.pair_soundness
#print axioms FlashVerify.Lane.Prox.K14Second.pair_completeness
#print axioms FlashVerify.Lane.Prox.K14Second.soundness
#print axioms FlashVerify.Lane.Prox.K14Second.completeness
#print axioms FlashVerify.Lane.Prox.K14Second.tw_sub_one
#print axioms FlashVerify.Lane.Prox.K14Second.tw_neg_one
#print axioms FlashVerify.Lane.Prox.K14Second.takeOver_eq
#print axioms FlashVerify.Lane.Prox.K14Second.second_eq
#print axioms FlashVerify.Lane.Prox.K14Second.tensorRep_of_spec
#print axioms FlashVerify.Lane.Prox.K14Second.second_of_spec
#print axioms FlashVerify.Lane.Prox.K14Second.second_of_circuit
#print axioms FlashVerify.Lane.Prox.K14Second.next_frame
#print axioms FlashVerify.Lane.Prox.K14Second.second_refuses_without_border
#print axioms FlashVerify.Lane.Prox.K14Second.second_cannot_repeat
#print axioms FlashVerify.Lane.Prox.K14Second.roundless
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_1_2_stages
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_1_2_ks
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_1_2_rounds
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_1_2_sizesOk
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_2_9_stages
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_2_9_ks
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_2_9_rounds
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_2_9_sizesOk
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_2_10_stages
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_2_10_ks
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_2_10_rounds
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_2_10_sizesOk
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_3_2_stages
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_3_2_ks
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_3_2_rounds
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_3_2_sizesOk
#print axioms FlashVerify.Lane.Prox.K12Instances.key_1_5_stages
#print axioms FlashVerify.Lane.Prox.K12Instances.key_1_5_ks
#print axioms FlashVerify.Lane.Prox.K12Instances.key_1_5_rounds
#print axioms FlashVerify.Lane.Prox.K12Instances.key_1_5_sizesOk
#print axioms FlashVerify.Lane.Prox.K12Instances.key_2_9_stages
#print axioms FlashVerify.Lane.Prox.K12Instances.key_2_9_ks
#print axioms FlashVerify.Lane.Prox.K12Instances.key_2_9_rounds
#print axioms FlashVerify.Lane.Prox.K12Instances.key_2_9_sizesOk
#print axioms FlashVerify.Lane.Prox.K12Instances.key_2_10_stages
#print axioms FlashVerify.Lane.Prox.K12Instances.key_2_10_ks
#print axioms FlashVerify.Lane.Prox.K12Instances.key_2_10_rounds
#print axioms FlashVerify.Lane.Prox.K12Instances.key_2_10_sizesOk
#print axioms FlashVerify.Lane.Prox.K12Instances.key_3_2_stages
#print axioms FlashVerify.Lane.Prox.K12Instances.key_3_2_ks
#print axioms FlashVerify.Lane.Prox.K12Instances.key_3_2_rounds
#print axioms FlashVerify.Lane.Prox.K12Instances.key_3_2_sizesOk
#print axioms FlashVerify.Lane.Prox.K12Instances.link_7_stages
#print axioms FlashVerify.Lane.Prox.K12Instances.link_7_ks
#print axioms FlashVerify.Lane.Prox.K12Instances.link_7_rounds
#print axioms FlashVerify.Lane.Prox.K12Instances.link_7_sizesOk
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_1_2_parameters
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_2_9_parameters
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_2_10_parameters
#print axioms FlashVerify.Lane.Prox.K12Instances.proof_3_2_parameters
#print axioms FlashVerify.Lane.Prox.K12Instances.key_1_5_ranges
#print axioms FlashVerify.Lane.Prox.K12Instances.key_2_9_shape
#print axioms FlashVerify.Lane.Prox.K12Instances.key_2_10_shape
#print axioms FlashVerify.Lane.Prox.K12Instances.key_3_2_shape
#print axioms FlashVerify.Lane.Prox.K12Instances.round_totals
#print axioms FlashVerify.Lane.Prox.K12Instances.link_7_parameters
#print axioms FlashVerify.Lane.Prox.K12Instances.link_7_answers
#print axioms FlashVerify.Lane.Prox.K12Instances.link_7_parameter_sizesOk
#print axioms FlashVerify.Lane.Prox.K12Instances.link_7_block
#print axioms FlashVerify.Lane.Prox.K12BatRows.equal_soundness
#print axioms FlashVerify.Lane.Prox.K12BatRows.equal_completeness
#print axioms FlashVerify.Lane.Prox.K12BatRows.row_soundness
#print axioms FlashVerify.Lane.Prox.K12BatRows.row_completeness
#print axioms FlashVerify.Lane.Prox.K12BatRows.eval_state_at
#print axioms FlashVerify.Lane.Prox.K12BatRows.eval_data_at
#print axioms FlashVerify.Lane.Prox.K12BatRows.soundness
#print axioms FlashVerify.Lane.Prox.K12BatRows.completeness
#print axioms FlashVerify.Lane.Prox.K12BatRows.stateAt_eq
#print axioms FlashVerify.Lane.Prox.K12BatRows.dataAt_eq
#print axioms FlashVerify.Lane.Prox.K12BatRows.chain_spec
#print axioms FlashVerify.Lane.Prox.K12BatRows.count_chain
#print axioms FlashVerify.Lane.Prox.K12BatRows.valid_all
#print axioms FlashVerify.Lane.Prox.K12Bat.tw_word
#print axioms FlashVerify.Lane.Prox.K12Bat.combineAt_of_rows
#print axioms FlashVerify.Lane.Prox.K12Bat.combOk_of_spec
#print axioms FlashVerify.Lane.Prox.K12Bat.fits_of_record
#print axioms FlashVerify.Lane.Prox.K12Group.new_counts_of_spec
#print axioms FlashVerify.Lane.Prox.K12Group.eval_countExpr
#print axioms FlashVerify.Lane.Prox.K12Group.begin_soundness
#print axioms FlashVerify.Lane.Prox.K12Group.begin_completeness
#print axioms FlashVerify.Lane.Prox.K12Group.runRows_size
#print axioms FlashVerify.Lane.Prox.K12Group.begin_rows_of_spec
#print axioms FlashVerify.Lane.Prox.K12Group.circuitRun_spec
#print axioms FlashVerify.Lane.Prox.K12Group.batch_spec_of_rows
#print axioms FlashVerify.Lane.Prox.K12Group.batch_of_rows
#print axioms FlashVerify.Lane.Batch.OwnBatch.spec_iff
#print axioms FlashVerify.Lane.Batch.OwnBatch.batch_of_chain
#print axioms FlashVerify.Lane.Prox.K12Stages.bwit_append_assoc
#print axioms FlashVerify.Lane.Prox.K12Stages.bwit_append_nil
#print axioms FlashVerify.Lane.Prox.K12Stages.bwit_nil_append
#print axioms FlashVerify.Lane.Prox.K12Stages.bwit_append_drop
#print axioms FlashVerify.Lane.Prox.K12Stages.flatten_acc
#print axioms FlashVerify.Lane.Prox.K12Stages.flatten_nil
#print axioms FlashVerify.Lane.Prox.K12Stages.flatten_cons
#print axioms FlashVerify.Lane.Prox.K12Stages.flatten_singleton
#print axioms FlashVerify.Lane.Prox.K12Stages.flatten_append
#print axioms FlashVerify.Lane.Prox.K12Stages.andThen_blockStep
#print axioms FlashVerify.Lane.Prox.K12Stages.blockStep_take
#print axioms FlashVerify.Lane.Prox.K12Stages.andThen_blockStep_inv
#print axioms FlashVerify.Lane.Prox.K12Stages.blockStep_partAt_nil
#print axioms FlashVerify.Lane.Prox.K12Stages.blockStep_asks
#print axioms FlashVerify.Lane.Prox.K12Stages.Composed.steps
#print axioms FlashVerify.Lane.Prox.K12Stages.Composed.steps_inv
#print axioms FlashVerify.Lane.Prox.K12Stages.stagesFrom_composed
#print axioms FlashVerify.Lane.Prox.K12Stages.stagesFrom_steps
#print axioms FlashVerify.Lane.Prox.K12Stages.stagesFrom_steps_inv
#print axioms FlashVerify.Lane.Prox.K12Stages.kindBody_composed
#print axioms FlashVerify.Lane.Prox.K12Stages.kind_step_eq
#print axioms FlashVerify.Lane.Prox.K12Stages.k12_steps
#print axioms FlashVerify.Lane.Prox.K12Stages.k12_steps_inv
#print axioms FlashVerify.Lane.Prox.K12Stages.inRange_of_roundsFit
#print axioms FlashVerify.Lane.Prox.K12Stages.tailRounds_ge_two
#print axioms FlashVerify.Lane.Prox.K12Stages.tailRounds_eq
#print axioms FlashVerify.Lane.Prox.K12Stages.roundsIn_eq
#print axioms FlashVerify.Lane.Prox.K12Stages.laid_lengths
#print axioms FlashVerify.Lane.Prox.K12Stages.laid_head_length
#print axioms FlashVerify.Lane.Prox.K12Stages.laid_base_length
#print axioms FlashVerify.Lane.Prox.K12Stages.laid_length_of_plan
#print axioms FlashVerify.Lane.Prox.K12Stages.stagesFrom_claims_nil
#print axioms FlashVerify.Lane.Prox.K12Stages.stagesFrom_after_nil
#print axioms FlashVerify.Lane.Prox.K12Stages.k12_claims_nil
#print axioms FlashVerify.Lane.Prox.K12Stages.k12_after_nil
#print axioms FlashVerify.Lane.Prox.K12Stages.blockStep_of_decide
#print axioms FlashVerify.Lane.Prox.K12Stages.StageSteps.steps
#print axioms FlashVerify.Lane.Prox.K12Stages.PartSteps.steps
#print axioms FlashVerify.Lane.Prox.K12Stages.k12_step_of_parts_generic
#print axioms FlashVerify.Lane.Prox.K12Stages.k12_step_of_parts
#print axioms FlashVerify.Lane.Prox.K12Stages.maskCame_cell
#print axioms FlashVerify.Lane.Prox.K12Stages.firstFits_of_guards
#print axioms FlashVerify.Lane.Prox.PartState.element_triple
#print axioms FlashVerify.Lane.Prox.PartState.element_read
#print axioms FlashVerify.Lane.Prox.PartState.element_canonical
#print axioms FlashVerify.Lane.Prox.PartState.dense_eq_or_collision
#print axioms FlashVerify.Lane.Prox.PartState.rowL_target_frame
#print axioms FlashVerify.Lane.Prox.PartState.coefficient_target_frame
#print axioms FlashVerify.Lane.Prox.PartState.tensorPayloadCells_abs
#print axioms FlashVerify.Lane.Prox.Record.enc_add
#print axioms FlashVerify.Lane.Prox.Record.enc_zero
#print axioms FlashVerify.Lane.Prox.Record.enc_inj
#print axioms FlashVerify.Lane.Prox.Record.allZero_enc
#print axioms FlashVerify.Lane.Prox.Record.zero_soundness
#print axioms FlashVerify.Lane.Prox.Record.zero_completeness
#print axioms FlashVerify.Lane.Prox.Record.val_eq_iff
#print axioms FlashVerify.Lane.Prox.Record.single_value
#print axioms FlashVerify.Lane.Prox.Record.single_soundness
#print axioms FlashVerify.Lane.Prox.Record.single_completeness
#print axioms FlashVerify.Lane.Prox.Record.single_localLength
#print axioms FlashVerify.Lane.Prox.Record.singleCheck_soundness
#print axioms FlashVerify.Lane.Prox.Record.singleCheck_completeness
#print axioms FlashVerify.Lane.Prox.Record.singles_soundness
#print axioms FlashVerify.Lane.Prox.Record.singles_completeness
#print axioms FlashVerify.Lane.Prox.Record.singles_coefficient
#print axioms FlashVerify.Lane.Prox.Record.singles_pad_zero
#print axioms FlashVerify.Lane.Prox.Record.singlesPad_soundness
#print axioms FlashVerify.Lane.Prox.Record.singlesPad_completeness
#print axioms FlashVerify.Lane.Prox.Record.singleNext_spec
#print axioms FlashVerify.Lane.Prox.Record.singlesWitness_spec
#print axioms FlashVerify.Lane.Prox.Record.singlesPad_witness
#print axioms FlashVerify.Lane.Prox.Record.singlesPad_acceptance_iff
#print axioms FlashVerify.Lane.Prox.Record.enc_mul
#print axioms FlashVerify.Lane.Prox.Record.enc_one
#print axioms FlashVerify.Lane.Prox.Record.product_mul_requirements
#print axioms FlashVerify.Lane.Prox.Record.product_mul_guarantees
#print axioms FlashVerify.Lane.Prox.Record.product_output_zero
#print axioms FlashVerify.Lane.Prox.Record.product_output_pos
#print axioms FlashVerify.Lane.Prox.Record.product_soundness_pos
#print axioms FlashVerify.Lane.Prox.Record.product_soundness
#print axioms FlashVerify.Lane.Prox.Record.product_completeness
#print axioms FlashVerify.Lane.Prox.Record.pairsAt_cons_fun
#print axioms FlashVerify.Lane.Prox.Record.pairsAt_eq_fold
#print axioms FlashVerify.Lane.Prox.Record.enc_fold_mul
#print axioms FlashVerify.Lane.Prox.Record.tensor_product_value
#print axioms FlashVerify.Lane.Prox.Record.tensor_value
#print axioms FlashVerify.Lane.Prox.Record.pair_eval_a
#print axioms FlashVerify.Lane.Prox.Record.pair_eval_b
#print axioms FlashVerify.Lane.Prox.Record.tensor_soundness
#print axioms FlashVerify.Lane.Prox.Record.tensor_completeness
#print axioms FlashVerify.Lane.Prox.K12FormInputs.closing_c_eq_recipe
#print axioms FlashVerify.Lane.Prox.K12FormInputs.closing_reads_inputs
#print axioms FlashVerify.Lane.Prox.K12FormInputs.restE_forms
#print axioms FlashVerify.Lane.Prox.K12FormInputs.restF_forms
#print axioms FlashVerify.Lane.Prox.K12FormInputs.generator_head_forms
#print axioms FlashVerify.Lane.Prox.K12FormInputs.swCarried_forms
#print axioms FlashVerify.Lane.Prox.K12FormInputs.entry_eq_of_reads
#print axioms FlashVerify.Lane.Prox.K12FormInputs.dot_eq_of_reads
#print axioms FlashVerify.Lane.Prox.K12FormInputs.writeOut_eq_of_reads
#print axioms FlashVerify.Lane.Prox.K12FormInputs.fixLow_eq_of_reads
#print axioms FlashVerify.Lane.Prox.K12FormInputs.switchLift_eq_of_reads
#print axioms FlashVerify.Lane.Prox.K12FormInputs.addForm_eq_of_reads
#print axioms FlashVerify.Lane.Prox.K12FormInputs.mle_eq_of_reads
#print axioms FlashVerify.Lane.Prox.K12FormInputs.foldOutput_eq_of_reads
#print axioms FlashVerify.Lane.Prox.K12FormInputs.badZero_reads
#print axioms FlashVerify.Lane.Prox.K12FormInputs.reads_not_formFits
#print axioms FlashVerify.Lane.Prox.K12FormInputs.insideZero_reads
#print axioms FlashVerify.Lane.Prox.K12FormInputs.reads_not_sameForm

#print axioms FlashVerify.Lane.Prox.K12Replay.replayBatch_eq
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_eq
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_kept_eq
#print axioms FlashVerify.Lane.Prox.K12Replay.foldD_result
#print axioms FlashVerify.Lane.Prox.K12Replay.foldD_forms
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_of_foldD
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_induction_step
#print axioms FlashVerify.Lane.Prox.K12Replay.install_eq
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_carried_eq
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_switch_eq
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_switch_of_foldD
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_send_eq
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_generator_forms
#print axioms FlashVerify.Lane.Prox.K12Replay.g28_of_eq
#print axioms FlashVerify.Lane.Prox.K12Replay.g28_of_addRowS
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_switch_g28
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_foldRowFits
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_fold_check_of_foldD
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_base_formFits
#print axioms FlashVerify.Lane.Prox.K12Replay.replay_formFits
#print axioms FlashVerify.Lane.Prox.K12Replay.first_instance_fold_cells
#print axioms FlashVerify.Lane.Prox.K12Replay.instance_base_cells
#print axioms FlashVerify.Lane.Prox.K12Replay.first_chain_padded_subtotal
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
#print axioms FlashVerify.Lane.Prox.K12Kind.params_stages
#print axioms FlashVerify.Lane.Prox.K12Kind.sizes_ok
#print axioms FlashVerify.Lane.Prox.K12Kind.rounds_in
#print axioms FlashVerify.Lane.Prox.K12Kind.stages_nonempty
#print axioms FlashVerify.Lane.Prox.K12Kind.stages_cons
#print axioms FlashVerify.Lane.Prox.K12Kind.rounds_made
#print axioms FlashVerify.Lane.Prox.K12Kind.oracles_made
#print axioms FlashVerify.Lane.Prox.K12Kind.plan_checks
#print axioms FlashVerify.Lane.Prox.K12Kind.plan_ok
#print axioms FlashVerify.Lane.Prox.K12Kind.kind_rounds
#print axioms FlashVerify.Lane.Prox.K12Kind.kind_round_count
#print axioms FlashVerify.Lane.Prox.K12Kind.laid_length
#print axioms FlashVerify.Lane.Prox.K12Kind.inside_plan_ok
#print axioms FlashVerify.Lane.Prox.K12Kind.inside_blockStep
#print axioms FlashVerify.Lane.Prox.K12Kind.step_of_parts
#print axioms FlashVerify.Lane.Prox.K12Kind.inside_of_parts
#print axioms FlashVerify.Lane.Prox.K12Kind.shared_inside_of_parts
#print axioms FlashVerify.Lane.Prox.K12Kind.link_test_of_parts
#print axioms FlashVerify.Lane.Prox.K12Kind.live_plan_ok
#print axioms FlashVerify.Lane.Prox.K12Kind.proof_1_2_step
#print axioms FlashVerify.Lane.Prox.K12Kind.proof_2_9_step
#print axioms FlashVerify.Lane.Prox.K12Kind.proof_2_10_step
#print axioms FlashVerify.Lane.Prox.K12Kind.proof_3_2_step
#print axioms FlashVerify.Lane.Prox.K12Kind.key_1_5_step
#print axioms FlashVerify.Lane.Prox.K12Kind.key_2_9_step
#print axioms FlashVerify.Lane.Prox.K12Kind.key_2_10_step
#print axioms FlashVerify.Lane.Prox.K12Kind.key_3_2_step
#print axioms FlashVerify.Lane.Prox.K12Kind.link_7_step
#print axioms FlashVerify.Lane.Prox.K12Stages.stepOfReady_bridge
#print axioms FlashVerify.Lane.Head.RoundChannel.stepOfReady
#print axioms FlashVerify.Lane.Prox.K12Adapters.inRange_noDigest
#print axioms FlashVerify.Lane.Prox.K12Adapters.blockStep_of_abs
#print axioms FlashVerify.Lane.Prox.K12Adapters.bat_step_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Adapters.behind_step_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Adapters.base_step_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Adapters.newGroupP_of_newGroupE
#print axioms FlashVerify.Lane.Prox.K12Adapters.fold_step_of_circuit
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
#print axioms FlashVerify.Lane.Prox.K14Blocks.blocksOr_eq
#print axioms FlashVerify.Lane.Prox.K14Blocks.shared_length
#print axioms FlashVerify.Lane.Prox.K14Blocks.shared_places
#print axioms FlashVerify.Lane.Prox.K14Blocks.fold_composed
#print axioms FlashVerify.Lane.Prox.K14Blocks.shared_composed
#print axioms FlashVerify.Lane.Prox.K14Blocks.shared_steps
#print axioms FlashVerify.Lane.Prox.K14Blocks.shared_steps_inv
#print axioms FlashVerify.Lane.Prox.K14Blocks.shared_witnesses_length
#print axioms FlashVerify.Lane.Prox.K14Blocks.SharedSteps.steps
#print axioms FlashVerify.Lane.Prox.K14Blocks.shared_step_of_blocks
#print axioms FlashVerify.Lane.Prox.K14Blocks.front_blockStep
#print axioms FlashVerify.Lane.Prox.K14Blocks.blockStep_of_ready
#print axioms FlashVerify.Lane.Prox.K14Blocks.why_of_some
#print axioms FlashVerify.Lane.Prox.K14Blocks.point_decide
#print axioms FlashVerify.Lane.Prox.K14Blocks.rec_decide
#print axioms FlashVerify.Lane.Prox.K14Blocks.loc_decide
#print axioms FlashVerify.Lane.Prox.K14Blocks.joins_decide
#print axioms FlashVerify.Lane.Prox.K14Blocks.zeta_decide
#print axioms FlashVerify.Lane.Prox.K14Blocks.split_decide
#print axioms FlashVerify.Lane.Prox.K14Blocks.point_blockStep
#print axioms FlashVerify.Lane.Prox.K14Blocks.loc_blockStep
#print axioms FlashVerify.Lane.Prox.K14Blocks.rec_blockStep
#print axioms FlashVerify.Lane.Prox.K14Blocks.joins_blockStep
#print axioms FlashVerify.Lane.Prox.K14Blocks.zeta_blockStep
#print axioms FlashVerify.Lane.Prox.K14Blocks.split_blockStep
#print axioms FlashVerify.Lane.Prox.K14Blocks.split_unsplit_blockStep
#print axioms FlashVerify.Lane.Prox.K14Blocks.second_blockStep
#print axioms FlashVerify.Lane.Prox.K14Blocks.stored_read_facts
#print axioms FlashVerify.Lane.Prox.K14Blocks.stored_colsMatch
#print axioms FlashVerify.Lane.Prox.K14Blocks.stored_groupedCols
#print axioms FlashVerify.Lane.Prox.K14Blocks.loc_rounds
#print axioms FlashVerify.Lane.Prox.K14Blocks.loc_stored_ready
#print axioms FlashVerify.Lane.Prox.K14Blocks.loc_blockStep_of_stored
#print axioms FlashVerify.Lane.Prox.K14Blocks.startThird_eq_upstream
#print axioms FlashVerify.Lane.Prox.K14Blocks.startThird_eq_start₃E
#print axioms FlashVerify.Lane.Prox.K14Blocks.startThird_ok_gates
#print axioms FlashVerify.Lane.Prox.K14Blocks.k14_steps
#print axioms FlashVerify.Lane.Prox.K14Blocks.k14_steps_inv
#print axioms FlashVerify.Lane.Prox.K14Blocks.shared_chainAt


#print axioms FlashVerify.Lane.Prox.PartState.tensorPayloadOfCells_abs
#print axioms FlashVerify.Lane.Prox.Record.cellSum_eval
#print axioms FlashVerify.Lane.Prox.Record.select_sum_c0
#print axioms FlashVerify.Lane.Prox.Record.select_sum_c1
#print axioms FlashVerify.Lane.Prox.Record.select_sum_c2
#print axioms FlashVerify.Lane.Prox.Record.ext_eval
#print axioms FlashVerify.Lane.Prox.Record.weightedExpr_eval
#print axioms FlashVerify.Lane.Prox.Record.select_soundness
#print axioms FlashVerify.Lane.Prox.Record.select_completeness
#print axioms FlashVerify.Lane.Prox.Record.sum_indicator
#print axioms FlashVerify.Lane.Prox.Record.selectSum_getD
#print axioms FlashVerify.Lane.Prox.Record.select_value
#print axioms FlashVerify.Lane.Prox.Record.flags_soundness
#print axioms FlashVerify.Lane.Prox.Record.flags_completeness
#print axioms FlashVerify.Lane.Prox.Record.field_sum_indicator
#print axioms FlashVerify.Lane.Prox.Record.prefixMask_eval
#print axioms FlashVerify.Lane.Prox.Record.prefix_soundness
#print axioms FlashVerify.Lane.Prox.Record.prefix_completeness
#print axioms FlashVerify.Lane.Prox.Record.clip_soundness
#print axioms FlashVerify.Lane.Prox.Record.clip_completeness
#print axioms FlashVerify.Lane.Prox.Record.clip_element
#print axioms FlashVerify.Lane.Prox.Record.clip_getD
#print axioms FlashVerify.Lane.Prox.Record.prefixRead_soundness
#print axioms FlashVerify.Lane.Prox.Record.prefixRead_completeness
#print axioms FlashVerify.Lane.Prox.Record.record_pow_lt
#print axioms FlashVerify.Lane.Prox.Record.compare_difference
#print axioms FlashVerify.Lane.Prox.Record.compare_top_bit
#print axioms FlashVerify.Lane.Prox.Record.compare_bits_value
#print axioms FlashVerify.Lane.Prox.Record.natLT_soundness
#print axioms FlashVerify.Lane.Prox.Record.natLT_completeness
#print axioms FlashVerify.Lane.Prox.Record.decode_enc
#print axioms FlashVerify.Lane.Prox.Record.enc_add_decode
#print axioms FlashVerify.Lane.Prox.Record.fold_add_decode
#print axioms FlashVerify.Lane.Prox.Record.array_fold_add_decode
#print axioms FlashVerify.Lane.Prox.Record.form_entry_value
#print axioms FlashVerify.Lane.Prox.Record.row_coefficient_value
#print axioms FlashVerify.Lane.Prox.Record.row_coefficient_canonical
#print axioms FlashVerify.Lane.Prox.Record.row_coefficient_zero_iff
#print axioms FlashVerify.Lane.Prox.Record.runCoeffsInput_abs
#print axioms FlashVerify.Lane.Prox.Record.baseExt_element
#print axioms FlashVerify.Lane.Prox.Record.baseExt_eval
#print axioms FlashVerify.Lane.Prox.Record.baseExt_prefix
#print axioms FlashVerify.Lane.Prox.Record.small_add_val
#print axioms FlashVerify.Lane.Prox.Record.coeffsGet_value
#print axioms FlashVerify.Lane.Prox.Record.coeffsGet_soundness
#print axioms FlashVerify.Lane.Prox.Record.coeffsGet_completeness
#print axioms FlashVerify.Lane.Prox.Record.addV_eval
#print axioms FlashVerify.Lane.Prox.Record.sumExtExpr_eval
#print axioms FlashVerify.Lane.Prox.Record.sum_soundness
#print axioms FlashVerify.Lane.Prox.Record.sum_completeness
#print axioms FlashVerify.Lane.Prox.Record.foldl_add_sum
#print axioms FlashVerify.Lane.Prox.Record.sum_value
#print axioms FlashVerify.Lane.Prox.Record.small_mul_add_lt
#print axioms FlashVerify.Lane.Prox.Record.natDiv_value
#print axioms FlashVerify.Lane.Prox.Record.natDiv_soundness
#print axioms FlashVerify.Lane.Prox.Record.natDiv_completeness
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
#print axioms FlashVerify.Lane.Prox.K12Switch.soundness
#print axioms FlashVerify.Lane.Prox.K12Switch.completeness
#print axioms FlashVerify.Lane.Prox.K12Switch.checks_of_spec
#print axioms FlashVerify.Lane.Prox.K12Switch.cs_decode
#print axioms FlashVerify.Lane.Prox.K12Switch.csDecode_soundness
#print axioms FlashVerify.Lane.Prox.K12Switch.swInput_adapter
#print axioms FlashVerify.Lane.Prox.K12Switch.joinS_of_record
#print axioms FlashVerify.Lane.Prox.K12Switch.joinKept_of_record
#print axioms FlashVerify.Lane.Prox.K12Switch.addRowS_of_record
#print axioms FlashVerify.Lane.Prox.K12Switch.addRows_of_record
#print axioms FlashVerify.Lane.Prox.K12Switch.swOutput_rows
#print axioms FlashVerify.Lane.Prox.K12Switch.swOutput_frame
#print axioms FlashVerify.Lane.Prox.K12Switch.switchBehind_of_specs
#print axioms FlashVerify.Lane.Prox.K12Switch.nextPS_frame
#print axioms FlashVerify.Lane.Prox.K12Switch.nextPS_debt
#print axioms FlashVerify.Lane.Prox.K12Switch.switchE_withoutTheta
#print axioms FlashVerify.Lane.Prox.K12Switch.switchE_of_specs
#print axioms FlashVerify.Lane.Prox.K12Switch.switchE_of_spec
#print axioms FlashVerify.Lane.Prox.K12Switch.switchE_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Switch.inRange_of_positions
#print axioms FlashVerify.Lane.Prox.K12Switch.guarded_switch_of_switchE
#print axioms FlashVerify.Lane.Prox.K12Switch.guarded_switch_of_spec
#print axioms FlashVerify.Lane.Prox.K12Switch.guarded_switch_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Switch.Behind.begin_of_record
#print axioms FlashVerify.Lane.Prox.K12Switch.Behind.batch_of_spec
#print axioms FlashVerify.Lane.Prox.K12Switch.Behind.guarded_behind_of_spec
#print axioms FlashVerify.Lane.Prox.K12Switch.Behind.guarded_behind_of_chain

-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
#print axioms FlashVerify.Lane.Prox.K15Point.point_eq
#print axioms FlashVerify.Lane.Prox.K15Point.point_frame
#print axioms FlashVerify.Lane.Prox.K15Point.soundness
#print axioms FlashVerify.Lane.Prox.K15Point.completeness
#print axioms FlashVerify.Lane.Prox.K15Point.point_of_spec
#print axioms FlashVerify.Lane.Prox.K15Point.point_of_circuit
#print axioms FlashVerify.Lane.Prox.K15Point.behind_eq
#print axioms FlashVerify.Lane.Prox.K15Point.behind_frame
#print axioms FlashVerify.Lane.Prox.K15Point.behind_missing_second
#print axioms FlashVerify.Lane.Prox.K15LaysRec.laysOne_of_spec
#print axioms FlashVerify.Lane.Prox.K15LaysRec.nextOne_frame
#print axioms FlashVerify.Lane.Prox.K15LaysRec.laysRec_of_specs
#print axioms FlashVerify.Lane.Prox.K15LaysRec.spec_of_batch
#print axioms FlashVerify.Lane.Prox.K15LaysRec.laysOne_of_circuit
#print axioms FlashVerify.Lane.Prox.K15LaysRec.pair_soundness
#print axioms FlashVerify.Lane.Prox.K15LaysRec.pair_completeness
#print axioms FlashVerify.Lane.Prox.K15LaysRec.laysRec_of_circuit
#print axioms FlashVerify.Lane.Prox.K15Link.readsAtLink_eq
#print axioms FlashVerify.Lane.Prox.K15Link.stored_part
#print axioms FlashVerify.Lane.Prox.K15Link.locOne_rows
#print axioms FlashVerify.Lane.Prox.K15Link.targets_of_spec
#print axioms FlashVerify.Lane.Prox.K15Link.locOne_of_spec
#print axioms FlashVerify.Lane.Prox.K15Link.locOne_of_circuit
#print axioms FlashVerify.Lane.Prox.K15Link.nextOne_frame
#print axioms FlashVerify.Lane.Prox.K15Link.link_of_specs
#print axioms FlashVerify.Lane.Prox.K15Link.link_wrong_groups
#print axioms FlashVerify.Lane.Prox.K15Phi.parts_some
#print axioms FlashVerify.Lane.Prox.K15Phi.eqPhi_eq
#print axioms FlashVerify.Lane.Prox.K15Phi.addAll_target
#print axioms FlashVerify.Lane.Prox.K15Phi.row_target
#print axioms FlashVerify.Lane.Prox.K15Phi.parts_value
#print axioms FlashVerify.Lane.Prox.K15Phi.soundness
#print axioms FlashVerify.Lane.Prox.K15Phi.completeness
#print axioms FlashVerify.Lane.Prox.K15Phi.coefficients_of_spec
#print axioms FlashVerify.Lane.Prox.K15Phi.phi_eq
#print axioms FlashVerify.Lane.Prox.K15Phi.phi_of_circuit
#print axioms FlashVerify.Lane.Prox.K15Phi.phi_frame
#print axioms FlashVerify.Lane.Prox.K15Blocks.linkBlocksBeforeTest_eq
#print axioms FlashVerify.Lane.Prox.K15Blocks.blocksOrV_eq
#print axioms FlashVerify.Lane.Prox.K15Blocks.composed
#print axioms FlashVerify.Lane.Prox.K15Blocks.prefix_steps
#print axioms FlashVerify.Lane.Prox.K15Blocks.prefix_steps_inv
#print axioms FlashVerify.Lane.Prox.K15Blocks.PartSteps.steps
#print axioms FlashVerify.Lane.Prox.K15Blocks.prefix_of_parts
#print axioms FlashVerify.Lane.Prox.K15Blocks.why_some
#print axioms FlashVerify.Lane.Prox.K15Blocks.point_decide
#print axioms FlashVerify.Lane.Prox.K15Blocks.phi_decide
#print axioms FlashVerify.Lane.Prox.K15Blocks.blockStep_of_decide
#print axioms FlashVerify.Lane.Prox.K15Blocks.no_claims_after
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
#print axioms FlashVerify.Lane.Prox.K15Link.stored_fields
#print axioms FlashVerify.Lane.Prox.K15Link.stored_shape_salt
#print axioms FlashVerify.Lane.Prox.K15Link.stored_read_facts
#print axioms FlashVerify.Lane.Prox.K15Link.stored_groups
#print axioms FlashVerify.Lane.Prox.K15Link.stored_colsMatch
#print axioms FlashVerify.Lane.Prox.K15Link.stored_groupedCols
#print axioms FlashVerify.Lane.Prox.K15Link.positions_eq_stored
#print axioms FlashVerify.Lane.Prox.K15Blocks.blockStep_of_ready
#print axioms FlashVerify.Lane.Prox.K15Blocks.point_blockStep
#print axioms FlashVerify.Lane.Prox.K15Blocks.phi_blockStep
#print axioms FlashVerify.Lane.Prox.K15Blocks.link_rounds
#print axioms FlashVerify.Lane.Prox.K15Blocks.link_stored_ready
#print axioms FlashVerify.Lane.Prox.K15Blocks.link_blockStep_of_stored


#print axioms FlashVerify.Lane.Prox.Record.tensorProductFactors_value
#print axioms FlashVerify.Lane.Prox.Record.prefix_product
#print axioms FlashVerify.Lane.Prox.Record.tensorProduct_value
#print axioms FlashVerify.Lane.Prox.Record.tensorProduct_soundness
#print axioms FlashVerify.Lane.Prox.Record.tensorProduct_completeness
#print axioms FlashVerify.Lane.Prox.Record.indexBit_high
#print axioms FlashVerify.Lane.Prox.Record.bitData_value
#print axioms FlashVerify.Lane.Prox.Record.bitAt_soundness
#print axioms FlashVerify.Lane.Prox.Record.bitAt_completeness
#print axioms FlashVerify.Lane.Prox.Record.denseIndex_shift
#print axioms FlashVerify.Lane.Prox.Record.denseIndex_lt
#print axioms FlashVerify.Lane.Prox.Record.denseIndex_zipIdx
#print axioms FlashVerify.Lane.Prox.Record.denseIndex_prefix_sum
#print axioms FlashVerify.Lane.Prox.Record.cast_nat_list_sum
#print axioms FlashVerify.Lane.Prox.Record.denseIndexExpr_value
#print axioms FlashVerify.Lane.Prox.Record.denseIndex_soundness
#print axioms FlashVerify.Lane.Prox.Record.denseIndex_completeness
#print axioms FlashVerify.Lane.Prox.Record.dense_vars_empty
#print axioms FlashVerify.Lane.Prox.Record.denseSlice_value
#print axioms FlashVerify.Lane.Prox.Record.denseSlice_soundness
#print axioms FlashVerify.Lane.Prox.Record.denseSlice_completeness
#print axioms FlashVerify.Lane.Prox.Record.tensorCells_value
#print axioms FlashVerify.Lane.Prox.Record.tensorCells_soundness
#print axioms FlashVerify.Lane.Prox.Record.tensorCells_completeness
#print axioms FlashVerify.Lane.Prox.Record.field_sub_val
#print axioms FlashVerify.Lane.Prox.Record.runPlacement_value
#print axioms FlashVerify.Lane.Prox.Record.runPlacement_soundness
#print axioms FlashVerify.Lane.Prox.Record.runPlacement_completeness
#print axioms FlashVerify.Lane.Prox.Record.coeffs_get_outside
#print axioms FlashVerify.Lane.Prox.Record.runValue_without_size
#print axioms FlashVerify.Lane.Prox.Record.runContribution_value
#print axioms FlashVerify.Lane.Prox.Record.runContribution_soundness
#print axioms FlashVerify.Lane.Prox.Record.runContribution_completeness
#print axioms FlashVerify.Lane.Prox.Record.entry_soundness
#print axioms FlashVerify.Lane.Prox.Record.entry_completeness
#print axioms FlashVerify.Lane.Prox.Record.fold_add_values
#print axioms FlashVerify.Lane.Prox.Record.prefix_sum_values
#print axioms FlashVerify.Lane.Prox.Record.formFieldValue_entry
#print axioms FlashVerify.Lane.Prox.Record.prefix_vector_sum
#print axioms FlashVerify.Lane.Prox.Record.form_value
#print axioms FlashVerify.Lane.Prox.Record.form_soundness
#print axioms FlashVerify.Lane.Prox.Record.form_completeness
#print axioms FlashVerify.Lane.Prox.Record.rowL_iff
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.seedsMade_eq
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.formMade_eq
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.sampleRows_of_rowsFor
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.withSamples_eq
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.replay_base_external
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.replay_entry
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.replay_door
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.replay_send
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.replay_append
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.replay_ordered
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.beginRun_result
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.next_input
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.next_batch
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.replay_switch
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.close_of_foldD
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.trace_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.terminal_batch
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.trace_step_of_foldD
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.addRowS_effect
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.replayAt_forms
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.replayAt_literal
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.sendRowRecipe_eq
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.rowsFor_recipes
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.sampleRows_recipes
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.resolve_send_recipes
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.exactRows_send
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.sendRow_values
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.sendRow_kept_values
#print axioms FlashVerify.Lane.Prox.K12ReplayFull.replay_values
-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.empty_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_empty
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.StoreBindings.transport
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.admitP_effect
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_admit
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.rowsFor_take
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.sampleLoop_bindings
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.membersHistory_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.members_flatMap
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.inputHistory_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.close_from_store
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_joinS
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_joins
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.withRows_other
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_withRows
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.addRowsS_effect
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_addRowsS
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_entry
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_door
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.replayAt_iff_literal_rest
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.literalAt_iff_interface
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.resolveRef_eq
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.exactRows_of_storeRefs
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_stSent
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_recvP
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.sendP_bindings
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.seeded_sendP
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.sampleSource_correct
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.sampleTable_materialize_list
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.sampleTable_materialize
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.switch_from_store
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_spendAsMaskP
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_foldD
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.switch_insert_from_store
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_closeLedgers
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_beginRunP
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.got_some
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.switchBehind_steps
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_closed
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.bindings_keptJoins
#print axioms FlashVerify.Lane.Prox.K12ReplayStore.switchBehind_bindings

#print axioms FlashVerify.Lane.Prox.PartState.passingAbs_nothing_iff
#print axioms FlashVerify.Lane.Prox.PartState.frontAbs_codes
#print axioms FlashVerify.Lane.Prox.PartState.frontAbs_roots_lt
#print axioms FlashVerify.Lane.Prox.PartState.frontAbs_oracle_count
#print axioms FlashVerify.Lane.Prox.PartState.frontAbs_group_count
#print axioms FlashVerify.Lane.Prox.PartState.frontAbs_place_count
#print axioms FlashVerify.Lane.Prox.PartState.frontAbs_tree_count
#print axioms FlashVerify.Lane.Prox.PartState.frontOracleAbs_sample_count
#print axioms FlashVerify.Lane.Prox.PartState.frontGroupAbs_member_count
#print axioms FlashVerify.Lane.Prox.PartState.frontGroupAbs_kept_count
#print axioms FlashVerify.Lane.Prox.PartState.frontGroupAbs_row_count
#print axioms FlashVerify.Lane.Prox.PartState.frontGroupAbs_rowL
#print axioms FlashVerify.Lane.Prox.PartState.frontGroupAbs_header_frame
#print axioms FlashVerify.Lane.Prox.PartState.frontOracleAbs_front_frame
#print axioms FlashVerify.Lane.Prox.PartState.frontTreeAbs_front_frame
#print axioms FlashVerify.Lane.Prox.RecordFront.bit_eq_one
#print axioms FlashVerify.Lane.Prox.RecordFront.cast_eq_iff
#print axioms FlashVerify.Lane.Prox.RecordFront.baseExt_prefix_c0
#print axioms FlashVerify.Lane.Prox.RecordFront.scalarRead_value
#print axioms FlashVerify.Lane.Prox.RecordFront.scalarRead_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.scalarRead_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.present_value
#print axioms FlashVerify.Lane.Prox.RecordFront.present_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.present_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.structRead_coordinate
#print axioms FlashVerify.Lane.Prox.RecordFront.structRead_value
#print axioms FlashVerify.Lane.Prox.RecordFront.structRead_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.structRead_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.tree_value
#print axioms FlashVerify.Lane.Prox.RecordFront.tree_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.tree_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.treeOption_of_front
#print axioms FlashVerify.Lane.Prox.RecordFront.tree_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.prefix_sum
#print axioms FlashVerify.Lane.Prox.RecordFront.prefix_sum_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.count_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.count_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.header_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.header_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.header_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.header_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordFront.groupHeader_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.groupHeader_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.groupHeader_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.mem_prefix_iff
#print axioms FlashVerify.Lane.Prox.RecordFront.contains_value
#print axioms FlashVerify.Lane.Prox.RecordFront.contains_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.contains_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.ceilLog2_threshold
#print axioms FlashVerify.Lane.Prox.RecordFront.pow_prefix_sum
#print axioms FlashVerify.Lane.Prox.RecordFront.powCeil_value
#print axioms FlashVerify.Lane.Prox.RecordFront.powCeil_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.powCeil_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.range_blocks
#print axioms FlashVerify.Lane.Prox.RecordFront.pad_rowBits
#print axioms FlashVerify.Lane.Prox.RecordFront.padMade_data
#print axioms FlashVerify.Lane.Prox.RecordFront.pad_index_lt
#print axioms FlashVerify.Lane.Prox.RecordFront.cast_getD
#print axioms FlashVerify.Lane.Prox.RecordFront.publicNat_getD_small
#print axioms FlashVerify.Lane.Prox.RecordFront.publicNat_value
#print axioms FlashVerify.Lane.Prox.RecordFront.publicNat_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.publicNat_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.padStep_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.padStep_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.codeLengths_getD
#print axioms FlashVerify.Lane.Prox.RecordFront.padOk_front
#print axioms FlashVerify.Lane.Prox.K12Front.coefficient_words_lt
#print axioms FlashVerify.Lane.Prox.K12Front.padWords_lt
/- PX-R3 live-record source cells and indexed reads. -/
#print axioms FlashVerify.Lane.Prox.PartState.Live.packed_eval
#print axioms FlashVerify.Lane.Prox.PartState.Live.read_value
#print axioms FlashVerify.Lane.Prox.PartState.Live.read_soundness
#print axioms FlashVerify.Lane.Prox.PartState.Live.read_completeness
#print axioms FlashVerify.Lane.Prox.PartState.Live.read_array
#print axioms FlashVerify.Lane.Prox.PartState.Live.read_present
#print axioms FlashVerify.Lane.Prox.PartState.Live.query_soundness
#print axioms FlashVerify.Lane.Prox.PartState.Live.query_completeness
#print axioms FlashVerify.Lane.Prox.PartState.Live.query_eval
#print axioms FlashVerify.Lane.Prox.PartState.Live.batch_soundness
#print axioms FlashVerify.Lane.Prox.PartState.Live.batch_completeness
#print axioms FlashVerify.Lane.Prox.PartState.Live.member_read
#print axioms FlashVerify.Lane.Prox.PartState.Live.mem_read
#print axioms FlashVerify.Lane.Prox.PartState.Live.mainRows_getD
#print axioms FlashVerify.Lane.Prox.PartState.Live.maskRows_getD
#print axioms FlashVerify.Lane.Prox.PartState.Live.answers_getD
#print axioms FlashVerify.Lane.Prox.PartState.Live.groups_getD
#print axioms FlashVerify.Lane.Prox.PartState.Live.treeAt_getD
#print axioms FlashVerify.Lane.Prox.PartState.Live.slot_read
#print axioms FlashVerify.Lane.Prox.PartState.Live.part_read
#print axioms FlashVerify.Lane.Prox.PartState.Live.partKey_read
#print axioms FlashVerify.Lane.Prox.PartState.Live.tree_read
#print axioms FlashVerify.Lane.Prox.PartState.Live.liveRep_selectLive
#print axioms FlashVerify.Lane.Prox.PartState.Live.liveRep_of_select_eq
#print axioms FlashVerify.Lane.Prox.PartState.Live.queryList_length
#print axioms FlashVerify.Lane.Prox.PartState.Live.batchSpec_queries
#print axioms FlashVerify.Lane.Prox.PartState.Live.memQueries_iff
#print axioms FlashVerify.Lane.Prox.PartState.Live.slotQueries_iff
#print axioms FlashVerify.Lane.Prox.PartState.Live.partQueries_iff
#print axioms FlashVerify.Lane.Prox.PartState.Live.treeQueries_iff
#print axioms FlashVerify.Lane.Prox.PartState.Live.select_eq_of_checks
#print axioms FlashVerify.Lane.Prox.PartState.Live.liveRep_of_partState
#print axioms FlashVerify.Lane.Prox.PartState.Live.bound_soundness
#print axioms FlashVerify.Lane.Prox.PartState.Live.bound_completeness
#print axioms FlashVerify.Lane.Prox.PartState.Live.capacities_iff
#print axioms FlashVerify.Lane.Prox.PartState.Live.cell_same
#print axioms FlashVerify.Lane.Prox.PartState.Live.scal_rep_unique
#print axioms FlashVerify.Lane.Prox.PartState.Live.mem_rep_unique
#print axioms FlashVerify.Lane.Prox.PartState.Live.slot_rep_unique
#print axioms FlashVerify.Lane.Prox.PartState.Live.part_rep_unique
#print axioms FlashVerify.Lane.Prox.PartState.Live.tree_rep_unique
#print axioms FlashVerify.Lane.Prox.PartState.Live.live_rep_unique
#print axioms FlashVerify.Lane.Prox.PartState.Live.checks_selectLive
#print axioms FlashVerify.Lane.Prox.PartState.Live.checks_of_liveRep
#print axioms FlashVerify.Lane.Prox.PartState.Live.liveRep_iff_checks
#print axioms FlashVerify.Lane.Prox.PartState.Live.equations_iff
#print axioms FlashVerify.Lane.Prox.PartState.Live.field_at
#print axioms FlashVerify.Lane.Prox.PartState.Live.bundle_soundness
#print axioms FlashVerify.Lane.Prox.PartState.Live.bundle_completeness
#print axioms FlashVerify.Lane.Prox.PartState.Live.bundleOf_spec_iff
#print axioms FlashVerify.Lane.Prox.PartState.Live.liveRep_of_bundle
#print axioms FlashVerify.Lane.Prox.PartState.Live.bundle_of_liveRep
#print axioms FlashVerify.Lane.Prox.PartState.Live.metadata_soundness
#print axioms FlashVerify.Lane.Prox.PartState.Live.metadata_completeness
#print axioms FlashVerify.Lane.Prox.PartState.Live.bit_of_gate
#print axioms FlashVerify.Lane.Prox.PartState.Live.option_decode
#print axioms FlashVerify.Lane.Prox.PartState.Live.oracle_decode_length
#print axioms FlashVerify.Lane.Prox.PartState.Live.tree_decode_length
#print axioms FlashVerify.Lane.Prox.PartState.Live.full_soundness
#print axioms FlashVerify.Lane.Prox.PartState.Live.full_completeness
#print axioms FlashVerify.Lane.Prox.PartState.Live.liveRep_of_full
#print axioms FlashVerify.Lane.Prox.PartState.Live.full_of_liveRep
#print axioms FlashVerify.Lane.Prox.PartState.Live.narrowPart_rep
#print axioms FlashVerify.Lane.Prox.PartState.Live.narrowTree_rep
#print axioms FlashVerify.Lane.Prox.PartState.Live.narrowLive_rep
#print axioms FlashVerify.Lane.Prox.PartState.Live.liveRep_of_widePartState
#print axioms FlashVerify.Lane.Prox.K14Exists.tensorBelow_some
#print axioms FlashVerify.Lane.Prox.K14Exists.fold_maddS_some
#print axioms FlashVerify.Lane.Prox.K14Exists.generator_product_vars
#print axioms FlashVerify.Lane.Prox.K14Exists.locX_some
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
-- Guarded K12 composition and the first-chain producer/K2 wrappers (K12-6d).
#print axioms FlashVerify.Lane.Prox.K12ReplayK2.bind_ok_eq
#print axioms FlashVerify.Lane.Prox.K12ReplayK2.k2_switchBehind_bindings
#print axioms FlashVerify.Lane.Prox.K12ReplayK2.sendByL8_bindings
#print axioms FlashVerify.Lane.Prox.K12ReplayK2.k2_switchE_bindings
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.there_ok
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_takeMaskP
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_takeN
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_asRow
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_addRowP
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.door_bindings
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_joinP
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_closeLedgerP
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.addRowsFrom_effect
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_addRowsP
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_joinG
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_closeLedgerG
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_joinsG
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_keptJoinsG
#print axioms FlashVerify.Lane.Prox.K12ReplayProducers.bindings_addRowsG
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.bind_ok
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.map_ok
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.mapError_ok
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.toOption_some
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.opt_ok
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.bindings_newGroupP
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.bat_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.closing_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.closeFrame_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.batE_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.foldE_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.newGroupE_bindings
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.switchE_bindings
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.beginRunE_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.askOwedE_st
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.behind_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.back_state
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.named_ok
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.ranged_result
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.batJ_ready
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.guarded_bat_ready
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.guarded_fold_ready
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.guarded_switch_ready
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.behindJ_ready
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.asks_state
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.base_input
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.stages_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.guarded_front_state
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.guarded_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.FullReplay.append
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.FullReplay.literal
#print axioms FlashVerify.Lane.Prox.K12ReplayPath.guarded_step_replay

/-! PX-R continuation: query, complete coefficient fold, numeric shape checks and pad scan. -/
#print axioms FlashVerify.Lane.Prox.Record.oracleTableValue_spec
#print axioms FlashVerify.Lane.Prox.Record.oracleTable_upstream_soundness
#print axioms FlashVerify.Lane.Prox.Record.prefixCount_value
#print axioms FlashVerify.Lane.Prox.Record.prefixCount_soundness
#print axioms FlashVerify.Lane.Prox.Record.prefixCount_completeness
#print axioms FlashVerify.Lane.Prox.Record.padCheckSpec_iff
#print axioms FlashVerify.Lane.Prox.Record.pad_eval
#print axioms FlashVerify.Lane.Prox.Record.oracleTable_value
#print axioms FlashVerify.Lane.Prox.Record.oracleTable_soundness
#print axioms FlashVerify.Lane.Prox.Record.oracleTable_completeness
#print axioms FlashVerify.Lane.Prox.Record.ceilLog2_threshold
#print axioms FlashVerify.Lane.Prox.Record.ceilLog2_bound
#print axioms FlashVerify.Lane.Prox.Record.threshold_sum
#print axioms FlashVerify.Lane.Prox.Record.ceilLog2_sum
#print axioms FlashVerify.Lane.Prox.Record.ceilLog2_flags_value
#print axioms FlashVerify.Lane.Prox.Record.ceilLog2_soundness
#print axioms FlashVerify.Lane.Prox.Record.ceilLog2_completeness
#print axioms FlashVerify.Lane.Prox.Record.variableRange_value
#print axioms FlashVerify.Lane.Prox.Record.variableRange_soundness
#print axioms FlashVerify.Lane.Prox.Record.variableRange_completeness
#print axioms FlashVerify.Lane.Prox.Record.scalarRead_value
#print axioms FlashVerify.Lane.Prox.Record.scalarRead_soundness
#print axioms FlashVerify.Lane.Prox.Record.scalarRead_completeness
#print axioms FlashVerify.Lane.Prox.Record.cellProduct_eval
#print axioms FlashVerify.Lane.Prox.Record.membershipProduct_zero
#print axioms FlashVerify.Lane.Prox.Record.membershipExpr_value
#print axioms FlashVerify.Lane.Prox.Record.membership_soundness
#print axioms FlashVerify.Lane.Prox.Record.membership_completeness
#print axioms FlashVerify.Lane.Prox.Record.singleSpec_value
#print axioms FlashVerify.Lane.Prox.Record.route_soundness
#print axioms FlashVerify.Lane.Prox.Record.route_completeness
#print axioms FlashVerify.Lane.Prox.Record.queryForm_soundness
#print axioms FlashVerify.Lane.Prox.Record.queryForm_completeness
#print axioms FlashVerify.Lane.Prox.Record.rowValue_sums
#print axioms FlashVerify.Lane.Prox.Record.queryTerm_soundness
#print axioms FlashVerify.Lane.Prox.Record.queryTerm_completeness
#print axioms FlashVerify.Lane.Prox.Record.queryMainForm_soundness
#print axioms FlashVerify.Lane.Prox.Record.queryMainForm_completeness
#print axioms FlashVerify.Lane.Prox.Record.prefix_family_sum
#print axioms FlashVerify.Lane.Prox.Record.rowCoefficient_value
#print axioms FlashVerify.Lane.Prox.Record.rowCoefficient_soundness
#print axioms FlashVerify.Lane.Prox.Record.rowCoefficient_completeness
#print axioms FlashVerify.Lane.Prox.Record.product_length
#print axioms FlashVerify.Lane.Prox.Record.indexBit_small_high
#print axioms FlashVerify.Lane.Prox.Record.queryRecode_denseIndex
#print axioms FlashVerify.Lane.Prox.Record.queryRecode_entry
#print axioms FlashVerify.Lane.Prox.Record.query_bits_getD
#print axioms FlashVerify.Lane.Prox.Record.query_pair_value
#print axioms FlashVerify.Lane.Prox.Record.queryPairExpr_value
#print axioms FlashVerify.Lane.Prox.Record.queryBitData_eval
#print axioms FlashVerify.Lane.Prox.Record.queryBitData_select
#print axioms FlashVerify.Lane.Prox.Record.queryBit_complement
#print axioms FlashVerify.Lane.Prox.Record.ext_cells_eq
#print axioms FlashVerify.Lane.Prox.Record.pair_cells_eq
#print axioms FlashVerify.Lane.Prox.Record.queryPrepare_soundness
#print axioms FlashVerify.Lane.Prox.Record.queryPrepare_completeness
#print axioms FlashVerify.Lane.Prox.Record.queryRecode_small
#print axioms FlashVerify.Lane.Prox.Record.queryTensor_soundness
#print axioms FlashVerify.Lane.Prox.Record.queryTensor_completeness
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
-- Guarded K12 composition and the first-chain producer/K2 wrappers (K12-6d).
-- K12-6d entry, first-chain wrappers and conditional 25-link composition.
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.firstRecord_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.startP_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.startReqP_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.decideSend_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.bindings_joinAll
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.bindings_joinOwnP
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.firstOwn_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.firstSegmentOpening_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.laterOwn_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.putLink_st
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.putFork_st
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.commitAtS_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.oneEquation_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayEntry.closing_stores_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.newGroupG_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.firstFront_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.finishFront_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.joinsOwnG_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.firstBehind_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.firstEW_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.chainFirstEW_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.switchAloneEW_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.finishFrontQ_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.finish_decide_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.link_decide_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.head_decide_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.finishBehindQ_st
#print axioms FlashVerify.Lane.Prox.K12ReplayFirstSwitch.finishPlace_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayChain.firstRecord_boundary
#print axioms FlashVerify.Lane.Prox.K12ReplayChain.startReqP_boundary
#print axioms FlashVerify.Lane.Prox.K12ReplayChain.guarded_decide_result
#print axioms FlashVerify.Lane.Prox.K12ReplayChain.guardMark_decide_result
#print axioms FlashVerify.Lane.Prox.K12ReplayChain.closingBlock_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayChain.link_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayChain.links_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayChain.FullReplay.last
#print axioms FlashVerify.Lane.Prox.K12ReplayChain.twentyFive_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayClear.pendingRowO_keepsSamples
#print axioms FlashVerify.Lane.Prox.K12ReplayClear.leaveLink_result
#print axioms FlashVerify.Lane.Prox.K12ReplayClear.clearWith_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayClear.tailHead_stores
#print axioms FlashVerify.Lane.Prox.K12ReplayHandoff.handoff_replay
#print axioms FlashVerify.Lane.Prox.K12ReplayHandoff.guarded_replay_after_handoff

/- K12-ST: deferred claim arithmetic and collision-tolerant Delta reads. -/
#print axioms FlashVerify.Lane.Prox.K12Settle.foldl_mul_prod
#print axioms FlashVerify.Lane.Prox.K12Settle.mapIdx_ignore
#print axioms FlashVerify.Lane.Prox.K12Settle.eval_pair_a
#print axioms FlashVerify.Lane.Prox.K12Settle.eval_pair_b
#print axioms FlashVerify.Lane.Prox.K12Settle.eval_push
#print axioms FlashVerify.Lane.Prox.K12Settle.eval_generated
#print axioms FlashVerify.Lane.Prox.K12Settle.eval_highInputs
#print axioms FlashVerify.Lane.Prox.K12Settle.eval_one
#print axioms FlashVerify.Lane.Prox.K12Settle.fixK_prefix
#print axioms FlashVerify.Lane.Prox.K12Settle.fixK_zip
#print axioms FlashVerify.Lane.Prox.K12Settle.highInputs_prod
#print axioms FlashVerify.Lane.Prox.K12Settle.tensor_value
#print axioms FlashVerify.Lane.Prox.K12Settle.tensor_soundness
#print axioms FlashVerify.Lane.Prox.K12Settle.tensor_completeness
#print axioms FlashVerify.Lane.Prox.K12Settle.product_localLength
#print axioms FlashVerify.Lane.Prox.K12Settle.tensor_localLength
#print axioms FlashVerify.Lane.Prox.K12Settle.tensor_length
#print axioms FlashVerify.Lane.Prox.K12Settle.sumExpr_eval
#print axioms FlashVerify.Lane.Prox.K12Settle.sum_soundness
#print axioms FlashVerify.Lane.Prox.K12Settle.sum_completeness
#print axioms FlashVerify.Lane.Prox.K12Settle.terms_soundness
#print axioms FlashVerify.Lane.Prox.K12Settle.terms_completeness
#print axioms FlashVerify.Lane.Prox.K12Settle.terms_length
#print axioms FlashVerify.Lane.Prox.K12Settle.partial_soundness
#print axioms FlashVerify.Lane.Prox.K12Settle.partial_completeness
#print axioms FlashVerify.Lane.Prox.K12Settle.partial_localLength
#print axioms FlashVerify.Lane.Prox.K12Settle.partial_cells_bound
#print axioms FlashVerify.Lane.Prox.K12Settle.terms_refines
#print axioms FlashVerify.Lane.Prox.K12Settle.fixK_append
#print axioms FlashVerify.Lane.Prox.K12Settle.tensor_fixLow_append
#print axioms FlashVerify.Lane.Prox.K12Settle.foldValue_add
#print axioms FlashVerify.Lane.Prox.K12Settle.foldValue_scale
#print axioms FlashVerify.Lane.Prox.K12Settle.settleTensor_eq
#print axioms FlashVerify.Lane.Prox.K12Settle.settleForm_value
#print axioms FlashVerify.Lane.Prox.K12Settle.settleValue_add
#print axioms FlashVerify.Lane.Prox.K12Settle.settleValue_scale
#print axioms FlashVerify.Lane.Prox.K12Settle.settleValue_sum
#print axioms FlashVerify.Lane.Prox.K12Settle.partials_sum
#print axioms FlashVerify.Lane.Prox.K12Settle.dense_read
#print axioms FlashVerify.Lane.Prox.K12Settle.base_dense_sum
#print axioms FlashVerify.Lane.Prox.K12Settle.claimAt_sum
#print axioms FlashVerify.Lane.Prox.K12Settle.delta_settle_value
#print axioms FlashVerify.Lane.Prox.K12Settle.delta_read
#print axioms FlashVerify.Lane.Prox.K12Settle.relation_unique
#print axioms FlashVerify.Lane.Prox.K12Settle.seq_step
#print axioms FlashVerify.Lane.Prox.K12Settle.authenticated_step
#print axioms FlashVerify.Lane.Prox.K12Settle.advance_relation
#print axioms FlashVerify.Lane.Prox.K12Settle.advance_segment
#print axioms FlashVerify.Lane.Prox.K12Settle.stepOK
#print axioms FlashVerify.Lane.Prox.K12Settle.chunkSoundR
#print axioms FlashVerify.Lane.Prox.K12Settle.product_metadata_length
#print axioms FlashVerify.Lane.Prox.K12Settle.partial_dense
#print axioms FlashVerify.Lane.Prox.K12Settle.words_eq_of_value
#print axioms FlashVerify.Lane.Prox.K12BaseValue.partial_cells
#print axioms FlashVerify.Lane.Prox.K12BaseValue.partial_cells_le
#print axioms FlashVerify.Lane.Prox.K12BaseValue.eval_column
#print axioms FlashVerify.Lane.Prox.K12BaseValue.soundness
#print axioms FlashVerify.Lane.Prox.K12BaseValue.completeness
#print axioms FlashVerify.Lane.Prox.K12BaseValue.dense_of_spec
#print axioms FlashVerify.Lane.Prox.K12BaseValue.claimAt_of_spec
#print axioms FlashVerify.Lane.Prox.K12BaseValue.formFits_of_shape
#print axioms FlashVerify.Lane.Prox.K12BaseValue.guarded_base_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Shape.formFits_split
#print axioms FlashVerify.Lane.Prox.K12Shape.formFits_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.foldRowFits_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.order_fixLow
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_scale
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_plus
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_fixLow
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_insertChoice
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_formInto
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_batch
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_switchLift
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_swCarried
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_swFormOn
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_generators
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_send
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_send_form
#print axioms FlashVerify.Lane.Prox.K12Shape.batch_shape_independent
#print axioms FlashVerify.Lane.Prox.K12Shape.closing_shape_independent
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_fold
#print axioms FlashVerify.Lane.Prox.K12Shape.base_formFits_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.batch_foldRowFits_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.closing_order
#print axioms FlashVerify.Lane.Prox.K12Shape.made_shape
#print axioms FlashVerify.Lane.Prox.K12Shape.made_order
#print axioms FlashVerify.Lane.Prox.K12Shape.made_formFits
#print axioms FlashVerify.Lane.Prox.K12Shape.made_base_formFits
#print axioms FlashVerify.Lane.Prox.K12Shape.closing_shape
#print axioms FlashVerify.Lane.Prox.K12Shape.closing_shape_at
#print axioms FlashVerify.Lane.Prox.K12Shape.denseForm_shape
#print axioms FlashVerify.Lane.Prox.K12Shape.denseForm_fits
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroE_ne_oneE
#print axioms FlashVerify.Lane.Prox.K12Shape.shape_does_not_determine_formFits
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
-- Guarded K12 composition and the first-chain producer/K2 wrappers (K12-6d).
-- K12-6d entry, first-chain wrappers and conditional 25-link composition.
#print axioms FlashVerify.Lane.Prox.RecordFront.padLength_small
#print axioms FlashVerify.Lane.Prox.RecordFront.padShape_values
#print axioms FlashVerify.Lane.Prox.RecordFront.padEach_le
#print axioms FlashVerify.Lane.Prox.RecordFront.padRows_lt
#print axioms FlashVerify.Lane.Prox.RecordFront.padShape_of_values
#print axioms FlashVerify.Lane.Prox.RecordFront.padShape_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.padShape_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.padOk_iff
#print axioms FlashVerify.Lane.Prox.RecordFront.stride_bounds
#print axioms FlashVerify.Lane.Prox.RecordFront.padIndex_lt
#print axioms FlashVerify.Lane.Prox.RecordFront.pred_cast
#print axioms FlashVerify.Lane.Prox.RecordFront.padWant_value
#print axioms FlashVerify.Lane.Prox.RecordFront.part_mask_iff
#print axioms FlashVerify.Lane.Prox.RecordFront.padList_value
#print axioms FlashVerify.Lane.Prox.RecordFront.padList_reverse
#print axioms FlashVerify.Lane.Prox.RecordFront.padList_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.padList_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.gatePad_one
#print axioms FlashVerify.Lane.Prox.RecordFront.gatePad_zero
#print axioms FlashVerify.Lane.Prox.RecordFront.guardPad_value
#print axioms FlashVerify.Lane.Prox.RecordFront.guardPad_reverse
#print axioms FlashVerify.Lane.Prox.RecordFront.guardPad_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.guardPad_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.order_value
#print axioms FlashVerify.Lane.Prox.RecordFront.order_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.order_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.mask_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.mask_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.noSamples_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.noSamples_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.mask_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.noSamples_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.order_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.oracle_eval_memberships
#print axioms FlashVerify.Lane.Prox.RecordFront.memberOracle_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.memberOracle_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.memberOracle_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.maskOracle_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.maskOracle_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.at_common
#print axioms FlashVerify.Lane.Prox.RecordFront.at_common_reverse
#print axioms FlashVerify.Lane.Prox.RecordFront.eval_front_counts
#print axioms FlashVerify.Lane.Prox.RecordFront.eval_front_oracles
#print axioms FlashVerify.Lane.Prox.RecordFront.eval_front_places
#print axioms FlashVerify.Lane.Prox.RecordFront.eval_front_trees
#print axioms FlashVerify.Lane.Prox.RecordFront.place_eval_tree
#print axioms FlashVerify.Lane.Prox.RecordFront.tree_eval_oneList
#print axioms FlashVerify.Lane.Prox.RecordFront.tree_eval_lists
#print axioms FlashVerify.Lane.Prox.RecordFront.at_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.at_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.at_oracle_selected
#print axioms FlashVerify.Lane.Prox.RecordFront.frontOracle_at
#print axioms FlashVerify.Lane.Prox.RecordFront.at_member_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.at_mask_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.at_tree_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.refuse_of_ok
#print axioms FlashVerify.Lane.Prox.RecordFront.openClaims_of_rows
#print axioms FlashVerify.Lane.Prox.RecordFront.frontL_of_facts
#print axioms FlashVerify.Lane.Prox.RecordFront.front_value
#print axioms FlashVerify.Lane.Prox.RecordFront.front_reverse
#print axioms FlashVerify.Lane.Prox.RecordFront.front_eval_group
#print axioms FlashVerify.Lane.Prox.RecordFront.group_eval_members
#print axioms FlashVerify.Lane.Prox.RecordFront.frontDataValue_eq_eval
#print axioms FlashVerify.Lane.Prox.RecordFront.frontValue_eq_eval
#print axioms FlashVerify.Lane.Prox.RecordFront.front_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.front_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.selectedGroup_of_prefix
#print axioms FlashVerify.Lane.Prox.RecordFront.frontGroup_at
#print axioms FlashVerify.Lane.Prox.RecordFront.frontL_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.openClaims_of_RowLOk
#print axioms FlashVerify.Lane.Prox.RecordFront.guarded_front_of_spec
#print axioms FlashVerify.Lane.Prox.K12Adapters.front_step_of_circuit

/-! PX-R: parametric assertion, pad and member scans, context reads. -/
#print axioms FlashVerify.Lane.Prox.Record.selectedGroup_value
#print axioms FlashVerify.Lane.Prox.Record.selectedGroup_soundness
#print axioms FlashVerify.Lane.Prox.Record.selectedGroup_completeness
#print axioms FlashVerify.Lane.Prox.Record.contextMember_clause
#print axioms FlashVerify.Lane.Prox.Record.padQuery_eval
#print axioms FlashVerify.Lane.Prox.Record.vector_get_fin
#print axioms FlashVerify.Lane.Prox.Record.gatedZero_soundness
#print axioms FlashVerify.Lane.Prox.Record.gatedZero_completeness
#print axioms FlashVerify.Lane.Prox.Record.computedZero_soundness
#print axioms FlashVerify.Lane.Prox.Record.computedZero_completeness
#print axioms FlashVerify.Lane.Prox.Record.assertionScan_soundness
#print axioms FlashVerify.Lane.Prox.Record.assertionScan_completeness
#print axioms FlashVerify.Lane.Prox.Record.padOracleView_eval
#print axioms FlashVerify.Lane.Prox.Record.padScan_soundness
#print axioms FlashVerify.Lane.Prox.Record.padScan_completeness
#print axioms FlashVerify.Lane.Prox.Record.padOracle_soundness
#print axioms FlashVerify.Lane.Prox.Record.padOracle_completeness
#print axioms FlashVerify.Lane.Prox.Record.rowPadQuery_eval
#print axioms FlashVerify.Lane.Prox.Record.padCheck_soundness
#print axioms FlashVerify.Lane.Prox.Record.rowPadHonest
#print axioms FlashVerify.Lane.Prox.Record.padCheck_completeness
#print axioms FlashVerify.Lane.Prox.Record.memberPad_soundness
#print axioms FlashVerify.Lane.Prox.Record.memberPad_completeness
#print axioms FlashVerify.Lane.Prox.Record.memberEntry_of_specs
#print axioms FlashVerify.Lane.Prox.Record.memberEntry_soundness
#print axioms FlashVerify.Lane.Prox.Record.memberEntry_honest_of_flag
#print axioms FlashVerify.Lane.Prox.Record.memberEntry_completeness
#print axioms FlashVerify.Lane.Prox.Record.recordRead_soundness
#print axioms FlashVerify.Lane.Prox.Record.recordRead_completeness
#print axioms FlashVerify.Lane.Prox.Record.recordReadSpec_get
#print axioms FlashVerify.Lane.Prox.Record.prefix_ones_present
#print axioms FlashVerify.Lane.Prox.Record.recordAt_soundness
#print axioms FlashVerify.Lane.Prox.Record.recordAt_completeness
#print axioms FlashVerify.Lane.Prox.Record.recordReadSpec_present
#print axioms FlashVerify.Lane.Prox.Record.gatedRange_soundness
#print axioms FlashVerify.Lane.Prox.Record.gatedRange_completeness
#print axioms FlashVerify.Lane.Prox.Record.rowMember_of_spec
#print axioms FlashVerify.Lane.Prox.Record.rowMember_soundness
#print axioms FlashVerify.Lane.Prox.Record.pair_first_component
#print axioms FlashVerify.Lane.Prox.Record.densePair_value
#print axioms FlashVerify.Lane.Prox.Record.densePair_soundness
#print axioms FlashVerify.Lane.Prox.Record.densePair_complete_value
#print axioms FlashVerify.Lane.Prox.Record.densePair_completeness
#print axioms FlashVerify.Lane.Prox.Record.fin_cast_ne
#print axioms FlashVerify.Lane.Prox.Record.distinct_soundness
#print axioms FlashVerify.Lane.Prox.Record.distinct_complete_value
#print axioms FlashVerify.Lane.Prox.Record.distinct_completeness
/-! PX-R continuation: query, complete coefficient fold, numeric shape checks and pad scan. -/
#print axioms FlashVerify.Lane.Prox.K12Shape.foldD_maker
#print axioms FlashVerify.Lane.Prox.K12Shape.foldD_shape_order
#print axioms FlashVerify.Lane.Prox.K12Shape.foldD_checks
#print axioms FlashVerify.Lane.Prox.K12Shape.all_congr_mem
#print axioms FlashVerify.Lane.Prox.K12Shape.g28_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.switch_g28
#print axioms FlashVerify.Lane.Prox.K12Shape.closing_kind_shape
#print axioms FlashVerify.Lane.Prox.K12Shape.closing_kind_order
#print axioms FlashVerify.Lane.Prox.K12Shape.closing_kind_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.send_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.door_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.switch_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.storeClosing_beginRun
#print axioms FlashVerify.Lane.Prox.K12Shape.storeClosing_batch
#print axioms FlashVerify.Lane.Prox.K12Shape.closing_checks
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_runRows
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_beginRun
#print axioms FlashVerify.Lane.Prox.K12Shape.beginRun_rowBits
#print axioms FlashVerify.Lane.Prox.K12Shape.storeClosing_beginRun_after
#print axioms FlashVerify.Lane.Prox.K12Shape.storeClosing_checks
#print axioms FlashVerify.Lane.Prox.K12Shape.order_of_formFits
#print axioms FlashVerify.Lane.Prox.K12Shape.send_order
#print axioms FlashVerify.Lane.Prox.K12Shape.orderRow_addForm
#print axioms FlashVerify.Lane.Prox.K12Shape.orderRow_addUnit
#print axioms FlashVerify.Lane.Prox.K12Shape.orderRow_addRun
#print axioms FlashVerify.Lane.Prox.K12Shape.orderRow_empty
#print axioms FlashVerify.Lane.Prox.K12Shape.switchLift_order
#print axioms FlashVerify.Lane.Prox.K12Shape.switchAddRestE_order
#print axioms FlashVerify.Lane.Prox.K12Shape.switchAddRestF_order
#print axioms FlashVerify.Lane.Prox.K12Shape.addKept_order
#print axioms FlashVerify.Lane.Prox.K12Shape.swCarried_order
#print axioms FlashVerify.Lane.Prox.K12Shape.swFormOn_order
#print axioms FlashVerify.Lane.Prox.K12Shape.door_blocks_order
#print axioms FlashVerify.Lane.Prox.K12Shape.door_terms_order
#print axioms FlashVerify.Lane.Prox.K12Shape.door_asRow_order
#print axioms FlashVerify.Lane.Prox.K12Shape.product_order
#print axioms FlashVerify.Lane.Prox.K12Shape.switchGenerators_order
#print axioms FlashVerify.Lane.Prox.K12Shape.swOldSamples_order
#print axioms FlashVerify.Lane.Prox.K12Shape.swRows_order
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
-- Guarded K12 composition and the first-chain producer/K2 wrappers (K12-6d).
-- K12-6d entry, first-chain wrappers and conditional 25-link composition.
/- K12-ST: deferred claim arithmetic and collision-tolerant Delta reads. -/
#print axioms FlashVerify.Lane.Batch.K10Delta.fixLow_plus_val
#print axioms FlashVerify.Lane.Prox.K12Settle.req_main_cut
#print axioms FlashVerify.Lane.Prox.K12Settle.stage_main_bits
#print axioms FlashVerify.Lane.Prox.K12Settle.uncut_of_lower
#print axioms FlashVerify.Lane.Prox.K12Settle.scalarFold_eq
#print axioms FlashVerify.Lane.Prox.K12Settle.fixPairs_fixK
#print axioms FlashVerify.Lane.Prox.K12Settle.insertChoice_lower
#print axioms FlashVerify.Lane.Prox.K12Settle.insertChoice_above
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.liftForm_tensors
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.dense_lower
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.uncut
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.stepTensor_eq
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.slice_unchanged
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.scalar_value
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.normalized_slice
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.stepForm_eq_plain
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.stepForm_value
#print axioms FlashVerify.Lane.Prox.K12Settle.settleClosings_slices
#print axioms FlashVerify.Lane.Prox.K12Settle.delta_cells
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.liftForm_plus
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.stepForm_plus_val
#print axioms FlashVerify.Lane.Prox.K12Settle.fixK_take
#print axioms FlashVerify.Lane.Prox.K12Settle.tensor_scalar_value
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.scalar_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Settle.scale_uncut
#print axioms FlashVerify.Lane.Prox.K12Settle.scale_storage
#print axioms FlashVerify.Lane.Prox.K12Settle.sliceOf_scale
#print axioms FlashVerify.Lane.Prox.K12Settle.sliceOf_insertChoice
#print axioms FlashVerify.Lane.Prox.K12Settle.Closing.lift_storage

#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_of_open_samples
#print axioms FlashVerify.Lane.Prox.K12Shape.first_chain_storeOrder
#print axioms FlashVerify.Lane.Prox.K12Shape.first_chain_closing_storeOrder
#print axioms FlashVerify.Lane.Prox.K12Shape.handoff_storeOrder
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_order_trace_from_start
#print axioms FlashVerify.Lane.Prox.K12Shape.firstShapeAt_reached
#print axioms FlashVerify.Lane.Prox.K12Shape.firstChainShapes_at
#print axioms FlashVerify.Lane.Prox.K12Shape.firstClosingRecipe_reached
#print axioms FlashVerify.Lane.Prox.K12Shape.firstClosing_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.locPositions_draw_count
#print axioms FlashVerify.Lane.Prox.K12Shape.roundsFit_poss
#print axioms FlashVerify.Lane.Prox.K12Shape.did_draw_count
#print axioms FlashVerify.Lane.Prox.K12Shape.switchBehind_poss_count
#print axioms FlashVerify.Lane.Prox.K12Shape.switchE_poss_count
#print axioms FlashVerify.Lane.Prox.K12Shape.switchJ_poss_count
#print axioms FlashVerify.Lane.Prox.K12Shape.switchClosing_cut
#print axioms FlashVerify.Lane.Prox.K12Shape.foldD_fresh
#print axioms FlashVerify.Lane.Prox.K12Shape.foldD_full_shape
#print axioms FlashVerify.Lane.Prox.K12Shape.batchPlan_of
#print axioms FlashVerify.Lane.Prox.K12Shape.foldPlan_of
#print axioms FlashVerify.Lane.Prox.K12Shape.switchGuards_did
#print axioms FlashVerify.Lane.Prox.K12Shape.switchPlan_of
#print axioms FlashVerify.Lane.Prox.K12Shape.switchPlan_of_short
#print axioms FlashVerify.Lane.Prox.K12Shape.nextPlan_of
#print axioms FlashVerify.Lane.Prox.K12Shape.stagesPlan_of
#print axioms FlashVerify.Lane.Prox.K12Shape.publicPlan_of
#print axioms FlashVerify.Lane.Prox.K12Shape.stagesPlan_length
#print axioms FlashVerify.Lane.Prox.K12Shape.finishThin_enter
#print axioms FlashVerify.Lane.Prox.K12Shape.firstPublicPlan_of
#print axioms FlashVerify.Lane.Prox.K12Shape.array_modify_preserves
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_closeLedgers
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_begun
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_withGroup
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_stSent
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_admitted
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_joined
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_withRow
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_withRows
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_ledgerShut
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_spent
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_beginRunP
#print axioms FlashVerify.Lane.Prox.K12Shape.storeOrder_foldD
#print axioms FlashVerify.Lane.Prox.K12Shape.bat_order
#print axioms FlashVerify.Lane.Prox.K12Shape.batJ_order
#print axioms FlashVerify.Lane.Prox.K12Shape.foldJ_order
#print axioms FlashVerify.Lane.Prox.K12Shape.switchDid_order
#print axioms FlashVerify.Lane.Prox.K12Shape.switchBehindJ_order
#print axioms FlashVerify.Lane.Prox.K12Shape.baseJ5_order
#print axioms FlashVerify.Lane.Prox.K12Shape.stages_order
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_order
#print axioms FlashVerify.Lane.Prox.K12Shape.passing_checks
#print axioms FlashVerify.Lane.Prox.K12Shape.stages_order_trace
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_order_trace
#print axioms FlashVerify.Lane.Prox.K12Shape.switchJoined_did
#print axioms FlashVerify.Lane.Prox.K12Shape.switchStores_did
#print axioms FlashVerify.Lane.Prox.K12Shape.switchClosing_did
#print axioms FlashVerify.Lane.Prox.K12Shape.storeClosing_combine
#print axioms FlashVerify.Lane.Prox.K12Shape.traversal_checks
#print axioms FlashVerify.Lane.Prox.K12Shape.proof_1_2_traversal
#print axioms FlashVerify.Lane.Prox.K12Shape.proof_2_9_traversal
#print axioms FlashVerify.Lane.Prox.K12Shape.proof_2_10_traversal
#print axioms FlashVerify.Lane.Prox.K12Shape.proof_3_2_traversal
#print axioms FlashVerify.Lane.Prox.K12Shape.key_1_5_traversal
#print axioms FlashVerify.Lane.Prox.K12Shape.key_2_9_traversal
#print axioms FlashVerify.Lane.Prox.K12Shape.key_2_10_traversal
#print axioms FlashVerify.Lane.Prox.K12Shape.key_3_2_traversal
#print axioms FlashVerify.Lane.Prox.K12Shape.link_7_traversal
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
-- Guarded K12 composition and the first-chain producer/K2 wrappers (K12-6d).
-- K12-6d entry, first-chain wrappers and conditional 25-link composition.
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.element_words
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.element_canon
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.tensorRaw_canon
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.sourceRaw_canon
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.tensor_encoded
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.source_encoded
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.source_eq
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.tensorWords_length
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.sourceWords_length
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.sourceVector_toList
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.sourceWords_eval
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.secWords_length
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.secWords_eval
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.sourceVector_eval
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.soundness
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.padded_prefix
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.formTensor_abs
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.formInput_abs
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.formTensor_eval
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.formInput_eval
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.formInput_small
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.entry_soundness
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.entry_completeness
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.eval_soundness
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.eval_completeness
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.eval_core
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.settle_source
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.read_source
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.circuit
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.entryCircuit
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.evalCircuit
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.blob_cells_planShape
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.kept_encoded
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.keptVector_eval
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.read_kept
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.keptSoundness
#print axioms FlashVerify.Lane.Prox.K12DeltaWire.keptCircuit
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.closingKs_eq
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.closingKs_length
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.closing_gamma_count
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.closingCells_eq
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.laterKs_length
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.last_link_no_later_closing
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.stageKs_eq
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.stage_gamma_count
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.with_base_zero_count
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.outputCells_eq
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.bareCoreCells_eq
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.core_with_closings
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.fits_split
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.Layout.list_sound
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.decode
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.decoded_size
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.hashCalls_eq
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.hashCalls_boundary
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.check_fits
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.check_soundness
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.check_completeness
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.soundness
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.decoded
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.read_component
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.read_core
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.core_unique
#print axioms FlashVerify.Lane.Prox.K12Settle.contribution_advance
#print axioms FlashVerify.Lane.Prox.K12Settle.accumulator_start
#print axioms FlashVerify.Lane.Prox.K12Settle.accumulator_step
#print axioms FlashVerify.Lane.Prox.K12Settle.accumulator_done
#print axioms FlashVerify.Lane.Prox.K12Settle.claimAt_actual
#print axioms FlashVerify.Lane.Prox.K12Settle.accumulator_claimAt
#print axioms FlashVerify.Lane.Prox.K12Settle.accumulator_words
#print axioms FlashVerify.Lane.Prox.K12Settle.claimAt_replace_c
#print axioms FlashVerify.Lane.Prox.K12Settle.stored_stage_folds
#print axioms FlashVerify.Lane.Prox.K12Settle.stored_base_cells
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.tensorLayout_length
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.blobLength_eq
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.blobLength_ge_two
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.secLength_eq
#print axioms FlashVerify.Lane.Prox.K12Settle.accumulator_seq_step
#print axioms FlashVerify.Lane.Prox.K12Settle.accumulator_runFrom
#print axioms FlashVerify.Lane.Prox.K12Settle.accumulator_segment
#print axioms FlashVerify.Lane.Prox.K12DeltaRead.circuit
#print axioms FlashVerify.Lane.Prox.K12Settle.canonArray_modify
#print axioms FlashVerify.Lane.Prox.K12Settle.canonArray_spread
#print axioms FlashVerify.Lane.Prox.K12Settle.canonArray_tensor
#print axioms FlashVerify.Lane.Prox.K12Settle.canonArray_fold
#print axioms FlashVerify.Lane.Prox.K12Settle.canonArray_form
#print axioms FlashVerify.Lane.Prox.K12Settle.writeOut_canonical
#print axioms FlashVerify.Lane.Prox.K12Settle.triple_canonical
#print axioms FlashVerify.Lane.Prox.K12Settle.actualClaim_canonical
#print axioms FlashVerify.Lane.Prox.K12Settle.accumulator_words_actual
/- K12-ST: deferred claim arithmetic and collision-tolerant Delta reads. -/

/-! PX-R: parametric assertion, pad and member scans, context reads. -/
/-! PX-R continuation: query, complete coefficient fold, numeric shape checks and pad scan. -/
/- Fixed-layout rowL assembly: constraints imply all eight upstream clauses. -/
#print axioms FlashVerify.Lane.Prox.Record.lock_soundness
#print axioms FlashVerify.Lane.Prox.Record.lock_completeness
#print axioms FlashVerify.Lane.Prox.Record.projectedLock_soundness
#print axioms FlashVerify.Lane.Prox.Record.projectedLock_completeness
#print axioms FlashVerify.Lane.Prox.Record.zeroCells_eval
#print axioms FlashVerify.Lane.Prox.Record.onePairCells_eval
#print axioms FlashVerify.Lane.Prox.Record.tensorShapeCells_eval
#print axioms FlashVerify.Lane.Prox.Record.entryShapeCells_eval
#print axioms FlashVerify.Lane.Prox.Record.formShapeCells_eval
#print axioms FlashVerify.Lane.Prox.Record.termShapeCells_eval
#print axioms FlashVerify.Lane.Prox.Record.singleShapeCells_eval
#print axioms FlashVerify.Lane.Prox.Record.runShapeCells_eval
#print axioms FlashVerify.Lane.Prox.Record.mainFormShapeCells_eval
#print axioms FlashVerify.Lane.Prox.Record.rowShapeCells_eval
#print axioms FlashVerify.Lane.Prox.Record.shapeInput_eval
#print axioms FlashVerify.Lane.Prox.Record.rowInput_eval
#print axioms FlashVerify.Lane.Prox.Record.struct_pair_eval
#print axioms FlashVerify.Lane.Prox.Record.struct_vector_get_eval
#print axioms FlashVerify.Lane.Prox.Record.assembly_soundness
#print axioms FlashVerify.Lane.Prox.Record.assembly_completeness
#print axioms FlashVerify.Lane.Prox.Record.list_all_congr_mem
#print axioms FlashVerify.Lane.Prox.Record.tensorShapeCells_vars
#print axioms FlashVerify.Lane.Prox.Record.tensorPair_prefix
#print axioms FlashVerify.Lane.Prox.Record.tensorShapeCells_order
#print axioms FlashVerify.Lane.Prox.Record.formShapeCells_fits
#print axioms FlashVerify.Lane.Prox.Record.runShapeCells_size
#print axioms FlashVerify.Lane.Prox.Record.runShapeCells_inside
#print axioms FlashVerify.Lane.Prox.Record.rowShapeTest_iff
#print axioms FlashVerify.Lane.Prox.Record.rowShapeCells_test
#print axioms FlashVerify.Lane.Prox.Record.tensorPairsView_eval
#print axioms FlashVerify.Lane.Prox.Record.tensorPairs_soundness
#print axioms FlashVerify.Lane.Prox.Record.tensorPairs_completeness
#print axioms FlashVerify.Lane.Prox.Record.formPairs_soundness
#print axioms FlashVerify.Lane.Prox.Record.formPairs_completeness
#print axioms FlashVerify.Lane.Prox.Record.rowPairs_soundness
#print axioms FlashVerify.Lane.Prox.Record.rowPairs_completeness
#print axioms FlashVerify.Lane.Prox.Record.rowL_of_components
#print axioms FlashVerify.Lane.Prox.Record.contextMemberInput_eval
#print axioms FlashVerify.Lane.Prox.Record.rowL_soundness
#print axioms FlashVerify.Lane.Prox.Record.rowL_completeness
#print axioms FlashVerify.Lane.Prox.K12SliceFold.zero_value
#print axioms FlashVerify.Lane.Prox.K12SliceFold.element_value
#print axioms FlashVerify.Lane.Prox.K12SliceFold.getD_eval
#print axioms FlashVerify.Lane.Prox.K12SliceFold.sound
#print axioms FlashVerify.Lane.Prox.K12SliceFold.calls_eq
#print axioms FlashVerify.Lane.Prox.K12SliceFold.circuit_localLength
#print axioms FlashVerify.Lane.Prox.K12SliceFold.upstream
#print axioms FlashVerify.Lane.Prox.K12SliceFold.lowWeights_fixK
#print axioms FlashVerify.Lane.Prox.K12SliceFold.pairsVal_wVal
#print axioms FlashVerify.Lane.Prox.K12SliceFold.tensor_upstream
#print axioms FlashVerify.Lane.Prox.K12SliceFold.fromSource_pairs
#print axioms FlashVerify.Lane.Prox.K12SliceFold.fromSource_eval
#print axioms FlashVerify.Lane.Prox.K12SliceFold.fromSource_upstream
#print axioms FlashVerify.Lane.Prox.K12SliceFold.leaf
#print axioms FlashVerify.Lane.Prox.K12SliceFold.node
#print axioms FlashVerify.Lane.Prox.K12SliceFold.build
#print axioms FlashVerify.Lane.Prox.K12SliceFold.circuit
#print axioms FlashVerify.Lane.Prox.K12SliceFold.one
#print axioms FlashVerify.Lane.Prox.K12SliceFold.tail
#print axioms FlashVerify.Lane.Prox.K12SliceFold.tensor
/- K12-ST: deferred claim arithmetic and collision-tolerant Delta reads. -/
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.pairForm_sameView
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.pairForm_base_guard
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.sameView_not_base_formFits
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.fixLowShared_shapes
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.fixLow_tensors
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.fixLow_shape
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.fixLow_shape_independent
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.fits_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.front_pad_guard_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.foldRowFits_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.formFits_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Switch.shapeFacts_with_sameShape
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Switch.carried_g29_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.scale_view_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.plus_view_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.addForm_view_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.insertChoice_view_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.sameDeltaValue_of_split
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.fixLow_value_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.fixLow_view_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.claimAt_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.base_decide_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.foldWitness_order
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ordered_sameView_not_fold_closed
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Composition.steps_transport
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Composition.guarded_kind_transport
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Composition.guarded_kind_outcomes
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.front_padClause_is
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.PadFrame.padClause
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.frontPadsZero_of_padClause
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Switch.carried_frontPadsZero
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.PadFrame.withRow
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.PadFrame.trans
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.PadFrame.withRows
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.canon_add
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.canon_modify
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.canon_spread
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.canon_tensor_addTo
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.canon_fold
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.canon_writeOut
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.dense_congr_of_delta
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ClaimRel.replace
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.sameView_of_delta
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.foldOutput_claimRel
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.fixOk_of_formFits
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.all_congr_rel
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowInB_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowL_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Composition.blockStep_decide_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Composition.base_partTransport
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.source_dimensions
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.zero_cut_count
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.one_cut_count
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.zero_producer_count
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.one_producer_count
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.zero_producer_plain
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.one_producer_plain
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.no_seed_independent_row_recipe
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.zero_batch_count
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.one_batch_count
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.no_seed_independent_c_recipe
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.zero_batch_fits
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.one_batch_fits
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.first_fold_count
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.zero_closed_count
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.one_closed_count
#print axioms FlashVerify.Lane.Prox.K12Shape.EntryObstruction.no_seed_independent_closed_recipe
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
-- Guarded K12 composition and the first-chain producer/K2 wrappers (K12-6d).
-- K12-6d entry, first-chain wrappers and conditional 25-link composition.

#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.canon_list_fold
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.entry_canonical
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.entry_eq_of_delta
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.foldl_congr_rel
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.row_coefficient_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowL_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.formObs_eq_iff
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.sequiv_equivalence
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.tableBits_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.tableThere_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowL_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.frontL_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.list_rel_of_map_eq
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowRel_of_obs
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.frontStatement_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.array_obs_get
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.forM_congr_rel
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.openClaims_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.frontE_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.front_decide_checks
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.frontChecks_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.partTransport_of_decide
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.front_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Switch.carried_front_clause
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.cancelForm_order
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.cancelForm_value
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.cancelForm_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.cancelForm_split
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.cancelForm_insert_val
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.insertChoice_not_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.behind_inputs_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.behind_inputs_order
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.behind_both_succeed
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.behind_coefficients_differ
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.behind_returns
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.behind_output_coefficient
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.passCoefficient_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.behind_outputs_not_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction.behind_not_partTransport

-- PX-R fixed-layout row assembly and PX-R2 front integration.
#print axioms FlashVerify.Lane.Prox.RecordFront.empty_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.empty_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.both_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.both_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.sequence_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.project_soundness
#print axioms FlashVerify.Lane.Prox.RecordFront.project_completeness
#print axioms FlashVerify.Lane.Prox.RecordFront.left_eval
#print axioms FlashVerify.Lane.Prox.RecordFront.right_eval
#print axioms FlashVerify.Lane.Prox.RecordFront.mem_activeRows
#print axioms FlashVerify.Lane.Prox.RecordFront.rows_of_fullFront
#print axioms FlashVerify.Lane.Prox.RecordFront.guarded_front_of_fullFront
#print axioms FlashVerify.Lane.Prox.RecordFront.rowView_rows
#print axioms FlashVerify.Lane.Prox.RecordFront.rowView_tableBits
#print axioms FlashVerify.Lane.Prox.RecordFront.rowView_tableThere
#print axioms FlashVerify.Lane.Prox.RecordFront.rowView_placeFits
#print axioms FlashVerify.Lane.Prox.RecordFront.rowView_rowL
#print axioms FlashVerify.Lane.Prox.RecordFront.publicCodeCells_abs
#print axioms FlashVerify.Lane.Prox.RecordFront.rowContextOf_abs
/-! K12-ST: runtime single-entry folds and scalar-only closing schedules. -/
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.coins_soundness
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.scalar_native
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.coins_completeness
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.coins_length
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.first_link_coin_cells
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.all_link_coin_cells
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.high_eval
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.fromBits_eval
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.quotient_lt
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.high_bits
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.high_value
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.factor_eval
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.factor_bit
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.factors_eval
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.factors_value
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.foldl_mul
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.eqVal_ofFn
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.weight_upstream
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.product_length
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.main_output
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.soundness
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.completeness
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.localLength
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.circuit_length
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.upstream
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.many_soundness
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.many_completeness
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.many_length
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.query_soundness
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.query_completeness
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.query_length
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.query_upstream
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.vector_soundness
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.vector_completeness
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.vector_length
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.entries_fold_sum
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.vector_entries
#print axioms FlashVerify.Lane.Prox.K12SettleSingle.vector_core
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.tensor_insert_zero
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.form_insert_zero
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.closing_lift
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.tensor_insert_row
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.form_insert_row
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.closing_lift_row
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.carryClose_value
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.closing_step_value
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.closing_step_row_value
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.run_value
#print axioms FlashVerify.Lane.Prox.K12SettleSchedule.run_fold_value
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.closing_main_rows
#print axioms FlashVerify.Lane.Prox.K12SettlePlan.closing_main_row_bits
/- K12-ST: deferred claim arithmetic and collision-tolerant Delta reads. -/
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.shapeRel_refl
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.widthView_of_exact
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.widthView_zeroComplete
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.widthView_base_dense
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.widthView_base_formFits
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.claimAt_widthView
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowShape_insert_bound
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.front_shape_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.stateShape_pendingFits
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_input_shape
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_input_order
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_input_rel
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_succeeds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_returns
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_output_bad_fit
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_output_entries
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_oracle_width
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_output_not_shape
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_row_not_in
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_group_ok
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.unit_layout_small
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction.behind_not_shape_partTransport

#print axioms FlashVerify.Lane.Prox.K12Shape.layout_stage_width
#print axioms FlashVerify.Lane.Prox.K12Shape.claim_stage_width
#print axioms FlashVerify.Lane.Prox.K12Shape.claim_stored_width_bound
#print axioms FlashVerify.Lane.Prox.K12Shape.bat_layout
#print axioms FlashVerify.Lane.Prox.K12Shape.bat_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.bat_safe_at_stage
#print axioms FlashVerify.Lane.Prox.K12Shape.batJ_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.batJ_stored_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.foldD_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.foldD_formFits
#print axioms FlashVerify.Lane.Prox.K12Shape.foldJ_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.csTest_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.switchEnvelope_lift
#print axioms FlashVerify.Lane.Prox.K12Shape.switchFrame_noKept
#print axioms FlashVerify.Lane.Prox.K12Shape.switchFrame_envelope
#print axioms FlashVerify.Lane.Prox.K12Shape.g28_restE
#print axioms FlashVerify.Lane.Prox.K12Shape.g28_restF
#print axioms FlashVerify.Lane.Prox.K12Shape.switch_carried_g28
#print axioms FlashVerify.Lane.Prox.K12Shape.switch_main_generator_g28
#print axioms FlashVerify.Lane.Prox.K12Shape.switch_mask_generator_g28
#print axioms FlashVerify.Lane.Prox.K12Shape.switch_generators_g28
#print axioms FlashVerify.Lane.Prox.K12Shape.switchRows_g28_noKept
#print axioms FlashVerify.Lane.Prox.K12Shape.switchRows_g28_of_dimensions
#print axioms FlashVerify.Lane.Prox.K12Shape.bat_inOrder
#print axioms FlashVerify.Lane.Prox.K12Shape.batJ_inOrder
#print axioms FlashVerify.Lane.Prox.K12Shape.noKept_all
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_bat_stored_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.switchTarget_lift_bounds
#print axioms FlashVerify.Lane.Prox.K12Shape.switchRows_g28_of_target
#print axioms FlashVerify.Lane.Prox.K12Shape.tensorOk_iff
#print axioms FlashVerify.Lane.Prox.K12Shape.formOk_iff
#print axioms FlashVerify.Lane.Prox.K12Shape.formFits_of_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.base_formFits_of_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.formOk_subset
#print axioms FlashVerify.Lane.Prox.K12Shape.formOk_empty
#print axioms FlashVerify.Lane.Prox.K12Shape.formOk_plus
#print axioms FlashVerify.Lane.Prox.K12Shape.formOk_scale
#print axioms FlashVerify.Lane.Prox.K12Shape.formOk_plain_tensor
#print axioms FlashVerify.Lane.Prox.K12Shape.tensorBelow_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.formFits_congr_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.safe_of_fit
#print axioms FlashVerify.Lane.Prox.K12Shape.safe_fit
#print axioms FlashVerify.Lane.Prox.K12Shape.safe_empty
#print axioms FlashVerify.Lane.Prox.K12Shape.safe_plus
#print axioms FlashVerify.Lane.Prox.K12Shape.safe_scale
#print axioms FlashVerify.Lane.Prox.K12Shape.safe_addEntry
#print axioms FlashVerify.Lane.Prox.K12Shape.safe_fixLow
#print axioms FlashVerify.Lane.Prox.K12Shape.safe_insertChoice
#print axioms FlashVerify.Lane.Prox.K12Shape.safe_switchLift
#print axioms FlashVerify.Lane.Prox.K12Shape.safe_omit
#print axioms FlashVerify.Lane.Prox.K12Shape.produced_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.produced_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroPadding_shape
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroPadding_order
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_order
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroPadding_value
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_value
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_view
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_formFits
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_wrong_width
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_changes_exact_shape
#print axioms FlashVerify.Lane.Prox.K12Shape.foldRowFitsS_of_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.foldRowFits_of_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.foldRowFits_decided
#print axioms FlashVerify.Lane.Prox.K12Shape.g28_of_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.g28_decided
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_g28
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_foldRowFits
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_base_formFits
#print axioms FlashVerify.Lane.Prox.K12Shape.normalizedView_fixLow
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroComplete_fold_view
#print axioms FlashVerify.Lane.Prox.K12BaseValue.formFits_of_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.batch_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.batch_closing_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.normalizedView_refl
#print axioms FlashVerify.Lane.Prox.K12Shape.normalizedView_symm
#print axioms FlashVerify.Lane.Prox.K12Shape.normalizedView_trans
#print axioms FlashVerify.Lane.Prox.K12Shape.normalizedView_scale
#print axioms FlashVerify.Lane.Prox.K12Shape.normalizedView_plus
#print axioms FlashVerify.Lane.Prox.K12Shape.normalizedView_addForm
#print axioms FlashVerify.Lane.Prox.K12Shape.normalizedView_insertChoice
#print axioms FlashVerify.Lane.Prox.K12Shape.normalizedView_formFits
#print axioms FlashVerify.Lane.Prox.K12Shape.all_stored_width_bounds
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_width_bounds
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_maker_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_fold_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_base_certificate
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
-- Guarded K12 composition and the first-chain producer/K2 wrappers (K12-6d).
-- K12-6d entry, first-chain wrappers and conditional 25-link composition.
-- K12-6S source/store propagation and actual first-chain fold guards.
#print axioms FlashVerify.Lane.Prox.K12Shape.frameValid_empty
#print axioms FlashVerify.Lane.Prox.K12Shape.FrameValid.same
#print axioms FlashVerify.Lane.Prox.K12Shape.FrameValid.oneGroup
#print axioms FlashVerify.Lane.Prox.K12Shape.FrameValid.withGroup
#print axioms FlashVerify.Lane.Prox.K12Shape.FrameValid.withRow
#print axioms FlashVerify.Lane.Prox.K12Shape.FrameValid.joined
#print axioms FlashVerify.Lane.Prox.K12Shape.FrameValid.begun
#print axioms FlashVerify.Lane.Prox.K12Shape.groundKeeps_frame
#print axioms FlashVerify.Lane.Prox.K12Shape.stKeeps_frame
#print axioms FlashVerify.Lane.Prox.K12Shape.first_chain_frameValid
#print axioms FlashVerify.Lane.Prox.K12Shape.oracleValid_same
#print axioms FlashVerify.Lane.Prox.K12Shape.oracleValid_sent
#print axioms FlashVerify.Lane.Prox.K12Shape.groundKeeps_oracle
#print axioms FlashVerify.Lane.Prox.K12Shape.stKeeps_oracle
#print axioms FlashVerify.Lane.Prox.K12Shape.first_chain_oracleValid
#print axioms FlashVerify.Lane.Prox.K12Shape.samplesOn_of_good
#print axioms FlashVerify.Lane.Prox.K12Shape.FrameValid.inOrder
#print axioms FlashVerify.Lane.Prox.K12Shape.first_chain_inOrder
#print axioms FlashVerify.Lane.Prox.K12Shape.beginRun_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.beginRun_batch_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.beginRun_fold_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.call_inOrder
#print axioms FlashVerify.Lane.Prox.K12Shape.calls_inOrder
#print axioms FlashVerify.Lane.Prox.K12Shape.calls_openOrd
#print axioms FlashVerify.Lane.Prox.K12Shape.samplesPure_iff
#print axioms FlashVerify.Lane.Prox.K12Shape.samplesPure_modify
#print axioms FlashVerify.Lane.Prox.K12Shape.samplesPure_sent
#print axioms FlashVerify.Lane.Prox.K12Shape.samplesPure_closeLedgers
#print axioms FlashVerify.Lane.Prox.K12Shape.rowsFor_plain
#print axioms FlashVerify.Lane.Prox.K12Shape.call_samplesPure
#print axioms FlashVerify.Lane.Prox.K12Shape.calls_samplesPlain
#print axioms FlashVerify.Lane.Prox.K12Shape.calls_sourceValid
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_sourceValid
#print axioms FlashVerify.Lane.Prox.K12Shape.mainOk_of_plain
#print axioms FlashVerify.Lane.Prox.K12Shape.runRows_mainOk
#print axioms FlashVerify.Lane.Prox.K12Shape.source_batch_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.member_main_width
#print axioms FlashVerify.Lane.Prox.K12Shape.mainOk_of_plain_present
#print axioms FlashVerify.Lane.Prox.K12Shape.runRows_mainOk_present
#print axioms FlashVerify.Lane.Prox.K12Shape.source_batch_safe_noKept
#print axioms FlashVerify.Lane.Prox.K12Shape.begin_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.calls_sourceTrace
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_sourceTrace
#print axioms FlashVerify.Lane.Prox.K12Shape.first_chain_sourceValid
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_sourceTrace_from_start
#print axioms FlashVerify.Lane.Prox.K12Shape.first_public_step
#print axioms FlashVerify.Lane.Prox.K12Shape.first_closing_public_guard
#print axioms FlashVerify.Lane.Prox.K12Shape.first_closing_fold_guard
#print axioms FlashVerify.Lane.Prox.K12Shape.first_closing_batch_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.first_closing_fixed_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.first_closing_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.first_closing_shapeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.samplesPlain_of_plain
#print axioms FlashVerify.Lane.Prox.K12Shape.shared_eight_sourceValid
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_sourceTrace_after_eight
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_sourceTrace_following
#print axioms FlashVerify.Lane.Prox.K12Shape.shared_seat_sourceTrace
#print axioms FlashVerify.Lane.Prox.K12Shape.shared_pair_sourceTraces
#print axioms FlashVerify.Lane.Prox.K12Shape.own_second_sourceValid
#print axioms FlashVerify.Lane.Prox.K12Shape.own_entry_sourceValid
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_sourceTrace_at_own
#print axioms FlashVerify.Lane.Prox.K12Shape.first_chain_end_sourceValid
#print axioms FlashVerify.Lane.Prox.K12Shape.own_entry_from_start₃
#print axioms FlashVerify.Lane.Prox.K12Shape.proof_own_entry_sources
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowsRel_refl
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowL_rows
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowL_terms_ok
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowL_safe
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.addRow_rows
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.addRows_rows
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.switch_addRow_guard
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.switch_addRow_rows
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.switch_addRow_safe
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.runRows_rows
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.beginRun_rows
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.batch_rows_safe
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.front_rows_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_rowL
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_group_ok
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_rows
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_shape
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_order
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_input_rel
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_succeeds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_returns
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_output_dimensions
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_output_bad_fit
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.wide_not_shape
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction.behind_not_rows_partTransport
-- K12-CI: collected maker bounds and full stored-state BASE transport.
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.planBounds_stage
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.planBounds_fold
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.planBounds_switch
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.proof_1_2_planBounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.proof_2_9_planBounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.proof_2_10_planBounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.proof_3_2_planBounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.key_1_5_planBounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.key_2_9_planBounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.key_2_10_planBounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.key_3_2_planBounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.link_7_planBounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.planRel_refl
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowIn_indices
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowL_bounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.front_plan_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.rowBounds_terms_ok
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.runRows_forall
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.runRows_terms_ok
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.batch_checkpoint_safe
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.boundedFormView_scale
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.boundedFormView_plus
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.boundedFormView_fixLow
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.boundedFormView_insertChoice
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.boundedFormView_switchLift
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.list_modify_all
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.list_modify_obs
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.maskSpent_extends
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.maskSpent_tableBits
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.maskSpent_layout
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.maskSpent_obs
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.baseDone_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.baseDone_invariant
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.baseDone_planRel
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.claimObs_fields
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.passObs_claim
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.lastMember_k
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.base_dense_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.lastPairOk_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.baseReady_of_success
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.BaseReady.success
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.BaseReady.view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.base_view
/-! PX-R: parametric assertion, pad and member scans, context reads. -/
/-! PX-R continuation: query, complete coefficient fold, numeric shape checks and pad scan. -/
/- Fixed-layout rowL assembly: constraints imply all eight upstream clauses. -/
-- PX-R: shape computation over varying metadata.
#print axioms FlashVerify.Lane.Prox.Record.tensorGeometry_power
#print axioms FlashVerify.Lane.Prox.Record.flag_one
#print axioms FlashVerify.Lane.Prox.Record.gate_flag
#print axioms FlashVerify.Lane.Prox.Record.compare_flag
#print axioms FlashVerify.Lane.Prox.Record.tensorGeometry_value
#print axioms FlashVerify.Lane.Prox.Record.tensorGeometry_soundness
#print axioms FlashVerify.Lane.Prox.Record.tensorGeometry_complete_value
#print axioms FlashVerify.Lane.Prox.Record.tensorGeometry_completeness
#print axioms FlashVerify.Lane.Prox.Record.denseVars_nodup
#print axioms FlashVerify.Lane.Prox.Record.tensorOrder_value
#print axioms FlashVerify.Lane.Prox.Record.tensorOrder_soundness
#print axioms FlashVerify.Lane.Prox.Record.tensorOrder_completeness
#print axioms FlashVerify.Lane.Prox.Record.gatedRecord_soundness
#print axioms FlashVerify.Lane.Prox.Record.gatedRecord_completeness
#print axioms FlashVerify.Lane.Prox.Record.shapeTableInput_eval
#print axioms FlashVerify.Lane.Prox.Record.shapeTableInput_spec
#print axioms FlashVerify.Lane.Prox.Record.oracleTableValue_bound
#print axioms FlashVerify.Lane.Prox.Record.membership_upstream
#print axioms FlashVerify.Lane.Prox.Record.placeFits_value
#print axioms FlashVerify.Lane.Prox.Record.placeFits_soundness
#print axioms FlashVerify.Lane.Prox.Record.placeFits_members
#print axioms FlashVerify.Lane.Prox.Record.placeFits_oracle_bounds
#print axioms FlashVerify.Lane.Prox.Record.membership_flag_of_member
#print axioms FlashVerify.Lane.Prox.Record.placeFits_complete_value
#print axioms FlashVerify.Lane.Prox.Record.placeFits_read_domain
#print axioms FlashVerify.Lane.Prox.Record.placeFits_completeness
#print axioms FlashVerify.Lane.Prox.Record.run_endpoint_bound
#print axioms FlashVerify.Lane.Prox.Record.runBounds_value
#print axioms FlashVerify.Lane.Prox.Record.runBounds_soundness
#print axioms FlashVerify.Lane.Prox.Record.runBounds_complete_value
#print axioms FlashVerify.Lane.Prox.Record.runBounds_completeness
#print axioms FlashVerify.Lane.Prox.Record.runBounds_upstream
#print axioms FlashVerify.Lane.Prox.Record.vector_prefix_all
#print axioms FlashVerify.Lane.Prox.Record.formTensor_dimension
#print axioms FlashVerify.Lane.Prox.Record.formTensor_soundness
#print axioms FlashVerify.Lane.Prox.Record.formTensor_completeness
#print axioms FlashVerify.Lane.Prox.Record.formShape_value
#print axioms FlashVerify.Lane.Prox.Record.formShape_soundness
#print axioms FlashVerify.Lane.Prox.Record.formShape_completeness
#print axioms FlashVerify.Lane.Prox.Record.project_soundness
#print axioms FlashVerify.Lane.Prox.Record.project_completeness
#print axioms FlashVerify.Lane.Prox.Record.discard_soundness
#print axioms FlashVerify.Lane.Prox.Record.discard_completeness
#print axioms FlashVerify.Lane.Prox.Record.both_soundness
#print axioms FlashVerify.Lane.Prox.Record.both_completeness
#print axioms FlashVerify.Lane.Prox.Record.withResult_soundness
#print axioms FlashVerify.Lane.Prox.Record.withResult_completeness
#print axioms FlashVerify.Lane.Prox.Record.termPlaceView_eval
#print axioms FlashVerify.Lane.Prox.Record.termShape_soundness
#print axioms FlashVerify.Lane.Prox.Record.termShape_completeness
#print axioms FlashVerify.Lane.Prox.Record.singlePlaceView_eval
#print axioms FlashVerify.Lane.Prox.Record.singleShape_soundness
#print axioms FlashVerify.Lane.Prox.Record.singleShape_completeness
#print axioms FlashVerify.Lane.Prox.Record.runNumericView_eval
#print axioms FlashVerify.Lane.Prox.Record.runLastView_eval
#print axioms FlashVerify.Lane.Prox.Record.runShape_of_spec
#print axioms FlashVerify.Lane.Prox.Record.mainFormPlaceView_eval
#print axioms FlashVerify.Lane.Prox.Record.mainFormBitsView_eval
#print axioms FlashVerify.Lane.Prox.Record.mainFormShape_of_spec
#print axioms FlashVerify.Lane.Prox.Record.gatedScan_soundness
#print axioms FlashVerify.Lane.Prox.Record.gatedScanInput_eval
#print axioms FlashVerify.Lane.Prox.Record.gatedScan_completeness
#print axioms FlashVerify.Lane.Prox.Record.rowTags_soundness
#print axioms FlashVerify.Lane.Prox.Record.rowTags_completeness
#print axioms FlashVerify.Lane.Prox.Record.rowTagsView_eval
#print axioms FlashVerify.Lane.Prox.Record.packTerm_eval
#print axioms FlashVerify.Lane.Prox.Record.packSingle_eval
#print axioms FlashVerify.Lane.Prox.Record.packRun_eval
#print axioms FlashVerify.Lane.Prox.Record.packMainForm_eval
#print axioms FlashVerify.Lane.Prox.Record.rowTermView_eval
#print axioms FlashVerify.Lane.Prox.Record.rowSingleView_eval
#print axioms FlashVerify.Lane.Prox.Record.rowRunView_eval
#print axioms FlashVerify.Lane.Prox.Record.rowMainFormView_eval
#print axioms FlashVerify.Lane.Prox.Record.rowShape_of_spec
#print axioms FlashVerify.Lane.Prox.Record.generalContextView_eval
#print axioms FlashVerify.Lane.Prox.Record.generalGroupRecordView_eval
#print axioms FlashVerify.Lane.Prox.Record.generalShapeView_eval
#print axioms FlashVerify.Lane.Prox.Record.generalMemberView_eval
#print axioms FlashVerify.Lane.Prox.Record.generalRowL_of_spec
#print axioms FlashVerify.Lane.Prox.Record.rowLGeneral_soundness
#print axioms FlashVerify.Lane.Prox.Record.generalMemberPack_eval
#print axioms FlashVerify.Lane.Prox.Record.rowLGeneral_completeness
#print axioms FlashVerify.Lane.Prox.Record.rowLGeneralHonest_of_parts
#print axioms FlashVerify.Lane.Prox.Record.rowCodeFrame_logEll
#print axioms FlashVerify.Lane.Prox.Record.rowStatementFrame_tableBits
#print axioms FlashVerify.Lane.Prox.Record.rowStatementFrame_tableThere
#print axioms FlashVerify.Lane.Prox.Record.rowStatementFrame_placeFits
#print axioms FlashVerify.Lane.Prox.Record.rowStatementFrame_pads
#print axioms FlashVerify.Lane.Prox.Record.rowStatementFrame_groups
#print axioms FlashVerify.Lane.Prox.Record.rowStatementFrame_rowL
#print axioms FlashVerify.Lane.Prox.Record.rowL_of_read_view

/-! PX-R: varying-metadata front dispatch and stored code instantiation. -/
#print axioms FlashVerify.Lane.Prox.RecordFront.frontRowChecked_spec
#print axioms FlashVerify.Lane.Prox.RecordFront.frontRowChecked_assumptions
#print axioms FlashVerify.Lane.Prox.RecordFront.frontRowChecked_general
#print axioms FlashVerify.Lane.Prox.RecordFront.frontRowChecked_layout_independent
#print axioms FlashVerify.Lane.Prox.RecordFront.frontRow_general_main
#print axioms FlashVerify.Lane.Prox.RecordFront.frontRow_main_layout_independent
#print axioms FlashVerify.Lane.Prox.RecordFront.frontRow_general_honest
#print axioms FlashVerify.Lane.Prox.RecordFront.storedCodeBounds
#print axioms FlashVerify.Lane.Prox.RecordFront.storedCodeSizes
#print axioms FlashVerify.Lane.Prox.RecordFront.storedCodeLengths
#print axioms FlashVerify.Lane.Prox.RecordFront.guarded_front_stored_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordFront.storedFrontPlan_ok
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_front_of_circuit
-- PX-R fixed-layout row assembly and PX-R2 front integration.
-- PX-R4: group/member reads and BASE oracle-pair validation.
#print axioms FlashVerify.Lane.Prox.RecordGroup.public_soundness
#print axioms FlashVerify.Lane.Prox.RecordGroup.public_completeness
#print axioms FlashVerify.Lane.Prox.RecordGroup.newGroup_of_spec
#print axioms FlashVerify.Lane.Prox.RecordGroup.value
#print axioms FlashVerify.Lane.Prox.RecordGroup.soundness
#print axioms FlashVerify.Lane.Prox.RecordGroup.completeness
#print axioms FlashVerify.Lane.Prox.RecordGroup.selected_inputOf
#print axioms FlashVerify.Lane.Prox.RecordGroup.record_of_spec
#print axioms FlashVerify.Lane.Prox.RecordGroup.groupValue_record
#print axioms FlashVerify.Lane.Prox.RecordGroup.record_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordBasePair.one_soundness
#print axioms FlashVerify.Lane.Prox.RecordBasePair.one_completeness
#print axioms FlashVerify.Lane.Prox.RecordBasePair.oneRowEach_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBasePair.shapeGate_soundness
#print axioms FlashVerify.Lane.Prox.RecordBasePair.shapeGate_completeness
#print axioms FlashVerify.Lane.Prox.RecordBasePair.present_yes
#print axioms FlashVerify.Lane.Prox.RecordBasePair.many_zero
#print axioms FlashVerify.Lane.Prox.RecordBasePair.member_soundness
#print axioms FlashVerify.Lane.Prox.RecordBasePair.member_completeness
#print axioms FlashVerify.Lane.Prox.RecordBasePair.mask_soundness
#print axioms FlashVerify.Lane.Prox.RecordBasePair.mask_completeness
#print axioms FlashVerify.Lane.Prox.RecordBasePair.oracle_length
#print axioms FlashVerify.Lane.Prox.RecordBasePair.soundness
#print axioms FlashVerify.Lane.Prox.RecordBasePair.completeness
#print axioms FlashVerify.Lane.Prox.RecordBasePair.lastPairOk_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBasePair.lastPairOk_of_reads
#print axioms FlashVerify.Lane.Prox.RecordBasePair.lastPairOk_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordBasePlan.facts_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBasePlan.facts_of_circuit
#print axioms FlashVerify.Lane.Prox.K12Group.newRecord_soundness
#print axioms FlashVerify.Lane.Prox.K12Group.newRecord_completeness
#print axioms FlashVerify.Lane.Prox.K12Group.beginRecord_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordBaseClaim.soundness
#print axioms FlashVerify.Lane.Prox.RecordBaseClaim.completeness
#print axioms FlashVerify.Lane.Prox.RecordBaseClaim.layout_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBaseClaim.facts_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBaseClaim.facts_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordBaseTree.tree_soundness
#print axioms FlashVerify.Lane.Prox.RecordBaseTree.tree_completeness
#print axioms FlashVerify.Lane.Prox.RecordBaseTree.tree_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBaseTree.present_yes
#print axioms FlashVerify.Lane.Prox.RecordBaseTree.soundness
#print axioms FlashVerify.Lane.Prox.RecordBaseTree.completeness
#print axioms FlashVerify.Lane.Prox.RecordBaseTree.lastTree_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBaseTree.lastTree_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordFoldPlan.facts_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFoldPlan.facts_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordBatView.soundness
#print axioms FlashVerify.Lane.Prox.RecordBatView.completeness
#print axioms FlashVerify.Lane.Prox.RecordBatView.facts_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBatView.facts_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordSpend.spend_of_spec
#print axioms FlashVerify.Lane.Prox.RecordSpend.spend_of_circuit
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
-- Guarded K12 composition and the first-chain producer/K2 wrappers (K12-6d).
-- K12-6d entry, first-chain wrappers and conditional 25-link composition.
-- K12-6S source/store propagation and actual first-chain fold guards.
-- K12-6S: actual theta batches, public layouts, independent switch guards.
#print axioms FlashVerify.Lane.Prox.K12Shape.batch_mask_size
#print axioms FlashVerify.Lane.Prox.K12Shape.behindJ_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.base_guard_of_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.foldJ_fresh_group
#print axioms FlashVerify.Lane.Prox.K12Shape.codesFit_at
#print axioms FlashVerify.Lane.Prox.K12Shape.all_stored_stage_dimensions
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_stage_dimensions
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_schedule
#print axioms FlashVerify.Lane.Prox.K12Shape.claimEnvelope_fold_guard
#print axioms FlashVerify.Lane.Prox.K12Shape.claimEnvelope_base_guard
#print axioms FlashVerify.Lane.Prox.K12Shape.foldJ_result
#print axioms FlashVerify.Lane.Prox.K12Shape.switchDid_g28
#print axioms FlashVerify.Lane.Prox.K12Shape.fold_switch_checkpoint
#print axioms FlashVerify.Lane.Prox.K12Shape.SwitchCheckpoint.layout_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.SwitchCheckpoint.layout_noKept
#print axioms FlashVerify.Lane.Prox.K12Shape.SwitchCheckpoint.row_noKept
#print axioms FlashVerify.Lane.Prox.K12Shape.SwitchCheckpoint.width_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.SwitchCheckpoint.theta_safe
#print axioms FlashVerify.Lane.Prox.K12Shape.SwitchCheckpoint.g28
#print axioms FlashVerify.Lane.Prox.K12Shape.SwitchCheckpoint.theta_envelope
#print axioms FlashVerify.Lane.Prox.K12Shape.SwitchCheckpoint.g28_stored
#print axioms FlashVerify.Lane.Prox.K12Shape.bat_mask_size
#print axioms FlashVerify.Lane.Prox.K12Shape.batJ_mask_codes
#print axioms FlashVerify.Lane.Prox.K12Shape.claim_stage_mask_layout
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_bat_envelope
#print axioms FlashVerify.Lane.Prox.K12Shape.trace_codes
#print axioms FlashVerify.Lane.Prox.K12Shape.stages_envelope_trace
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_first_positive
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_envelope_trace
#print axioms FlashVerify.Lane.Prox.K12Shape.fold_retype_bare
#print axioms FlashVerify.Lane.Prox.K12Shape.sharedPre_sourceValid
#print axioms FlashVerify.Lane.Prox.K12Shape.zeroCellAt_of_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.first_entry_zeroCellAt
#print axioms FlashVerify.Lane.Prox.K12Shape.shared_prefix_zeroCellAt
#print axioms FlashVerify.Lane.Prox.K12Shape.following_zeroCellAt
/-! K12-ST: mixed tensor/slice/single-entry fold, authentication and allocation. -/
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.prefix_list
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.trim_raw
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.trim_eval
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.tensorInput_eval
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.start_le_fold_max
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.le_fold_max
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.tensor_budget
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.tail_length
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.tensor_length
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.padded_length
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.padded_closed
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.tensors_soundness
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.soundness
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.completeness
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.singleton_tensor
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.form_parts
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.upstream
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.tensors_length
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.localLength
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.auth_soundness
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.auth_completeness
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.core
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.padded
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.tensors
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.circuit
#print axioms FlashVerify.Lane.Prox.K12SettleMixed.authenticated
/-! K12-ST: runtime single-entry folds and scalar-only closing schedules. -/
/- K12-ST: deferred claim arithmetic and collision-tolerant Delta reads. -/
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.sequiv_equivalence
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.formObs_eq_iff
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.legacy_form
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.legacy_statement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.legacy_sequiv
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.frontStatement_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.claimObs_iff
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.boundedFormView_of_obs
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.planRel_of_legacy
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.planRel_symm
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.zeroComplete_formObs
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.row_coefficient_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowL_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowShape_metadata
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.openClaims_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.frontChecks_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.front_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.addTensor_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.addEntry_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.list_modify_obs_two
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.list_filter_obs
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.onKept_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowBits_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.entryInto_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.termInto_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.addForm_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.formInto_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldlM_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldlM_view_same
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.runInto_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.ready_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.option_bind_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowInto_view_of_forms
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowInto_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.formInto_same_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowInto_same_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.batchStep_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.batch_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowBits_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.layoutOf_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.layoutOf_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.beginRunL_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.samples_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.runRows_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.onOracle_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.closeLedgers_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.begun_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.beginRun_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldRowFits_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.kept_scale_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.keptRows_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldOutput_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.withRow_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.addRowS_of_rowL
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.addRowS_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.instance_planBounds
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.codesFit_at
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.layout_checkpoint_bounds
-- K12-CI: collected maker bounds and full stored-state BASE transport.

/- K12-REL: relational boundary and order-aware shape consumers. -/
/-! PX-R: varying-metadata front dispatch and stored code instantiation. -/
#print axioms FlashVerify.Lane.Prox.PartState.tensorAbs_storage
#print axioms FlashVerify.Lane.Prox.PartState.formAbs_storage
#print axioms FlashVerify.Lane.Prox.PartState.runAbs_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowAbs_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_of_cells
#print axioms FlashVerify.Lane.Prox.PartState.stretch_storage_obstruction
#print axioms FlashVerify.Lane.Prox.PartState.tensorBelow_plain_storage
#print axioms FlashVerify.Lane.Prox.PartState.tensorStorage_insertChoice
#print axioms FlashVerify.Lane.Prox.PartState.tensorStorage_onTable
#print axioms FlashVerify.Lane.Prox.PartState.formStorage_empty
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_empty
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_addUnit
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_add
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_counts
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_optionalAdd
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_foldUnits
#print axioms FlashVerify.Lane.Prox.PartState.send_pad_storage
#print axioms FlashVerify.Lane.Prox.PartState.send_tensor_storage
#print axioms FlashVerify.Lane.Prox.PartState.send_row_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_addLaid
#print axioms FlashVerify.Lane.Prox.PartState.recGamma_row_storage
#print axioms FlashVerify.Lane.Prox.PartState.locX_row_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_part
#print axioms FlashVerify.Lane.Prox.PartState.storage_mapM
#print axioms FlashVerify.Lane.Prox.PartState.laysRec_produced_storage
#print axioms FlashVerify.Lane.Prox.PartState.storageTestRow_rowL
#print axioms FlashVerify.Lane.Prox.PartState.storageTestRow_not_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowL_does_not_bound_storage
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_stage_storage_arithmetic
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRecGamma_capacity
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRecGamma_general
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_recGamma_storage
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_laysRec_storage
#print axioms FlashVerify.Lane.Prox.RecordFront.storedLocX_capacity
#print axioms FlashVerify.Lane.Prox.RecordFront.storedLocX_general
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_locX_storage
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRecGamma_no_fallback
-- PX-R fixed-layout row assembly and PX-R2 front integration.
-- PX-R4: group/member reads and BASE oracle-pair validation.
/-! PX-R4 continuation: FOLD record checks and BAT begin/run/frame data. -/
#print axioms FlashVerify.Lane.Prox.RecordFoldView.soundness
#print axioms FlashVerify.Lane.Prox.RecordFoldView.completeness
#print axioms FlashVerify.Lane.Prox.RecordFoldView.root_difference
#print axioms FlashVerify.Lane.Prox.RecordFoldView.facts_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFoldView.facts_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordFoldArrival.soundness
#print axioms FlashVerify.Lane.Prox.RecordFoldArrival.completeness
#print axioms FlashVerify.Lane.Prox.RecordFoldArrival.arrival_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFoldArrival.arrival_of_circuit
#print axioms FlashVerify.Lane.Prox.RecordFoldShape.shape_view
#print axioms FlashVerify.Lane.Prox.RecordFoldShape.mask_view
#print axioms FlashVerify.Lane.Prox.RecordFoldShape.tableBits_view
#print axioms FlashVerify.Lane.Prox.RecordFoldShape.row_view
#print axioms FlashVerify.Lane.Prox.RecordFoldShape.statement_view
#print axioms FlashVerify.Lane.Prox.RecordFoldShape.shape_layout
#print axioms FlashVerify.Lane.Prox.RecordFoldShape.mask_layout
#print axioms FlashVerify.Lane.Prox.RecordFoldShape.row_layout
#print axioms FlashVerify.Lane.Prox.RecordFoldShape.shape_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFoldShape.mask_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFoldRow.pass_soundness
#print axioms FlashVerify.Lane.Prox.RecordFoldRow.pass_completeness
#print axioms FlashVerify.Lane.Prox.RecordFoldRow.metadata_eval
#print axioms FlashVerify.Lane.Prox.RecordFoldRow.row_frame
#print axioms FlashVerify.Lane.Prox.RecordFoldRow.row_metadata
#print axioms FlashVerify.Lane.Prox.RecordFoldRow.pairsInput_eval
#print axioms FlashVerify.Lane.Prox.RecordFoldRow.rowFits_of_spec
#print axioms FlashVerify.Lane.Prox.RecordFoldRow.input_eval
#print axioms FlashVerify.Lane.Prox.RecordFoldRow.formPair_eval
#print axioms FlashVerify.Lane.Prox.RecordExecution.spec
#print axioms FlashVerify.Lane.Prox.RecordFoldChecks.facts
#print axioms FlashVerify.Lane.Prox.RecordBatBegin.soundness
#print axioms FlashVerify.Lane.Prox.RecordBatBegin.completeness
#print axioms FlashVerify.Lane.Prox.RecordBatBegin.sum_bound
#print axioms FlashVerify.Lane.Prox.RecordBatBegin.run_bound
#print axioms FlashVerify.Lane.Prox.RecordBatBegin.bindings_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBatBegin.facts_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBatRows.rowInB_erase
#print axioms FlashVerify.Lane.Prox.RecordBatRows.rowInB_of_rowL
#print axioms FlashVerify.Lane.Prox.RecordBatRows.rowInB_of_shape
#print axioms FlashVerify.Lane.Prox.RecordBatRows.shape_tableBits
#print axioms FlashVerify.Lane.Prox.RecordBatRows.shape_there
#print axioms FlashVerify.Lane.Prox.RecordBatRows.shape_rowInB
#print axioms FlashVerify.Lane.Prox.RecordBatRows.closed_groups
#print axioms FlashVerify.Lane.Prox.RecordBatRows.closed_codes
#print axioms FlashVerify.Lane.Prox.RecordBatRows.closed_shapes
#print axioms FlashVerify.Lane.Prox.RecordBatRows.shape_rowBits
#print axioms FlashVerify.Lane.Prox.RecordBatRows.begun_group
#print axioms FlashVerify.Lane.Prox.RecordBatRows.rowInB_begun
#print axioms FlashVerify.Lane.Prox.RecordBatRows.rowValidator_shape
#print axioms FlashVerify.Lane.Prox.RecordBatRows.rows_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBatFrame.groupOk_view
#print axioms FlashVerify.Lane.Prox.RecordBatFrame.groupOk_fields
#print axioms FlashVerify.Lane.Prox.RecordBatFrame.groupOk_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBatFrame.layout_begun
#print axioms FlashVerify.Lane.Prox.RecordBatFrame.groupOk_begun
#print axioms FlashVerify.Lane.Prox.RecordBatFrame.frame_of_groupOk
#print axioms FlashVerify.Lane.Prox.RecordBatFrame.frame_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBatChecks.facts
#print axioms FlashVerify.Lane.Prox.RecordBatPost.soundness
#print axioms FlashVerify.Lane.Prox.RecordBatPost.completeness
#print axioms FlashVerify.Lane.Prox.RecordBatPost.kept_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBatPost.codes_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBatPost.codes_after
#print axioms FlashVerify.Lane.Prox.RecordBatPost.noKept_of_batch
#print axioms FlashVerify.Lane.Prox.RecordBatTrees.labels_row
#print axioms FlashVerify.Lane.Prox.RecordBatTrees.gp_row
#print axioms FlashVerify.Lane.Prox.RecordBatTrees.trees_of_spec
#print axioms FlashVerify.Lane.Prox.RecordBatchKept.foldlM_keeps
#print axioms FlashVerify.Lane.Prox.RecordBatchKept.term_kept
#print axioms FlashVerify.Lane.Prox.RecordBatchKept.entry_kept
#print axioms FlashVerify.Lane.Prox.RecordBatchKept.form_kept
#print axioms FlashVerify.Lane.Prox.RecordBatchKept.row_kept
#print axioms FlashVerify.Lane.Prox.RecordBatchKept.batch_kept_empty
/-! K12-9: kind and inside-seat glue at the nine written instances. -/
/-! K14-8: whole-block composition and adapters (RC-1 / PX-R interfaces). -/
/- K12-6 remains conditional on Encoding SW-2..5 / K1-1 and PX-R RecordOk.
SW-0b's `Fits w (fragW s)` is explicitly owned by SW-5; it is not discharged here.
BX-1's mask-input tie is the separate K10-C maskSum producer obligation. -/
-- K15-1..3: point/behind, recGamma twice, locX twice, phi, prefix composition.
-- K15 continuation: direct RC-1 round and two-table stored-read integration.
-- Guarded K12 composition and the first-chain producer/K2 wrappers (K12-6d).
-- K12-6d entry, first-chain wrappers and conditional 25-link composition.
-- K12-6S source/store propagation and actual first-chain fold guards.
-- K12-6S: actual theta batches, public layouts, independent switch guards.
#print axioms FlashVerify.Lane.Prox.K12Shape.SourcePrim.pure_iff
#print axioms FlashVerify.Lane.Prox.K12Shape.SourcePrim.modify
#print axioms FlashVerify.Lane.Prox.K12Shape.SourcePrim.sent
#print axioms FlashVerify.Lane.Prox.K12Shape.SourcePrim.close
#print axioms FlashVerify.Lane.Prox.K12Shape.SourcePrim.open_same
#print axioms FlashVerify.Lane.Prox.K12Shape.SourcePrim.open_modify
#print axioms FlashVerify.Lane.Prox.K12Shape.SourcePrim.rowOrd_guard
#print axioms FlashVerify.Lane.Prox.K12Shape.SourcePrim.groundKeeps_open
#print axioms FlashVerify.Lane.Prox.K12Shape.SourcePrim.add_plain
#print axioms FlashVerify.Lane.Prox.K12Shape.SourcePrim.sampleRow_plain
#print axioms FlashVerify.Lane.Prox.K12Shape.sourceReady_of
#print axioms FlashVerify.Lane.Prox.K12Shape.groundQuiet_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.decideSend_samplesPure
#print axioms FlashVerify.Lane.Prox.K12Shape.decideSend_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.groundQuiet_samples
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.seat
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.openRanges
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.idx
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.msg
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.pile
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.batt
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.w
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.caller
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.layRows
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.link
#print axioms FlashVerify.Lane.Prox.K12Shape.KeySamples.first
#print axioms FlashVerify.Lane.Prox.K12Shape.link_why_ok
#print axioms FlashVerify.Lane.Prox.K12Shape.link_behind_st
#print axioms FlashVerify.Lane.Prox.K12Shape.link_point_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.link_laysOne_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.link_laysRec_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.link_locOne_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.link_locations_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.link_phi_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.link_send_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.link_prefix_steps
#print axioms FlashVerify.Lane.Prox.K12Shape.link_prefix_sourceReady
#print axioms FlashVerify.Lane.Prox.K12Shape.storedParams_stages
#print axioms FlashVerify.Lane.Prox.K12Shape.storedParams_controls
#print axioms FlashVerify.Lane.Prox.K12Shape.link_prefix_present
#print axioms FlashVerify.Lane.Prox.K12Shape.link_prefix_public
#print axioms FlashVerify.Lane.Prox.K12Shape.link_codes_public
#print axioms FlashVerify.Lane.Prox.K12Shape.fold_bare
#print axioms FlashVerify.Lane.Prox.K12Shape.link_prefix_length
#print axioms FlashVerify.Lane.Prox.K12Shape.link_first_six
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_link_entry_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_link_enter_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.shared_seat_sourceReady
#print axioms FlashVerify.Lane.Prox.K12Shape.shared_pair_end_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.shared_whole_sourceReady
#print axioms FlashVerify.Lane.Prox.K12Shape.ranges_statements
#print axioms FlashVerify.Lane.Prox.K12Shape.ranges_samples
#print axioms FlashVerify.Lane.Prox.K12Shape.ranges_openOrd
#print axioms FlashVerify.Lane.Prox.K12Shape.key_first_sourceValid
#print axioms FlashVerify.Lane.Prox.K12Shape.key_shared_end_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.key_own_entry_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.sourceReady_iff
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_zeroCellAt
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_link_zeroCellAt
#print axioms FlashVerify.Lane.Prox.K12Shape.rangesRecord_st
#print axioms FlashVerify.Lane.Prox.K12Shape.key_later_places_full
#print axioms FlashVerify.Lane.Prox.K12Shape.key_full_seat_stages
#print axioms FlashVerify.Lane.Prox.K12Shape.key_ranges_zeroCellAt
#print axioms FlashVerify.Lane.Prox.K12Shape.key_own_zeroCellAt
#print axioms FlashVerify.Lane.Prox.K12Shape.sharedPre_sourceReady
#print axioms FlashVerify.Lane.Prox.K12Shape.sharedOmegaPre_sourceReady
#print axioms FlashVerify.Lane.Prox.K12Shape.shared_enter_st
#print axioms FlashVerify.Lane.Prox.K12Shape.shared_gu_zeroCellAt
#print axioms FlashVerify.Lane.Prox.K12Shape.shared_omega_zeroCellAt
#print axioms FlashVerify.Lane.Prox.K12Shape.entryProvenance_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.stored_seatPlan
#print axioms FlashVerify.Lane.Prox.K12Shape.seat_zero_cell_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.nine_seat_zero_cell_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.concrete_nine_zero_cell_certificate
#print axioms FlashVerify.Lane.Prox.K12Shape.guarded_attached_envelope
#print axioms FlashVerify.Lane.Prox.K12Shape.attached_implies_zeroCellAt
#print axioms FlashVerify.Lane.Prox.K12Shape.attached_of_entry
#print axioms FlashVerify.Lane.Prox.K12Shape.concrete_nine_attached_certificate

/-! K12-CI: live checkpoint preservation and complete part transports (NormalizedBase, LiveBounds, BehindView, MetadataView, CloseBatView, BatTransport, PendingLayout, LiveParts, LiveGuards). -/
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.baseRel_symm
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.passObs_claim
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.maskSpent_obs
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.baseDone_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.baseDone_planRel
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.baseDone_baseRel
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.base_dense_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.baseReady_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.base_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.tableBits_of_shapes
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.begun_tableBits
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.closeLedgers_samples
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.begun_stored
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.begun_layout
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.begun_invariant
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.batch_live_invariant
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.lay_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.psObs_statement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.psObs_owed
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.beginRunE_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.askOwedE_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.beginRunE_inv
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.askOwedE_inv
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.beginRun_input_shapes
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.csBehind_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.csBehind_inv
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.back_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.back_fields
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.invariant_of_fields
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.behind_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stSent_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.recvL_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.recvP_meta
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.entered_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.seatOf_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.gpOf_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.kept_empty_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.gpL_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.gpOk_labels_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.closeBatReady_of_success
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.CloseBatReady.success
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.CloseBatReady.view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.batE_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.batE_checkpoint
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.combOk_of_order
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.combOk_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.groupCodes_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.noKept_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.batJ_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.bat_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.liveRel_symm
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.planRel_trans
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.liveRel_trans
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.liveRel_refl
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.lastMember_mem
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.base_width_of_pending
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.baseWidth_of_one
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.baseReady_widths
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.batch_live_pending
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.base_live_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.behind_pending
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.batJ_pending
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.guardedBat_pending
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.partTransport_live
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.Live.front_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.Live.bat_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.Live.behind_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.Live.base_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.groupMeta_frontStatement
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.group_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.maskCame_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.asks_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.Live.group_guard_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.Live.mask_guard_view
/-! K12-CI (Claude, build server): FOLD transport, stage-indexed whole-kind composition (StoreGrow, FoldEffect, FoldTransport, KindTransport). -/
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.RowsSub.trans
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowIn_tableBits
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowShape_extends
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowBounds_extends
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stored_grow
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stored_invariant_grow
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowsSub_stSent
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowsSub_modify
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowsSub_withGroup
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.extends_modify
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stSh_front
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stSh_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldShapeFits_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldMaskFits_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.spend_ok_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.named_ok_of_ok
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.ok_of_named_ok
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.statementObs_stSent
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.oracleObs_spend
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.statementObs_spend
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.statementObs_withGroup
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.dstate_parts
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.dstateObs_mk
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.recvP_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.spendAsMaskP_eq
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.spendAsMaskP_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rounds_length
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldD_effect
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldD_of
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.maskStep_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldFinish_effect
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldFinish_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldD_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.partTransport2_of_decide
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.partTransport2_of_one
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stageAt_inv
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.zip_mem
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.codes_getD_base
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.fold_k_pos
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.fold_width
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldE_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldE_effect
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.newGroupE_inv
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.newGroupE_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.tableBits_none
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.tableBits_shape
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.layoutOf_empty
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldJ_invariant
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.pending_safe
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.fold_width_n
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.foldJ_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.codesOk_back
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.fold_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stepsT_nil
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stepsT_cons
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stepsT_append
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.partTransport2_mono
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.partTransport2_side
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.decide_of_step
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.begun_codes
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.batJ_side
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.bat_side
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.behindJ_codes
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.head_transport
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stageBounds_h
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.tie_of_hist
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.behind_decide_nil
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.stage_transport
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.getElem?_of_drop
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.drop_succ_of
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.partsFrom_transport
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.k12Parts_transport
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.kind_live_transport
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.kind_live_outcomes

-- ROWL-PAD: FRONT's rowL pad clause on open rows
#print axioms FlashVerify.Lane.Prox.K12FrontPads.rowL_pad_is
#print axioms FlashVerify.Lane.Prox.K12FrontPads.frontPadClause_eq
#print axioms FlashVerify.Lane.Prox.K12FrontPads.padFrame_clause
#print axioms FlashVerify.Lane.Prox.K12FrontPads.padClause_of_rowL
#print axioms FlashVerify.Lane.Prox.K12FrontPads.withRows_group
#print axioms FlashVerify.Lane.Prox.K12FrontPads.openPads_of_rows
#print axioms FlashVerify.Lane.Prox.K12FrontPads.addRowsFrom_pads
#print axioms FlashVerify.Lane.Prox.K12FrontPads.addRowsG_pads
#print axioms FlashVerify.Lane.Prox.K12FrontPads.openPads_of_addRowsG
#print axioms FlashVerify.Lane.Prox.K12FrontPads.openPads_of_carried
#print axioms FlashVerify.Lane.Prox.K12FrontPads.padWords_zero
#print axioms FlashVerify.Lane.Prox.K12FrontPads.front_pads_true
#print axioms FlashVerify.Lane.Prox.K12FrontPads.front_pads_of_switch
/-! Harvest from old build server work folders (13 Nov): K12-CI switch first pieces, PX-R4 BatSource, K12-6S NoForm. -/
/-! K12-CI (Claude, build server): SWITCH first pieces (K12SwitchRows). -/
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowShape_withRow
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.addRowsS_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowShape_of_g28
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.orderRow_of_obs

-- K12-CI switch congruence, first part (K12SwitchView)
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.old_eq_of_meta
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.front_codes
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.front_oracle
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.front_group
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.front_osize
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.front_gsize
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.oracle_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.grp_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.codes_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.osize_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.gsize_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.getD_shape_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.targetOk_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.targetOk_old
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.admitL_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.obs_omod
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.obs_gmod
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.obs_admitted
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.obs_ledger
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.obs_join
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.obs_withRows
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.dstateObs_with
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.admitP_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.sampleLoop_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.recvP_obs
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.bind_map_congr
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.sendP_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.tableBits_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.padOf_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.switchParts_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.openOne_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.symbolsAt_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.rowsSymbols_old
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.readOld_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.swFrame_view
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.restE_erase
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.gens_old
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.swOldSamples_nil
#print axioms FlashVerify.Lane.Prox.K12CoeffIndep.Normalized.swFrame_kept
-- PX-R4 (Claude): BAT run array wired from carried cells (RecordBatSource)
#print axioms FlashVerify.Lane.Prox.RecordBatSource.lockCheck_spec
#print axioms FlashVerify.Lane.Prox.RecordBatSource.zero_ne_two
#print axioms FlashVerify.Lane.Prox.RecordBatSource.erase_rowAbs
#print axioms FlashVerify.Lane.Prox.RecordBatSource.rowAbs_kind
#print axioms FlashVerify.Lane.Prox.RecordBatSource.take_zipIdx
#print axioms FlashVerify.Lane.Prox.RecordBatSource.getElem?_zipIdx_take
#print axioms FlashVerify.Lane.Prox.RecordBatSource.foldl_append
#print axioms FlashVerify.Lane.Prox.RecordBatSource.flatMap_members
#print axioms FlashVerify.Lane.Prox.RecordBatSource.ofFn_take
#print axioms FlashVerify.Lane.Prox.RecordBatSource.group_of_get
#print axioms FlashVerify.Lane.Prox.RecordBatSource.oracle_of_lt
#print axioms FlashVerify.Lane.Prox.RecordBatSource.sampleRows_erase
#print axioms FlashVerify.Lane.Prox.RecordBatSource.groupRows_erase
#print axioms FlashVerify.Lane.Prox.RecordBatSource.runRows_erase
#print axioms FlashVerify.Lane.Prox.RecordBatSource.runInputs_get
#print axioms FlashVerify.Lane.Prox.RecordBatSource.reading
#print axioms FlashVerify.Lane.Prox.RecordBatChecks.facts
#print axioms FlashVerify.Lane.Prox.K12Adapters.bat_step_of_circuit
-- K12-6S: NoForm erased test and part-by-part equality
#print axioms FlashVerify.Lane.Prox.K12Shape.bind_congr_ok
#print axioms FlashVerify.Lane.Prox.K12Shape.except_throw_bind
#print axioms FlashVerify.Lane.Prox.K12Shape.recvP_codes
#print axioms FlashVerify.Lane.Prox.K12Shape.spendAsMaskP_codes
#print axioms FlashVerify.Lane.Prox.K12Shape.foldDNoForm_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.foldENoForm_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.foldJNoForm_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.baseJ5NoForm_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.ranged_congr
#print axioms FlashVerify.Lane.Prox.K12Shape.addRowSNoForm_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.withRow_group_push
#print axioms FlashVerify.Lane.Prox.K12Shape.addRowsNoForm_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.g28_core
#print axioms FlashVerify.Lane.Prox.K12Shape.switchBehindNoForm_split
#print axioms FlashVerify.Lane.Prox.K12Shape.tailBNoForm_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.switchBehindNoForm_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.switchENoForm_eq
#print axioms FlashVerify.Lane.Prox.K12Shape.switchJNoForm_eq
