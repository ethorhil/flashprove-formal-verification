-- Imported from Codex 4.6 prep (build server codex/4-6-lanes @ 9a6362d, Job2/Counts.lean).
import FlashVerify.Census.Total
import Johnson.G.DryProofLit
import Johnson.Top.H.KeyRangesFull
import OnBytes.Params.KeyRec.RangesDefs

/-!
Job 2: counts of the WRITTEN schedules and typed full-size parameters.
These do not instantiate the live-file hypotheses recorded in docs/census.md.
`maskCells` is the dense `GroupRow.d` payload, NOT the whole K12 state.
The cut/hash functions are explicit layout cost models, NOT circuit-size theorems.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

namespace FlashVerify.Lane.Prep.Carried
open OnBytes OnBytes.Params

def proofEntries : List (List Fmt.Entry) :=
  [Johnson.G.dryProofFull.1, Johnson.G.dryProofFull.2.1, Johnson.G.dryProofFull.2.2].map
    (fun rs => rs.map (·.1.entry))
def keyEntries : List (List Fmt.Entry) :=
  [Johnson.G.dryKeyFull.1, Johnson.G.dryKeyFull.2.1, Johnson.G.dryKeyFull.2.2].map
    (fun rs => rs.map (·.1.entry))
def linkEntries : List Fmt.Entry := Census.linkBlocks.flatMap fun b => b.rounds.map (·.entry)
def answerCount (es : List Fmt.Entry) : Nat := Johnson.G.sumE 0 (es.map (·.answers))
def seedCount (es : List Fmt.Entry) : Nat :=
  Johnson.G.sumE 0 ((es.filter (·.name == "SEND seed")).map (·.drawE))
def batchRows (es : List Fmt.Entry) : List Nat :=
  (es.filter (·.name == "BAT")).map (·.rows)

/-- The eager accumulator changes kernel evaluation cost, not the counted quantity. -/
theorem answerCount_eq (es : List Fmt.Entry) : answerCount es = (es.map (·.answers)).sum := by
  simp [answerCount, Johnson.G.sumE_eq]

theorem seedCount_eq (es : List Fmt.Entry) :
    seedCount es = ((es.filter (·.name == "SEND seed")).map (·.drawE)).sum := by
  simp [seedCount, Johnson.G.sumE_eq]

/-- Counts INCLUDE answers received in LOC/CS, not only SEND answer. -/
theorem answers_written :
    proofEntries.map answerCount = [167, 10, 4] ∧
    keyEntries.map answerCount = [6, 10, 4] ∧ answerCount linkEntries = 6 := by decide +kernel

/-- drawNZ is a subset of drawE in Fmt.Entry, not additional seed coordinates. -/
theorem seeds_written :
    proofEntries.map seedCount = [2157, 171, 61] ∧
    keyEntries.map seedCount = [100, 171, 59] ∧ seedCount linkEntries = 99 := by decide +kernel

/-- Three cells per seed E3 and answer E3; recipe payload before log framing. -/
def sampleRecipeCells (es : List Fmt.Entry) : Nat := 3 * (seedCount es + answerCount es)

theorem sample_recipe_payload :
    proofEntries.map sampleRecipeCells = [6972, 543, 195] ∧
    keyEntries.map sampleRecipeCells = [318, 543, 189] ∧
    sampleRecipeCells linkEntries = 315 := by decide +kernel

theorem sample_totals :
    (proofEntries.map answerCount).sum + (keyEntries.map answerCount).sum +
      answerCount linkEntries = 207 ∧
    (proofEntries.map seedCount).sum + (keyEntries.map seedCount).sum +
      seedCount linkEntries = 2818 ∧
    (proofEntries.map sampleRecipeCells).sum + (keyEntries.map sampleRecipeCells).sum +
      sampleRecipeCells linkEntries = 9075 := by
  rw [answers_written.1, answers_written.2.1, answers_written.2.2,
    seeds_written.1, seeds_written.2.1, seeds_written.2.2,
    sample_recipe_payload.1, sample_recipe_payload.2.1, sample_recipe_payload.2.2]
  decide

theorem batch_rows_written :
    proofEntries.map batchRows =
      [[6,3295,1324,3295,1324,3295,1324,3295,1324,3295,1324,3295,1324,
        3295,1324,3295,1324,3295,1324,3295,1324,3295,1324,3295,1322,659],
       [68,3], [5]] ∧
    keyEntries.map batchRows = [[981],[66,3],[5]] ∧ batchRows linkEntries = [129] := by
  decide +kernel

/-- Repeated uses of a sample row are counted each time in these consumer totals. -/
theorem batch_consumer_totals :
    ((proofEntries.flatten |> batchRows).sum,
      (keyEntries.flatten |> batchRows).sum, (batchRows linkEntries).sum) =
      (56167,1055,129) := by decide +kernel

/-- The one key BAT-sigma combines 24 pending rows. Proof's final one combines 13.
Other BAT-sigma rows in the proof implement other batching protocols. -/
theorem pending_batch_rows :
    ((keyEntries[0]!).filter (·.name == "BAT-sigma")).map (·.rows) = [24] ∧
    (((proofEntries[0]!).filter (·.name == "BAT-sigma")).getLast?).map (·.rows) = some 13 := by
  decide +kernel

def maskCells (s : StageSize) : Nat := 3 * 2 ^ s.g.h * s.g.mask.ell
def stageFamilies : List (List StageSize) :=
  [keyRStages, keyUStages, keyOStages, keyWStages, _root_.Desc.K15.frP.stages]

theorem dense_masks_typed : stageFamilies.map (List.map maskCells) =
    [[196608,49152,24576,12288], [192,3072,3072,3072,3072],
     [192,3072,1536,1536], [1536,3072,1536,1536,768],
     [192,1536,1536,1536,1536]] := by decide +kernel

/-- Tie the payload formula to the actual allocation in GroupRow.ready. -/
theorem ready_mask_size (L : GroupLayout) :
    (({ } : GroupRow).ready L).d.size = 2 ^ (L.h + L.logEllZk) := by
  simp [GroupRow.ready]

def keyRangeLayout : GroupLayout :=
  { h := keyR1.h, k := keyR1.k, logEllZk := ceilLog2 keyR1.mask.ell,
    logEll := ceilLog2 keyR1.main.ell }

theorem key_range_ready_cells :
    3 * (({} : GroupRow).ready keyRangeLayout).d.size = 196608 := by
  rw [ready_mask_size]
  decide

theorem key_range_masks_total : (keyRStages.map maskCells).sum = 282624 := by decide

def recordPayload (s : IndexShape) : Nat := 3 * (s.rows * s.answers + s.answers * (s.cubeBits + 1))

/-- Payload only: fixed array lengths and item numbers are omitted by layout. -/
theorem table_key_payload :
    recordPayload keyOnceShape.fold.index = 6234 ∧
    recordPayload _root_.Desc.K15.frP.S.table = 6234 ∧
    2 * recordPayload _root_.Desc.K15.frP.S.table = 12468 := by decide

theorem k14_points :
    (keyOnceShape.kCol, keyOnceShape.kRow) = (18,22) ∧
    3 * (keyOnceShape.kCol + keyOnceShape.kRow) = 120 := by decide

theorem k15_points :
    (_root_.Desc.K15.frP.S.table.v, _root_.Desc.K15.frP.S.entryBits) = (11,29) ∧
    3 * _root_.Desc.K15.frP.S.table.v = 33 := by decide

theorem key_parts :
    ([Johnson.Pack.lk0Full,Johnson.Pack.lk1Full].map fun l =>
      (l.parts.length, (l.parts.map fun p => p.runs.length).sum)) = [(12,812),(12,396)] := by
  decide +kernel

/-- Dense equality-vector payload if one logs one full eqPlaces per key part.
The program's tensors share these vectors; duplicating per tensor costs still more. -/
def keyDensePlaces : Nat :=
  ((Johnson.Pack.lk0Full.parts ++ Johnson.Pack.lk1Full.parts).map fun p => 3 * 2 ^ p.logPlaces).sum

theorem key_dense_places : keyDensePlaces = 14155776 := by decide +kernel

/-- Column and place coordinates determine these equality vectors. This payload
does not include masks, targets, framing, or the proof that a live row has this recipe. -/
def keyPlacePoints : Nat :=
  ((Johnson.Pack.lk0Full.parts ++ Johnson.Pack.lk1Full.parts).map
    fun p => 3 * (keyOnceShape.kCol + p.logPlaces)).sum

theorem key_place_points : keyPlacePoints = 2556 := by decide +kernel

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d
/-- Contract.stateHash uses a 16-byte label: 2 cells, then 16 cells per block. -/
def cutCompressions (cells cuts : Nat) : Nat := 2 * cuts * ceilDiv (cells + 2) 16
/-- At 10 cells per block, one writer and `readers` complete passes. -/
def logCompressions (cells readers : Nat) : Nat := (1 + readers) * ceilDiv cells 10

theorem key_range_cut_cost :
    cutCompressions (3 * (({} : GroupRow).ready keyRangeLayout).d.size) 1 = 24578 ∧
    cutCompressions (3 * (({} : GroupRow).ready keyRangeLayout).d.size) 10 = 245780 := by
  rw [key_range_ready_cells]
  decide

theorem dense_pending_log_cost : logCompressions keyDensePlaces 1 = 2831156 := by
  rw [key_dense_places]
  decide

theorem recipe_pending_log_cost : logCompressions keyPlacePoints 1 = 512 := by
  rw [key_place_points]
  decide

/-- Rounding independently at the seven arm/chain boundaries. Actual consumer
partitioning may introduce more padding and more reads. -/
theorem sample_recipe_log_cost :
    ((proofEntries ++ keyEntries ++ [linkEntries]).map
      fun es => logCompressions (sampleRecipeCells es) 1).sum = 1822 := by decide +kernel

/-- The Fiat-Shamir allocation in census_size.py, over the upstream entry/kind. -/
def fsCompressions (r : Fmt.Round × List Fmt.Stored) : Nat :=
  let e := r.1.entry
  let words := 18 * (e.drawE - e.drawNZ) + 36 * e.drawNZ + e.poss +
    ceilDiv e.trits 32 + (if r.1.kind == .sealed then 4 else 0)
  let calls := ((if e.work == 0 then 1 else 2) + ceilDiv words 4 + 1) / 2
  calls * ceilDiv (e.msg + 32) 128

def keyLookupFS : List Nat :=
  [Johnson.G.sumE 0 (((Johnson.G.dryKeyFull.1.drop 4).take 9581).map fsCompressions),
   Johnson.G.sumE 0 (((Johnson.G.dryKeyFull.1.drop 9585).take 9220).map fsCompressions)]

theorem key_lookup_fs : keyLookupFS = [28783,27712] := by decide +kernel

/-- Capacity arithmetic only: reserves no room for logs, Merkle, padding or arithmetic. -/
def insideCuts (budget : Nat) : List Nat := keyLookupFS.map fun n => ceilDiv n budget - 1

theorem key_lookup_internal_cuts :
    insideCuts 4096 = [7,6] ∧ insideCuts 8192 = [3,3] ∧ insideCuts 16384 = [1,1] := by
  simp only [insideCuts, key_lookup_fs]
  decide

/-- Same explicit log policy as costs.py: key K14 plus two link K15 keys.
This is a selected-payload subtotal, not the total verifier overhead. -/
theorem selected_log_subtotal :
    1822 + logCompressions keyPlacePoints 1 +
      logCompressions (recordPayload keyOnceShape.fold.index) 1 +
      2 * logCompressions (recordPayload _root_.Desc.K15.frP.S.table) 1 = 6078 := by
  rw [key_place_points, table_key_payload.1, table_key_payload.2.1]
  decide

end FlashVerify.Lane.Prep.Carried

-- Job 2 axiom audit (kept local to the owned lane).
