-- Imported from Codex 4.6 prep (build server codex/4-6-lanes @ 9a6362d, Job3/MaskRows.lean).
import Johnson.Desc.First.Close.Law.StBehind
import Johnson.Desc.First.Close.Law.CarriedRows
import Johnson.Desc.First.Close.Kind
import Johnson.Desc.K14.Blocks
import Johnson.Desc.K12.JoinGuarded
import Johnson.Desc.First.Batch.Shape.DoorParts
import Johnson.Desc.Third.State
import Johnson.Desc.ReqLit.Full
import Johnson.Desc.K12.Law.Sizes.WrittenIsTyped
import FlashVerify.Census.Proof

/-!
Job 3: the mask-row lifetime and the actual batching shape, upstream 9e2bdd8f.

The central correction is `closeFrame_clears`: the first-chain K10 closing
consumes the current link's rows. They are not accumulated as open group rows
until a later chain. This is a generic theorem at every successful closing,
not an evaluation of the stored full-size proof. `batch_shape` deliberately
exposes the large accumulators: a fold over rows is not a small-state stream.
No CLean circuit, serializer, or end-to-end cost theorem is claimed here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prep.MaskRows

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close

/-- The real K10 block lives on the first chain. -/
theorem k10_chain (p : Par) : ((kind (Cl := Unit)) p).place.chain = 1 := rfl

/-- A successful link closing empties its own group; no old dense run survives
in that group's open rows. The statement says nothing about sampleRows. -/
theorem closeFrame_clears {owed : Option Nat} {f : ReqFrame} {S : Statement}
    {es : List Fmt.Entry} {rs : List Fmt.RoundView} {out : ReqFrame × Statement}
    (h : closeFrame owed f S es rs = .ok out) :
    ∃ G, S.groups[f.group]? = some G ∧
      out.2.groups[f.group]? = some { G with inRun := true, rows := #[] } := by
  obtain ⟨G, id, _, hG, hS⟩ := closeFrame_st h
  refine ⟨G, hG, ?_⟩
  rw [hS]
  exact behind_group S f.group G id hG

/-- `beginRunP` cannot consume the same group a second time once it is marked. -/
theorem beginRunP_refuses_marked {X : Type} (d : _root_.Desc.Plain.DState X)
    (g : Nat) (G : Group) (hG : d.st.groups[g]? = some G) (hRun : G.inRun = true) :
    Ground.beginRunP d g = none := by
  simp [Ground.beginRunP, Ground.beginRunL, Ground.ok, Ground.has, hG, hRun]

/-- The shared chain's actual description starts without any earlier group. -/
theorem shared_starts_empty (codes : Codes) (key : TableKey) :
    (_root_.Desc.K14.first codes key).st.groups = #[] ∧
    (_root_.Desc.K14.first codes key).st.oracles = #[] := ⟨rfl, rfl⟩

/-- The chain named `second` in FileDescription is chain 3: it reuses the
first chain's final statement, not a saved pre-closing group. -/
theorem third_start_statement (codes : Codes) (f : Third.FirstOut)
    (o : Third.SharedOut) (s : Third.S₃) (h : Third.start₃ codes f o = some s) :
    s.st = f.st := by
  unfold Third.start₃ at h
  split at h
  · cases h
    rfl
  · cases h

/-- Each successful door equation really has one mask coefficient per slot. -/
theorem door_mask_slots (L : OnBytes.Model.LinkCtx) (F F' : OnBytes.Model.Fork)
    (q : K9.Equation) (h : K9.equation L F = .ok (q, F')) :
    q.onMasks.size = F.ns := K9.Shape.equation_size L F F' q h

/-- This is the exact accumulating algorithm called by K10 and K12. -/
theorem batch_shape (S : Statement) (g : Nat) (input : RunInput) (x : E) :
    Own.batch S g input x = (do
      let s ← input.rows.foldlM (fun (s : GroupRow × Row × E) r => do
        let structured : Row := { r with units := #[], runs := #[] }
        let acc ← Own.rowInto S input.layout structured s.2.2 s.1
        let written : Row := { units := r.units, runs := r.runs }
        pure (acc, s.2.1.addScaled written s.2.2, mulE s.2.2 x))
        (({ group := g }, {}, oneE) : GroupRow × Row × E)
      Own.rowInto S input.layout s.2.1 oneE s.1) := rfl

/-- Within a run the source coefficients are visited in increasing order;
the target GroupRow is still a dense, indexed accumulator. -/
theorem runInto_shape (S : Statement) (L : GroupLayout) (x : E)
    (acc : GroupRow) (w : Run) :
    Own.runInto S L x acc w =
      (List.range w.coeffs.size).foldlM (fun a j =>
        Own.entryInto S L x a w.oracle w.part (w.first + w.step * j)
          (w.coeffs.get j)) acc := rfl

/-- The freshly allocated accumulator size comes from upstream, not a guess. -/
theorem ready_size (L : GroupLayout) :
    (({ } : GroupRow).ready L).d.size = 2 ^ (L.h + L.logEllZk) := by
  simp [GroupRow.ready]

/-- A dense run on one mask row becomes strided writes into the group table. -/
theorem single_mask_index (j first h : Nat) :
    groupIndex j 0 first h = first + j * 2 ^ h := by
  simp [groupIndex, Nat.mod_one]

/-- The upstream low-variable fold halves its vector once per challenge. -/
theorem fold_size (v : Array E) (gamma : List E) :
    (foldLow v gamma).size = v.size / 2 ^ gamma.length :=
  foldLow_size gamma v

/-- The old-mask output has one mask-code width after all row bits are folded. -/
theorem mask_output_size (h ell : Nat) (d : Array E) (eps : E) (gamma : List E)
    (hd : d.size = ell * 2 ^ h) (hg : h ≤ gamma.length) :
    (foldMaskForm h d eps gamma).size = ell := by
  rw [foldMaskForm_size, Nat.min_eq_left hg, hd, Nat.mul_div_cancel]
  exact Nat.two_pow_pos h

/-- With no mask-row variables, folding only applies one common scalar.
A compact implementation could defer this map; no such refinement is claimed. -/
theorem mask_fold_zero (d : Array E) (eps : E) (gamma : List E) :
    foldMaskForm 0 d eps gamma = d.map (fun v => mulE v (gamma.foldl mulE eps)) := by
  simp [foldMaskForm, foldLow]

/-- The coefficient part of a dense mask run has one E3 entry per input slot. -/
theorem dense_run_size (v : Array E) : (Coeffs.own v).size = v.size := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Written full-size request: every link group has no mask-row variable;
the mask code's message length is 8192. This is not a live-file instantiation. -/
theorem written_link_mask_shape :
    ReqLit.shapeFull.link.length = 25 ∧
    ReqLit.shapeFull.maskCode = 0 ∧
    ((reqGroups ReqLit.shapeFull).toList.all (fun G => G.h == 0)) = true ∧
    (VerifiableInference.PlanWritten.proofSizedFull.codes.mask[0]?).map (·.ell) = some 8192 := by
  decide

/-- Each stage's dense mask accumulator payload, at three cells per E3.
These are projections of upstream written sizes, not all of K12's carried state. -/
def stageMaskCells (s : Params.StageSize) : Nat := 3 * s.g.mask.ell * 2 ^ s.g.h

theorem written_stage_payloads :
    H2K.Member.szUFull.map stageMaskCells = [192, 3072, 3072, 3072, 3072] ∧
    H2K.Member.szOFull.map stageMaskCells = [192, 12288, 6144, 3072] ∧
    H2K.Member.szLFull.map stageMaskCells = [24576, 98304, 49152, 24576, 12288, 3072] ∧
    H2K.Member.szWFull.map stageMaskCells = [1536, 24576, 12288, 6144, 3072] := by decide

/-- Padding to ten-cell log blocks. This is a cost model, not a circuit count. -/
def absorbs (cells : Nat) : Nat := (cells + 9) / 10

def rereadAbsorbs (cells readers : Nat) : Nat := (1 + readers) * absorbs cells

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Written-schedule counts; Census.proofFirst_tie supplies the upstream tie.
These do not assert a live mask-slot count. -/
theorem written_k10_count :
    (Census.proofFirst.filter (fun r => r.1.kind == .K10)).length = 25 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem written_sumcheck_rounds :
    ((Census.proofFirst.filter (fun r => r.1.kind == .K3)).map (·.2.1)).sum = 43730 ∧
    ((Census.proofFirst.filter (fun r => r.1.kind == .K4 || r.1.kind == .K5)).map (·.2.1)).sum =
      3962 := by decide

/-- The old 143k heuristic's arithmetic only: no slot lower bound is inferred. -/
theorem heuristic_arithmetic : 3 * (43730 + 3962) = 143076 ∧
    absorbs 143076 = 14308 ∧ absorbs 300000 = 30000 := by decide

/-- Counterfactual repeated full reads: one write plus k complete reads. -/
theorem repeated_read_examples :
    (rereadAbsorbs 143076 1, rereadAbsorbs 300000 1) = (28616, 60000) ∧
    (rereadAbsorbs 143076 2, rereadAbsorbs 300000 2) = (42924, 90000) ∧
    (rereadAbsorbs 143076 4, rereadAbsorbs 300000 4) = (71540, 150000) ∧
    (rereadAbsorbs 143076 8, rereadAbsorbs 300000 8) = (128772, 270000) := by decide

/-- Cost scenarios if EVERY written link closing logs the complete padded old
mask vector (or both old and fresh vectors), with one write and one read. -/
theorem per_link_log_scenarios :
    3 * ((VerifiableInference.PlanWritten.proofSizedFull.codes.mask[0]?).getD default).ell = 24576 ∧
    ReqLit.shapeFull.link.length * rereadAbsorbs 24576 1 = 122900 ∧
    ReqLit.shapeFull.link.length * rereadAbsorbs 49152 1 = 245800 := by decide

end FlashVerify.Lane.Prep.MaskRows
