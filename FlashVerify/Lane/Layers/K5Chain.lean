import Johnson.Desc.First.Att.K5AttentionKind
import Johnson.AtFull.Public.Owners
import Johnson.Desc.First.Att.K5Returns

/-!
# Step 4.6 K5-C: one K5 group step's rounds as shapes and a plan (the chain kind's data)

A K5 group step (one attention segment's own rounds) is 162 rounds of 16 shapes at the stored own
rounds (`armAW.2.1`; the same for all twelve groups, `K5PlanStored.planOk_stored`). Lookup's K3-C
(lane/lookup, in progress, `Lane/Lookup/K3Chunk.lean`) builds the generic chunk kind over a place's
chain: positions = rounds, one step table per round shape, a fixed plan table `(p, shape + 1)`,
step = upstream's `Fmt.Chain.queryW` at `formatHash`. This file is K5's instance data for it:

* `ChainShape`: message words, kind, verifier blocks (Lookup's `Shape` also carries the entry, here
  `(rounds p)[k].entry`, which is plan data).
* `shapesS` (16) and `planS` (162 shape indices, `planStrS`), read off `fixtures/k5/payload.json`
  (`proof:c1:l1:p3`).
* `script_ownC_slots` (1072 slots) and `rounds_ownC_length` (162 rounds).
* Ties to upstream's declared rounds by `decide` (no run is unrolled):
  - `planS_length`: 162 positions = `(rounds p).length` (`rounds_ownC_length`);
  - **`plan_msg`**: round `k`'s message has `8 · n` bytes, `n` the plan shape's words, exactly the
    declared entry's `msg`;
  - **`plan_kind`**: the kind (which upstream reads off the
    round's name: "PSC epsilon" joins, "PSC values" sends nothing back) of every round;
  - **`plan_drawE`**: each round draws the declared number of elements (30 at "ZERO", none at
    "PSC values", else 1).
  The verifier blocks `K` are the stored file's (`K_blocks`), as in Lookup's K3-C.
-/

namespace FlashVerify.Lane.Layers.K5

open VerifiableInference.Desc.First.Att.P

/-- The stored own rounds (as `K5PlanStored.ownW` and `K5HearOk.ownS`). -/
abbrev ownC : OnBytes.Params.AttentionRounds := OnBytes.Road.K4.Trial.AttK7Owners.armAW.2.1

/-- A round's shape on the chain: message words, kind, verifier blocks. -/
structure ChainShape where
  n : Nat
  kd : Fmt.Kind
  K : Nat
  deriving DecidableEq, Inhabited

/-- **The 16 round shapes of a K5 group step** (`a` … `p` in `planStrS`). -/
def shapesS : List ChainShape :=
  [⟨42, .join, 5⟩, ⟨9, .elems, 5⟩, ⟨6, .elems, 9⟩, ⟨120, .nothing, 0⟩, ⟨24, .join, 5⟩,
   ⟨54, .join, 5⟩, ⟨0, .elems, 5⟩, ⟨9, .join, 5⟩, ⟨3, .join, 5⟩, ⟨0, .elems, 135⟩,
   ⟨60, .elems, 5⟩, ⟨6, .elems, 5⟩, ⟨36, .elems, 5⟩, ⟨33, .elems, 5⟩, ⟨33, .elems, 9⟩,
   ⟨612, .nothing, 0⟩]

/-- The plan of a group step, one letter per round (`'a' + shape index`). -/
def planStrS : String :=
  "abbbbbbbbbbbbbbbbbcdebbbbbbbbbbbbbbcdfbbbbbbbbbbbbbcdghbbbbbbbbbbbbbbbbcdibbbbbbbbbbbbbcdjkibbbbbbbbbbbbbbbbbbbbcdgillllllllllmmmnnnnnnnnnnopgibbbbbbbbbbbbbbbbbcd"

/-- **The plan**: 162 shape indices. -/
def planS : List Nat := planStrS.toList.map fun c => c.toNat - 97

/-- The shape at position `k`. -/
def shapeAtS (k : Nat) : ChainShape := shapesS.getD (planS.getD k 0) default

theorem planS_length : planS.length = 162 := by decide +kernel

theorem planS_lt : ∀ j ∈ planS, j < shapesS.length := by decide +kernel

/-- The kind of a round, from its name (FORMAT: "the kind of a round … follows from the round's
name"). -/
def kindOfName (name : String) : Fmt.Kind :=
  if name = "PSC epsilon" then .join else if name = "PSC values" then .nothing else .elems

/-- The declared entries at the stored own rounds (any link, piece, work, `before`). -/
theorem rounds_entries (p : Par) (h : p.own = ownC) :
    (rounds p).map (fun d => (d.entry.name, d.entry.msg, d.entry.drawE)) =
      (entriesOf 0 (script ownC)).map (fun e => (e.name, e.msg, e.drawE)) := by
  unfold rounds
  rw [h, List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  split <;> rfl

/-- **Message bytes, round for round**: 8 · the plan shape's words. -/
theorem plan_msg (p : Par) (h : p.own = ownC) :
    (rounds p).map (fun d => d.entry.msg) = (List.range 162).map fun k => 8 * (shapeAtS k).n := by
  have e := congrArg (List.map fun x => x.2.1) (rounds_entries p h)
  simp only [List.map_map] at e
  rw [show (rounds p).map (fun d => d.entry.msg) = _ from e]
  decide +kernel

/-- **Draw counts, round for round.** -/
theorem plan_drawE (p : Par) (h : p.own = ownC) :
    (rounds p).map (fun d => d.entry.drawE) =
      (List.range 162).map fun k => if (shapeAtS k).K = 0 then 0 else if (shapeAtS k).K = 135 then 30 else 1 := by
  have e := congrArg (List.map fun x => x.2.2) (rounds_entries p h)
  simp only [List.map_map] at e
  rw [show (rounds p).map (fun d => d.entry.drawE) = _ from e]
  decide +kernel

/-- **The kind of every round** is the plan shape's. -/
theorem plan_kind (p : Par) (h : p.own = ownC) :
    (rounds p).map (fun d => kindOfName d.entry.name) = (List.range 162).map fun k => (shapeAtS k).kd := by
  have e := congrArg (List.map fun x => kindOfName x.1) (rounds_entries p h)
  simp only [List.map_map] at e
  rw [show (rounds p).map (fun d => kindOfName d.entry.name) = _ from e]
  decide +kernel

/-- The slots K5's stretch takes at the stored own rounds (the ledger room `Free` must give). -/
theorem script_ownC_slots : slotsOf (script ownC) = 1072 := by decide +kernel

/-- **162 rounds per group** at the stored own rounds (any link, piece, work and `before`). -/
theorem rounds_ownC_length (p : Par) (h : p.own = ownC) : (rounds p).length = 162 := by
  unfold rounds
  rw [h, List.length_map]
  decide +kernel

end FlashVerify.Lane.Layers.K5
