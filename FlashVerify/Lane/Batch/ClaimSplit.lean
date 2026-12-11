import FlashVerify.Lane.Batch.Claims
import FlashVerify.Contract.Blob
import Johnson.Desc.First.Shape.Parts

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# CL-1e: a claim as a plan skeleton plus a value list (docs/lane-notes/CL-1e.md; lead decision
"chunk B → C claims, option (b)", step4-status.md)

The claims of K3a and K4-front are made from chunk B's state and used in chunk C. Only their field
elements cross the cut: the rest of each claim (the **skeleton**: labels, slots, entries, counts)
is rebuilt in chunk C from the plan.

## Exported names and guarantees

**1. The split** (`Skel` = upstream's `First.Shape.ClaimSh`, "no field element, by type",
`Johnson/Desc/First/Shape/Parts.lean:157`):
* `skel c = claimSh c` (eqFirst, each entry's (tree,row,idx), each slot's number, each run's
  (tree,row,first,#w,w0,n)); `vals c` = const, entry coefficients, slot coefficients, then per run
  its factor and weights. `nVals k = 1 + #ents + #slots + Σ (1 + #w)` (a function of the skeleton),
  **`vals_length`**.
* `rebuildP` (prefix form), `rebuild`; **`rebuild_skel_vals`** (`rebuild (skel c) (vals c) = some c`),
  `rebuildP_enc`, **`rebuild_dec`** (what rebuilds has that skeleton and those values),
  **`skel_vals_inj`**; lists: `valsL`, `rebuildL`, `rebuildL_enc`, `rebuildL_dec`, `skelL_valsL_inj`.

**2. The value-only codec**: `claimValCodec k : Codec Cl` (cells = the values' `cellsE` only; the
skeleton `k` is the decoder's parameter; `canon c := skel c = k ∧ values canonical`);
`canonVals_of_canonCl`. The stream `encVals xs = Codec.e.encL (valsL xs)`, the reader
`readCls ks` (one `claimValCodec` per skeleton), **`readCls_enc`**, **`readCls_dec`**,
**`encVals_inj`** (one skeleton list, one stream: one claim list).
Cells: **`encVals_length`** (`3 · Σ nVals`), **`encClaim_length`** (CL-1's cells = value cells +
`skelCells`, `skelCells k = 4 + 3·#ents + #slots + 6·#runs`).

**3. The cut cells over the value stream**:
* blob (contract 16.2 rule 2, the lead's choice): `ValCut` (8 cells: the handle as 4 words),
  `ValCut.Holds H x xs` (handle = `CutHashI` hash of the stream's cell bytes, as
  `Ledger.BlobFor.cellList`); **`valCut_unique`**;
  the reader's guarantee **`valRead`** (chunk C's witness stream hashing to chunk B's handle
  decodes, against the skeletons, to chunk B's claims, or `H.Collision`), `valRead_eq`,
  **`valRead_hc`** (at `stateHashI`: or `HashCollision`).
* log (CL-1's `ClaimCut`, for a schedule that streams it): **`valLog_read`**.

**4. The skeleton from the plan**: `SkRun Pl` (a run on skeletons over a public projection
`plan : S → Pl`), **`SkelLaw plan Inv run G`** (the named hypothesis per run kind: from an
invariant state, the run's claims have skeletons `G n (plan s)` and the projection behind is
`plan s'`), `skelIn` (the fold over the order); **`skeleton_of_plan`** (any segment of the claim
fold), **`skeleton_of_plan_in`** (`claimsInBy`): the claims' skeleton list is `skelIn G order`
applied to `plan s` alone. `skelLaw_of_strong`: upstream's strong `RunLaw` form
(`Johnson/Desc/First/Batch/Shape/ClaimShape.lean`, `plan := chainSh`) is such a law.
Evidence for the K3a/K4-front instances (executable, not a theorem): lane/lookup 8456951,
`tools/k8_bc_skeleton.lean` rebuilds all 39,649 skeleton cells of the stored link's 532 claims from
the plan alone, on three fabricated inputs; the value part is 44,475 cells (K8-7.md "B/C value blob").
-/

namespace FlashVerify.Lane.Batch.ClaimSplit

open FlashVerify.Contract
open FlashVerify.Lane.Batch
open FlashVerify.Log (canonE cellsE)
open FlashVerify.Narrow (Word)
open OnBytes (E)
open OnBytes.Model (Ent Aff Run2)
open VerifiableInference.Desc (Block claimsInStep claimsInBy named)
open VerifiableInference.Desc.First.Shape (ClaimSh claimSh AffSh RunSh EntSh affSh runSh entSh)


/-! ## 1. The split -/

/-- **The skeleton**: a claim without its field elements (upstream's `ClaimSh`). -/
abbrev Skel : Type := ClaimSh

/-- The skeleton's parts (upstream's `ClaimSh.eqFirst`, `AffSh.ents ∘ form`, ...). -/
def Skel.eqF (k : Skel) : Option ℕ := k.1
def Skel.ents (k : Skel) : List EntSh := k.2.1.1
def Skel.slots (k : Skel) : List ℕ := k.2.1.2
def Skel.runs (k : Skel) : List RunSh := k.2.2

/-- A run's skeleton parts (upstream's `RunSh.tree` ... `RunSh.n`). -/
def rsTree (r : RunSh) : ℕ := r.1
def rsRow (r : RunSh) : ℕ := r.2.1
def rsFirst (r : RunSh) : ℕ := r.2.2.1
def rsWeights (r : RunSh) : ℕ := r.2.2.2.1
def rsW0 (r : RunSh) : ℕ := r.2.2.2.2.1
def rsN (r : RunSh) : ℕ := r.2.2.2.2.2

/-- The skeleton of a claim. -/
def skel (c : Cl) : Skel := claimSh c

theorem eqF_skel (c : Cl) : Skel.eqF (skel c) = c.eqFirst := rfl
theorem ents_skel (c : Cl) : Skel.ents (skel c) = c.form.ents.toList.map entSh := rfl
theorem slots_skel (c : Cl) : Skel.slots (skel c) = c.form.slots.toList.map (·.1) := rfl
theorem runs_skel (c : Cl) : Skel.runs (skel c) = c.runs.toList.map runSh := rfl
theorem weights_runSh (r : Run2) : rsWeights (runSh r) = r.w.toList.length := rfl

/-- A run's values: its factor, then its weights. -/
def runVals (r : Run2) : List E := r.coef :: r.w.toList

/-- **The values of a claim**: the constant, the entries' coefficients, the slots' coefficients,
then each run's factor and weights. -/
def vals (c : Cl) : List E :=
  c.form.const :: (c.form.ents.toList.map (·.coef) ++ c.form.slots.toList.map (·.2) ++
    c.runs.toList.flatMap runVals)

/-- How many values a claim of skeleton `k` has. -/
def nVals (k : Skel) : ℕ :=
  1 + (Skel.ents k).length + (Skel.slots k).length + ((Skel.runs k).map fun r => 1 + rsWeights r).sum

theorem sum_map_runVals (rs : List Run2) :
    (rs.flatMap runVals).length = ((rs.map runSh).map fun r => 1 + rsWeights r).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons, runVals,
      List.length_cons, weights_runSh]
    omega

/-- **The number of values is the skeleton's.** -/
theorem vals_length (c : Cl) : (vals c).length = nVals (skel c) := by
  rw [nVals, ents_skel, slots_skel, runs_skel, ← sum_map_runVals]
  simp only [vals, List.length_cons, List.length_append, List.length_map]
  omega

/-! ### Rebuilding -/

def rbEnts : List EntSh → List E → Option (List Ent × List E)
  | [], vs => some ([], vs)
  | _ :: _, [] => none
  | (t, ro, i) :: ks, e :: vs =>
    (rbEnts ks vs).map fun p => ({ tree := t, row := ro, idx := i, coef := e } :: p.1, p.2)

def rbSlots : List ℕ → List E → Option (List (ℕ × E) × List E)
  | [], vs => some ([], vs)
  | _ :: _, [] => none
  | j :: ks, e :: vs => (rbSlots ks vs).map fun p => ((j, e) :: p.1, p.2)

def takeN : ℕ → List E → Option (List E × List E)
  | 0, vs => some ([], vs)
  | _ + 1, [] => none
  | n + 1, e :: vs => (takeN n vs).map fun p => (e :: p.1, p.2)

def mkRun (k : RunSh) (co : E) (w : List E) : Run2 :=
  { tree := rsTree k, row := rsRow k, first := rsFirst k, coef := co, w := Array.mk w,
    w0 := rsW0 k, n := rsN k }

def rbRun (k : RunSh) : List E → Option (Run2 × List E)
  | [] => none
  | co :: vs => (takeN (rsWeights k) vs).map fun p => (mkRun k co p.1, p.2)

def rbRuns : List RunSh → List E → Option (List Run2 × List E)
  | [], vs => some ([], vs)
  | k :: ks, vs => (rbRun k vs).bind fun p => (rbRuns ks p.2).map fun q => (p.1 :: q.1, q.2)

def mkClaim (k : Skel) (c0 : E) (es : List Ent) (ss : List (ℕ × E)) (rs : List Run2) : Cl :=
  { form := { ents := Array.mk es, slots := Array.mk ss, const := c0 }, runs := Array.mk rs,
    eqFirst := Skel.eqF k }

/-- **Rebuild a claim from its skeleton** and the front of a value list; the rest is returned. -/
def rebuildP (k : Skel) : List E → Option (Cl × List E)
  | [] => none
  | c0 :: vs =>
    (rbEnts (Skel.ents k) vs).bind fun a =>
      (rbSlots (Skel.slots k) a.2).bind fun b =>
        (rbRuns (Skel.runs k) b.2).map fun d => (mkClaim k c0 a.1 b.1 d.1, d.2)

/-- **Rebuild a claim** from its skeleton and exactly its values. -/
def rebuild (k : Skel) (vs : List E) : Option Cl :=
  match rebuildP k vs with
  | some (c, []) => some c
  | _ => none

theorem rbEnts_enc : ∀ (es : List Ent) (r : List E),
    rbEnts (es.map entSh) (es.map (·.coef) ++ r) = some (es, r)
  | [], _ => rfl
  | e :: es, r => by
    simp only [List.map_cons, List.cons_append, entSh, rbEnts, rbEnts_enc es r, Option.map_some]

theorem rbSlots_enc : ∀ (ss : List (ℕ × E)) (r : List E),
    rbSlots (ss.map (·.1)) (ss.map (·.2) ++ r) = some (ss, r)
  | [], _ => rfl
  | s :: ss, r => by
    simp only [List.map_cons, List.cons_append, rbSlots, rbSlots_enc ss r, Option.map_some]

theorem takeN_enc : ∀ (w r : List E), takeN w.length (w ++ r) = some (w, r)
  | [], _ => rfl
  | e :: w, r => by
    simp only [List.length_cons, List.cons_append, takeN, takeN_enc w r, Option.map_some]

theorem rbRun_enc (x : Run2) (r : List E) : rbRun (runSh x) (runVals x ++ r) = some (x, r) := by
  simp only [runVals, List.cons_append, rbRun]
  rw [weights_runSh, takeN_enc]
  all_goals rfl

theorem rbRuns_enc : ∀ (rs : List Run2) (r : List E),
    rbRuns (rs.map runSh) (rs.flatMap runVals ++ r) = some (rs, r)
  | [], _ => rfl
  | x :: rs, r => by
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc, rbRuns, rbRun_enc,
      Option.bind_some, rbRuns_enc rs r, Option.map_some]

theorem rebuildP_enc (c : Cl) (r : List E) : rebuildP (skel c) (vals c ++ r) = some (c, r) := by
  simp only [vals, List.cons_append, rebuildP, List.append_assoc, ents_skel, slots_skel, runs_skel,
    rbEnts_enc, rbSlots_enc, rbRuns_enc, Option.bind_some, Option.map_some]
  all_goals rfl

/-- **The skeleton and the values give the claim back.** -/
theorem rebuild_skel_vals (c : Cl) : rebuild (skel c) (vals c) = some c := by
  have h := rebuildP_enc c []
  rw [List.append_nil] at h
  simp only [rebuild, h]

theorem rbEnts_dec : ∀ (ks : List EntSh) (l : List E) (es : List Ent) (r : List E),
    rbEnts ks l = some (es, r) → es.map entSh = ks ∧ l = es.map (·.coef) ++ r
  | [], l, es, r, h => by
    simp only [rbEnts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | _ :: _, [], _, _, h => by simp [rbEnts] at h
  | (t, ro, i) :: ks, e :: vs, es, r, h => by
    simp only [rbEnts, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨es', r', h1, rfl, rfl⟩ := h
    obtain ⟨e1, e2⟩ := rbEnts_dec ks vs es' r' h1
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, e1]
      all_goals rfl
    · rw [e2]
      all_goals rfl

theorem rbSlots_dec : ∀ (ks : List ℕ) (l : List E) (ss : List (ℕ × E)) (r : List E),
    rbSlots ks l = some (ss, r) → ss.map (·.1) = ks ∧ l = ss.map (·.2) ++ r
  | [], l, ss, r, h => by
    simp only [rbSlots, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | _ :: _, [], _, _, h => by simp [rbSlots] at h
  | j :: ks, e :: vs, ss, r, h => by
    simp only [rbSlots, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨ss', r', h1, rfl, rfl⟩ := h
    obtain ⟨e1, e2⟩ := rbSlots_dec ks vs ss' r' h1
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, e1]
    · rw [e2]
      all_goals rfl

theorem takeN_dec : ∀ (n : ℕ) (l w r : List E), takeN n l = some (w, r) → w.length = n ∧ l = w ++ r
  | 0, l, w, r, h => by
    simp only [takeN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | _ + 1, [], _, _, h => by simp [takeN] at h
  | n + 1, e :: vs, w, r, h => by
    simp only [takeN, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨w', r', h1, rfl, rfl⟩ := h
    obtain ⟨e1, e2⟩ := takeN_dec n vs w' r' h1
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, e1]
    · rw [e2]
      all_goals rfl

theorem runSh_mkRun (k : RunSh) (co : E) (w : List E) (h : w.length = rsWeights k) :
    runSh (mkRun k co w) = k := by
  show (k.1, k.2.1, k.2.2.1, w.length, k.2.2.2.2.1, k.2.2.2.2.2) = k
  rw [h]
  all_goals rfl

theorem rbRun_dec {k : RunSh} {l : List E} {x : Run2} {r : List E} (h : rbRun k l = some (x, r)) :
    runSh x = k ∧ l = runVals x ++ r := by
  cases l with
  | nil => simp [rbRun] at h
  | cons co vs =>
    simp only [rbRun, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨w, r', h1, rfl, rfl⟩ := h
    obtain ⟨e1, e2⟩ := takeN_dec _ vs w r' h1
    refine ⟨runSh_mkRun k co w e1, ?_⟩
    rw [e2]
    all_goals rfl

theorem rbRuns_dec : ∀ (ks : List RunSh) (l : List E) (rs : List Run2) (r : List E),
    rbRuns ks l = some (rs, r) → rs.map runSh = ks ∧ l = rs.flatMap runVals ++ r
  | [], l, rs, r, h => by
    simp only [rbRuns, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | k :: ks, l, rs, r, h => by
    simp only [rbRuns, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
      Prod.mk.injEq] at h
    obtain ⟨x, l1, h1, rs', r', h2, rfl, rfl⟩ := h
    obtain ⟨e1, e2⟩ := rbRun_dec h1
    obtain ⟨e3, e4⟩ := rbRuns_dec ks l1 rs' r' h2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, e1, e3]
    · rw [e2, e4, List.flatMap_cons]
      simp only [List.append_assoc]

/-- **What rebuilds from the front** has that skeleton, and the list starts with its values. -/
theorem rebuildP_dec {k : Skel} {l : List E} {c : Cl} {r : List E} (h : rebuildP k l = some (c, r)) :
    skel c = k ∧ l = vals c ++ r := by
  cases l with
  | nil => simp [rebuildP] at h
  | cons c0 vs =>
    simp only [rebuildP, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
      Prod.mk.injEq] at h
    obtain ⟨es, l1, h1, ss, l2, h2, rs, r', h3, rfl, rfl⟩ := h
    obtain ⟨e1, e2⟩ := rbEnts_dec _ _ _ _ h1
    obtain ⟨s1, s2⟩ := rbSlots_dec _ _ _ _ h2
    obtain ⟨r1, r2⟩ := rbRuns_dec _ _ _ _ h3
    refine ⟨?_, ?_⟩
    · obtain ⟨q, ⟨ke, ks⟩, kr⟩ := k
      show (q, (es.map entSh, ss.map (·.1)), rs.map runSh) = (q, (ke, ks), kr)
      rw [e1, s1, r1]
      all_goals rfl
    · rw [e2, s2, r2]
      simp only [vals, mkClaim, List.cons_append, List.append_assoc]

/-- **What rebuilds** has that skeleton and exactly those values. -/
theorem rebuild_dec {k : Skel} {vs : List E} {c : Cl} (h : rebuild k vs = some c) :
    skel c = k ∧ vals c = vs := by
  cases hr : rebuildP k vs with
  | none => simp [rebuild, hr] at h
  | some p =>
    obtain ⟨c', r⟩ := p
    cases r with
    | nil =>
      simp only [rebuild, hr, Option.some.injEq] at h
      subst h
      obtain ⟨e1, e2⟩ := rebuildP_dec hr
      exact ⟨e1, by rw [e2, List.append_nil]⟩
    | cons x r => simp [rebuild, hr] at h

/-- **The skeleton and the values fix the claim.** -/
theorem skel_vals_inj {c c' : Cl} (hk : skel c = skel c') (hv : vals c = vals c') : c = c' := by
  have h1 := rebuild_skel_vals c
  rw [hk, hv, rebuild_skel_vals c'] at h1
  exact (Option.some.inj h1).symm

/-! ### Lists of claims -/

/-- The values of a claim list, one claim after the other. -/
def valsL (xs : List Cl) : List E := xs.flatMap vals

theorem valsL_cons (c : Cl) (xs : List Cl) : valsL (c :: xs) = vals c ++ valsL xs := rfl

/-- Rebuild a claim list from its skeletons and the values, all used. -/
def rebuildL : List Skel → List E → Option (List Cl)
  | [], vs => if vs.isEmpty then some [] else none
  | k :: ks, vs => (rebuildP k vs).bind fun p => (rebuildL ks p.2).map (p.1 :: ·)

theorem rebuildL_enc : ∀ xs : List Cl, rebuildL (xs.map skel) (valsL xs) = some xs
  | [] => rfl
  | c :: xs => by
    rw [List.map_cons, valsL_cons]
    simp only [rebuildL, rebuildP_enc, Option.bind_some, rebuildL_enc xs, Option.map_some]

theorem rebuildL_dec : ∀ (ks : List Skel) (vs : List E) (xs : List Cl),
    rebuildL ks vs = some xs → xs.map skel = ks ∧ valsL xs = vs
  | [], vs, xs, h => by
    cases vs with
    | nil =>
      simp [rebuildL] at h
      subst h
      exact ⟨rfl, rfl⟩
    | cons v vs => simp [rebuildL] at h
  | k :: ks, vs, xs, h => by
    simp only [rebuildL, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨c, r, h1, ys, h2, rfl⟩ := h
    obtain ⟨e1, e2⟩ := rebuildP_dec h1
    obtain ⟨e3, e4⟩ := rebuildL_dec ks r ys h2
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, e1, e3]
    · rw [valsL_cons, e4, e2]

/-- **The skeleton list and the value list fix the claim list.** -/
theorem skelL_valsL_inj {xs ys : List Cl} (hk : xs.map skel = ys.map skel)
    (hv : valsL xs = valsL ys) : xs = ys := by
  have h1 := rebuildL_enc xs
  rw [hk, hv, rebuildL_enc ys] at h1
  exact (Option.some.inj h1).symm

/-! ## 2. The value-only codec -/

/-- The values are canonical elements. -/
def CanonV (c : Cl) : Prop := Codec.e.canonL (vals c)

def CanonVL (xs : List Cl) : Prop := ∀ c ∈ xs, CanonV c

/-- CL-1's canonical claims have canonical values. -/
theorem canonVals_of_canonCl {c : Cl} (h : canonCl c) : CanonV c := by
  obtain ⟨-, -, -, -, hk, he, hs, hr⟩ := h
  intro e he'
  simp only [vals, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, runVals] at he'
  rcases he' with rfl | ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl | hw⟩)
  · exact hk
  · have h' := he x hx
    unfold canonEnt at h'
    exact h'.2.2.2
  · have h' := hs x hx
    unfold canonSlot at h'
    exact h'.2
  · have h' := hr x hx
    unfold canonRun at h'
    exact h'.2.2.2.2.2.2.1
  · have h' := hr x hx
    unfold canonRun at h'
    exact h'.2.2.2.2.2.2.2 e hw

theorem canonVL_of_canonCls {xs : List Cl} (h : canonCls xs) : CanonVL xs :=
  fun c hc => canonVals_of_canonCl (h c hc)

theorem vals_ne (c : Cl) : vals c ≠ [] := List.cons_ne_nil _ _

/-- **A claim's cells given its skeleton**: only the values' cells; the decoder reads `nVals k`
elements and rebuilds against `k`. -/
def claimValCodec (k : Skel) : Codec Cl where
  enc c := Codec.e.encL (vals c)
  dec l := (Codec.e.decL (nVals k) l).bind fun p => (rebuild k p.1).map fun c => (c, p.2)
  canon c := skel c = k ∧ CanonV c
  dec_enc c h r := by
    obtain ⟨hk, hc⟩ := h
    show (Codec.e.decL (nVals k) (Codec.e.encL (vals c) ++ r)).bind
      (fun p => (rebuild k p.1).map fun c => (c, p.2)) = some (c, r)
    subst hk
    rw [← vals_length, Codec.e.decL_enc hc, Option.bind_some]
    dsimp only
    rw [rebuild_skel_vals, Option.map_some]
  dec_canon l c r h := by
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨vs, r', h1, c', h2, rfl, rfl⟩ := h
    obtain ⟨hc, hl, -⟩ := Codec.e.decL_dec h1
    obtain ⟨hk, hv⟩ := rebuild_dec h2
    refine ⟨⟨hk, ?_⟩, ?_⟩
    · show Codec.e.canonL (vals c')
      rw [hv]
      exact hc
    · show l = Codec.e.encL (vals c') ++ r'
      rw [hl, hv]
  enc_ne c := by
    show (vals c).flatMap cellsE ≠ []
    cases h : vals c with
    | nil => exact absurd h (vals_ne c)
    | cons e _ => simp [cellsE]

/-- **The value stream** of a claim list (the blob's cells). -/
def encVals (xs : List Cl) : List (F P) := Codec.e.encL (valsL xs)

theorem encVals_cons (c : Cl) (xs : List Cl) (k : Skel) :
    encVals (c :: xs) = (claimValCodec k).enc c ++ encVals xs := by
  show Codec.e.encL (vals c ++ valsL xs) = Codec.e.encL (vals c) ++ Codec.e.encL (valsL xs)
  rw [Codec.encL_append]

/-- **The reader**: one claim per skeleton, from the front of the stream. -/
def readCls : List Skel → Rd (List Cl)
  | [], l => some ([], l)
  | k :: ks, l => ((claimValCodec k).dec l).bind fun p =>
      (readCls ks p.2).map fun q => (p.1 :: q.1, q.2)

theorem readCls_enc : ∀ (xs : List Cl), CanonVL xs → ∀ r,
    readCls (xs.map skel) (encVals xs ++ r) = some (xs, r)
  | [], _, _ => rfl
  | c :: xs, h, r => by
    have hc : (claimValCodec (skel c)).canon c :=
      show skel c = skel c ∧ CanonV c from ⟨rfl, h c List.mem_cons_self⟩
    have hd := (claimValCodec (skel c)).dec_enc c hc (encVals xs ++ r)
    have ih := readCls_enc xs (fun x hx => h x (List.mem_cons_of_mem c hx)) r
    rw [List.map_cons, encVals_cons c xs (skel c), List.append_assoc]
    simp only [readCls, hd, Option.bind_some, ih, Option.map_some]

theorem readCls_dec : ∀ (ks : List Skel) (l : List (F P)) (xs : List Cl) (r : List (F P)),
    readCls ks l = some (xs, r) → xs.map skel = ks ∧ CanonVL xs ∧ l = encVals xs ++ r
  | [], l, xs, r, h => by
    simp only [readCls, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | k :: ks, l, xs, r, h => by
    simp only [readCls, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists,
      Prod.mk.injEq] at h
    obtain ⟨c, l1, h1, ys, r', h2, rfl, rfl⟩ := h
    obtain ⟨⟨hk, hc⟩, e1⟩ := (claimValCodec k).dec_canon _ _ _ h1
    obtain ⟨e2, hc2, e3⟩ := readCls_dec ks l1 ys r' h2
    refine ⟨?_, fun x hx => ?_, ?_⟩
    · rw [List.map_cons, hk, e2]
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hc
      · exact hc2 x hx
    · rw [e1, e3, encVals_cons c ys k, List.append_assoc]

/-- **One skeleton list and one value stream: one claim list.** -/
theorem encVals_inj {xs ys : List Cl} (hk : xs.map skel = ys.map skel) (hx : CanonVL xs)
    (hy : CanonVL ys) (he : encVals xs = encVals ys) : xs = ys := by
  have h1 := readCls_enc xs hx []
  rw [hk, he, readCls_enc ys hy []] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-! ### Cell counts -/

theorem encL_e_length (vs : List E) : (Codec.e.encL vs).length = 3 * vs.length := by
  induction vs with
  | nil => rfl
  | cons e vs ih =>
    show (cellsE e ++ Codec.e.encL vs).length = 3 * (e :: vs).length
    rw [List.length_append, ih, List.length_cons]
    simp only [cellsE, List.length_cons, List.length_nil]
    omega

/-- **Value cells**: three per value, `nVals` values per claim. -/
theorem encVals_length (xs : List Cl) : (encVals xs).length = 3 * ((xs.map skel).map nVals).sum := by
  unfold encVals
  rw [encL_e_length]
  congr 1
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    simp only [valsL_cons, List.length_append, vals_length, ih, List.map_cons, List.sum_cons]

/-- The cells of CL-1's claim encoding that the split leaves to the plan. -/
def skelCells (k : Skel) : ℕ :=
  4 + 3 * (Skel.ents k).length + (Skel.slots k).length + 6 * (Skel.runs k).length

theorem flatMap_length_const {α : Type} (f : α → List (F P)) (n : ℕ) (hf : ∀ a, (f a).length = n) :
    ∀ l : List α, (l.flatMap f).length = n * l.length
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf, flatMap_length_const f n hf l, List.length_cons]
    ring

theorem encRun_length (r : Run2) : (encRun r).length = 6 + 3 * (1 + rsWeights (runSh r)) := by
  have hw : (r.w.toList.flatMap cellsE).length = 3 * r.w.toList.length :=
    encL_e_length r.w.toList
  rw [weights_runSh]
  unfold encRun
  rw [List.length_append, List.length_append, hw]
  simp only [cellsE, List.length_cons, List.length_nil]
  omega

theorem encRuns_length : ∀ rs : List Run2,
    (rs.flatMap encRun).length = 6 * rs.length + 3 * ((rs.map runSh).map fun r => 1 + rsWeights r).sum
  | [] => rfl
  | r :: rs => by
    rw [List.flatMap_cons, List.length_append, encRun_length, encRuns_length rs]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    ring

/-- **CL-1's claim cells = value cells + skeleton cells.** -/
theorem encClaim_length (c : Cl) :
    (encClaim c).length = 3 * nVals (skel c) + skelCells (skel c) := by
  have he : (c.form.ents.toList.flatMap encEnt).length = 6 * c.form.ents.toList.length :=
    flatMap_length_const encEnt 6 (fun e => by simp [encEnt, cellsE]) _
  have hs : (c.form.slots.toList.flatMap encSlot).length = 4 * c.form.slots.toList.length :=
    flatMap_length_const encSlot 4 (fun s => by simp [encSlot, cellsE]) _
  have hr := encRuns_length c.runs.toList
  rw [nVals, skelCells, ents_skel, slots_skel, runs_skel]
  unfold encClaim
  rw [List.length_append, List.length_append, List.length_append, List.length_append, he, hs, hr]
  simp only [cellsE, List.length_cons, List.length_nil, List.length_map, Array.length_toList]
  ring

/-! ## 3. Cut cells over the value stream -/

/-- **The value blob at the cut** (8 cells): its handle as four words. -/
structure ValCut (F : Type) where
  handle : Vector (Word F) 4
deriving ProvableStruct

theorem valCut_size : ProvableType.size ValCut = 8 := rfl

def ValCut.digB (x : ValCut (F P)) : ByteArray :=
  Transcript.Call.wordsBA (x.handle.toList.map Word.toU)

/-- **The cells stand for the claims' values**: the handle is the hash of the value stream's cell
bytes (`Ledger.BlobFor.cellList`, 16 cells per compression). -/
def ValCut.Holds (H : CutHashI) (x : ValCut (F P)) (xs : List Cl) : Prop :=
  x.digB = H.hash (Ledger.cellListBytes (encVals xs))

/-- **One cell state, one skeleton list: one claim list**, or a collision. -/
theorem valCut_unique (H : CutHashI) {x : ValCut (F P)} {xs ys : List Cl} (h : x.Holds H xs)
    (h' : x.Holds H ys) (hk : xs.map skel = ys.map skel) (hx : CanonVL xs) (hy : CanonVL ys) :
    xs = ys ∨ H.Collision := by
  rcases H.eq_or_collision Ledger.cellListBytes_inj (h.symm.trans h') with he | hc
  · exact Or.inl (encVals_inj hk hx hy he)
  · exact Or.inr hc

/-- **The reader's guarantee**: chunk C's witness stream `w` hashes to the handle chunk B wrote;
read against the skeletons `ks` (rebuilt from the plan), it gives chunk B's claims, nothing left;
or the hash collides. -/
theorem valRead (H : CutHashI) {x : ValCut (F P)} {xs : List Cl} {ks : List Skel} {w : List (F P)}
    (hx : CanonVL xs) (hk : xs.map skel = ks) (hW : x.Holds H xs)
    (hR : x.digB = H.hash (Ledger.cellListBytes w)) :
    readCls ks w = some (xs, []) ∨ H.Collision := by
  rcases H.eq_or_collision Ledger.cellListBytes_inj (hW.symm.trans hR) with he | hc
  · left
    rw [← he, ← hk]
    have h := readCls_enc xs hx []
    rwa [List.append_nil] at h
  · exact Or.inr hc

/-- The same from the reader's side: whatever chunk C reads is chunk B's list, or a collision. -/
theorem valRead_eq (H : CutHashI) {x : ValCut (F P)} {xs ys : List Cl} {ks : List Skel}
    {w r : List (F P)} (hx : CanonVL xs) (hk : xs.map skel = ks) (hW : x.Holds H xs)
    (hR : x.digB = H.hash (Ledger.cellListBytes w)) (hd : readCls ks w = some (ys, r)) :
    (ys = xs ∧ r = []) ∨ H.Collision := by
  rcases valRead H hx hk hW hR with h | hc
  · rw [h] at hd
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj hd)
    exact Or.inl ⟨e1.symm, e2.symm⟩
  · exact Or.inr hc

/-- **At the statement's hash**: chunk C's claims are chunk B's, or `HashCollision`. -/
theorem valRead_hc (H : CutHashI) (hH : H.InStatement) {x : ValCut (F P)} {xs ys : List Cl}
    {ks : List Skel} {w r : List (F P)} (hx : CanonVL xs) (hk : xs.map skel = ks)
    (hW : x.Holds H xs) (hR : x.digB = H.hash (Ledger.cellListBytes w))
    (hd : readCls ks w = some (ys, r)) : (ys = xs ∧ r = []) ∨ HashCollision :=
  (valRead_eq H hx hk hW hR hd).imp id hH

/-- **The log form** (CL-1's `ClaimCut` over the value stream): a reader's stream behind the
writer's cut cells reads, against the skeletons, to the writer's claims; or a collision. -/
theorem valLog_read {cc : ClaimCut (F P)} {xs : List Cl} {ks : List Skel} {w : List (F P)}
    {n n' : ℕ} (hx : CanonVL xs) (hk : xs.map skel = ks) (hW : cc.Holds (encVals xs) n)
    (hR : cc.Holds w n') : (readCls ks w = some (xs, []) ∧ n' = n) ∨ HashCollision := by
  rcases ClaimCut.holds_unique hR hW with ⟨rfl, rfl⟩ | hc
  · left
    refine ⟨?_, rfl⟩
    rw [← hk]
    have h := readCls_enc xs hx []
    rwa [List.append_nil] at h
  · exact Or.inr hc

/-! ## 4. The skeleton from the plan -/

variable {S Pl : Type}

/-- **A run on skeletons**: from the claim count and a public projection of the state to the
claims' skeletons and the projection behind (upstream's `RunLaw.runG`, at `Option`). -/
abbrev SkRun (Pl : Type) : Type := ℕ → Pl → Option (List Skel × Pl)

/-- **The skeleton law of one run** (the named hypothesis per run kind): from a state with `Inv`,
a return of the run has `Inv` behind it, and its claims' skeletons and the projection behind are
what `G` computes from the count and `plan s` alone. -/
def SkelLaw (plan : S → Pl) (Inv : S → Prop) (run : ℕ → S → Except String (List Cl × S))
    (G : SkRun Pl) : Prop :=
  ∀ n s cs s', Inv s → run n s = .ok (cs, s') → Inv s' ∧ G n (plan s) = some (cs.map skel, plan s')

/-- The skeleton fold over an order (`claimsInStep` on skeletons). -/
def skelStep (G : ℕ × String → SkRun Pl) (x : List Skel × Pl) (o : ℕ × String) :
    Option (List Skel × Pl) :=
  (G o x.1.length x.2).map fun y => (x.1 ++ y.1, y.2)

def skelIn (G : ℕ × String → SkRun Pl) (order : List (ℕ × String)) (x : List Skel × Pl) :
    Option (List Skel × Pl) :=
  order.foldl (fun acc o => acc.bind fun x => skelStep G x o) (some x)

theorem skelIn_cons (G : ℕ × String → SkRun Pl) (o : ℕ × String) (order : List (ℕ × String))
    (x z : List Skel × Pl) (h : skelStep G x o = some z) :
    skelIn G (o :: order) x = skelIn G order z := by
  show order.foldl (fun acc o => acc.bind fun x => skelStep G x o) (skelStep G x o) = _
  rw [h]
  all_goals rfl

theorem claimsInStep_ok {each : ℕ × String → List Cl → S → Except String Unit}
    {bs : List (Block S Cl)} {x x' : List Cl × S} {o : ℕ × String}
    (h : claimsInStep each bs x o = .ok x') :
    ∃ run ys s', ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run ∧
      run x.1.length x.2 = .ok (ys, s') ∧ x' = (x.1 ++ ys, s') := by
  unfold claimsInStep at h
  cases hl : ((bs[o.1]?).bind fun b => b.claims.lookup o.2) with
  | none => simp [hl, named, Except.bind] at h
  | some run =>
    cases hr : run x.1.length x.2 with
    | error e => simp [hl, named, Except.bind, hr] at h
    | ok y =>
      cases he : each o y.1 y.2 with
      | error e => simp [hl, named, Except.bind, hr, he] at h
      | ok u =>
        simp [hl, named, Except.bind, hr, he] at h
        subst h
        exact ⟨run, y.1, y.2, rfl, by first | rfl | exact hr, rfl⟩

/-- **The skeleton from the plan**, on any segment of the claim fold: if every run the order names
has its skeleton law, the claims a segment adds have skeletons that `skelIn G order` computes from
the count and `plan s` alone. -/
theorem skeleton_of_plan (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (plan : S → Pl) (Inv : S → Prop) (G : ℕ × String → SkRun Pl) :
    ∀ (order : List (ℕ × String)),
    (∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      SkelLaw plan Inv run (G o)) →
    ∀ (x y : List Cl × S), Inv x.2 →
      order.foldl (fun (acc : Except String (List Cl × S)) o =>
        acc.bind fun x => claimsInStep each bs x o) (Except.ok x) = Except.ok y →
      ∃ ys, y.1 = x.1 ++ ys ∧ Inv y.2 ∧
        skelIn G order (x.1.map skel, plan x.2) = some (y.1.map skel, plan y.2)
  | [], _, x, y, hi, h => by
    simp only [List.foldl_nil, Except.ok.injEq] at h
    subst h
    exact ⟨[], by rw [List.append_nil], hi, rfl⟩
  | o :: order, hlaw, x, y, hi, h => by
    change order.foldl (fun (acc : Except String (List Cl × S)) o =>
      acc.bind fun x => claimsInStep each bs x o) (claimsInStep each bs x o) = Except.ok y at h
    cases hc : claimsInStep each bs x o with
    | error e =>
      rw [hc, Compose.claimsFold_error] at h
      cases h
    | ok x' =>
      rw [hc] at h
      obtain ⟨run, ys, s', hl, hr, rfl⟩ := claimsInStep_ok hc
      obtain ⟨hi', hG⟩ := hlaw o List.mem_cons_self run hl x.1.length x.2 ys s' hi hr
      obtain ⟨zs, hz, hi'', hs⟩ := skeleton_of_plan each bs plan Inv G order
        (fun o' ho' => hlaw o' (List.mem_cons_of_mem o ho')) (x.1 ++ ys, s') y hi' h
      refine ⟨ys ++ zs, by rw [hz]; simp, hi'', ?_⟩
      have hst : skelStep G (x.1.map skel, plan x.2) o = some ((x.1 ++ ys).map skel, plan s') := by
        simp only [skelStep, List.length_map, hG, Option.map_some, List.map_append]
      rw [skelIn_cons G o order _ _ hst]
      exact hs

/-- **The skeleton from the plan, for a link's claims** (`claimsInBy`): the claim list's skeletons
are `skelIn G order ([], plan s)`, a function of `plan s` alone. -/
theorem skeleton_of_plan_in (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (plan : S → Pl) (Inv : S → Prop) (G : ℕ × String → SkRun Pl)
    (order : List (ℕ × String))
    (hlaw : ∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      SkelLaw plan Inv run (G o))
    {s : S} {xs : List Cl} {s' : S} (hi : Inv s) (h : claimsInBy each bs order s = .ok (xs, s')) :
    skelIn G order ([], plan s) = some (xs.map skel, plan s') := by
  obtain ⟨-, -, -, hs⟩ := skeleton_of_plan each bs plan Inv G order hlaw ([], s) (xs, s') hi h
  exact hs

/-! ### A plan-level premise `P` beside `Inv`

Some runs need premises that are facts about the PLAN (`plan s`), not the state. `SkelLawP` takes
`P (plan s)` as an extra hypothesis; the fold carries `P` along the plan by a preservation premise on
`G` alone, so runs whose law does not need `P` owe nothing (`skelLawP_of_skelLaw`). -/

/-- **The skeleton law of one run, under a plan premise `P`**: `SkelLaw` with `P (plan s)` as an
extra hypothesis. -/
def SkelLawP (plan : S → Pl) (Inv : S → Prop) (P : Pl → Prop)
    (run : ℕ → S → Except String (List Cl × S)) (G : SkRun Pl) : Prop :=
  ∀ n s cs s', Inv s → P (plan s) → run n s = .ok (cs, s') →
    Inv s' ∧ G n (plan s) = some (cs.map skel, plan s')

/-- **Every skeleton law is one under any plan premise.** -/
theorem skelLawP_of_skelLaw {plan : S → Pl} {Inv : S → Prop} (P : Pl → Prop)
    {run : ℕ → S → Except String (List Cl × S)} {G : SkRun Pl} (h : SkelLaw plan Inv run G) :
    SkelLawP plan Inv P run G :=
  fun n s cs s' hi _ hr => h n s cs s' hi hr

/-- **The skeleton from the plan, under a plan premise `P`**, on any segment of the claim fold:
as `skeleton_of_plan`, where each run's law may assume `P` of the plan before it, `P` holds at the
segment start, and every `G o` the order names keeps `P`. Also returns `P` of the plan behind. -/
theorem skeleton_of_planP (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (plan : S → Pl) (Inv : S → Prop) (P : Pl → Prop)
    (G : ℕ × String → SkRun Pl) :
    ∀ (order : List (ℕ × String)),
    (∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      SkelLawP plan Inv P run (G o)) →
    (∀ o ∈ order, ∀ n p ys p', P p → G o n p = some (ys, p') → P p') →
    ∀ (x y : List Cl × S), Inv x.2 → P (plan x.2) →
      order.foldl (fun (acc : Except String (List Cl × S)) o =>
        acc.bind fun x => claimsInStep each bs x o) (Except.ok x) = Except.ok y →
      ∃ ys, y.1 = x.1 ++ ys ∧ Inv y.2 ∧ P (plan y.2) ∧
        skelIn G order (x.1.map skel, plan x.2) = some (y.1.map skel, plan y.2)
  | [], _, _, x, y, hi, hp, h => by
    simp only [List.foldl_nil, Except.ok.injEq] at h
    subst h
    exact ⟨[], by rw [List.append_nil], hi, hp, rfl⟩
  | o :: order, hlaw, hpres, x, y, hi, hp, h => by
    change order.foldl (fun (acc : Except String (List Cl × S)) o =>
      acc.bind fun x => claimsInStep each bs x o) (claimsInStep each bs x o) = Except.ok y at h
    cases hc : claimsInStep each bs x o with
    | error e =>
      rw [hc, Compose.claimsFold_error] at h
      cases h
    | ok x' =>
      rw [hc] at h
      obtain ⟨run, ys, s', hl, hr, rfl⟩ := claimsInStep_ok hc
      obtain ⟨hi', hG⟩ := hlaw o List.mem_cons_self run hl x.1.length x.2 ys s' hi hp hr
      have hp' : P (plan s') := hpres o List.mem_cons_self _ _ _ _ hp hG
      obtain ⟨zs, hz, hi'', hp'', hs⟩ := skeleton_of_planP each bs plan Inv P G order
        (fun o' ho' => hlaw o' (List.mem_cons_of_mem o ho'))
        (fun o' ho' => hpres o' (List.mem_cons_of_mem o ho')) (x.1 ++ ys, s') y hi' hp' h
      refine ⟨ys ++ zs, by rw [hz]; simp, hi'', hp'', ?_⟩
      have hst : skelStep G (x.1.map skel, plan x.2) o = some ((x.1 ++ ys).map skel, plan s') := by
        simp only [skelStep, List.length_map, hG, Option.map_some, List.map_append]
      rw [skelIn_cons G o order _ _ hst]
      exact hs

/-- **The skeleton from the plan, for a link's claims, under a plan premise `P`**
(`claimsInBy`): as `skeleton_of_plan_in`, with `P (plan s)` at the start and `P` kept by every
`G o` the order names. -/
theorem skeleton_of_planP_in (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (plan : S → Pl) (Inv : S → Prop) (P : Pl → Prop)
    (G : ℕ × String → SkRun Pl) (order : List (ℕ × String))
    (hlaw : ∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      SkelLawP plan Inv P run (G o))
    (hpres : ∀ o ∈ order, ∀ n p ys p', P p → G o n p = some (ys, p') → P p')
    {s : S} {xs : List Cl} {s' : S} (hi : Inv s) (hp : P (plan s))
    (h : claimsInBy each bs order s = .ok (xs, s')) :
    skelIn G order ([], plan s) = some (xs.map skel, plan s') := by
  obtain ⟨-, -, -, -, hs⟩ :=
    skeleton_of_planP each bs plan Inv P G order hlaw hpres ([], s) (xs, s') hi hp h
  exact hs

/-- **Upstream's strong `RunLaw` form is a skeleton law** (`RunLaw.ofStrong`,
`Johnson/Desc/First/Batch/Shape/ClaimShape.lean`): with `plan := chainSh` and no invariant. -/
theorem skelLaw_of_strong (plan : S → Pl) (run : ℕ → S → Except String (List Cl × S))
    (runG : ℕ → Pl → Except String (List ClaimSh × Pl))
    (strong : ∀ n s s' cs, run n s = .ok (cs, s') → runG n (plan s) = .ok (cs.map claimSh, plan s')) :
    SkelLaw plan (fun _ => True) run (fun n p => (runG n p).toOption) := by
  intro n s cs s' _ hr
  refine ⟨trivial, ?_⟩
  show (runG n (plan s)).toOption = some (cs.map skel, plan s')
  rw [strong n s s' cs hr]
  all_goals rfl

/-- With `P := True`, `skeleton_of_planP_in` gives back `skeleton_of_plan_in` (a sanity check of
the generalisation). -/
example (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (plan : S → Pl) (Inv : S → Prop) (G : ℕ × String → SkRun Pl)
    (order : List (ℕ × String))
    (hlaw : ∀ o ∈ order, ∀ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run →
      SkelLaw plan Inv run (G o))
    {s : S} {xs : List Cl} {s' : S} (hi : Inv s) (h : claimsInBy each bs order s = .ok (xs, s')) :
    skelIn G order ([], plan s) = some (xs.map skel, plan s') :=
  skeleton_of_planP_in each bs plan Inv (fun _ => True) G order
    (fun o ho run hl => skelLawP_of_skelLaw _ (hlaw o ho run hl))
    (fun _ _ _ _ _ _ _ _ => trivial) hi trivial h

end FlashVerify.Lane.Batch.ClaimSplit
