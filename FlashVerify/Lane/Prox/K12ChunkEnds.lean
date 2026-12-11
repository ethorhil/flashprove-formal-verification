import FlashVerify.Lane.Prox.K12ChunkCuts
import FlashVerify.Lane.Prox.K12ChunkValueLaw
import FlashVerify.Pilot.ChunkVmEx

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! K12-C2: the ends of K12's chunk kind, in progress form (lane decision 13 Nov ~16:10: built
from the arguments of `Ends.prog`, i.e. Layers' `ProgEnds` (lane/layers
`Pilot/ChunkVmFrameKind.lean:34`), so `MKind.frame`'s `hE` is `rfl`; no K12 frame handle).

The entry reads the chunk's input cut digest: it recomputes the cut digest of the carried cells
(record handle `recH`, RC-1 carry cells, hist handle `histH`: `K12ChunkValueLaw.Cells`) with the
cut-digest gadget `G` and outputs it as the chunk's `digIn`; the exit writes the cut digest of the
last carried cells as `digOut`. The cut bytes are the canonical ones (`bytes`).

`ProgEnds` is not on this branch yet (lane/layers 059ee696). Its fields are the named pieces below:
`{ hP, h0, hn, HE := R.Cells, HX := unit, entry := entry R G, exit := exit R G, entryA, entryS,
entryN, exitA, exitS, exitN, entryHint := entryHint R name, exitHint := fun _ => (),
entryPad := entryPad R, exitPad := exitPad R }`, and `ends` below is `Ends.prog` of exactly these,
so `ProgEnds.toEnds` of that literal is `ends` by `rfl`. -/
namespace FlashVerify.Lane.Prox.K12ChunkEnds

open FlashVerify.Contract FlashVerify.Compose FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm FlashVerify.Pilot.ChunkVmM
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## Progress-form ends for any relation (the `ProgEnds` fields) -/

section Generic

variable {Q : SeqSpec} (R : StateRelR Q.σ) {H : CutHashI} (G : CutDigest.Gadget H R.Cells)

/-- Canonical injective cut bytes of the carried cells (independent of the gadget). -/
def bytes : StateBytes R.Cells (8 * ProvableType.size R.Cells) :=
  (FlashVerify.Compose.stateBytesFor (CutDigest.rel R.Cells)).toStateBytes

/-- Entry circuit: reads the input cut digest (cut digest of the carried cells). -/
abbrev entry : GeneralFormalCircuit (F P) R.Cells (EOut R.Cells) := Std.entry R G

/-- Exit circuit: writes the output cut digest of the last carried cells. -/
abbrev exit : GeneralFormalCircuit (F P) (XH R.Cells unit) Digest32 := Std.exit R G

/-- The entry row's hint: the chunk's first cut cells (hint table `name ++ ":in"`, one row). -/
def entryHint (name : String) (_ : Var (Msg R.Cells) (F P)) : R.Cells (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet (name ++ ":in") (ProvableType.size R.Cells) (.const 0) j))

/-- Padding rows (disabled): all cells zero. -/
def entryPad : EnIn R.Cells (F P) :=
  ⟨0, ProvableType.fromElements (Vector.replicate (ProvableType.size R.Cells) 0)⟩

def exitPad : ExIn R.Cells unit (F P) :=
  ⟨0, ProvableType.fromElements (Vector.replicate (ProvableType.size R.Cells) 0), ()⟩

variable (hH : H.hash = stateHash) {nP nO N : Nat} (cuts : Cuts Q N)
  (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
-- `hH` is used only in the proof BODIES of `entryS`/`exitS`, never in a statement, so Lean 4
-- does not auto-include it there (`Unknown identifier hH`). It is included ONLY in those two:
-- a section-wide `include hH` (lane-prox-4, 14 Nov) also made `hH` an explicit argument of
-- `entryN`/`exitN`, shifting every caller (`entryN R G name hG` then fed `name` to `hH`: five
-- type mismatches, build server chk-prox-k12c-land-20261115-144535-47697, Prox 7).
include hH in
/-- Entry duty (`ProgEnds.entryS`). `hstart`: chunk 0's start clause (vacuous off chunk 0). -/
theorem entryS (hstart : i.val = 0 → ∀ pub x, ∃ s, Start pub x ∧ R.Rel x s) :
    ∀ a o d, (entry R G).Spec a o d →
      EntryOK R (bytes R) Start i R.Rel (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x :=
  Std.entryOK (R := R) (G := G) (sb := bytes R) (hsb := fun _ => rfl) (hH := hH) (Start := Start)
    (i := i) hstart

include hH in
/-- Exit duty (`ProgEnds.exitS`). `hfin`: the finish test at the last chunk. -/
theorem exitS (hfin : i.val + 1 = N → ∀ pub x, Finish pub x) :
    ∀ a o d, (exit R G).Spec a o d →
      ExitOK R (bytes R) Finish i R.Rel (d.getPublicInput (ChunkPub nP nO)).pub a.x o :=
  Std.exitOK (R := R) (G := G) (sb := bytes R) (hsb := fun _ => rfl) (hH := hH)
    (Finish := Finish) (i := i) hfin

variable (name : String)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements,
    ch.name ≠ name)

include hG in
theorem entryN : ∀ off a, ∀ ia ∈ FlatOperation.interactions ((entry R G).toSubcircuit off a).ops.toFlat,
    ia.channel.name ≠ name :=
  -- Enc's pattern (`K2ChunkRoundsInst` exitN): the gadget lemma, not `simpa [circuit_norm]`, which
  -- timed out on `Nonempty (RawChannel (F P))` (synthInstance, 20000 heartbeats).
  name_ok (Std.entry R G) name (by
    intro ch hch
    rcases List.mem_append.mp hch with h | h
    · exact hG ch (List.mem_append_left _ (ChunkVmEx.std_entry_guar R G ch h))
    · exact hG ch (List.mem_append_right _ h))

include hG in
theorem exitN : ∀ off a, ∀ ia ∈ FlatOperation.interactions ((exit R G).toSubcircuit off a).ops.toFlat,
    ia.channel.name ≠ name :=
  name_ok (Std.exit R G) name (by
    intro ch hch
    rcases List.mem_append.mp hch with h | h
    · exact hG ch (List.mem_append_left _ (ChunkVmEx.std_exit_guar R G ch h))
    · exact hG ch (List.mem_append_right _ h))

/-- **The progress-form ends** (`Ends.prog` of the `ProgEnds` fields above). -/
def ends (hstart : i.val = 0 → ∀ pub x, ∃ s, Start pub x ∧ R.Rel x s)
    (hfin : i.val + 1 = N → ∀ pub x, Finish pub x)
    (ρ : Nat → Nat) (n : Nat) (hP : n + 2 < P) (h0 : ρ 0 = cuts.pos i.val)
    (hn : ρ n = cuts.pos (i.val + 1)) :
    Ends nP nO R cuts (bytes R) Start Finish i R.Cells R.Rel ρ n name :=
  Ends.prog hP h0 hn (entry R G) (exit R G) (fun _ _ => trivial)
    (entryS R G hH Start i hstart) (entryN R G name hG)
    (fun _ _ => trivial) (exitS R G hH Finish i hfin) (exitN R G name hG)
    (entryHint R name) (fun _ => ()) (entryPad R) (exitPad R)

/-- The ends are the standard progress-form ends (`Ends.progStd`), definitionally. -/
theorem ends_eq_progStd (hstart : i.val = 0 → ∀ pub x, ∃ s, Start pub x ∧ R.Rel x s)
    (hfin : i.val + 1 = N → ∀ pub x, Finish pub x)
    (ρ : Nat → Nat) (n : Nat) (hP : n + 2 < P) (h0 : ρ 0 = cuts.pos i.val)
    (hn : ρ n = cuts.pos (i.val + 1)) :
    ends R G hH cuts Start Finish i name hG hstart hfin ρ n hP h0 hn =
      Ends.progStd (nP := nP) (nO := nO) (cuts := cuts) (sb := bytes R) (Start := Start)
        (Finish := Finish) (i := i) R G (fun _ => rfl) hH hstart hfin ρ n name hP h0 hn hG
        (entryHint R name) (entryPad R) (exitPad R) := rfl

end Generic

/-! ## K12's chunk ends at proof 1/2, on the settle-free cuts -/

section K12

open K12ChunkValueLaw K12ChunkViewParts K12ChunkCuts

variable {V : Type} (formVals : OnBytes.Form → V)
  (RB : Ledger.BlobFor VerifiableInference.Desc.K12.T12) (HL : HistLaw formVals) (lab : Nat)
  (ci : CI (EV12 formVals) K12ChunkValueLaw.Inv 0) (Rr : Nat) (Hc : CutHashI) (hHc : Hc.InStatement)

/-- K12's chunk relation as MS-1 sees it (the quotient of `relV`, as in `K12Chunk.chunkSoundR`). -/
abbrev rel12 :=
  K12ChunkViewRel.quotientRel (state_equivalence _ (ev12_equivalence formVals))
    (stateOrder K12ChunkValueLaw.Inv) (relV RB Rr Hc hHc HL)

/-- The class sequence the view cuts live on (`cuts12`'s `Q`). Named so `bytes` can be given its
`Q`: from `rel12` alone Lean must solve `?Q.σ =?= <the unfolded state type>`, which it cannot, so the
two statements below left `bytes`'s argument as a metavariable (Prox 7, build server 15 Nov). -/
noncomputable abbrev seq12 :=
  K12ChunkViewSeq.seq (K12ChunkSeq.seq .proof_1_2 lab 0) (stateEquiv (EV12 formVals))
    (state_equivalence _ (ev12_equivalence formVals)) (stateOrder K12ChunkValueLaw.Inv)
    (K12Chunk.stepViewV formVals .proof_1_2 lab 0 ci)

/-- The view cuts over the settle-free `csB`. -/
abbrev cuts12 :=
  K12ChunkViewSeq.cuts (K12ChunkSeq.seq .proof_1_2 lab 0) (stateEquiv (EV12 formVals))
    (state_equivalence _ (ev12_equivalence formVals)) (stateOrder K12ChunkValueLaw.Inv)
    (K12Chunk.stepViewV formVals .proof_1_2 lab 0 ci) (csB lab)

variable {H : CutHashI} (G : CutDigest.Gadget H (Cells Rr)) (hH : H.hash = stateHash)
  {nP nO : Nat} (c : Fin (sched .proof_1_2).length) (hc : c.val ≠ 0) (name : String)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements,
    ch.name ≠ name)

/-- **K12's chunk ends** at chunk `c ≠ 0` (b, 4.7: never the run's first chunk), start and
finish tests trivial; `ρ = prog`, `n = len` of the settle-free schedule. -/
noncomputable def ends12 :
    Ends nP nO (rel12 formVals RB HL Rr Hc hHc) (cuts12 formVals lab ci)
      (bytes (Q := seq12 formVals lab ci) (rel12 formVals RB HL Rr Hc hHc))
      (fun _ _ => True) (fun _ _ => True) c (Cells Rr) (rel12 formVals RB HL Rr Hc hHc).Rel
      (prog .proof_1_2 c.val) (len .proof_1_2 c.val) name :=
  ends (rel12 formVals RB HL Rr Hc hHc) G hH (cuts12 formVals lab ci) (fun _ _ => True)
    (fun _ _ => True) c name hG (fun h => absurd h hc) (fun _ _ _ => trivial)
    (prog .proof_1_2 c.val) (len .proof_1_2 c.val) (len_add_two_lt c.val)
    (h0 .proof_1_2 lab 0 last_proof_1_2 c) (hn .proof_1_2 lab 0 last_proof_1_2 c)

/-- MS-1 progress monotonicity for `ends12`'s view cuts. -/
theorem mono12 : ProgMono (cuts12 formVals lab ci) c (prog .proof_1_2 c.val) (len .proof_1_2 c.val) :=
  progMono .proof_1_2 lab 0 last_proof_1_2 c

/-- **K12's chunk kind at chunk `c`** from the nine shape rows (`rows`, K12-C own, still open):
ends `ends12`, cuts `csB`, plan offset `rowOff`, settle sizes `[]` (stages ++ [BASE]). -/
noncomputable def kind12 (planName : String)
    (rows : K12ChunkAssembly.Rows (Q := seq12 formVals lab ci) (rel12 formVals RB HL Rr Hc hHc).Rel (prog .proof_1_2 c.val)
      .proof_1_2 [] (rowOff .proof_1_2 c.val) (len .proof_1_2 c.val) name)
    (hne : planName ≠ name)
    (hnames : ((name ++ ":entry") ::
      (List.ofFn fun s => name ++ ":step:" ++ K12ChunkAssembly.tag s) ++ [name ++ ":exit"]).Nodup) :
    MKind nP nO (rel12 formVals RB HL Rr Hc hHc) (cuts12 formVals lab ci)
      (bytes (Q := seq12 formVals lab ci) (rel12 formVals RB HL Rr Hc hHc)) (fun _ _ => True) (fun _ _ => True) c (Cells Rr)
      (rel12 formVals RB HL Rr Hc hHc).Rel (prog .proof_1_2 c.val) (len .proof_1_2 c.val) name 9 10 :=
  K12ChunkAssembly.kind (nP := nP) (nO := nO) (rel12 formVals RB HL Rr Hc hHc).Rel (prog .proof_1_2 c.val)
    .proof_1_2 [] (rowOff .proof_1_2 c.val) (len .proof_1_2 c.val) name planName
    (rel12 formVals RB HL Rr Hc hHc) (cuts12 formVals lab ci)
    (bytes (Q := seq12 formVals lab ci) (rel12 formVals RB HL Rr Hc hHc))
    (fun _ _ => True) (fun _ _ => True) c
    (ends12 formVals RB HL lab ci Rr Hc hHc G hH c hc name hG) rows
    (mono12 formVals lab ci c) (len_add_two_lt c.val) (off_add_len_lt c.val) hne hnames

end K12

end FlashVerify.Lane.Prox.K12ChunkEnds
