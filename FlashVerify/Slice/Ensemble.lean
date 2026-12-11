import FlashVerify.Blake2b.Vertex
import Clean.Air.Lookup
import Clean.Air.WitnessGeneration

/-!
# The vertex slice as an exportable ensemble

Public input: `n` vertex tuples `(cfg, l, r, d)`, 128 byte cells each. The verifier pulls every tuple
from the `vertex` channel. A `vertex` row (one per distinct tuple, demand mode) range-checks its
96 input cells through the `bytes` lookup, runs the proved `Vertex.circuit` and pushes
`(cfg, l, r, d)` with the guarantee that `d` is FlashProve's vertex hash of `(cfg, l, r)`.
The `bytes` and `byte_xor` lookups serve the range checks and the Xor64 gadgets.
-/

namespace FlashVerify.Slice
open Air.Flat
open FlashVerify.Bytes
open Air.Flat.WitnessGeneration (Cell)

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

structure Msg (F : Type) where
  cfg : Vector F 32
  l : Vector F 32
  r : Vector F 32
  d : Vector F 32
deriving ProvableStruct

/-- What the `vertex` channel guarantees: the inputs are bytes, and `d` is the vertex hash. -/
def VertexOK (m : Msg (F p)) : Prop :=
  AllBytes m.cfg ∧ AllBytes m.l ∧ AllBytes m.r ∧ Vertex.Spec ⟨m.cfg, m.l, m.r⟩ m.d

def vertexChannel : Channel (F p) Msg where
  name := "vertex"
  Guarantees m _ := VertexOK m

structure RowInput (F : Type) where
  cfg : Vector F 32
  l : Vector F 32
  r : Vector F 32
  m : F
deriving ProvableStruct

def rowMain (i : Var RowInput (F p)) : Circuit (F p) Unit := do
  Circuit.forEach i.cfg fun x => bytes.channel.pull x
  Circuit.forEach i.l fun x => bytes.channel.pull x
  Circuit.forEach i.r fun x => bytes.channel.pull x
  let d ← Vertex.circuit ⟨i.cfg, i.l, i.r⟩
  vertexChannel.emit i.m ⟨i.cfg, i.l, i.r, d⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
@[reducible] instance rowElaborated : ElaboratedCircuit (F p) RowInput unit rowMain := by
  elaborate_circuit_with {
    localLength _ := 32 + 13984
    output _ _ := ()
    channelsWithGuarantees := [bytes.channel.toRaw, byteXor.channel.toRaw]
  } using (by
    refine ⟨fun _ => by ac_rfl, fun _ _ => rfl, ?_⟩
    try simp only [circuit_norm]
    intro c hc
    simp only [List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
    by_contra hne
    simp only [not_or] at hne
    simp_all)

omit p_large_enough in
theorem allBytes_iff {env : Environment (F p)} {v : Vector (Expression (F p)) 32}
    {w : Vector (F p) 32} (h : v.map (Expression.eval env) = w) :
    AllBytes w ↔ ∀ i : Fin 32, (Expression.eval env v[i.val]).val < 256 := by
  subst h; simp [AllBytes]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def row : GeneralFormalCircuit (F p) RowInput unit where
  name := "vertex"
  main := rowMain
  elaborated := rowElaborated
  ProverAssumptions i _ _ := AllBytes i.cfg ∧ AllBytes i.l ∧ AllBytes i.r
  Spec _ _ _ := True
  channelsWithRequirements := [vertexChannel.toRaw]
  soundness := by
    circuit_proof_start [rowMain, Vertex.circuit, bytes, vertexChannel]
    obtain ⟨hic, hil, hir, -⟩ := h_input
    obtain ⟨bc, bl, br, V⟩ := h_holds
    have hc := (allBytes_iff hic).2 bc
    have hl := (allBytes_iff hil).2 bl
    have hr := (allBytes_iff hir).2 br
    exact fun _ => ⟨hc, hl, hr, V ⟨hc, hl, hr⟩⟩
  completeness := by
    circuit_proof_start [rowMain, Vertex.circuit, bytes, vertexChannel]
    obtain ⟨hic, hil, hir, -⟩ := h_input
    obtain ⟨hc, hl, hr⟩ := h_assumptions
    exact ⟨(allBytes_iff hic).1 hc, (allBytes_iff hil).1 hl, (allBytes_iff hir).1 hr, hc, hl, hr⟩

/-- A message cell as a witness cell of the row. -/
def cell (x : Expression (F p)) : Cell (F p) := .witness (.expr x)

/-- A row's input cells, from the message it answers. -/
def rowInputOf (msg : Var Msg (F p)) : RowInput (Cell (F p)) :=
  ⟨msg.cfg.map cell, msg.l.map cell, msg.r.map cell, .multiplicity⟩

/-- One row per distinct tuple the verifier pulls; its multiplicity counts the pulls. -/
def vertexComponent : Component (F p) where
  circuit := row
  generation := .demand {
    trigger := .pull
    channel := vertexChannel
    input msg := pure (rowInputOf msg)
  }

/-- The public input: `n` tuples. -/
@[reducible] def Public (n : ℕ) := ProvableVector Msg n

def pullAll : List (Var Msg (F p)) → VerifierM (F p) Unit
  | [] => pure ()
  | m :: ms => do Verifier.pull vertexChannel m; pullAll ms

omit p_large_enough in
theorem pullAll_sound (env : Environment (F p)) : ∀ ms : List (Var Msg (F p)),
    (pullAll ms).circuitOperations.FullGuarantees env → ∀ m ∈ ms, VertexOK (eval env m)
  | [] => by simp
  | m :: ms => by
    intro h k hk
    simp only [pullAll, circuit_norm] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [ProvableStruct.eval_eq_eval]; simpa [vertexChannel] using h1
    · exact pullAll_sound env ms h2 k hk

omit p_large_enough in
theorem pullAll_guarantees : ∀ (ms : List (Var Msg (F p))) (c : RawChannel (F p)),
    c ∈ (pullAll ms).operations.channelsWithGuarantees → c = vertexChannel.toRaw
  | [] => by simp [pullAll, circuit_norm]
  | m :: ms => by
    intro c hc
    simp only [pullAll, circuit_norm] at hc
    rcases hc with hc | hc
    · exact hc
    · exact pullAll_guarantees ms c hc

omit p_large_enough in
theorem pullAll_requirements : ∀ (ms : List (Var Msg (F p))),
    (pullAll ms).operations.channelsWithRequirements = []
  | [] => by simp [pullAll, circuit_norm]
  | m :: ms => by
    simp only [pullAll, circuit_norm] at *
    exact pullAll_requirements ms

def verifier (n : ℕ) : Verifier.Program (F p) (Public n) where
  main input := pullAll input.toList
  Spec input _ := ∀ m ∈ input.toList, VertexOK m
  soundness data h m hm := by
    rw [eval_vector, Vector.toList_map, List.mem_map] at hm
    obtain ⟨v, hv, rfl⟩ := hm
    exact pullAll_sound _ _ h v hv

def ensemble (n : ℕ) : Ensemble (F p) (Public n) where
  tables := [vertexComponent, bytes.component, byteXor.component]
  unique_names := by simp [circuit_norm, vertexComponent, row, bytes, byteXor]
  channels := [vertexChannel.toRaw, bytes.channel.toRaw, byteXor.channel.toRaw]
  unique_channel_names := by simp [circuit_norm, vertexChannel, bytes, byteXor]
  verifier := verifier n
  tables_channels := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · have hc' : c ∈ [bytes.channel.toRaw, byteXor.channel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
      · have hc' : c ∈ [vertexChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · simp [circuit_norm]
    · simp [circuit_norm]
  verifier_channels := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [pullAll_guarantees _ _ hc]; simp
    · have hc' : c ∈ (pullAll (varFromOffset (F := F p) (Public n) 0).toList).operations.channelsWithRequirements := hc
      rw [pullAll_requirements] at hc'; simp at hc'

/-! ## What the proof says -/

/-- Every public tuple is a vertex hash: its 96 input cells are bytes, and its `d` is FlashProve's
`Fmt.formatHash 166 0 0 cfg (l ++ r)` (so `Fmt.vertexW (HO Fmt.oracle) cfg l r`, by
`Vertex.spec_vertexW`). -/
def SliceSpec (n : ℕ) (pub : Public n (F p)) : Prop := ∀ m ∈ pub.toList, VertexOK m

/-- **Ensemble soundness.** For any balance check: if a witness for the public tuples satisfies all
table constraints and balances every channel, every public tuple is a correct vertex hash. -/
theorem soundness (n : ℕ) (balance : Balance (F p)) :
    (ensemble n).Soundness balance (fun _ _ => True) (SliceSpec n) := by
  apply Ensemble.soundness_of_tableSoundness_and_specConsistency
  · apply Ensemble.tableSoundness_of_soundChannels
    refine ⟨[vertexChannel.toRaw, bytes.channel.toRaw, byteXor.channel.toRaw], List.Subset.refl _,
      ?_, ?_, ?_⟩
    · rw [Ensemble.channelsWithGuarantees_subset_iff]
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [pullAll_guarantees _ _ hc]; simp
      · intro t ht
        simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · intro c hc
          have hc' : c ∈ [bytes.channel.toRaw, byteXor.channel.toRaw] := hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
          tauto
        · simp [circuit_norm]
        · simp [circuit_norm]
    · intro c hc
      have noReq : c ∉ (verifier (p := p) n).channelsWithRequirements := fun h => by
        have h' : c ∈ (pullAll (varFromOffset (F := F p) (Public n) 0).toList).operations.channelsWithRequirements := h
        rw [pullAll_requirements] at h'; simp at h'
      refine ⟨Or.inr noReq, ?_, Or.inr ?_⟩
      · intro i hi j hj hg hr
        simp only [ensemble, List.length_cons, List.length_nil] at hi hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        have nvb : vertexChannel.toRaw ≠ bytes.channel.toRaw (F := F p) := fun h => by
          have := congrArg RawChannel.name h; simp [Channel.toRaw, Lookup.channel, vertexChannel, bytes] at this
        have nvx : vertexChannel.toRaw ≠ byteXor.channel.toRaw (F := F p) := fun h => by
          have := congrArg RawChannel.name h; simp [Channel.toRaw, Lookup.channel, vertexChannel, byteXor] at this
        have nbx : bytes.channel.toRaw ≠ byteXor.channel.toRaw (F := F p) := fun h => by
          have := congrArg RawChannel.name h; simp [Channel.toRaw, Lookup.channel, bytes, byteXor] at this
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
        all_goals first
          | omega
          | (simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hg hr
             change c ∈ [bytes.channel.toRaw, byteXor.channel.toRaw] at hg
             change c ∈ [vertexChannel.toRaw] at hr
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hg hr
             subst hr; rcases hg with hg | hg
             · exact absurd hg nvb
             · exact absurd hg nvx)
          | (simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hg
             simp [circuit_norm] at hg)
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact noReq
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> infer_instance
  · intro _ _ _ t ht input data
    simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> trivial
  · intro witness h
    have hv := h.1
    simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hv
    exact hv

omit p_large_enough in
/-- **Against FlashProve's verifier.** Under the slice's spec, every public `d` is
`Fmt.vertexW (HO Fmt.oracle) cfg l r`. -/
theorem sliceSpec_vertexW {n : ℕ} {pub : Public n (F p)} (h : SliceSpec n pub) :
    ∀ m ∈ pub.toList,
      toBA m.d = Fmt.vertexW (m := Id) (Fmt.HO Fmt.oracle) (toBA m.cfg) (toBA m.l) (toBA m.r) :=
  fun m hm => Vertex.spec_vertexW (i := ⟨m.cfg, m.l, m.r⟩) (o := m.d) (h m hm).2.2.2

end FlashVerify.Slice
