/-
FlashVerify/Merkle/Proto2.lean: the rest of the ancestor-grid prototype (docs/merkle-design.md),
for N = 2 slots and depth a = 3: the slot row, the root row, the ensemble and its soundness.

- The slot row checks that the positions are bits, sorted, and that equal positions carry equal
  leaf digests, and pushes `walk 0` (guarantee by `walkOK_zero`).
- The three level rows of Proto.lean carry `walk t` to `walk (t + 1)`.
- The root row pulls `walk 3` with both slots' values equal to one root and pushes the `open`
  channel, whose guarantee says the same (`OpenG`).
- The verifier pulls the public opening `(cfg, positions, leaf digests, root)` from `open`.

`soundness`: the ensemble accepts ⇒ `OpenG` of the public opening. `readOpening_of_openG`: then
FlashProve's reader `Fmt.readOpening` (`readOpeningW` at `Fmt.hId`, the hash `formatHash`) returns
that root on any bytes that parse as columns whose leaf hashes are the public leaf digests.
-/
import FlashVerify.Merkle.Proto

namespace FlashVerify.Merkle.Proto
open FlashVerify.Merkle FlashVerify.Bytes Octopus
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

/-! ### The open channel -/

/-- One opening's public result: configuration digest, positions as bits, leaf digests, root. -/
structure OMsg (F : Type) where
  cfg : Vector F 32
  b0 : Vector F 3
  b1 : Vector F 3
  lf0 : Vector F 32
  lf1 : Vector F 32
  root : Vector F 32
deriving ProvableStruct

/-- The walk message at the root level that an opening result stands for. -/
def OMsg.toW {F : Type} (m : OMsg F) : WMsg F := ⟨m.cfg, m.b0, m.b1, m.lf0, m.lf1, m.root, m.root⟩

/-- **The open channel's guarantee**: the walk guarantee at the root level, both values the root. -/
def OpenG (m : OMsg (F p)) : Prop := WalkG 3 m.toW

def openChannel : Channel (F p) OMsg where
  name := "open"
  Guarantees m _ := OpenG m

/-! ### The slot row -/

/-- The slot row's cells: configuration, positions, leaf digests, the bits of the positions'
difference, the equality flag and its inverse. -/
structure SRow (F : Type) where
  cfg : Vector F 32
  b0 : Vector F 3
  b1 : Vector F 3
  lf0 : Vector F 32
  lf1 : Vector F 32
  c : Vector F 3
  e : F
  i : F
deriving ProvableStruct

def slotMain (r : Var SRow (F p)) : Circuit (F p) Unit := do
  Circuit.forEach (Vector.ofFn fun i : Fin 3 => r.b0[i] * (r.b0[i] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun i : Fin 3 => r.b1[i] * (r.b1[i] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun i : Fin 3 => r.c[i] * (r.c[i] - 1)) assertZero
  assertZero (placeE r.b1 0 - placeE r.b0 0 - placeE r.c 0)
  assertZero ((placeE r.b1 0 - placeE r.b0 0) * r.i - (1 - r.e))
  assertZero ((placeE r.b1 0 - placeE r.b0 0) * r.e)
  Circuit.forEach (Vector.ofFn fun i : Fin 32 => r.e * (r.lf1[i] - r.lf0[i])) assertZero
  (walkChannel 0).push ⟨r.cfg, r.b0, r.b1, r.lf0, r.lf1, r.lf0, r.lf1⟩

instance slotElaborated : ElaboratedCircuit (F p) SRow unit slotMain := by
  elaborate_circuit

omit p_large_enough in
theorem bits_of {b : Vector (F p) 3} (h : ∀ i : Fin 3, b[i] * (b[i] - 1) = 0) : Bits b :=
  fun i => bool_of (h i)

/-- The slot row on values: bits, sorted, equal positions with equal leaf digests give `WalkG 0`. -/
theorem slotG {cfg lf0 lf1 : Vector (F p) 32} {b0 b1 c : Vector (F p) 3} {e i : F p}
    (hb0 : Bits b0) (hb1 : Bits b1) (hc : Bits c)
    (hd : placeV b1 0 - placeV b0 0 - placeV c 0 = 0)
    (h1 : (placeV b1 0 - placeV b0 0) * i - (1 - e) = 0)
    (heq : ∀ k : Fin 32, e * (lf1[k] - lf0[k]) = 0) :
    WalkG 0 ⟨cfg, b0, b1, lf0, lf1, lf0, lf1⟩ := by
  obtain ⟨q0, -⟩ := placeV_eq hb0 (t := 0) (by omega)
  obtain ⟨q1, -⟩ := placeV_eq hb1 (t := 0) (by omega)
  obtain ⟨qc, -⟩ := placeV_eq hc (t := 0) (by omega)
  have l0 := bitsVal_lt hb0
  have l1 := bitsVal_lt hb1
  have lc := bitsVal_lt hc
  simp only [pow_zero, Nat.div_one] at q0 q1 qc
  rw [q0, q1, qc, sub_eq_zero, sub_eq_iff_eq_add, ← Nat.cast_add] at hd
  have hd' := (cast_inj (p := p) (by omega) (by omega)).1 hd
  show Bits b0 ∧ Bits b1 ∧ bitsVal b0 ≤ bitsVal b1 ∧ WalkOK (vh (toBA cfg)) 3 0
    (sl (bitsVal b0) (bitsVal b1)) (sl (toBA lf0) (toBA lf1)) (sl (toBA lf0) (toBA lf1))
  have hsame : bitsVal b0 = bitsVal b1 → toBA lf0 = toBA lf1 := fun hkk => by
    rw [q0, q1, hkk, sub_self, zero_mul, zero_sub, neg_eq_zero, sub_eq_zero] at h1
    have he : ∀ j : Fin 32, lf1[j] = lf0[j] := fun j => by
      have := heq j; rw [← h1, one_mul, sub_eq_zero] at this; exact this
    exact (congrArg toBA (vec_ext he)).symm
  refine ⟨hb0, hb1, by omega, walkOK_zero _ _ _ _ fun k k' hkk => ?_⟩
  rcases (show k.val = 0 ∨ k.val = 1 by omega) with hk | hk <;>
  rcases (show k'.val = 0 ∨ k'.val = 1 by omega) with hk' | hk'
  · rw [sl_zero _ _ _ hk, sl_zero _ _ _ hk']
  · rw [sl_zero _ _ _ hk, sl_one _ _ _ hk'] at hkk ⊢; exact hsame hkk
  · rw [sl_one _ _ _ hk, sl_zero _ _ _ hk'] at hkk ⊢; exact (hsame hkk.symm).symm
  · rw [sl_one _ _ _ hk, sl_one _ _ _ hk']

/-- What an honest prover's slot row satisfies: every constraint. -/
def SlotOK (r : SRow (F p)) : Prop :=
  (∀ i : Fin 3, r.b0[i] * (r.b0[i] - 1) = 0) ∧ (∀ i : Fin 3, r.b1[i] * (r.b1[i] - 1) = 0) ∧
  (∀ i : Fin 3, r.c[i] * (r.c[i] - 1) = 0) ∧
  placeV r.b1 0 - placeV r.b0 0 - placeV r.c 0 = 0 ∧
  (placeV r.b1 0 - placeV r.b0 0) * r.i - (1 - r.e) = 0 ∧
  (placeV r.b1 0 - placeV r.b0 0) * r.e = 0 ∧
  ∀ i : Fin 32, r.e * (r.lf1[i] - r.lf0[i]) = 0

/-- **The slot row.** Sound for any witness: its push carries a message with `WalkG 0`. -/
def slot : GeneralFormalCircuit (F p) SRow unit where
  name := "slot"
  main := slotMain
  elaborated := slotElaborated
  ProverAssumptions r _ _ := SlotOK r
  Spec _ _ _ := True
  channelsWithRequirements := [(walkChannel 0).toRaw]
  soundness := by
    circuit_proof_start [slotMain, walkChannel]
    obtain ⟨hcfg, hb0, hb1, hl0, hl1, hc, he, hi⟩ := h_input
    subst hcfg hb0 hb1 hl0 hl1 hc he hi
    simp only [eval_placeE] at h_holds
    obtain ⟨hB0, hB1, hC, hd, h1, -, heq⟩ := h_holds
    exact slotG (bits_of fun i => by simpa using hB0 i) (bits_of fun i => by simpa using hB1 i)
      (bits_of fun i => by simpa using hC i) hd h1 (fun k => by simpa using heq k)
  completeness := by
    circuit_proof_start [slotMain, walkChannel]
    obtain ⟨hcfg, hb0, hb1, hl0, hl1, hc, he, hi⟩ := h_input
    subst hcfg hb0 hb1 hl0 hl1 hc he hi
    simp only [eval_placeE]
    simpa [SlotOK, Vector.getElem_map] using h_assumptions

/-! ### The root row -/

omit p_large_enough in
theorem eval_toW (env : Environment (F p)) (m : Var OMsg (F p)) :
    ProvableStruct.eval env m.toW = (ProvableStruct.eval env m).toW := rfl

def rootMain (r : Var OMsg (F p)) : Circuit (F p) Unit := do
  (walkChannel 3).pull r.toW
  openChannel.push r

instance rootElaborated : ElaboratedCircuit (F p) OMsg unit rootMain := by
  elaborate_circuit

/-- **The root row.** It pulls `walk 3` with both values equal to the root and pushes `open`. -/
def rootRow : GeneralFormalCircuit (F p) OMsg unit where
  name := "root"
  main := rootMain
  elaborated := rootElaborated
  ProverAssumptions r _ _ := OpenG r
  Spec _ _ _ := True
  channelsWithRequirements := [openChannel.toRaw]
  soundness := by
    circuit_proof_start [rootMain, walkChannel, openChannel]
    obtain ⟨hcfg, hb0, hb1, hl0, hl1, hr⟩ := h_input
    subst hcfg hb0 hb1 hl0 hl1 hr
    rw [eval_toW] at h_holds
    simpa [OpenG, circuit_norm, explicit_provable_type] using h_holds
  completeness := by
    circuit_proof_start [rootMain, walkChannel, openChannel]
    obtain ⟨hcfg, hb0, hb1, hl0, hl1, hr⟩ := h_input
    subst hcfg hb0 hb1 hl0 hl1 hr
    rw [eval_toW]
    simpa [OpenG, circuit_norm, explicit_provable_type] using h_assumptions

/-! ### Channel order by rank -/

section
variable {F : Type} [FiniteField F] {PublicIO : TypeMap} [ProvableType PublicIO]
open Air.Flat.ChannelInterface (channelsWithGuarantees channelsWithRequirements)

/-- A channel is ordered in a list of tables if a rank separates them: table i gets guarantees
only on channels of rank above i, and owes requirements only on channels of rank at most i. -/
theorem orderedChannel_of_rank {tables : List (Component F)} (rank : RawChannel F → ℕ)
    (hg : ∀ i (hi : i < tables.length), ∀ c ∈ channelsWithGuarantees tables[i], i < rank c)
    (hr : ∀ j (hj : j < tables.length), ∀ c ∈ channelsWithRequirements tables[j], rank c ≤ j)
    (c : RawChannel F) : _root_.OrderedChannel c tables :=
  fun i hi j hj h1 h2 => lt_of_lt_of_le (hg i hi c h1) (hr j hj c h2)

/-- **Sound channels from a rank.** An ensemble whose verifier only pulls, whose channels are all
consistent, and whose tables are ordered by a rank on channels, satisfies `SoundChannels` on all
its channels. -/
theorem soundChannels_of_rank (ens : Ensemble F PublicIO) (rank : RawChannel F → ℕ)
    (hg : ∀ i (hi : i < ens.tables.length), ∀ c ∈ channelsWithGuarantees ens.tables[i], i < rank c)
    (hr : ∀ j (hj : j < ens.tables.length), ∀ c ∈ channelsWithRequirements ens.tables[j],
      rank c ≤ j)
    (hv : ens.verifier.channelsWithRequirements = [])
    (hcons : ∀ c ∈ ens.channels, c.Consistent) :
    ∃ finished, finished ⊆ ens.channels ∧ ens.SoundChannels finished := by
  refine ⟨ens.channels, List.Subset.refl _, ?_, fun c _ => ⟨?_, orderedChannel_of_rank rank hg hr c, ?_⟩,
    hcons⟩
  · rw [Ensemble.channelsWithGuarantees_subset_iff]
    refine ⟨fun c hc => ens.verifier_channels (List.mem_append_left _ hc), fun t ht c hc => ?_⟩
    exact ens.tables_channels t ht (List.mem_append_left _ hc)
  · right
    show c ∉ ens.verifier.channelsWithRequirements
    rw [hv]; simp
  · right
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    show c ∉ ens.verifier.channelsWithRequirements
    rw [hv]; simp

end

/-! ### Components -/

def z32 : Vector (Cell (F p)) 32 := Vector.replicate 32 (0 : Cell (F p))
def z3 : Vector (Cell (F p)) 3 := Vector.replicate 3 (0 : Cell (F p))

def omsgCells (m : Var OMsg (F p)) : OMsg (Cell (F p)) :=
  ⟨m.cfg.map Slice.cell, m.b0.map Slice.cell, m.b1.map Slice.cell, m.lf0.map Slice.cell,
    m.lf1.map Slice.cell, m.root.map Slice.cell⟩

/-- The root row, one per pulled opening. -/
def rootComponent : Component (F p) where
  circuit := rootRow
  generation := .demand {
    trigger := .pull
    channel := openChannel
    input msg := pure (omsgCells msg)
  }

/-- A level row's input from the message it answers. Only the message's cells are filled: the
children's values, siblings and flags need the level below (prover data); witness generation for
the level rows is not done. -/
def lrowCells (m : Var WMsg (F p)) : LRow (Cell (F p)) :=
  ⟨⟨m.cfg.map Slice.cell, m.b0.map Slice.cell, m.b1.map Slice.cell, m.lf0.map Slice.cell,
    m.lf1.map Slice.cell, z32, z32⟩, m.v0.map Slice.cell, m.v1.map Slice.cell, z32, z32, z32, z32,
    z32, z32, 0, 0, 0, 0, 0, 0⟩

def levelComponent (t : ℕ) (ht : t < 3) : Component (F p) where
  circuit := row t ht
  generation := .demand {
    trigger := .pull
    channel := walkChannel (t + 1)
    input msg := pure (lrowCells msg)
  }

/-- A slot row's input from the message it answers (the difference bits and the flag are not
generated). -/
def srowCells (m : Var WMsg (F p)) : SRow (Cell (F p)) :=
  ⟨m.cfg.map Slice.cell, m.b0.map Slice.cell, m.b1.map Slice.cell, m.lf0.map Slice.cell,
    m.lf1.map Slice.cell, z3, 0, 0⟩

def slotComponent : Component (F p) where
  circuit := slot
  generation := .demand {
    trigger := .pull
    channel := walkChannel 0
    input msg := pure (srowCells msg)
  }

/-! ### The channels of each table -/

theorem row_guar (t : ℕ) (ht : t < 3) : (row (p := p) t ht).channelsWithGuarantees =
    [(walkChannel t).toRaw, Slice.vertexChannel.toRaw, Slice.vertexChannel.toRaw] := by
  simp [row, rowElaborated, circuit_norm]

theorem slot_guar : (slot (p := p)).channelsWithGuarantees = [] := by
  simp [slot, slotElaborated, circuit_norm]

omit p_large_enough in
theorem root_guar : (rootRow (p := p)).channelsWithGuarantees = [(walkChannel 3).toRaw] := by
  simp [rootRow, rootElaborated, circuit_norm]

theorem vrow_guar : (Slice.row (p := p)).channelsWithGuarantees =
    [bytes.channel.toRaw, byteXor.channel.toRaw] := rfl

theorem bytes_guar : (bytes (p := p)).component.circuit.channelsWithGuarantees = [] := by
  simp [circuit_norm]

theorem bytes_req : (bytes (p := p)).component.circuit.channelsWithRequirements =
    [bytes.channel.toRaw] := by
  simp [circuit_norm]

theorem byteXor_guar : (byteXor (p := p)).component.circuit.channelsWithGuarantees = [] := by
  simp [circuit_norm]

theorem byteXor_req : (byteXor (p := p)).component.circuit.channelsWithRequirements =
    [byteXor.channel.toRaw] := by
  simp [circuit_norm]

/-! ### The verifier and the ensemble -/

def verifier : Verifier.Program (F p) OMsg where
  main input := Verifier.pull openChannel input
  Spec input _ := OpenG input
  soundness data h := by
    simp only [circuit_norm] at h
    simpa [openChannel, circuit_norm, explicit_provable_type] using h

omit p_large_enough in
theorem root_req : (rootRow (p := p)).channelsWithRequirements = [openChannel.toRaw] := rfl
theorem row_req (t : ℕ) (ht : t < 3) :
    (row (p := p) t ht).channelsWithRequirements = [(walkChannel (t + 1)).toRaw] := rfl
theorem slot_req : (slot (p := p)).channelsWithRequirements = [(walkChannel 0).toRaw] := rfl
theorem vrow_req : (Slice.row (p := p)).channelsWithRequirements = [Slice.vertexChannel.toRaw] := rfl

omit p_large_enough in
theorem verifier_guar : (verifier (p := p)).channelsWithGuarantees = [openChannel.toRaw] := by
  simp [verifier, circuit_norm]

omit p_large_enough in
theorem verifier_req : (verifier (p := p)).channelsWithRequirements = [] := by
  simp [verifier, circuit_norm]

/-- Every table's channels: what it pulls (guarantees) and what it pushes (requirements). -/
theorem comp_channels :
    (rootComponent (p := p)).circuit.channelsWithGuarantees = [(walkChannel 3).toRaw] ∧
    (rootComponent (p := p)).circuit.channelsWithRequirements = [openChannel.toRaw] ∧
    (∀ t ht, (levelComponent (p := p) t ht).circuit.channelsWithGuarantees =
      [(walkChannel t).toRaw, Slice.vertexChannel.toRaw, Slice.vertexChannel.toRaw]) ∧
    (∀ t ht, (levelComponent (p := p) t ht).circuit.channelsWithRequirements =
      [(walkChannel (t + 1)).toRaw]) ∧
    (slotComponent (p := p)).circuit.channelsWithGuarantees = [] ∧
    (slotComponent (p := p)).circuit.channelsWithRequirements = [(walkChannel 0).toRaw] ∧
    (Slice.vertexComponent (p := p)).circuit.channelsWithGuarantees =
      [bytes.channel.toRaw, byteXor.channel.toRaw] ∧
    (Slice.vertexComponent (p := p)).circuit.channelsWithRequirements =
      [Slice.vertexChannel.toRaw] :=
  ⟨root_guar, root_req, row_guar, row_req, slot_guar, slot_req, vrow_guar, vrow_req⟩

def ensemble : Ensemble (F p) OMsg where
  tables := [rootComponent, levelComponent 2 (by norm_num), levelComponent 1 (by norm_num),
    levelComponent 0 (by norm_num), slotComponent, Slice.vertexComponent, bytes.component,
    byteXor.component]
  unique_names := by
    simp [circuit_norm, rootComponent, levelComponent, slotComponent, rootRow, row, slot,
      Slice.vertexComponent, Slice.row, bytes, byteXor]
    decide
  channels := [openChannel.toRaw, (walkChannel 3).toRaw, (walkChannel 2).toRaw,
    (walkChannel 1).toRaw, (walkChannel 0).toRaw, Slice.vertexChannel.toRaw, bytes.channel.toRaw,
    byteXor.channel.toRaw]
  unique_channel_names := by
    simp [circuit_norm, Channel.toRaw, openChannel, walkChannel, Slice.vertexChannel, bytes,
      byteXor, Lookup.channel]
    decide
  verifier := verifier
  tables_channels := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro c hc
      obtain ⟨g1, r1, g2, r2, g3, r3, g4, r4⟩ := comp_channels (p := p)
      simp only [GeneralFormalCircuit.channels, g1, r1, g2, r2, g3, r3, g4, r4, bytes_guar,
        bytes_req, byteXor_guar, byteXor_req, List.mem_cons, List.not_mem_nil, or_false,
        List.nil_append, List.cons_append] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp
  verifier_channels := by
    intro c hc
    simp only [Verifier.Program.channels, verifier_guar, verifier_req, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [hc]; simp

/-! ### Soundness -/

/-- The channels' rank: the verifier's `open` first, then the walk from the root down, then the
vertex hash and the lookups. Table i of the ensemble pushes only rank-i channels and pulls only
channels of higher rank. -/
def rank (c : RawChannel (F p)) : ℕ :=
  if c.name = "open" then 0 else if c.name = "walk3" then 1 else if c.name = "walk2" then 2
  else if c.name = "walk1" then 3 else if c.name = "walk0" then 4 else if c.name = "vertex" then 5
  else if c.name = "bytes" then 6 else 7

omit p_large_enough in
theorem rank_open : rank (openChannel (p := p)).toRaw = 0 := by
  rw [rank, show (openChannel (p := p)).toRaw.name = "open" from rfl]; decide
omit p_large_enough in
theorem rank_walk3 : rank (walkChannel (p := p) 3).toRaw = 1 := by
  rw [rank, show (walkChannel (p := p) 3).toRaw.name = "walk" ++ toString 3 from rfl]; decide
omit p_large_enough in
theorem rank_walk2 : rank (walkChannel (p := p) 2).toRaw = 2 := by
  rw [rank, show (walkChannel (p := p) 2).toRaw.name = "walk" ++ toString 2 from rfl]; decide
omit p_large_enough in
theorem rank_walk1 : rank (walkChannel (p := p) 1).toRaw = 3 := by
  rw [rank, show (walkChannel (p := p) 1).toRaw.name = "walk" ++ toString 1 from rfl]; decide
omit p_large_enough in
theorem rank_walk0 : rank (walkChannel (p := p) 0).toRaw = 4 := by
  rw [rank, show (walkChannel (p := p) 0).toRaw.name = "walk" ++ toString 0 from rfl]; decide
omit p_large_enough in
theorem rank_vertex : rank (Slice.vertexChannel (p := p)).toRaw = 5 := by
  rw [rank, show (Slice.vertexChannel (p := p)).toRaw.name = "vertex" from rfl]; decide
theorem rank_bytes : rank (bytes (p := p)).channel.toRaw = 6 := by
  rw [rank, show (bytes (p := p)).channel.toRaw.name = "bytes" from rfl]; decide
theorem rank_byteXor : rank (byteXor (p := p)).channel.toRaw = 7 := by
  rw [rank, show (byteXor (p := p)).channel.toRaw.name = "byte_xor" from rfl]; decide

omit [Fact p.Prime] p_large_enough in
theorem mem_of_eq {α : Type} {l l' : List α} {c : α} (h : l = l') (hc : c ∈ l) : c ∈ l' := h ▸ hc

/-- **Ensemble soundness.** For any balance check: if a witness for the public opening satisfies
all table constraints and balances every channel, the public opening satisfies `OpenG`: its
positions are sorted bits and some valuation, consistent along both paths under FlashProve's vertex
hash, gives the leaf digests at the leaves and the root at the top. -/
theorem soundness (balance : Balance (F p)) :
    (ensemble (p := p)).Soundness balance (fun _ _ => True) OpenG := by
  obtain ⟨g1, r1, g2, r2, g3, r3, g4, r4⟩ := comp_channels (p := p)
  apply Ensemble.soundness_of_tableSoundness_and_specConsistency
  · apply Ensemble.tableSoundness_of_soundChannels
    apply soundChannels_of_rank ensemble rank
    · intro i hi c hc
      simp only [Air.Flat.ChannelInterface.channelsWithGuarantees_component] at hc
      have hi' : i < 8 := hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
      all_goals try omega
      all_goals simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hc
      · have h := mem_of_eq g1 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; rw [rank_walk3]; omega
      · have h := mem_of_eq (g2 _ _) hc
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h
        rcases h with rfl | rfl
        · rw [rank_walk2]; omega
        · rw [rank_vertex]; omega
      · have h := mem_of_eq (g2 _ _) hc
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h
        rcases h with rfl | rfl
        · rw [rank_walk1]; omega
        · rw [rank_vertex]; omega
      · have h := mem_of_eq (g2 _ _) hc
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h
        rcases h with rfl | rfl
        · rw [rank_walk0]; omega
        · rw [rank_vertex]; omega
      · have h := mem_of_eq g3 hc
        simp at h
      · have h := mem_of_eq g4 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · rw [rank_bytes]; omega
        · rw [rank_byteXor]; omega
      · have h := mem_of_eq bytes_guar hc
        simp at h
      · have h := mem_of_eq byteXor_guar hc
        simp at h
    · intro j hj c hc
      simp only [Air.Flat.ChannelInterface.channelsWithRequirements_component] at hc
      have hj' : j < 8 := hj
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
      all_goals try omega
      all_goals simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hc
      · have h := mem_of_eq r1 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; rw [rank_open]
      · have h := mem_of_eq (r2 _ _) hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; rw [rank_walk3]
      · have h := mem_of_eq (r2 _ _) hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; rw [rank_walk2]
      · have h := mem_of_eq (r2 _ _) hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; rw [rank_walk1]
      · have h := mem_of_eq r3 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; rw [rank_walk0]
      · have h := mem_of_eq r4 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; rw [rank_vertex]
      · have h := mem_of_eq bytes_req hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; rw [rank_bytes]
      · have h := mem_of_eq byteXor_req hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; rw [rank_byteXor]
    · exact verifier_req
    · intro c hc
      simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · intro _ _ _ t ht input data
    simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro witness h
    have hv := h.1
    simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hv
    exact hv

/-! ### Against FlashProve's reader -/

omit [Fact p.Prime] p_large_enough in
theorem ofFn_sl (x y : ℕ) : List.ofFn (sl x y) = [x, y] := by
  simp [List.ofFn_succ, sl]

omit p_large_enough in
/-- **The public opening against FlashProve's reader.** Under `OpenG` (what `soundness` gives),
let `l` be the drawn positions, whose members are the two public positions, and `col` columns whose
leaf hashes (the reader's own, at FlashProve's `formatHash`) are the public leaf digests. Then there
is a given list of `need` digests such that, wherever the bytes read as these columns and digests,
FlashProve's `Fmt.readOpening` (`readOpeningW` at `Fmt.hId`) returns these columns and salts, that
given list and the public root. -/
theorem readOpening_of_openG {pub : OMsg (F p)} (hG : OpenG pub) (f : Fmt.Fld) (salt : ℕ)
    (sh : Fmt.Shape) (ha : sh.a = 3) (start : ByteArray) (hsl : Fmt.saltLenOK salt = true)
    (l : List ℕ) (hl : ∀ x, x = bitsVal pub.b0 ∨ x = bitsVal pub.b1 ↔ x ∈ l)
    (col : ℕ → List UInt64 × ByteArray)
    (hlf0 : toBA pub.lf0 = leafHash Fmt.formatHash sh start (bitsVal pub.b0) (col (bitsVal pub.b0)))
    (hlf1 : toBA pub.lf1 = leafHash Fmt.formatHash sh start (bitsVal pub.b1) (col (bitsVal pub.b1))) :
    ∃ given : List ByteArray, given.length = need sh.a (Fmt.listOf l) ∧
      ∀ (b : ByteArray) (i next : ℕ),
        Fmt.rdOpening f salt sh (Fmt.listOf l) b i = some (((Fmt.listOf l).map col, given), next) →
        ∃ seen, Fmt.readOpening (toBA pub.cfg) f salt sh start (Fmt.listOf l) b i =
          some ⟨((Fmt.listOf l).map col).map (·.1), ((Fmt.listOf l).map col).map (·.2), given,
            toBA pub.root, seen, next⟩ := by
  obtain ⟨hb0, hb1, hle, hw⟩ := hG
  have hm := mono_sl hle
  have hxs : Fmt.listOf l = (List.ofFn (sl (bitsVal pub.b0) (bitsVal pub.b1))).destutter (· ≠ ·) := by
    refine listOf_eq_of_mem (pairwise_ofFn_mono hm) fun x => ?_
    rw [ofFn_sl, ← hl x]; simp
  have hlt : ∀ k, sl (bitsVal pub.b0) (bitsVal pub.b1) k < 2 ^ sh.a := fun k => by
    rw [ha]; unfold sl; split
    · exact bitsVal_lt hb0
    · exact bitsVal_lt hb1
  rw [← ha] at hw
  have := readOpeningW_of_walkOK Fmt.formatHash (toBA pub.cfg) f salt sh start hsl _ (by omega) hm
    hlt col _ _ (toBA pub.root) hw (fun k => by
      unfold sl; split
      · exact hlf0
      · exact hlf1) (fun k => by unfold sl; split <;> rfl)
  rw [hxs]
  exact this

end FlashVerify.Merkle.Proto
