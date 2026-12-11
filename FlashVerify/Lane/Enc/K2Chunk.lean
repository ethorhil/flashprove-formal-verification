import FlashVerify.Lane.Enc.K2ChunkStep
import FlashVerify.Pilot.ChunkVmEx
import FlashVerify.Lane.Enc.K2ChunkGrid
import FlashVerify.Lane.Enc.K2ChunkBound

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 4: chunk A's position chunks as a `ChunkVm.Kind`, and their ensemble

A chunk of chunk A's sequence (`K2ChunkSeq.seq`) that lies between the rounds and the close
(`Place`: `1 ≤ cuts.pos i`, `cuts.pos i + n ≤ m + 1`, `n` steps of one position each) is the
standard many-row kind (`ChunkVm.Std.kind`): entry and exit are the cut digest `Gc` of `Cut`, the
step row is `K2ChunkStep.step` with the log gadget `G`. Both gadgets are for the hash interface `H`
(`hHs : H.hash = stateHash` for the cut digest, `hH : H.InStatement` for the relation's handles).

* `kindWithLeaf`: the generic `ChunkVm.Kind` for any hash and chunk cap.
* `kind` / `kindB`, `ensemble`, **`chunkSoundR`**: BLAKE2b, `colG3K`, the RC-2 grid and vertex
  providers. Every balance check gives `ChunkSpecR` at `boundRel`: every logged position has
  all three leaf bindings under the state's root vector, or a cut-hash collision.
* `Unbound`: the earlier `LeafG.none` ensemble, retained for the fixture export until RC-2
  grid witnesses can be generated.

The rounds chunk (position 0) and the close chunk (position `m + 1`, upstream's `Block.step`) are
not here: they need the record in cells (see docs/lane-notes/K2-C.md).
-/

namespace FlashVerify.Lane.Enc.K2Chunk

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Pilot.ChunkVmEx (ver_guar ver_req tables_guar tables_req std_entry_guar std_exit_guar gFin)
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkStep
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- **Where a position chunk sits**: after the rounds, `n` positions, before the close. -/
structure Place {Q : SeqSpec} {N : ℕ} (cuts : Cuts Q N) (m n : ℕ) (i : Fin N) : Prop where
  hin : 1 ≤ cuts.pos i.val
  hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * 1
  hout : cuts.pos i.val + n ≤ m + 1
  hP : n + 2 < P

theorem place_notFirst {Q : SeqSpec} {N m n : ℕ} {cuts : Cuts Q N} {i : Fin N}
    (pl : Place cuts m n i) : i.val ≠ 0 := fun h => by
  have := pl.hin; rw [h, cuts.zero] at this; omega

theorem place_notLast {Q : SeqSpec} {N m n : ℕ} {cuts : Cuts Q N} {i : Fin N} (hQ : Q.len = m + 2)
    (pl : Place cuts m n i) : i.val + 1 ≠ N := fun h => by
  have := pl.hlen; rw [h, cuts.last, hQ] at this; have := pl.hout; omega

/-- **Every position chunk of the cap schedule is a `Place`** (`1 ≤ i ≤ c`; `n` its positions). -/
theorem place_cap {S Cl : Type} (ft : ℕ) (b : Block S Cl) (lay : List Slot) (m cap c : ℕ)
    (hc : m ≤ c * cap) (hmP : m + 3 < P) (i : Fin (c + 2)) (h1 : 1 ≤ i.val) (h2 : i.val ≤ c) :
    Place (capCuts ft b lay m cap c hc) m (capPos m cap c (i.val + 1) - capPos m cap c i.val) i := by
  obtain ⟨a1, a2, a3⟩ := capPos_mid m cap c h1 h2
  refine ⟨a1, ?_, ?_, ?_⟩
  · show capPos m cap c (i.val + 1) = capPos m cap c i.val + _ * 1
    omega
  · show capPos m cap c i.val + _ ≤ m + 1
    omega
  · omega

/-- The cut cells' bytes: the canonical ones. -/
def sb : StateBytes Cut (8 * ProvableType.size Cut) := (Compose.stateBytesFor (CutDigest.rel Cut)).toStateBytes

theorem hsb : ∀ y, sb.enc y = Ledger.stateBytesCanon (CutDigest.rel Cut) y := fun _ => rfl

variable (Lc T : ℕ) (Lh : TypeMap) [ProvableType Lh] {H : CutHashI} (G : CutDigest.Gadget H (LogIn Lc))
  (Gr : CutDigest.Gadget H (ProvableVector (fields 32) T)) (L : LeafG Lc T Lh)

/-- The step row's guarantees are the log gadget's, the roots gadget's and the leaf gadget's. -/
theorem step_guar (ch : RawChannel (F P)) (h : ch ∈ (step Lc T Lh G Gr L).channelsWithGuarantees) :
    ch ∈ G.circuit.channelsWithGuarantees ∨ ch ∈ Gr.circuit.channelsWithGuarantees ∨
      ch ∈ L.circuit.channelsWithGuarantees := by
  simpa [step, K2ChunkStep.stepMain, K2ChunkStep.stepElaborated, Gadgets.ToBits.rangeCheck,
    circuit_norm, or_assoc] using h

/-- The step row's hint cells: the position's `Lc` cells, then the `T` roots, row `k` of the hint
table `k2a` (`Lc + 32 T` wide); the leaf gadget's cells from `lhHint`. -/
def stepHint (lhHint : Var (Msg Cut) (F P) → Lh (Cell (F P))) (msg : Var (Msg Cut) (F P)) :
    SH Lc T Lh (Cell (F P)) :=
  ⟨Vector.ofFn fun j => .witness (.hintGet "k2a" (Lc + 32 * T) (.val (.expr msg.k)) ⟨j.val, by omega⟩),
    Vector.ofFn fun t => Vector.ofFn fun j =>
      .witness (.hintGet "k2a" (Lc + 32 * T) (.val (.expr msg.k)) ⟨Lc + 32 * t.val + j.val, by omega⟩),
    lhHint msg⟩

/-- The entry row's hint cells: the chunk's first cut cells, from the hint table `k2a_in`. -/
def entryHint (_ : Var (Msg Cut) (F P)) : Cut (Cell (F P)) :=
  ⟨.witness (.hintGet "k2a_in" 97 (.const 0) 0),
    Vector.ofFn fun j => .witness (.hintGet "k2a_in" 97 (.const 0) ⟨j.val + 1, by omega⟩),
    Vector.ofFn fun j => .witness (.hintGet "k2a_in" 97 (.const 0) ⟨j.val + 33, by omega⟩),
    Vector.ofFn fun j => .witness (.hintGet "k2a_in" 97 (.const 0) ⟨j.val + 65, by omega⟩)⟩

/-- The zero cut with stage `t`. -/
def cut0 (t : F P) : Cut (F P) := ⟨t, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩

/-- The padding rows: a step pad stands between positions (`tag = 1`) with byte log cells. -/
def stepPad (lhPad : Lh (F P)) : StepIn Cut (SH Lc T Lh) (F P) :=
  ⟨0, 0, cut0 1, ⟨Vector.replicate Lc 0, Vector.replicate T (Vector.replicate 32 0), lhPad⟩⟩

def entryPad : EnIn Cut (F P) := ⟨0, cut0 0⟩

def exitPad : ExIn Cut unit (F P) := ⟨0, cut0 0, ()⟩

variable {S Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m : ℕ}
  (encS : S → ByteArray) (encO : S × List Fmt.RoundView → ByteArray) (fr : S → ByteArray)
  (hH : H.InStatement) (hS : Binds H encS) (hO : Binds H encO)

/-- **Chunk A's position chunk kind** (any hash, any cap): `n` rows of one opening position each. -/
def kindWithLeaf {nP nO N : ℕ} (Start Finish : PubIn nP nO (F P) → Cut (F P) → Prop)
    (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (n : ℕ) (pl : Place cuts m n i)
    (Gc : CutDigest.Gadget H Cut) (hHs : H.hash = stateHash) (name : String)
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ name)
    (hGr : ∀ ch ∈ Gr.circuit.channelsWithGuarantees ++ Gr.circuit.channelsWithRequirements, ch.name ≠ name)
    (hL : ∀ ch ∈ L.circuit.channelsWithGuarantees ++ L.circuit.channelsWithRequirements, ch.name ≠ name)
    (hGc : ∀ ch ∈ Gc.circuit.channelsWithGuarantees ++ Gc.circuit.channelsWithRequirements, ch.name ≠ name)
    (lhHint : Var (Msg Cut) (F P) → Lh (Cell (F P))) (sPad : StepIn Cut (SH Lc T Lh) (F P)) :
    Kind nP nO (rel H encS encO fr hH hS hO) cuts sb Start Finish i Cut (Rel H encS encO fr) 1 n name :=
  Std.kind (R := rel H encS encO fr hH hS hO) (G := Gc) (cuts := cuts) (sb := sb)
    (Start := Start) (Finish := Finish) (i := i)
    hsb hHs (fun h0 => absurd h0 (place_notFirst pl)) (fun hl => absurd hl (place_notLast rfl pl))
    1 n name pl.hP pl.hlen (step Lc T Lh G Gr L) (fun _ _ => trivial)
    (stepOK Lc T Lh G Gr L encS encO fr cuts i n pl.hin pl.hout)
    (fun ch hch => by
      rcases List.mem_append.mp hch with h | h
      · rcases step_guar Lc T Lh G Gr L ch h with h | h | h
        · exact hG ch (List.mem_append_left _ h)
        · exact hGr ch (List.mem_append_left _ h)
        · exact hL ch (List.mem_append_left _ h)
      · have h' : ch ∈ G.circuit.channelsWithRequirements ++ Gr.circuit.channelsWithRequirements ++
            L.circuit.channelsWithRequirements := h
        rcases List.mem_append.mp h' with h | h
        · rcases List.mem_append.mp h with h | h
          · exact hG ch (List.mem_append_right _ h)
          · exact hGr ch (List.mem_append_right _ h)
        · exact hL ch (List.mem_append_right _ h))
    hGc (stepHint Lc T Lh lhHint) entryHint sPad entryPad exitPad

/-! ## The ensemble at today's hash (BLAKE2b) -/

/-- **The BLAKE2b cut digest's guarantees** (any cell type): only `bytes`, `xor64`, `blake2b_f`. -/
theorem gChans (M : TypeMap) [ProvableType M] [NeZero (ProvableType.size M)]
    (h2 : 2 ≤ ProvableType.size M) (hL : 8 * (ProvableType.size M + 2) < 2 ^ 64) {ch : RawChannel (F P)}
    (h : ch ∈ (CutDigest.blake2b M h2 hL).circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = Narrow.xChannel.toRaw ∨ ch = Narrow.fChannel.toRaw := by
  simp only [CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  rcases h with ⟨_, ⟨_, rfl⟩, hm⟩ | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
    subst hm
    exact Or.inl rfl
  · rcases h with rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | h
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | (subst h; exact Or.inl rfl)

theorem size_cut : ProvableType.size Cut = 97 := by
  first | rfl | (simp [ProvableType.size, ProvableStruct.combinedSize, explicit_provable_type]; try omega)

instance : NeZero (ProvableType.size Cut) := ⟨by rw [size_cut]; norm_num⟩

theorem size_logIn (Lc : ℕ) : ProvableType.size (LogIn Lc) = 32 + Lc := by
  first | rfl | (simp [ProvableType.size, ProvableStruct.combinedSize, explicit_provable_type]; try omega)

instance (Lc : ℕ) : NeZero (ProvableType.size (LogIn Lc)) := ⟨by rw [size_logIn]; omega⟩

/-- Today's cut digest of `Cut`. -/
def gc : CutDigest.Gadget stateHashI Cut :=
  CutDigest.blake2b Cut (by rw [size_cut]; norm_num) (by rw [size_cut]; norm_num)

theorem size_roots (T : ℕ) : ProvableType.size (ProvableVector (fields 32) T) = 32 * T := by
  first | rfl | (simp [ProvableType.size, explicit_provable_type]; try omega) | (simp; ring)

instance neZeroRoots (T : ℕ) [NeZero T] : NeZero (ProvableType.size (ProvableVector (fields 32) T)) :=
  ⟨by rw [size_roots]; have := NeZero.ne T; omega⟩

/-- Today's roots gadget (`T ≠ 0` roots, fewer than `2 ^ 50`). -/
def gr (T : ℕ) [NeZero T] (hT : T < 2 ^ 50) :
    CutDigest.Gadget stateHashI (ProvableVector (fields 32) T) :=
  CutDigest.blake2b (ProvableVector (fields 32) T) (by rw [size_roots]; have := NeZero.ne T; omega)
    (by rw [size_roots]; omega)

theorem none_guar (T : ℕ) {ch : RawChannel (F P)}
    (h : ch ∈ (LeafG.none Lc T unit).circuit.channelsWithGuarantees ++
      (LeafG.none Lc T unit).circuit.channelsWithRequirements) : False := by
  simp [LeafG.none, noLeafCirc, circuit_norm] at h

/-- Today's log gadget (positions of up to `2 ^ 32` cells). -/
def gl (hLc : Lc < 2 ^ 32) : CutDigest.Gadget stateHashI (LogIn Lc) :=
  CutDigest.blake2b (LogIn Lc) (by rw [size_logIn]; omega) (by rw [size_logIn]; omega)

theorem chan_name {ch : RawChannel (F P)}
    (h : ch = bytes.channel.toRaw ∨ ch = Narrow.xChannel.toRaw ∨ ch = Narrow.fChannel.toRaw) :
    ch.name ≠ "k2a" := by
  rcases h with rfl | rfl | rfl <;>
    simp [bytes, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel]

/-! The legacy, unbound ensemble is retained only for the printed fixture export. -/
namespace Unbound

variable [NeZero T] (hT : T < 2 ^ 50) (hLc : Lc < 2 ^ 32) (encS' : S → ByteArray) (encO' : S × List Fmt.RoundView → ByteArray)
  (fr' : S → ByteArray)
  (hS' : Binds stateHashI encS') (hO' : Binds stateHashI encO')
  {nP nO N : ℕ} (Start Finish : PubIn nP nO (F P) → Cut (F P) → Prop)
  (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (n : ℕ) (pl : Place cuts m n i)
  (sPad : StepIn Cut (SH Lc T unit) (F P))
  (balance : Balance (F P))

/-- **The kind at today's hash**, chain `k2a`. -/
def kindB : Kind nP nO (rel stateHashI encS' encO' fr' stateHashI_inStatement hS' hO') cuts sb Start Finish i
    Cut (Rel stateHashI encS' encO' fr') 1 n "k2a" :=
  kindWithLeaf Lc T unit (gl Lc hLc) (gr T hT) (LeafG.none Lc T unit) encS' encO' fr' stateHashI_inStatement hS' hO'
    Start Finish cuts i n pl gc rfl "k2a"
    (fun ch hch => by
      rcases List.mem_append.mp hch with h | h
      · exact chan_name (gChans _ _ _ h)
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (fun ch hch => by
      rcases List.mem_append.mp hch with h | h
      · exact chan_name (gChans _ _ _ h)
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (fun ch hch => (none_guar Lc T hch).elim)
    (fun ch hch => by
      rcases List.mem_append.mp hch with h | h
      · exact chan_name (gChans _ _ _ h)
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (fun _ => ()) sPad

theorem fresh : (kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).vm.channel.name ∉
    (ChipBase.base (ChunkPub nP nO) balance).channels.map (·.name) := by
  simp only [ChipBase.base_channels, Kind.vm, chain]
  simp [bytes, byteXor, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel,
    Narrow.gChannel]

theorem notFin : (kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).vm.channel.toRaw ∉
    (ChipBase.base (ChunkPub nP nO) balance).finished :=
  fun h => fresh Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad balance
    (List.mem_map.mpr ⟨_, (ChipBase.base (ChunkPub nP nO) balance).finished_subset h, rfl⟩)

theorem tables_eq : (kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).vm.tables ++
    (ChipBase.base (ChunkPub nP nO) balance).tables =
    [(kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).entryC,
      (kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).stepC,
      (kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).exitC, Narrow.fComponent,
      Narrow.xComponent, Narrow.gComponent, byteXor.component, bytes.component] := rfl

/-- **Chunk A's position-chunk ensemble**: the hash chips and the kind's VM. -/
def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (ChipBase.base (ChunkPub nP nO) balance).addVm (kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).vm
    (fresh Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (gFin nP nO balance (gChans Cut _ _ (std_entry_guar _ _ ch h)))
        · rcases step_guar Lc T unit _ _ _ ch h with h | h | h
          · exact List.mem_cons_of_mem _ (gFin nP nO balance (gChans (LogIn Lc) _ _ h))
          · exact List.mem_cons_of_mem _ (gFin nP nO balance (gChans (ProvableVector (fields 32) T) _ _ h))
          · exact (none_guar Lc T (List.mem_append_left _ h)).elim
        · exact List.mem_cons_of_mem _ (gFin nP nO balance (gChans Cut _ _ (std_exit_guar _ _ ch h))))
    (by
      have key : ∀ ch, ch = (kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).vm.channel.toRaw →
          ch ∈ (kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).vm.channel.toRaw ::
            (ChipBase.base (ChunkPub nP nO) balance).channels ∧
          ch ∉ (ChipBase.base (ChunkPub nP nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      all_goals exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eq]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm])

/-- **K2-C: chunk A's position chunks are sound.** At every balance check, the public tuple
`(pub, digIn, digOut)` meets `ChunkSpecR` for chunk `i`: every opened state behind `digIn` (record
handle, column log) goes, by the `n` opening positions of the split K2 block, to the opened state
behind `digOut` with the positions' columns logged — or a BLAKE2b collision. -/
theorem chunkSoundR :
    (ensemble Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad balance).ensemble.Soundness balance
      (fun _ _ => True)
      (ChunkSpecR (rel stateHashI encS' encO' fr' stateHashI_inStatement hS' hO') cuts sb Start Finish i) :=
  (kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).soundness
    (ensemble Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad balance) rfl (by
    intro c hc _ _
    have hc' : c ∈ (kindB Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad).vm.tables ++
        (ChipBase.base (ChunkPub nP nO) balance).tables := hc
    rw [tables_eq] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

/-- **Balance independence** (ruling 172): the ensemble's verifier and tables do not depend on the
balance it is built at. -/
theorem ensemble_indep (b b' : Balance (F P)) :
    (ensemble Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad b).ensemble = (ensemble Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad b').ensemble := rfl

/-- `chunkSoundR` for the ensemble built at any balance, checked at any balance. -/
theorem chunkSoundR_all (b : Balance (F P)) : ∀ balance' : Balance (F P),
    (ensemble Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad b).ensemble.Soundness balance'
      (fun _ _ => True)
      (ChunkSpecR (rel stateHashI encS' encO' fr' stateHashI_inStatement hS' hO') cuts sb Start Finish i) := by
  intro balance'
  rw [ensemble_indep Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad b balance']
  exact chunkSoundR Lc T hT hLc encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad balance'

end Unbound

/-! ## K2-Cg: real leaf binding and RC-2 providers -/

open FlashVerify.Lane.Head.MerkleGrid

theorem hash_fresh {M : TypeMap} [ProvableType M] {H : CutHashI} (D : CutDigest.Gadget H M)
    (hg : ∀ ch ∈ D.circuit.channelsWithGuarantees,
      ch = bytes.channel.toRaw ∨ ch = Narrow.xChannel.toRaw ∨ ch = Narrow.fChannel.toRaw)
    (hr : D.circuit.channelsWithRequirements = []) :
    ∀ ch ∈ D.circuit.channelsWithGuarantees ++ D.circuit.channelsWithRequirements, ch.name ≠ "k2a" := by
  intro ch hc
  rw [hr, List.append_nil] at hc
  exact chan_name (hg ch hc)

section Bound

variable (p : LeafParams)
  (encS' : S → ByteArray) (encO' : S × List Fmt.RoundView → ByteArray) (fr' : S → ByteArray)
  (V : S → ProvableVector (fields 32) 3 (F P))
  (hfr : ∀ s, fr' s = (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) 3)).handle stateHashI (V s))
  (hS' : Binds stateHashI encS') (hO' : Binds stateHashI encO')
  {nP nO N : ℕ} (Start Finish : PubIn nP nO (F P) → Cut (F P) → Prop)
  (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (n : ℕ) (pl : Place cuts m n i)
  (lhHint : Var (Msg Cut) (F P) → p.Own (Cell (F P)))
  (sPad : StepIn Cut (SH 319 3 p.Own) (F P))

/-- The position kind checks all three logged groups with `colG3K`. The generic `kindWithLeaf` above
still supports other layouts and hash interfaces. -/
def kind : Kind nP nO (boundRel p encS' encO' fr' V hS' hO') cuts sb Start Finish i
    Cut (BoundRel p encS' encO' fr' V) 1 n "k2a" :=
  Std.kind (R := boundRel p encS' encO' fr' V hS' hO') (G := gc) (cuts := cuts) (sb := sb)
    (Start := Start) (Finish := Finish) (i := i) hsb rfl
    (fun h0 => absurd h0 (place_notFirst pl)) (fun hl => absurd hl (place_notLast rfl pl))
    1 n "k2a" pl.hP pl.hlen (step 319 3 p.Own (gl 319 (by decide)) (gr 3 (by decide)) p.gadget)
    (fun _ _ => trivial)
    (stepOK_bound p encS' encO' fr' V hfr cuts i n pl.hin pl.hout
      (gl 319 (by decide)) (gr 3 (by decide)))
    (fun ch hc => by
      rcases List.mem_append.mp hc with hc | hc
      · rcases step_guar 319 3 p.Own _ _ _ ch hc with hc | hc | hc
        · exact chan_name (gChans _ _ _ hc)
        · exact chan_name (gChans _ _ _ hc)
        · rcases leaf_guar p ch hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [slotChannelOf, forestChannelP, Narrow.fChannel, Narrow.xChannel, Narrow.gChannel,
              byteXor, bytes, Channel.toRaw, Lookup.channel]
      · change ch ∈ [] ++ [] ++ p.gadget.circuit.channelsWithRequirements at hc
        rw [leaf_req] at hc
        simp at hc)
    (hash_fresh gc (fun _ h => gChans _ _ _ h) rfl)
    (stepHint 319 3 p.Own lhHint) entryHint sPad entryPad exitPad

/-- BLAKE2b instance of the real position kind. -/
abbrev kindB := kind p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad

variable (balance : Balance (F P))

theorem fresh : (kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).vm.channel.name ∉
    (gridBase (ChunkPub nP nO) balance).channels.map (·.name) := by
  rw [gridBase_channels, ChipBase.base_channels]
  simp [Kind.vm, chain, slotChannelOf, forestChannelP, Slice.vertexChannel, bytes, byteXor,
    Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel, Narrow.gChannel]

theorem notFin : (kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).vm.channel.toRaw ∉
    (gridBase (ChunkPub nP nO) balance).finished :=
  fun h => fresh p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance
    (List.mem_map.mpr ⟨_, (gridBase (ChunkPub nP nO) balance).finished_subset h, rfl⟩)

theorem tables_eq : (kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).vm.tables ++
    (gridBase (ChunkPub nP nO) balance).tables =
    [(kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).entryC,
      (kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).stepC,
      (kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).exitC,
      gridCompT 22 3 20 pow22 three_lt_P (by decide), Slice.vertexComponent,
      Narrow.fComponent, Narrow.xComponent, Narrow.gComponent, byteXor.component, bytes.component] := rfl

/-- The real position ensemble: hash chips, BLAKE2b vertices, RC-2 grid, and the position VM. -/
def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (gridBase (ChunkPub nP nO) balance).addVm
    (kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).vm
    (fresh p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance)
    (by
      have hf : ∀ ch, (ch = bytes.channel.toRaw ∨ ch = Narrow.xChannel.toRaw ∨ ch = Narrow.fChannel.toRaw) →
          ch ∈ (gridBase (ChunkPub nP nO) balance).finished := by
        intro ch hc
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (gFin nP nO balance hc))
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hf _ (gChans Cut _ _ (std_entry_guar _ _ ch h)))
        · rcases step_guar 319 3 p.Own _ _ _ ch h with h | h | h
          · exact List.mem_cons_of_mem _ (hf _ (gChans (LogIn 319) _ _ h))
          · exact List.mem_cons_of_mem _ (hf _ (gChans (ProvableVector (fields 32) 3) _ _ h))
          · apply List.mem_cons_of_mem
            rw [gridBase_finished, ChipBase.base_finished]
            rcases leaf_guar p ch h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · exact List.mem_cons_of_mem _ (hf _ (gChans Cut _ _ (std_exit_guar _ _ ch h))))
    (by
      have key : ∀ ch, ch = (kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).vm.channel.toRaw →
          ch ∈ (kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).vm.channel.toRaw ::
            (gridBase (ChunkPub nP nO) balance).channels ∧
          ch ∉ (gridBase (ChunkPub nP nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
      · change ch ∈ [] ++ [] ++ p.gadget.circuit.channelsWithRequirements at h
        rw [leaf_req] at h
        simp at h
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eq]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm,
        gridCompT, rowC, Slice.vertexComponent, Slice.row])

theorem assumptions : ∀ component ∈
    (ensemble p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance).tables,
    ∀ input data, component.Assumptions input data := by
  intro c hc _ _
  change c ∈ (kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).vm.tables ++
    (gridBase (ChunkPub nP nO) balance).tables at hc
  rw [tables_eq] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- The usual forward clause; all leaf and forest facts are obtained from circuit checks. -/
theorem chunkSpecR :
    (ensemble p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance).ensemble.Soundness balance
      (fun _ _ => True)
      (ChunkSpecR (boundRel p encS' encO' fr' V hS' hO') cuts sb Start Finish i) :=
  (kindB p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad).soundness
    (ensemble p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance) rfl
    (assumptions p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance)

/-- K2-Cg forward soundness, including all three leaf bindings in the carried relation.
`hB` is the RC-2 route-B interface premise. Single-slot binding itself is exact; the bridge is
needed when the caller joins openings into a whole forest (`joinFB`). -/
theorem chunkSoundR (_hB : ∀ cfg : ByteArray, VertexCollision cfg → Blake2bCollision) :
    (ensemble p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance).ensemble.Soundness balance
      (fun _ _ => True)
      (ChunkSpecR (boundRel p encS' encO' fr' V hS' hO') cuts sb Start Finish i) :=
  chunkSpecR p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance

/-- **Balance independence** (ruling 172), K2-Cg's ensemble. -/
theorem ensemble_indep (b b' : Balance (F P)) :
    (ensemble p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad b).ensemble = (ensemble p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad b').ensemble := rfl

/-- K2-Cg's `chunkSoundR` for the ensemble built at any balance, checked at any balance. -/
theorem chunkSoundR_all (hB : ∀ cfg : ByteArray, VertexCollision cfg → Blake2bCollision)
    (b : Balance (F P)) : ∀ balance' : Balance (F P),
    (ensemble p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad b).ensemble.Soundness balance'
      (fun _ _ => True)
      (ChunkSpecR (boundRel p encS' encO' fr' V hS' hO') cuts sb Start Finish i) := by
  intro balance'
  rw [ensemble_indep p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad b balance']
  exact chunkSoundR p encS' encO' fr' V hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance' hB

end Bound

end FlashVerify.Lane.Enc.K2Chunk
