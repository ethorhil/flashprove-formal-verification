import FlashVerify.Lane.Enc.K2ChunkCloseCirc
import FlashVerify.Lane.Enc.K2RecordSplit
import FlashVerify.Pilot.ChunkVmEx

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-Ce: the close chunk's ensemble (chunk `c + 1` of `capCuts`)

The close row (`K2ChunkCloseCirc.close`, through `closeG`) as a one-row `ChunkVm` kind
(`K2ChunkCloseRow.kindClose`) on the hash chips (`ChipBase.base`: the close row's only lookups are
its three BLAKE2b gadgets: the opened record `Go`, the log re-read `Gl`, the out record `Gr`; the
SW sub-rows pull nothing, `sw_guar`).

* `closeEnsemble`, `close_ensemble_soundness`: at every balance check, the public tuple meets
  `ChunkSpecR` for the close chunk under the K2 record relation (`rel` with `encS`/`encO` of K2's
  record split, `fr = frS … 3 iFK`), forward clause, up to a BLAKE2b collision.
* `close_chunkSoundRK`: the same at every balance implementation.
* `close_capCuts`: the close chunk `c + 1` of `capCuts` meets the position facts (`hpos`, `hlen`).

Remaining hypotheses: `hT` (the close's `Ties` for every row, `K2ChunkCloseCirc.TiesFor`; see the
lane note), and the public-file parameters (`Ly`, `e`, `hk`, `Sl`, the switch sizes `w`).
Unfused close only (`nR = 0`).
-/

namespace FlashVerify.Lane.Enc.K2ChunkCloseEns

open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Pilot.ChunkVmEx (ver_guar ver_req tables_guar tables_req std_entry_guar std_exit_guar gFin)
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkCloseCirc
open FlashVerify.Lane.Enc.K2RecordSplit
open FlashVerify.Lane.Enc.K2RecordInst (pA plK2 e2A)
open FlashVerify.Lane.Enc.K2ChunkRounds (OpenIn encS encO encS_binds encO_binds frS)
open FlashVerify.Lane.Enc.K2Chunk (sb gc gChans chan_name size_logIn)
open FlashVerify.Lane.Enc.SwitchState (CanonD)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- **The close's sizes on K2's record**: the rounds' cells and the record's are the rounds
chunk's (`plK2`, `e2A`, `LrK`), a position's cells are 319, nothing fused (`nR = 0`); the switch's
own sizes come from `w` (plan numbers). -/
def zK (w : Sz) : Sz :=
  { w with sd := plK2.sd, need := plK2.need, nr := 0, np := e2A.poss, Lr := LrK, Lc := 319, nR := 0 }

instance (w : Sz) [h : NeZero w.nT] : NeZero (zK w).nT := h

/-- The three BLAKE2b gadgets of the close row. -/
abbrev goK (_w : Sz) : CutDigest.Gadget stateHashI (OpenIn LrK plK2.sd plK2.need 0 e2A.poss) :=
  CutDigest.blake2b (OpenIn LrK plK2.sd plK2.need 0 e2A.poss) h22K hL2K
abbrev glK (_w : Sz) : CutDigest.Gadget stateHashI (K2ChunkStep.LogIn 319) :=
  K2Chunk.gl 319 (by decide)
abbrev grK (_w : Sz) : CutDigest.Gadget stateHashI (fields LrK) :=
  CutDigest.blake2b (fields LrK) h21K hL1K

theorem glK_len (w : Sz) : ∀ a b : Var (K2ChunkStep.LogIn 319) (F P),
    (glK w).circuit.localLength a = (glK w).circuit.localLength b := fun _ _ => rfl

/-- `EqTable` pulls no channel. -/
theorem eqTab_guar : ∀ k, (FlashVerify.E3.eqTableP k).1.channelsWithGuarantees = []
  | 0 => rfl
  | k + 1 => by
    show (FlashVerify.E3.succElaborated k (FlashVerify.E3.eqTableP k).1).channelsWithGuarantees = []
    unfold FlashVerify.E3.succElaborated
    simp only [circuit_norm]
    exact eqTab_guar k

/-- G16 pulls no channel. -/
theorem g16_guar (k h nK m NW : ℕ) (S : ReadOld.SymC.Sel (2 ^ k) (2 ^ h) nK) :
    (ReadOld.SymC.circuit k h nK m NW S).channelsWithGuarantees = [] := by
  show (ReadOld.SymC.g16Elaborated k h nK m NW S).channelsWithGuarantees = []
  unfold ReadOld.SymC.g16Elaborated
  simp only [circuit_norm]
  exact (congrArg₂ (· ++ ·) (eqTab_guar k) (eqTab_guar h)).trans rfl

section Close

variable (d0Blob : Ledger.BlobFor CanonD) (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
  (ts : Fin 3 → ℕ) (w : Sz) [NeZero w.nT] (Ly : Lay (zK w)) (e : Fmt.Entry) (hk : e.logN ≤ 32)
  (Sl : ReadOld.SymC.Sel (2 ^ (zK w).kk) (2 ^ (zK w).hh) (zK w).nKs)
  {Cl : Type} {ft : ℕ} {lay : List Slot} {nP nO N : ℕ}
  (cuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (i : Fin N)
  (hpos : cuts.pos i.val = e2A.poss + 1) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
  (hT : ∀ (a : CI (zK w) (F P)) s acc,
    TiesFor Ly e Sl (Cl := Cl) ft pA lay (k2Parts d0Blob tailOf ts).form a s acc)
  (stepHint : Var (Msg Cut) (F P) → CHz (zK w) (Cell (F P)))
  (stepPad : StepIn Cut (CHz (zK w)) (F P))

/-- The K2 record relation of the close (the rounds and position chunks' `encS`/`encO`/`frS`). -/
abbrev relK := rel stateHashI (encS (k2Parts d0Blob tailOf ts).form)
  (encO (k2Parts d0Blob tailOf ts).form plK2.sd plK2.need 0 e2A.poss)
  (frS (k2Parts d0Blob tailOf ts).form 3 iFK) stateHashI_inStatement
  (encS_binds (k2Parts d0Blob tailOf ts).form) (encO_binds (k2Parts d0Blob tailOf ts).form)

/-- The close gadget on K2's record (unfused). -/
def closeGK : K2ChunkCloseRow.CloseG ft (VerifiableInference.Desc.First.K2.codeSwitchKind (Cl := Cl) pA) lay
    stateHashI (encS (k2Parts d0Blob tailOf ts).form)
    (encO (k2Parts d0Blob tailOf ts).form plK2.sd plK2.need 0 e2A.poss)
    (frS (k2Parts d0Blob tailOf ts).form 3 iFK) (CHz (zK w)) :=
  closeG Ly e hk Sl (goK w) (glK w) (grK w) (glK_len w) ft pA lay (k2Parts d0Blob tailOf ts).form
    (frS (k2Parts d0Blob tailOf ts).form 3 iFK) stateHashI_inStatement rfl hT

/-- The SW sub-rows pull no channel. -/
theorem sw_guar :
    (SwLive Ly).channelsWithGuarantees = [] ∧ (SwLoc Ly e hk).channelsWithGuarantees = [] ∧
      (SwJg Ly).channelsWithGuarantees = [] ∧ (SwJk Ly).channelsWithGuarantees = [] ∧
      (SwRows Ly).channelsWithGuarantees = [] ∧ (SwG16 Ly Sl).channelsWithGuarantees = [] := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩
  · show (locElaborated e hk (zK w).mL (zK w).nE (zK w).nTr).channelsWithGuarantees = []
    unfold locElaborated
    simp only [circuit_norm]
    exact flatten_ofFn_nil _
  · show (joinsElaborated (zK w).nJ (zK w).nXk (zK w).nKp Ly.hXk).channelsWithGuarantees = []
    unfold joinsElaborated
    simp only [circuit_norm]
    exact flatten_ofFn_nil _
  · unfold SwG16 comapC
    simp only [circuit_norm]
    exact g16_guar _ _ _ _ _ Sl

/-- **The close row's lookups are the hash chips'.** -/
theorem close_guar (ch : RawChannel (F P))
    (h : ch ∈ (close Ly e hk Sl (goK w) (glK w) (grK w) (glK_len w)).channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = Narrow.xChannel.toRaw ∨ ch = Narrow.fChannel.toRaw := by
  change ch ∈ (closeElaborated Ly e hk Sl (goK w) (glK w) (grK w) (glK_len w)).channelsWithGuarantees at h
  unfold closeElaborated at h
  simp only at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sw_guar w Ly e hk Sl
  change ch ∈ (goK w).circuit.channelsWithGuarantees ++
    ((List.ofFn fun _ : Fin (zK w).nP => (glK w).circuit.channelsWithGuarantees).flatten ++
      ((SwLive Ly).channelsWithGuarantees ++ ((SwLoc Ly e hk).channelsWithGuarantees ++
        ((SwJg Ly).channelsWithGuarantees ++ ((SwJk Ly).channelsWithGuarantees ++
          ((SwRows Ly).channelsWithGuarantees ++ ((SwG16 Ly Sl).channelsWithGuarantees ++
            (grK w).circuit.channelsWithGuarantees))))))) at h
  rw [h1, h2, h3, h4, h5, h6] at h
  simp only [List.nil_append, List.mem_append, List.mem_flatten, List.mem_ofFn] at h
  rcases h with h | ⟨_, ⟨_, rfl⟩, h⟩ | h
  · exact @gChans (OpenIn LrK plK2.sd plK2.need 0 e2A.poss) _ ⟨by rw [size_openK]; decide⟩ h22K hL2K _ h
  · exact gChans (K2ChunkStep.LogIn 319) (by rw [size_logIn]; omega) (by rw [size_logIn]; omega) h
  · exact @gChans (fields LrK) _ ⟨by rw [size_fieldsK]; decide⟩ h21K hL1K _ h

/-- The close row's requirements: none (BLAKE2b gadgets require nothing). -/
theorem close_req :
    (close Ly e hk Sl (goK w) (glK w) (grK w) (glK_len w)).channelsWithRequirements = [] := by
  show (goK w).circuit.channelsWithRequirements ++
    (List.ofFn fun _ : Fin (zK w).nP => (glK w).circuit.channelsWithRequirements).flatten ++
    (grK w).circuit.channelsWithRequirements = []
  have h1 : (goK w).circuit.channelsWithRequirements = [] := rfl
  have h2 : (glK w).circuit.channelsWithRequirements = [] := rfl
  have h3 : (grK w).circuit.channelsWithRequirements = [] := rfl
  rw [h1, h2, h3]
  simp

theorem hP3 : 1 + 2 < P := by have := p32; omega

/-- **The close chunk's kind** on K2's record (chain `k2c`). -/
def kindK : Kind nP nO (relK d0Blob tailOf ts) cuts sb (fun _ _ => True) (fun _ _ => True) i Cut
    (Rel stateHashI (encS (k2Parts d0Blob tailOf ts).form)
      (encO (k2Parts d0Blob tailOf ts).form plK2.sd plK2.need 0 e2A.poss)
      (frS (k2Parts d0Blob tailOf ts).form 3 iFK)) 1 1 "k2c" :=
  K2ChunkCloseRow.kindClose (closeGK d0Blob tailOf ts w Ly e hk Sl hT) stateHashI_inStatement
    (encS_binds (k2Parts d0Blob tailOf ts).form) (encO_binds (k2Parts d0Blob tailOf ts).form)
    (fun _ _ => True) (fun _ _ => True) cuts i hpos hlen hP3 (fun _ _ _ => trivial) gc rfl "k2c"
    (fun ch hc => by
      rcases List.mem_append.mp hc with hc | hc
      · rcases close_guar w Ly e hk Sl ch hc with rfl | rfl | rfl <;>
          simp [bytes, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel]
      · have : ch ∈ (close Ly e hk Sl (goK w) (glK w) (grK w) (glK_len w)).channelsWithRequirements := hc
        rw [close_req] at this
        simp at this)
    (fun ch hc => by
      rcases List.mem_append.mp hc with hc | hc
      · rcases gChans _ _ _ hc with rfl | rfl | rfl <;>
          simp [bytes, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel]
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from hc) (by simp))
    stepHint stepPad

variable (balance : Balance (F P))

theorem fresh : (kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad
    (nP := nP) (nO := nO)).vm.channel.name ∉
    (ChipBase.base (ChunkPub nP nO) balance).channels.map (·.name) := by
  simp only [ChipBase.base_channels, Kind.vm, ChunkVm.chain]
  simp [bytes, byteXor, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel,
    Narrow.gChannel]

theorem notFin : (kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad
    (nP := nP) (nO := nO)).vm.channel.toRaw ∉ (ChipBase.base (ChunkPub nP nO) balance).finished :=
  fun h => fresh d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance
    (List.mem_map.mpr ⟨_, (ChipBase.base (ChunkPub nP nO) balance).finished_subset h, rfl⟩)

theorem tables_eq : (kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad
    (nP := nP) (nO := nO)).vm.tables ++ (ChipBase.base (ChunkPub nP nO) balance).tables =
    [(kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad (nP := nP) (nO := nO)).entryC,
      (kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad (nP := nP) (nO := nO)).stepC,
      (kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad (nP := nP) (nO := nO)).exitC,
      Narrow.fComponent, Narrow.xComponent, Narrow.gComponent, byteXor.component, bytes.component] := rfl

/-- **The close chunk's ensemble**: the hash chips and the close kind's VM. -/
def closeEnsemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (ChipBase.base (ChunkPub nP nO) balance).addVm
    (kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad).vm
    (fresh d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (gFin nP nO balance (gChans Cut _ _ (std_entry_guar _ _ ch h)))
        · exact List.mem_cons_of_mem _ (gFin nP nO balance (close_guar w Ly e hk Sl ch h))
        · exact List.mem_cons_of_mem _ (gFin nP nO balance (gChans Cut _ _ (std_exit_guar _ _ ch h))))
    (by
      have key : ∀ ch, ch = (kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad
            (nP := nP) (nO := nO)).vm.channel.toRaw →
          ch ∈ (kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad
            (nP := nP) (nO := nO)).vm.channel.toRaw :: (ChipBase.base (ChunkPub nP nO) balance).channels ∧
          ch ∉ (ChipBase.base (ChunkPub nP nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint
          stepPad balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
      · have h' : ch ∈ (close Ly e hk Sl (goK w) (glK w) (grK w) (glK_len w)).channelsWithRequirements := h
        rw [close_req] at h'
        simp at h'
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eq]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm])

theorem closeEnsemble_indep (balance' : Balance (F P)) :
    (closeEnsemble d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance
      (nP := nP) (nO := nO)).ensemble =
    (closeEnsemble d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance'
      (nP := nP) (nO := nO)).ensemble := rfl

/-- **K2-Ce: the close chunk is sound** (forward clause): at every balance check, every opened
state behind `digIn` (record cells, rounds, logged columns, `frH`) goes by the close to the post
state behind `digOut` whose record is `Block.step`'s, or BLAKE2b collides. -/
theorem close_ensemble_soundness :
    (closeEnsemble d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance
      (nP := nP) (nO := nO)).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (relK d0Blob tailOf ts) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  (kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad).soundness
    (closeEnsemble d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance) rfl (by
    intro c hc _ _
    have hc' : c ∈ (kindK d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad
        (nP := nP) (nO := nO)).vm.tables ++ (ChipBase.base (ChunkPub nP nO) balance).tables := hc
    rw [tables_eq] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

/-- **The close chunk at every balance implementation.** -/
theorem close_chunkSoundRK : ∀ balance' : Balance (F P),
    (closeEnsemble d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance
      (nP := nP) (nO := nO)).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (relK d0Blob tailOf ts) cuts sb (fun _ _ => True) (fun _ _ => True) i) := by
  intro balance'
  rw [closeEnsemble_indep d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance balance']
  exact close_ensemble_soundness d0Blob tailOf ts w Ly e hk Sl cuts i hpos hlen hT stepHint stepPad balance'

end Close

/-- **The close chunk of `capCuts`** (chunk `c + 1`) has the close's place: it starts at the
close position and covers one. -/
theorem close_capCuts {S' Cl' : Type} (ft : ℕ) (b : Block S' Cl') (lay : List Slot) (m cap c : ℕ)
    (hc : m ≤ c * cap) :
    (capCuts ft b lay m cap c hc).pos (c + 1) = m + 1 ∧
      (capCuts ft b lay m cap c hc).pos (c + 1 + 1) = (capCuts ft b lay m cap c hc).pos (c + 1) + 1 * 1 := by
  refine ⟨capPos_close m cap c hc, ?_⟩
  show capPos m cap c (c + 1 + 1) = capPos m cap c (c + 1) + 1 * 1
  rw [capPos_close m cap c hc]
  simp [capPos]

end FlashVerify.Lane.Enc.K2ChunkCloseEns
