import FlashVerify.Lane.Enc.K2ChunkLeafG

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-Cf3: pairing leaf-binding gadgets; the 3-group gadget `colG3`

K2 opens 3 column groups per position (widths 124, 3, 31). `colG` binds one column.

* `LP A B`: a pair of own-cell layouts (fields `l`, `r`).
* `pairG L1 L2 : LeafG Lc T (LP A B)`: runs `L1` on the hint with own cells `lh.l` and `L2` with
  `lh.r` (same logged cells `c`, same roots `R`). `Bound` is the conjunction (`pair_sound`).
* `colG3`: `pairG (colG …₁) (pairG (colG …₂) (colG …₃))`, each group with its own width `Wᵢ`,
  word offset `oᵢ` and position cell `opᵢ` in the step hint's cells `c`.
* `step_binds3`: with `colG3`, the position step's spec gives the roots `R` behind `frH`, the handle
  carried, and all three groups' `colG` bindings (forward clause). Not wired into the ensemble.
-/

namespace FlashVerify.Lane.Enc.K2ChunkLeafG3

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Narrow
open FlashVerify.Lane.Enc.K2ChunkStep
open FlashVerify.Lane.Enc.K2ChunkLeafG

section
variable (A B : TypeMap) [ProvableType A] [ProvableType B]
/-- Two gadgets' own cells side by side. -/
structure LP (F : Type) where
  l : A F
  r : B F
deriving ProvableStruct
end

variable {Lc T : ℕ} {A B : TypeMap} [ProvableType A] [ProvableType B]

/-- The hint seen by the left / right gadget. -/
def hl {F : Type} (x : SH Lc T (LP A B) F) : SH Lc T A F := ⟨x.c, x.R, x.lh.l⟩
def hr {F : Type} (x : SH Lc T (LP A B) F) : SH Lc T B F := ⟨x.c, x.R, x.lh.r⟩

variable (L1 : LeafG Lc T A) (L2 : LeafG Lc T B)

def pairMain (x : Var (SH Lc T (LP A B)) (F P)) : Circuit (F P) Unit := do
  L1.circuit (hl x)
  L2.circuit (hr x)

instance pairElaborated : ElaboratedCircuit (F P) (SH Lc T (LP A B)) unit (pairMain L1 L2) := by
  elaborate_circuit

set_option maxHeartbeats 4000000 in
theorem pair_soundness : GeneralFormalCircuit.Soundness (Input := SH Lc T (LP A B)) (Output := unit)
    (F P) (pairMain L1 L2) (fun _ _ => True)
    (fun x u d => L1.circuit.Spec (hl x) u d ∧ L2.circuit.Spec (hr x) u d) := by
  circuit_proof_start [pairMain, hl, hr]
  obtain ⟨h1, h2⟩ := h_holds
  obtain ⟨hc, hR, hl1, hr1⟩ := h_input
  subst hc hR hl1 hr1
  exact ⟨⟨h1 (L1.assume _ _), h2 (L2.assume _ _)⟩, Or.inr (L1.assume _ _), Or.inr (L2.assume _ _)⟩

set_option maxHeartbeats 4000000 in
theorem pair_completeness : GeneralFormalCircuit.Completeness (Input := SH Lc T (LP A B))
    (Output := unit) (F P) (pairMain L1 L2)
    (fun x d h => L1.circuit.ProverAssumptions (hl x) d h ∧ L2.circuit.ProverAssumptions (hr x) d h)
    (fun _ _ _ => True) := by
  circuit_proof_start [pairMain, hl, hr]
  obtain ⟨hc, hR, hl1, hr1⟩ := h_input
  subst hc hR hl1 hr1
  exact h_assumptions

/-- **The pair circuit**: both gadgets on the shared cells and roots. -/
def pairCirc : GeneralFormalCircuit (F P) (SH Lc T (LP A B)) unit where
  main := pairMain L1 L2
  elaborated := pairElaborated L1 L2
  Spec x u d := L1.circuit.Spec (hl x) u d ∧ L2.circuit.Spec (hr x) u d
  ProverAssumptions x d h := L1.circuit.ProverAssumptions (hl x) d h ∧
    L2.circuit.ProverAssumptions (hr x) d h
  ProverSpec _ _ _ := True
  channelsWithRequirements := L1.circuit.channelsWithRequirements ++ L2.circuit.channelsWithRequirements
  soundness := pair_soundness L1 L2
  completeness := pair_completeness L1 L2

theorem pair_sound (x : SH Lc T (LP A B) (F P)) (u : Unit) (d : ProverData (F P))
    (h : (pairCirc L1 L2).Spec x u d) : L1.Bound (hl x) ∧ L2.Bound (hr x) :=
  ⟨L1.sound _ _ _ h.1, L2.sound _ _ _ h.2⟩

/-- **Pairing leaf-binding gadgets**: `Bound` is the conjunction. -/
def pairG : LeafG Lc T (LP A B) where
  circuit := pairCirc L1 L2
  assume _ _ := trivial
  Bound x := L1.Bound (hl x) ∧ L2.Bound (hr x)
  sound := pair_sound L1 L2

/-! ## Three column groups -/

variable (sh₁ sh₂ sh₃ : Fmt.Shape) (a d s8 : ℕ) (ha : 2 ^ (a + 1) < P) (hsa₁ : sh₁.a = a)
  (hsa₂ : sh₂.a = a) (hsa₃ : sh₃.a = a)
  (cfg : Vector (F P) 32)
  (W₁ W₂ W₃ : ℕ) (h4₁ : 4 ≤ Leaf.L W₁ s8) (h64₁ : 8 * Leaf.L W₁ s8 < 2 ^ 64)
  (h4₂ : 4 ≤ Leaf.L W₂ s8) (h64₂ : 8 * Leaf.L W₂ s8 < 2 ^ 64)
  (h4₃ : 4 ≤ Leaf.L W₃ s8) (h64₃ : 8 * Leaf.L W₃ s8 < 2 ^ 64)
  (o₁ o₂ o₃ op₁ op₂ op₃ : ℕ) (ho₁ : o₁ + 2 * W₁ ≤ Lc) (ho₂ : o₂ + 2 * W₂ ≤ Lc)
  (ho₃ : o₃ + 2 * W₃ ≤ Lc) (hop₁ : op₁ < Lc) (hop₂ : op₂ < Lc) (hop₃ : op₃ < Lc)
  (st₁ st₂ st₃ : Vector (Word (F P)) 4)

/-- The 3-group own cells. -/
abbrev ColH3 (T : ℕ) := LP (ColH a T d W₁ s8) (LP (ColH a T d W₂ s8) (ColH a T d W₃ s8))

/-- **K2-Cf3: the 3-group leaf-binding gadget**: group `i` has width `Wᵢ`, its words at cells
`oᵢ + 2k`, `oᵢ + 2k + 1`, its position at cell `opᵢ`, its leaf hash's start words `stᵢ`; all
open under the step's roots `R` with configuration digest `cfg`. -/
def colG3 : LeafG Lc T (ColH3 a d s8 W₁ W₂ W₃ T) :=
  pairG (colG sh₁ a T d W₁ s8 h4₁ h64₁ Lc o₁ op₁ ho₁ hop₁ cfg st₁ ha hsa₁)
    (pairG (colG sh₂ a T d W₂ s8 h4₂ h64₂ Lc o₂ op₂ ho₂ hop₂ cfg st₂ ha hsa₂)
      (colG sh₃ a T d W₃ s8 h4₃ h64₃ Lc o₃ op₃ ho₃ hop₃ cfg st₃ ha hsa₃))

/-- `colG3`'s `Bound` unfolded: each group's `colG` binding on its own cells. -/
theorem colG3_bound (x : SH Lc T (ColH3 a d s8 W₁ W₂ W₃ T) (F P))
    (h : (colG3 sh₁ sh₂ sh₃ a d s8 ha hsa₁ hsa₂ hsa₃ cfg W₁ W₂ W₃ h4₁ h64₁ h4₂ h64₂ h4₃ h64₃ o₁ o₂ o₃ op₁ op₂ op₃
      ho₁ ho₂ ho₃ hop₁ hop₂ hop₃ st₁ st₂ st₃).Bound x) :
    Bound sh₁ a T d W₁ s8 Lc o₁ op₁ ho₁ hop₁ cfg st₁ ⟨x.c, x.R, x.lh.l⟩ ∧
      Bound sh₂ a T d W₂ s8 Lc o₂ op₂ ho₂ hop₂ cfg st₂ ⟨x.c, x.R, x.lh.r.l⟩ ∧
      Bound sh₃ a T d W₃ s8 Lc o₃ op₃ ho₃ hop₃ cfg st₃ ⟨x.c, x.R, x.lh.r.r⟩ :=
  ⟨h.1, h.2.1, h.2.2⟩

variable {H : CutHashI} (G : CutDigest.Gadget H (LogIn Lc))
  (Gr : CutDigest.Gadget H (ProvableVector (fields 32) T))

/-- **K2-Cf3: the position step with `colG3` binds all three group leaves** (forward clause): the
roots in the hint are behind the cut's `frH`, the handle is carried, and each group's leaf hash of
its logged words at its logged position opens under those roots. -/
theorem step_binds3 (x : KX Cut (SH Lc T (ColH3 a d s8 W₁ W₂ W₃ T)) (F P)) (o : Cut (F P))
    (dt : ProverData (F P))
    (h : (step Lc T (ColH3 a d s8 W₁ W₂ W₃ T) G Gr
      (colG3 sh₁ sh₂ sh₃ a d s8 ha hsa₁ hsa₂ hsa₃ cfg W₁ W₂ W₃ h4₁ h64₁ h4₂ h64₂ h4₃ h64₃ o₁ o₂ o₃ op₁ op₂ op₃
        ho₁ ho₂ ho₃ hop₁ hop₂ hop₃ st₁ st₂ st₃)).Spec x o dt) :
    digestOf x.x.frH = (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) T)).handle H x.h.R ∧
      o.frH = x.x.frH ∧
      Bound sh₁ a T d W₁ s8 Lc o₁ op₁ ho₁ hop₁ cfg st₁ ⟨x.h.c, x.h.R, x.h.lh.l⟩ ∧
      Bound sh₂ a T d W₂ s8 Lc o₂ op₂ ho₂ hop₂ cfg st₂ ⟨x.h.c, x.h.R, x.h.lh.r.l⟩ ∧
      Bound sh₃ a T d W₃ s8 Lc o₃ op₃ ho₃ hop₃ cfg st₃ ⟨x.h.c, x.h.R, x.h.lh.r.r⟩ := by
  obtain ⟨h1, h2, h3⟩ := step_binds Lc T _ G Gr _ x o dt h
  exact ⟨h1, h2, colG3_bound sh₁ sh₂ sh₃ a d s8 ha hsa₁ hsa₂ hsa₃ cfg W₁ W₂ W₃ h4₁ h64₁ h4₂ h64₂ h4₃ h64₃
    o₁ o₂ o₃ op₁ op₂ op₃ ho₁ ho₂ ho₃ hop₁ hop₂ hop₃ st₁ st₂ st₃ x.h h3⟩

/-- **K2-Cr: the three group leaves open under the state's roots** (forward clause): on the cells
of an opened state whose forest-roots handle is `fr s = handle (V s)` (`Rel`), the hint's roots are
`V s` (or the hash collides) and each group's leaf opens under them. On K2's record `V` is
`K2RecordSplit.rootsK` (`frS_k2`). -/
theorem step_binds3_rel {S : Type} (encS : S → ByteArray) (encO : S × List Fmt.RoundView → ByteArray)
    (fr : S → ByteArray) (V : S → ProvableVector (fields 32) T (F P))
    (hfr : ∀ s, fr s = (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) T)).handle H (V s))
    (x : KX Cut (SH Lc T (ColH3 a d s8 W₁ W₂ W₃ T)) (F P)) (o : Cut (F P)) (dt : ProverData (F P))
    (h : (step Lc T (ColH3 a d s8 W₁ W₂ W₃ T) G Gr
      (colG3 sh₁ sh₂ sh₃ a d s8 ha hsa₁ hsa₂ hsa₃ cfg W₁ W₂ W₃ h4₁ h64₁ h4₂ h64₂ h4₃ h64₃ o₁ o₂ o₃ op₁ op₂ op₃
        ho₁ ho₂ ho₃ hop₁ hop₂ hop₃ st₁ st₂ st₃)).Spec x o dt)
    (s : S) (rs : List Fmt.RoundView) (acc : List (List (F P)))
    (hs : K2ChunkCells.Rel H encS encO fr x.x (.opened s rs acc)) :
    (x.h.R = V s ∨ H.Collision) ∧
      Bound sh₁ a T d W₁ s8 Lc o₁ op₁ ho₁ hop₁ cfg st₁ ⟨x.h.c, x.h.R, x.h.lh.l⟩ ∧
      Bound sh₂ a T d W₂ s8 Lc o₂ op₂ ho₂ hop₂ cfg st₂ ⟨x.h.c, x.h.R, x.h.lh.r.l⟩ ∧
      Bound sh₃ a T d W₃ s8 Lc o₃ op₃ ho₃ hop₃ cfg st₃ ⟨x.h.c, x.h.R, x.h.lh.r.r⟩ := by
  obtain ⟨hR, hb⟩ := roots_of_rel Lc T _ G Gr _ encS encO fr V hfr x o dt h s rs acc hs
  exact ⟨hR, colG3_bound sh₁ sh₂ sh₃ a d s8 ha hsa₁ hsa₂ hsa₃ cfg W₁ W₂ W₃ h4₁ h64₁ h4₂ h64₂ h4₃ h64₃
    o₁ o₂ o₃ op₁ op₂ op₃ ho₁ ho₂ ho₃ hop₁ hop₂ hop₃ st₁ st₂ st₃ x.h hb⟩

end FlashVerify.Lane.Enc.K2ChunkLeafG3

namespace FlashVerify.Lane.Enc.K2ChunkLeafG3.K2

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Lane.Enc.K2ChunkStep
open FlashVerify.Lane.Enc.K2ChunkLeafG
open FlashVerify.Lane.Enc.K2ChunkLeafG3

/-! ## K2's layout (`K2ChunkSeq.Slot`, `fixtures/k2/input.json`: widths 124, 3, 31, `Lc = 319`)

At a group's offset `off` stand its position cell, then its `W` words as two limbs each; the groups
follow each other: `off = 0, 249, 256` (`1 + 2·124 = 249`, `249 + 1 + 2·3 = 256`,
`256 + 1 + 2·31 = 319`). So `opᵢ = offᵢ` and `oᵢ = offᵢ + 1`. -/

abbrev LcK : ℕ := 319

/-- **The 3-group gadget at K2's layout** (salt words `s8`, the plan's: one salt length per chain,
`Fmt.Plan.salt`, so the same for all groups; each group its own tree shape `shᵢ` and start). -/
def colG3K (sh₁ sh₂ sh₃ : Fmt.Shape) (a d s8 : ℕ) (ha : 2 ^ (a + 1) < P) (hsa₁ : sh₁.a = a)
    (hsa₂ : sh₂.a = a) (hsa₃ : sh₃.a = a) (cfg : Vector (F P) 32) {T : ℕ}
    (h4₁ : 4 ≤ Leaf.L 124 s8) (h64₁ : 8 * Leaf.L 124 s8 < 2 ^ 64)
    (h4₂ : 4 ≤ Leaf.L 3 s8) (h64₂ : 8 * Leaf.L 3 s8 < 2 ^ 64)
    (h4₃ : 4 ≤ Leaf.L 31 s8) (h64₃ : 8 * Leaf.L 31 s8 < 2 ^ 64)
    (st₁ st₂ st₃ : Vector (Word (F P)) 4) :
    LeafG LcK T (ColH3 a d s8 124 3 31 T) :=
  colG3 (Lc := LcK) sh₁ sh₂ sh₃ a d s8 ha hsa₁ hsa₂ hsa₃ cfg 124 3 31 h4₁ h64₁ h4₂ h64₂ h4₃ h64₃
    1 250 257 0 249 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) st₁ st₂ st₃

end FlashVerify.Lane.Enc.K2ChunkLeafG3.K2
