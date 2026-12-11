import FlashVerify.Lane.Enc.K2ChunkCells
import FlashVerify.Pilot.ChunkVm
import FlashVerify.Pilot.CutDigest

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 3: chunk A's step row (one opening position)

`step Lc G`: one position of `K2ChunkSeq.seq` on the cut cells `Cut`. It checks the stage (`tag = 1`,
between positions) and that the log's 32 cells are bytes, then extends the column log by the
position's `Lc` cells (the hint: each opened group's position and words as limbs) with the log
gadget `G` (a `CutDigest.Gadget H`, so the hash is the swappable interface, PLAN decision 12); the
record handle and the stage are copied.

**K2-Cf (forest leaf binding).** The hint also holds the `T` old roots `R` and the leaf-binding
gadget's own cells `lh`. The row hashes `R` with `Gr` and asserts the digest is the cut's
forest-roots handle `frH` (copied), then runs the leaf-binding gadget `L` (`LeafG`) on the
hint: its spec `L.Bound a.h` is, for the concrete gadget, that each opened
column's leaf hash opens to its tree's root among `R` (`forestChannelP`, `K2ChunkLeaf.LeafCol`).
`step_binds`: the row's spec gives `R` behind `frH` and `L.Bound a.h` (forward clause only).

`stepOK`: the step's spec is `ChunkVm.StepOK` for any chunk `i` that lies between the rounds and the
close (`1 ≤ cuts.pos i`, `cuts.pos i + n ≤ m + 1`): every opened state the cells stand for goes, by
the sequence's position step, to the opened state with the position's cells appended, which the new
cells stand for. Never unrolled: one row per position, `n` free.
-/

namespace FlashVerify.Lane.Enc.K2ChunkStep

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells

variable (Lc : ℕ)

/-- The log gadget's input: the previous log digest and the position's cells. -/
structure LogIn (F : Type) where
  d : Digest32 F
  c : Vector F Lc
deriving ProvableStruct

theorem cells_logIn (d : Digest32 (F P)) (c : Vector (F P) Lc) :
    (Ledger.BlobFor.ofProvable (LogIn Lc)).cells ⟨d, c⟩ = d.toList ++ c.toList := by
  simp [Ledger.BlobFor.ofProvable, explicit_provable_type, circuit_norm]

theorem p8 : 2 ^ 8 < P := by have := p32; omega

variable (T : ℕ) (Lh : TypeMap) [ProvableType Lh]

/-- **The step's hint**: the position's `Lc` cells (logged), the `T` old roots, and the
leaf-binding gadget's own cells. -/
structure SH (F : Type) where
  c : fields Lc F
  R : ProvableVector (fields 32) T F
  lh : Lh F
deriving ProvableStruct

/-- **A leaf-binding gadget** on the step's hint (the position's cells `c`, the roots `R`, its own
cells `lh`): a circuit whose spec gives `Bound`. The concrete one (`K2ChunkLeafG`: one
`K2ChunkLeaf.LeafCol` per opened column, wired to the column's cells and position) binds each leaf
to its root through `forestChannelP`; `none` binds nothing. -/
structure LeafG where
  circuit : GeneralFormalCircuit (F P) (SH Lc T Lh) unit
  assume : ∀ x data, circuit.Assumptions x data
  Bound : SH Lc T Lh (F P) → Prop
  sound : ∀ x u data, circuit.Spec x u data → Bound x

/-- The empty leaf-binding gadget (no cells checked, `Bound` true). -/
def noLeafCirc : GeneralFormalCircuit (F P) (SH Lc T Lh) unit where
  main _ := pure ()
  elaborated := { output _ _ := (), localLength _ := 0 }
  Spec _ _ _ := True
  ProverAssumptions _ _ _ := True
  ProverSpec _ _ _ := True
  soundness := by circuit_proof_start
  completeness := by circuit_proof_start

def LeafG.none : LeafG Lc T Lh where
  circuit := noLeafCirc Lc T Lh
  assume _ _ := trivial
  Bound _ := True
  sound _ _ _ _ := trivial

variable {H : CutHashI} (G : CutDigest.Gadget H (LogIn Lc))
  (Gr : CutDigest.Gadget H (ProvableVector (fields 32) T)) (L : LeafG Lc T Lh)

def stepMain (a : Var (KX Cut (SH Lc T Lh)) (F P)) : Circuit (F P) (Var Cut (F P)) := do
  assertZero (a.x.tag - 1)
  Circuit.forEach a.x.logH fun c => Gadgets.ToBits.rangeCheck 8 p8 c
  let d ← G.circuit ⟨a.x.logH, a.h.c⟩
  let r ← Gr.circuit a.h.R
  assertEquals (M := fields 32) r a.x.frH
  L.circuit a.h
  return ⟨a.x.tag, a.x.recH, d, a.x.frH⟩

instance stepElaborated : ElaboratedCircuit (F P) (KX Cut (SH Lc T Lh)) Cut
    (stepMain Lc T Lh G Gr L) := by
  elaborate_circuit

/-- What the step row says. -/
def Spec (a : KX Cut (SH Lc T Lh) (F P)) (o : Cut (F P)) : Prop :=
  a.x.tag = 1 ∧ (∀ j : Fin 32, a.x.logH[j.val].val < 2 ^ 8) ∧ o.tag = a.x.tag ∧ o.recH = a.x.recH ∧
    digestOf o.logH = (Ledger.BlobFor.ofProvable (LogIn Lc)).handle H ⟨a.x.logH, a.h.c⟩ ∧
    o.frH = a.x.frH ∧
    digestOf a.x.frH = (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) T)).handle H a.h.R ∧
    L.Bound a.h

/-- What the honest prover gives. -/
def ProverOk (a : KX Cut (SH Lc T Lh) (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) :
    Prop :=
  a.x.tag = 1 ∧ (∀ j : Fin 32, a.x.logH[j.val].val < 2 ^ 8) ∧
    G.circuit.ProverAssumptions ⟨a.x.logH, a.h.c⟩ data hint ∧
    Gr.circuit.ProverAssumptions a.h.R data hint ∧
    (∀ o, Gr.circuit.ProverSpec a.h.R o hint → o = a.x.frH) ∧
    L.circuit.ProverAssumptions a.h data hint

set_option maxHeartbeats 4000000 in
theorem stepSoundness :
    GeneralFormalCircuit.Soundness (Input := KX Cut (SH Lc T Lh)) (Output := Cut) (F P)
      (stepMain Lc T Lh G Gr L) (fun _ _ => True) (fun a o _ => Spec Lc T Lh L (H := H) a o) := by
  circuit_proof_start [stepMain, Spec, Gadgets.ToBits.rangeCheck]
  obtain ⟨ht, hb, hg, hgr, heq, hl⟩ := h_holds
  obtain ⟨hk, ⟨htg, hrh, hlh, hfr⟩, hc, hR, hlh'⟩ := h_input
  subst hk htg hrh hlh hfr hc hR hlh'
  refine ⟨⟨sub_eq_zero.1 ht, fun j => (by simpa using hb j), G.sound _ _ _ (hg (G.assume _ _)), ?_,
    L.sound _ _ _ (hl (L.assume _ _))⟩,
    Or.inr (G.assume _ _), Or.inr (Gr.assume _ _), Or.inr (L.assume _ _)⟩
  rw [← heq]; exact Gr.sound _ _ _ (hgr (Gr.assume _ _))

set_option maxHeartbeats 4000000 in
theorem stepCompleteness :
    GeneralFormalCircuit.Completeness (Input := KX Cut (SH Lc T Lh)) (Output := Cut) (F P)
      (stepMain Lc T Lh G Gr L) (fun a d h => ProverOk Lc T Lh G Gr L a d h) (fun _ _ _ => True) := by
  circuit_proof_start [stepMain, ProverOk, Gadgets.ToBits.rangeCheck]
  obtain ⟨hk, ⟨htg, hrh, hlh, hfr⟩, hc, hR, hlh'⟩ := h_input
  subst hk htg hrh hlh hfr hc hR hlh'
  obtain ⟨ht, hb, hg, hgr, hgs, hl⟩ := h_assumptions
  exact ⟨sub_eq_zero.2 ht, fun j => (by simpa using hb j), hg, hgr, hgs _ ((h_env.2.1 hgr).2), hl⟩

/-- **The step row**: one opening position. -/
def step : GeneralFormalCircuit (F P) (KX Cut (SH Lc T Lh)) Cut where
  main := stepMain Lc T Lh G Gr L
  elaborated := stepElaborated Lc T Lh G Gr L
  Spec a o _ := Spec Lc T Lh L (H := H) a o
  ProverAssumptions a data hint := ProverOk Lc T Lh G Gr L a data hint
  channelsWithRequirements := G.circuit.channelsWithRequirements ++
    Gr.circuit.channelsWithRequirements ++ L.circuit.channelsWithRequirements
  soundness := stepSoundness Lc T Lh G Gr L
  completeness := stepCompleteness Lc T Lh G Gr L

/-- **K2-Cf: the position step binds each leaf to the forest root** (forward clause): the roots
in the row's hint are the ones behind the cut's forest-roots handle, the handle is carried, and
the leaf-binding gadget's `Bound` holds for the logged cells under those roots. -/
theorem step_binds (a : KX Cut (SH Lc T Lh) (F P)) (o : Cut (F P)) (d : ProverData (F P))
    (h : (step Lc T Lh G Gr L).Spec a o d) :
    digestOf a.x.frH = (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) T)).handle H a.h.R ∧
      o.frH = a.x.frH ∧ L.Bound a.h :=
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ## The step's duty -/

/-- Byte cells read as a digest and back. -/
theorem byteCells_digestOf (v : Digest32 (F P)) (hv : ∀ j : Fin 32, v[j.val].val < 2 ^ 8) :
    byteCells (digestOf v) = v.toList := by
  unfold byteCells digestOf FlashVerify.Bytes.toBA
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < 32 := by simpa using h2
  simp only [List.getElem_map, Array.getElem_toList, Vector.getElem_toArray, Vector.getElem_map,
    Vector.getElem_toList]
  rw [FlashVerify.Bytes.u8_toNat (hv ⟨j, hj⟩), ZMod.natCast_zmod_val]

/-- The log link the step row computes is the sequence's next log. -/
theorem log_next (logH : Digest32 (F P)) (c : Vector (F P) Lc) (acc : List (List (F P)))
    (hl : digestOf logH = logOf H acc) (hv : ∀ j : Fin 32, logH[j.val].val < 2 ^ 8) :
    (Ledger.BlobFor.ofProvable (LogIn Lc)).handle H ⟨logH, c⟩ = logOf H (acc ++ [c.toList]) := by
  rw [logOf_append, ← hl, byteCells_digestOf _ hv]
  unfold Ledger.BlobFor.handle Ledger.BlobFor.bytes
  rw [cells_logIn]

variable {S Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m : ℕ}
  (encS : S → ByteArray) (encO : S × List Fmt.RoundView → ByteArray) (fr : S → ByteArray)

/-- **The step's duty** (`ChunkVm.StepOK`, one position per row) for a chunk between the rounds and
the close. -/
theorem stepOK {N : ℕ} (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (n : ℕ)
    (hin : 1 ≤ cuts.pos i.val) (hout : cuts.pos i.val + n ≤ m + 1) :
    ∀ a o d, (step Lc T Lh G Gr L).Spec a o d →
      StepOK cuts i (Rel H encS encO fr) 1 n a.k.val a.x o := by
  rintro a o d ⟨ht, hb, hot, hor, hol, hof, -⟩ hk1 hkn s hs
  obtain ⟨t2, t21, t10⟩ := two_ne
  cases s with
  | pre s => exact absurd (hs.1.symm.trans ht) (Ne.symm t10)
  | post s => exact absurd (hs.1.symm.trans ht) t21
  | opened s rs acc =>
    refine Or.inl ⟨.opened s rs (acc ++ [a.h.c.toList]),
      ⟨hot.trans ht, by rw [hor]; exact hs.2.1, ?_, by rw [hof]; exact hs.2.2.2⟩, ?_⟩
    · rw [hol]; exact log_next Lc a.x.logH a.h.c acc hs.2.2.1 hb
    · refine ⟨fun _ => ([], a.h.c.toList), ?_⟩
      rw [Nat.mul_one, Nat.mul_one, show cuts.pos i.val + a.k.val - (cuts.pos i.val + (a.k.val - 1)) = 1
        by omega]
      show ((seq ft b lay m).step _ _ _).bind _ = _
      rw [step_mid ft b lay m (by omega) (by omega)]
      rfl

/-- **K2-Cr: the step's roots are the state's** (forward clause): when `fr` is the handle of a
root vector `V s` of the state, a passing step row on the cells of an opened state has `R = V s`,
or the hash collides; with `step_binds`, each leaf the gadget binds opens under `V s`. -/
theorem roots_of_rel (V : S → ProvableVector (fields 32) T (F P))
    (hfr : ∀ s, fr s = (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) T)).handle H (V s))
    (a : KX Cut (SH Lc T Lh) (F P)) (o : Cut (F P)) (d : ProverData (F P))
    (h : (step Lc T Lh G Gr L).Spec a o d) (s : S) (rs : List Fmt.RoundView) (acc : List (List (F P)))
    (hs : Rel H encS encO fr a.x (.opened s rs acc)) :
    (a.h.R = V s ∨ H.Collision) ∧ L.Bound a.h := by
  obtain ⟨h1, -, h3⟩ := step_binds Lc T Lh G Gr L a o d h
  refine ⟨(Ledger.BlobFor.ofProvable (ProvableVector (fields 32) T)).eq_or_collision H ?_, h3⟩
  rw [← h1, hs.2.2.2, hfr]

end FlashVerify.Lane.Enc.K2ChunkStep
