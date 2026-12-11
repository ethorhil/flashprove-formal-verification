import FlashVerify.Lane.Enc.K2RecordSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! K2-CT2: the rounds row's guards cross the cut (route G of `docs/lane-notes/K2-close-ties.md`).

`GuardBound Gd` is a predicate on the opened state `opened s rs acc` that reads only `(s, rs)`,
which the cut cells already bind (`encO (s, rs)`): no new cut cells. The carried relation is
`Rel ∧ LogBound ∧ GuardBound` (`GuardRel`, `guardRel`). At K2 the guard is `GdR`: some passing
tied rounds row (`SpecT`, every check of the rounds circuit) stood on the cut cells of `pre s` and
opened exactly the rounds `rs`. Every guard fact the close needs is then a lemma of `GdR`
(`guard_facts`: S4, G35, S5, the sending's `Send.Spec` and S6; `guard_inRange`: G34).

* `stepOK_guard`: a position step keeps the relation (as `stepOK_bound`; it changes neither `s`
  nor `rs`).
* `stepOKT_guard`: the tied rounds row establishes it (its `SpecT` is the guard's witness).
* the rounds and position kinds and ensembles at the guard relation (same circuits as
  `K2ChunkRoundsEns.ensemble` / `K2Chunk.ensemble`, only the chain channel's guarantee changes),
  and their K2 instances.

No honest-run lemma is used: the guard reaches later chunks only through the cut relation. -/

namespace FlashVerify.Lane.Enc.K2ChunkGuard

open VerifiableInference.Desc
open FlashVerify.Contract FlashVerify.Pilot FlashVerify.Pilot.ChunkVm
open FlashVerify.Lane.Enc.K2ChunkSeq FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkStep
open FlashVerify.Lane.Head.MerkleGrid
open FlashVerify.Lane.Enc.K2Chunk (LeafParams LogBound BoundRel ColBound stepOK_bound)
open FlashVerify.Lane.Enc.K2ChunkRounds
open FlashVerify.Lane.Enc.K2ChunkRoundsInst

/-! ## The relation -/

/-- The guard on the opened state: a predicate of the record and the rounds only. -/
def GuardBound {S : Type} (Gd : S → List Fmt.RoundView → Prop) : St S → Prop
  | .opened s rs _ => Gd s rs
  | _ => True

section Rel

variable {S : Type} (p : LeafParams) (encS : S → ByteArray)
  (encO : S × List Fmt.RoundView → ByteArray) (fr : S → ByteArray)
  (V : S → ProvableVector (fields 32) 3 (F P)) (Gd : S → List Fmt.RoundView → Prop)

/-- The cut relation with the leaf log invariant and the guard. -/
def GuardRel (x : Cut (F P)) (s : St S) : Prop :=
  BoundRel p encS encO fr V x s ∧ GuardBound Gd s

def guardRel (hS : Binds stateHashI encS) (hO : Binds stateHashI encO) : StateRelR (St S) where
  Cells := Cut
  Rel := GuardRel p encS encO fr V Gd
  unique x s s' h h' := rel_unique stateHashI_inStatement hS hO x s s' h.1.1 h'.1.1

variable (hfr : ∀ s, fr s =
  (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) 3)).handle stateHashI (V s))

include hfr in
/-- **A position step keeps the guard relation** (or the cut hash collides): `stepOK_bound`'s
step, which keeps the record and the rounds. -/
theorem stepOK_guard {Cl : Type} {ft : ℕ} {b : Block S Cl}
    {lay : List Slot} {m N : ℕ} (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (n : ℕ)
    (hin : 1 ≤ cuts.pos i.val) (hout : cuts.pos i.val + n ≤ m + 1)
    (G : CutDigest.Gadget stateHashI (LogIn 319))
    (Gr : CutDigest.Gadget stateHashI (ProvableVector (fields 32) 3)) :
    ∀ a o d, (K2ChunkStep.step 319 3 p.Own G Gr p.gadget).Spec a o d →
      StepOK cuts i (GuardRel p encS encO fr V Gd) 1 n a.k.val a.x o := by
  intro a o d h hk1 hkn st hs
  obtain ⟨t2, t21, t10⟩ := two_ne
  cases st with
  | pre s => exact absurd (hs.1.1.1.symm.trans h.1) (Ne.symm t10)
  | post s => exact absurd (hs.1.1.1.symm.trans h.1) t21
  | opened s rs acc =>
    rcases stepOK_bound p encS encO fr V hfr cuts i n hin hout G Gr a o d h hk1 hkn
      (.opened s rs acc) hs.1 with ⟨s', hr, hseg⟩ | hc
    · -- one position step keeps the record and the rounds: `s'` is `opened s rs _`
      obtain ⟨ws, hw⟩ := hseg
      have hw' := hw
      rw [Nat.mul_one, Nat.mul_one,
        show cuts.pos i.val + a.k.val - (cuts.pos i.val + (a.k.val - 1)) = 1 by omega] at hw'
      change ((seq ft b lay m).step _ _ _).bind _ = _ at hw'
      rw [step_mid ft b lay m (by omega) (by omega)] at hw'
      have e : some (St.opened s rs
          (acc ++ [(ws (cuts.pos i.val + (a.k.val - 1))).2])) = some s' := hw'
      obtain rfl := Option.some.inj e
      exact Or.inl ⟨_, ⟨hr, hs.2⟩, ws, hw⟩
    · exact Or.inr hc

end Rel

/-! ## The guard at the rounds row -/

section Rounds

variable (Pl : Send.SendPlan) (nr Lr : ℕ) (iR iS iG : Fin Lr) (grp eR : ℕ) (T iF : ℕ)
  (lab r0 nR : ℕ) (e1 e2 : Fmt.Entry) (w1 K1 w2 K2 : ℕ) (he1 : e1.drawE = Pl.sd)
  {S : Type} (bf : RecForm stateHashI S)

/-- **The guard at K2**: some passing tied rounds row (every check of `stepT`) stood on the cut
cells of `pre s` and opened exactly the rounds `rs`. -/
def GdR (s : S) (rs : List Fmt.RoundView) : Prop :=
  ∃ (a : TI Pl nr Lr nR e1 e2 (F P)) (o : Cut (F P)),
    SpecT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 (H := stateHashI) a o ∧
    Rel stateHashI (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF) a.x (.pre s) ∧
    roundsOf (inner Pl nr Lr nR e1 e2 a).h.q = rs

variable (p : LeafParams) (V : S → ProvableVector (fields 32) 3 (F P))

/-- The guard relation at the rounds row's record form. -/
abbrev GRel := GuardRel p (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF) V
  (GdR Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 bf)

abbrev gRel := guardRel p (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF) V
  (GdR Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 bf) (encS_binds bf) (encO_binds bf)

/-- **The tied rounds row establishes the guard relation** (`ChunkVm.StepOK`, chunk at
`cuts.pos i = 0`): from `pre s` to `opened s rs []` with the rounds the row's cells spell; the
log is empty and the row itself is the guard's witness. -/
theorem stepOKT_guard {Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m N : ℕ}
    (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (h0 : cuts.pos i.val = 0) :
    ∀ a o (_ : ProverData (F P)),
      SpecT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 (H := stateHashI) a o →
      StepOK cuts i (GRel Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 bf p V)
        1 1 a.k.val a.x o := by
  intro a o d h hk1 hk2 s hs
  obtain ⟨t2, t21, t10⟩ := two_ne
  have hsp := h.2.2.2
  cases s with
  | opened s rs acc => exact absurd (hsp.1.symm.trans hs.1.1.1) (Ne.symm t10)
  | post s => exact absurd (hsp.1.symm.trans hs.1.1.1) (Ne.symm t2)
  | pre s =>
    rcases open_of_spec bf Pl nr e2.poss Lr iR iS iG grp eR T iF stateHashI_inStatement
      (inner Pl nr Lr nR e1 e2 a) o hsp s hs.1.1 with ⟨-, hr⟩ | c
    · refine Or.inl ⟨_, ⟨⟨hr, by simp [LogBound]⟩, ⟨a, o, h, hs.1.1, rfl⟩⟩, ?_⟩
      rw [h0, show a.k.val = 1 by omega]
      exact segment0 ft b lay m s _
    · exact Or.inr c

end Rounds

/-! ## The rounds chunk at the guard relation

The kind and ensemble are `K2ChunkRoundsInst.kindRB` / `K2ChunkRoundsEns.ensemble` with the same
circuits (`stepT`, `entry`, `Std.exit`, the round-fact rows, the chips); only the relation the
chain channel carries is `gRel`. -/

section RoundsEns

open FlashVerify.Narrow
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg Kind EOut XH EntryOK name_ok)
open FlashVerify.Pilot.ChunkVmEx (ver_guar ver_req tables_guar tables_req std_entry_guar std_exit_guar)
open FlashVerify.Lane.Enc.K2ChunkRoundsEns
open FlashVerify.Lane.Enc.K2Chunk (sb hsb)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable (Pl : Send.SendPlan) (nr Lr : ℕ) (iR iS iG : Fin Lr) (grp eR : ℕ) (T iF : ℕ)
  (lab r0 nR : ℕ) (e1 e2 : Fmt.Entry) (w1 K1 w2 K2 : ℕ) (he1 : e1.drawE = Pl.sd)
  (hnr : Pl.need + nr < 2 ^ 32) (heR : eR < 2 ^ 32)
  (RV : FormalAssertion (F P) (fields Lr))
  {S : Type} (bf : RecForm stateHashI S) [NeZero T] (hT : T < 2 ^ 50)
  (hn1 : 8 * nR + 32 < 2 ^ 64) (hw1 : w1 = 0 ∨ (16 ≤ w1 ∧ w1 ≤ 32)) (hlab : lab < 2 ^ 48)
  (hp1 : e1.poss = 0) (ht1 : e1.trits = 0) (hle1 : e1.drawNZ ≤ e1.drawE) (hK1 : 3 * e1.drawE ≤ 4 * K1)
  (hn2 : 8 * (3 * (Pl.need + nr)) + 32 < 2 ^ 64) (hw2 : w2 = 0 ∨ (16 ≤ w2 ∧ w2 ≤ 32))
  (hk2 : e2.logN ≤ 32) (ht2 : e2.trits = 0) (hE2 : e2.drawE = 0) (hz2 : e2.drawNZ = 0)
  (hK2 : e2.poss ≤ 4 * K2) (hname : e1.name ≠ e2.name)
  {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m : ℕ}
  [NeZero (ProvableType.size (fields Lr))]
  [NeZero (ProvableType.size (OpenIn Lr Pl.sd Pl.need nr e2.poss))]
  (h21 : 2 ≤ ProvableType.size (fields Lr)) (hL1 : 8 * (ProvableType.size (fields Lr) + 2) < 2 ^ 64)
  (h22 : 2 ≤ ProvableType.size (OpenIn Lr Pl.sd Pl.need nr e2.poss))
  (hL2 : 8 * (ProvableType.size (OpenIn Lr Pl.sd Pl.need nr e2.poss) + 2) < 2 ^ 64)
  (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (h0 : cuts.pos i.val = 0)
  (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
  (hRVA : ∀ r, RV.Assumptions r) (hi : i.val ≠ 0)
  (hRVg : ∀ c ∈ RV.channelsWithGuarantees,
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw)
  (hRVr : RV.channelsWithRequirements = [])
  (stepHint : Var (Msg Cut) (F P) → TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2 (Cell (F P)))
  (entryHint : Var (Msg Cut) (F P) → E0 Lr (Cell (F P)))
  (stepPad : StepIn Cut (TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2) (F P))
  (entryPad : EnIn (E0 Lr) (F P)) (exitPad : ExIn Cut unit (F P))
  (p : LeafParams) (V : S → ProvableVector (fields 32) 3 (F P))
  (balance : Balance (F P))

local notation "GR" => GRel Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 bf p V
local notation "gR" => gRel Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 bf p V

include hi in
/-- **The entry's duty at the guard relation** (forward clause, chunks after the run's first). -/
theorem entryOKG :
    ∀ a o (d : ProverData (F P)), EntrySpec Lr RV K2Chunk.gc (H := stateHashI) a o d →
      EntryOK (Q := seq ft b lay m) gR sb (fun _ _ => True) i GR
        (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x := by
  rintro a ⟨od, ox⟩ d ⟨-, -, -, hgc, hx⟩
  simp only at hgc hx ⊢
  subst hx
  have hd : digestOf od = stateHash (sb.enc a.x) := by
    rw [K2Chunk.gc.sound _ _ _ hgc, hsb, Ledger.BlobFor.handle]
    rfl
  refine ⟨fun y s hy hr => ?_, fun h => absurd h hi⟩
  rcases eq_or_collision sb (hd.symm.trans hy) with rfl | hc
  · exact Or.inl hr
  · exact Or.inr hc

/-- **The rounds chunk kind at the guard relation** (`kindRB`'s circuits, BLAKE2b, chain `k2a`). -/
def kindRG : Kind nP nO gR cuts sb (fun _ _ => True) (fun _ _ => True) i Cut GR 1 1 "k2a" where
  H := TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2
  HE := E0 Lr
  HX := unit
  step := stepT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1
    (CutDigest.blake2b (fields Lr) h21 hL1) (CutDigest.blake2b _ h22 hL2) (K2Chunk.gr T hT) hnr heR
  entry := entry Lr (CutDigest.blake2b (fields Lr) h21 hL1) RV K2Chunk.gc hRVA
  exit := ChunkVm.Std.exit (Q := seq ft b lay m) gR K2Chunk.gc
  hP := p3
  hlen := hlen
  stepA _ _ := trivial
  stepS := stepOKT_guard Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 bf p V cuts i h0
  stepN := (kindRB Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT h21 hL1
    h22 hL2 cuts i h0 hlen hRVA hi (hRVn Lr RV hRVg hRVr) stepHint entryHint stepPad entryPad exitPad
    (nP := nP) (nO := nO)).stepN
  entryA _ _ := trivial
  entryS := entryOKG Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 RV bf i hi p V
  entryN := (kindRB Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT h21 hL1
    h22 hL2 cuts i h0 hlen hRVA hi (hRVn Lr RV hRVg hRVr) stepHint entryHint stepPad entryPad exitPad
    (nP := nP) (nO := nO)).entryN
  exitA _ _ := trivial
  exitS := ChunkVm.Std.exitOK (Q := seq ft b lay m) gR K2Chunk.gc sb hsb rfl (fun _ _ => True) i
    (fun _ _ _ => trivial)
  exitN := by
    refine name_ok _ "k2a" ?_
    intro ch hch
    rcases List.mem_append.mp hch with h | h
    · exact blake_names Cut _ _ ch (List.mem_append_left _
        (std_exit_guar (Q := seq ft b lay m) gR K2Chunk.gc ch h))
    · have hh : ch ∈ K2Chunk.gc.circuit.channelsWithRequirements := h
      exact blake_names Cut _ _ ch (List.mem_append_right _ hh)
  stepHint := stepHint
  entryHint := entryHint
  exitHint _ := ()
  stepPad := stepPad
  entryPad := entryPad
  exitPad := exitPad

local notation "KG" => kindRG Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT
  h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr stepHint entryHint stepPad entryPad exitPad p V
  (nP := nP) (nO := nO)

local notation "B" => below Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
  hK2 hname balance (nP := nP) (nO := nO)

theorem freshG : (KG).vm.channel.name ∉ (B).channels.map (·.name) := by
  rw [below_channels, ChipBase.base_channels]
  simp only [Kind.vm, ChunkVm.chain]
  intro h
  obtain ⟨c, hc, he⟩ := List.mem_map.mp h
  rcases List.mem_cons.mp hc with rfl | hc
  · exact K2ChunkRoundsInst.round_ne _ he
  rcases List.mem_cons.mp hc with rfl | hc
  · exact K2ChunkRoundsInst.round_ne _ he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [chip_names] at he

theorem notFinG : (KG).vm.channel.toRaw ∉ (B).finished :=
  fun h => freshG Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT hn1 hw1 hlab
    hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr
    stepHint entryHint stepPad entryPad exitPad p V balance
    (List.mem_map.mpr ⟨_, (B).finished_subset h, rfl⟩)

theorem tables_eqG : (KG).vm.tables ++ (B).tables =
    [(KG).entryC, (KG).stepC, (KG).exitC, compLoc Pl nr lab e2 w2 K2 hlab hn2 hw2 hk2 ht2 hE2 hz2 hK2,
      compSeed lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1, fComponent, xComponent, gComponent,
      byteXor.component, bytes.component] := rfl

theorem names_nodupG : (((KG).vm.tables ++ (B).tables).map (·.circuit.name)).Nodup := by
  rw [tables_eqG]
  have e1n : ((KG).entryC).circuit.name = "k2a:entry" := rfl
  have e2n : ((KG).stepC).circuit.name = "k2a:step" := rfl
  have e3n : ((KG).exitC).circuit.name = "k2a:exit" := rfl
  have e4n : (compLoc Pl nr lab e2 w2 K2 hlab hn2 hw2 hk2 ht2 hE2 hz2 hK2).circuit.name = "round:" ++ e2.name := rfl
  have e5n : (compSeed lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1).circuit.name = "round:" ++ e1.name := rfl
  simp only [List.map_cons, List.map_nil, e1n, e2n, e3n, e4n, e5n, ChipBase.fName, ChipBase.xName,
    ChipBase.gName, table_names.1, table_names.2]
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
    List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨by decide, by decide, (round_ne _ _ (by decide)).symm, (round_ne _ _ (by decide)).symm,
      by decide, by decide, by decide, by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨by decide, (round_ne _ _ (by decide)).symm, (round_ne _ _ (by decide)).symm,
      by decide, by decide, by decide, by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨(round_ne _ _ (by decide)).symm, (round_ne _ _ (by decide)).symm,
      by decide, by decide, by decide, by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨round_ne2 hname.symm, round_ne _ _ (by decide), round_ne _ _ (by decide),
      round_ne _ _ (by decide), round_ne _ _ (by decide), round_ne _ _ (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨round_ne _ _ (by decide), round_ne _ _ (by decide),
      round_ne _ _ (by decide), round_ne _ _ (by decide), round_ne _ _ (by decide)⟩
  · decide

/-- **The rounds chunk's ensemble at the guard relation**: `K2ChunkRoundsEns.ensemble`'s tables,
channels and verifier, the chain carrying `gRel`. -/
def ensembleRG : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (B).addVm (KG).vm
    (freshG Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT hn1 hw1 hlab hp1 ht1
      hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr stepHint
      entryHint stepPad entryPad exitPad p V balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · refine List.mem_cons_of_mem _ ?_
          have h2 : ch ∈ (entry Lr (CutDigest.blake2b (fields Lr) h21 hL1) RV K2Chunk.gc
              hRVA).channelsWithGuarantees := h
          rcases entry_guar Lr _ RV K2Chunk.gc hRVA ch h2 with h | h | h
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (hRVg ch h)
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (K2Chunk.gChans _ _ _ h)
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (K2Chunk.gChans _ _ _ h)
        · refine List.mem_cons_of_mem _ ?_
          have h2 : ch ∈ (stepT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1
              (CutDigest.blake2b (fields Lr) h21 hL1) (CutDigest.blake2b _ h22 hL2) (K2Chunk.gr T hT) hnr
              heR).channelsWithGuarantees := h
          rcases stepT_guar Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 _ _ _ hnr heR ch h2
            with rfl | rfl | h | h | h
          · rw [below_finished]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [below_finished]; exact List.mem_cons_self ..
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (K2Chunk.gChans _ _ _ h)
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (K2Chunk.gChans _ _ _ h)
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (K2Chunk.gChans (ProvableVector (fields 32) T) _ _ h)
        · refine List.mem_cons_of_mem _ ?_
          exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
            hK2 hname balance (K2Chunk.gChans Cut _ _ (std_exit_guar _ _ ch h)))
    (by
      have key : ∀ ch, ch = (KG).vm.channel.toRaw →
          ch ∈ (KG).vm.channel.toRaw :: (B).channels ∧ ch ∉ (B).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFinG Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1
          hnr heR RV bf hT hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2
          cuts i h0 hlen hRVA hi hRVg hRVr stepHint entryHint stepPad entryPad exitPad p V balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      · have h' : ch ∈ RV.channelsWithRequirements ++ (CutDigest.blake2b (fields Lr) h21 hL1).circuit.channelsWithRequirements ++
            K2Chunk.gc.circuit.channelsWithRequirements := h
        rw [hRVr] at h'
        exact absurd h' (by simp [CutDigest.blake2b, CutDigest.circuit, K2Chunk.gc])
      · have h' : ch ∈ (CutDigest.blake2b (fields Lr) h21 hL1).circuit.channelsWithRequirements ++
            (CutDigest.blake2b _ h22 hL2).circuit.channelsWithRequirements := h
        exact absurd h' (by simp [CutDigest.blake2b, CutDigest.circuit])
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (names_nodupG Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT hn1 hw1 hlab
      hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr
      stepHint entryHint stepPad entryPad exitPad p V balance)

local notation "ENG" bb:max => ensembleRG Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV
  bf hT hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA
  hi hRVg hRVr stepHint entryHint stepPad entryPad exitPad p V bb (nP := nP) (nO := nO)

/-- **K2-CT2 (1): the rounds chunk establishes the guard relation.** At every balance check, each
public tuple meets `ChunkSpecR` at `gRel` for chunk `i` (`cuts.pos i = 0`): every record behind
`digIn` goes, by position 0, to an opened state behind `digOut` whose log is empty and whose
guard `GdR` holds (the passing rounds row) — or a BLAKE2b collision. -/
theorem rounds_chunkSpec_guard :
    (ENG balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR gR cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  (KG).soundness _ rfl (by
    intro c hc _ _
    have hc' : c ∈ (KG).vm.tables ++ (B).tables := hc
    rw [tables_eqG] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

theorem ensembleRG_indep (b b' : Balance (F P)) : (ENG b).ensemble = (ENG b').ensemble := rfl

/-- The rounds chunk's guard entry, on the ensemble built for any balance. -/
theorem rounds_chunkSoundG (b : Balance (F P)) : ∀ balance' : Balance (F P),
    (ENG b).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR gR cuts sb (fun _ _ => True) (fun _ _ => True) i) := by
  intro balance'
  rw [ensembleRG_indep Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT hn1 hw1
    hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr
    stepHint entryHint stepPad entryPad exitPad p V b balance']
  exact rounds_chunkSpec_guard Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT
    hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi
    hRVg hRVr stepHint entryHint stepPad entryPad exitPad p V balance'

end RoundsEns

/-! ## Position chunks at the guard relation

`K2Chunk.kind`/`K2Chunk.ensemble`'s circuits; the step duty is `stepOK_guard`. -/

section Positions

open FlashVerify.Lane.Head
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg Kind)
open FlashVerify.Pilot.ChunkVmEx (ver_guar ver_req tables_guar tables_req std_entry_guar std_exit_guar)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {S Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m : ℕ}
  (p : LeafParams)
  (encS' : S → ByteArray) (encO' : S × List Fmt.RoundView → ByteArray) (fr' : S → ByteArray)
  (V : S → ProvableVector (fields 32) 3 (F P)) (Gd : S → List Fmt.RoundView → Prop)
  (hfr : ∀ s, fr' s = (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) 3)).handle stateHashI (V s))
  (hS' : Binds stateHashI encS') (hO' : Binds stateHashI encO')
  {nP nO N : ℕ} (Start Finish : PubIn nP nO (F P) → Cut (F P) → Prop)
  (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (n : ℕ) (pl : K2Chunk.Place cuts m n i)
  (lhHint : Var (Msg Cut) (F P) → p.Own (Cell (F P)))
  (sPad : StepIn Cut (SH 319 3 p.Own) (F P))
  (balance : Balance (F P))

/-- The position kind at the guard relation. -/
def kindPG : Kind nP nO (guardRel p encS' encO' fr' V Gd hS' hO') cuts K2Chunk.sb Start Finish i
    Cut (GuardRel p encS' encO' fr' V Gd) 1 n "k2a" :=
  ChunkVm.Std.kind (R := guardRel p encS' encO' fr' V Gd hS' hO') (G := K2Chunk.gc) (cuts := cuts)
    (sb := K2Chunk.sb) (Start := Start) (Finish := Finish) (i := i) K2Chunk.hsb rfl
    (fun h0 => absurd h0 (K2Chunk.place_notFirst pl)) (fun hl => absurd hl (K2Chunk.place_notLast rfl pl))
    1 n "k2a" pl.hP pl.hlen
    (K2ChunkStep.step 319 3 p.Own (K2Chunk.gl 319 (by decide)) (K2Chunk.gr 3 (by decide)) p.gadget)
    (fun _ _ => trivial)
    (stepOK_guard p encS' encO' fr' V Gd hfr cuts i n pl.hin pl.hout
      (K2Chunk.gl 319 (by decide)) (K2Chunk.gr 3 (by decide)))
    (fun ch hc => by
      rcases List.mem_append.mp hc with hc | hc
      · rcases K2Chunk.step_guar 319 3 p.Own _ _ _ ch hc with hc | hc | hc
        · exact K2Chunk.chan_name (K2Chunk.gChans _ _ _ hc)
        · exact K2Chunk.chan_name (K2Chunk.gChans _ _ _ hc)
        · rcases K2Chunk.leaf_guar p ch hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [slotChannelOf, forestChannelP, Narrow.fChannel, Narrow.xChannel, Narrow.gChannel,
              byteXor, bytes, Channel.toRaw, Lookup.channel]
      · change ch ∈ [] ++ [] ++ p.gadget.circuit.channelsWithRequirements at hc
        rw [K2Chunk.leaf_req] at hc
        simp at hc)
    (K2Chunk.hash_fresh K2Chunk.gc (fun _ h => K2Chunk.gChans _ _ _ h) rfl)
    (K2Chunk.stepHint 319 3 p.Own lhHint) K2Chunk.entryHint sPad K2Chunk.entryPad K2Chunk.exitPad

local notation "KP" => kindPG p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl lhHint sPad

theorem freshPG : (KP).vm.channel.name ∉ (K2Chunk.gridBase (ChunkPub nP nO) balance).channels.map (·.name) := by
  rw [K2Chunk.gridBase_channels, ChipBase.base_channels]
  simp [Kind.vm, ChunkVm.chain, slotChannelOf, forestChannelP, Slice.vertexChannel, bytes, byteXor,
    Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel, Narrow.gChannel]

theorem notFinPG : (KP).vm.channel.toRaw ∉ (K2Chunk.gridBase (ChunkPub nP nO) balance).finished :=
  fun h => freshPG p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance
    (List.mem_map.mpr ⟨_, (K2Chunk.gridBase (ChunkPub nP nO) balance).finished_subset h, rfl⟩)

theorem tables_eqPG : (KP).vm.tables ++ (K2Chunk.gridBase (ChunkPub nP nO) balance).tables =
    [(KP).entryC, (KP).stepC, (KP).exitC,
      gridCompT 22 3 20 pow22 three_lt_P (by decide), Slice.vertexComponent,
      Narrow.fComponent, Narrow.xComponent, Narrow.gComponent, byteXor.component, bytes.component] := rfl

/-- The position ensemble at the guard relation: `K2Chunk.ensemble`'s tables, channels and
verifier. -/
def ensemblePG : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (K2Chunk.gridBase (ChunkPub nP nO) balance).addVm (KP).vm
    (freshPG p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance)
    (by
      have hf : ∀ ch, (ch = bytes.channel.toRaw ∨ ch = Narrow.xChannel.toRaw ∨ ch = Narrow.fChannel.toRaw) →
          ch ∈ (K2Chunk.gridBase (ChunkPub nP nO) balance).finished := by
        intro ch hc
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ChunkVmEx.gFin nP nO balance hc))
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hf _ (K2Chunk.gChans Cut _ _ (std_entry_guar _ _ ch h)))
        · rcases K2Chunk.step_guar 319 3 p.Own _ _ _ ch h with h | h | h
          · exact List.mem_cons_of_mem _ (hf _ (K2Chunk.gChans (LogIn 319) _ _ h))
          · exact List.mem_cons_of_mem _ (hf _ (K2Chunk.gChans (ProvableVector (fields 32) 3) _ _ h))
          · apply List.mem_cons_of_mem
            rw [K2Chunk.gridBase_finished, ChipBase.base_finished]
            rcases K2Chunk.leaf_guar p ch h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · exact List.mem_cons_of_mem _ (hf _ (K2Chunk.gChans Cut _ _ (std_exit_guar _ _ ch h))))
    (by
      have key : ∀ ch, ch = (KP).vm.channel.toRaw →
          ch ∈ (KP).vm.channel.toRaw :: (K2Chunk.gridBase (ChunkPub nP nO) balance).channels ∧
          ch ∉ (K2Chunk.gridBase (ChunkPub nP nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFinPG p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl
          lhHint sPad balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
      · change ch ∈ [] ++ [] ++ p.gadget.circuit.channelsWithRequirements at h
        rw [K2Chunk.leaf_req] at h
        simp at h
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eqPG]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, ChunkVm.entryComp, ChunkVm.stepComp, ChunkVm.exitComp,
        ChunkVm.entryRow, ChunkVm.stepRow, ChunkVm.exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        bytes, byteXor, circuit_norm, gridCompT, rowC, Slice.vertexComponent, Slice.row])

/-- **K2-CT2 (2)–(3): position chunks keep the guard relation** (forward clause; leaf and forest
facts from circuit checks, the guard carried unchanged). -/
theorem chunkSpecPG :
    (ensemblePG p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR (guardRel p encS' encO' fr' V Gd hS' hO') cuts K2Chunk.sb Start Finish i) :=
  (KP).soundness
    (ensemblePG p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance) rfl
    (by
      intro c hc _ _
      change c ∈ (KP).vm.tables ++ (K2Chunk.gridBase (ChunkPub nP nO) balance).tables at hc
      rw [tables_eqPG] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

/-- **Balance independence** (ruling 172), the position ensemble at the guard relation. -/
theorem ensemblePG_indep (b b' : Balance (F P)) :
    (ensemblePG p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl lhHint sPad b).ensemble = (ensemblePG p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl lhHint sPad b').ensemble := rfl

/-- `chunkSpecPG` for the ensemble built at any balance, checked at any balance. -/
theorem chunkSpecPG_all (b : Balance (F P)) : ∀ balance' : Balance (F P),
    (ensemblePG p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl lhHint sPad b).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (guardRel p encS' encO' fr' V Gd hS' hO') cuts K2Chunk.sb Start Finish i) := by
  intro balance'
  rw [ensemblePG_indep p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl lhHint sPad b balance']
  exact chunkSpecPG p encS' encO' fr' V Gd hfr hS' hO' Start Finish cuts i n pl lhHint sPad balance'

end Positions

/-! ## What the guard gives the close (K2-CT2 (4))

Each fact below is read off the carried relation at `opened s rs acc`: the guard `GdR` (the
rounds row's checks) or the leaf log. The record's own cells (`bf.cells s` at `iR`/`iS`/`iG`) are
named as cells; `K2RecordSplit.cell_iRK`/`cell_iSK`/`cell_iGK` turn them into the record's fields. -/

section Facts

variable (Pl : Send.SendPlan) (nr Lr : ℕ) (iR iS iG : Fin Lr) (grp eR : ℕ) (T iF : ℕ)
  (lab r0 nR : ℕ) (e1 e2 : Fmt.Entry) (w1 K1 w2 K2 : ℕ) (he1 : e1.drawE = Pl.sd)
  {S : Type} (bf : RecForm stateHashI S)

/-- **The guard's facts** (`K2ChunkRounds.guards` at the guard's row): the rounds are two,
S4 (the settled cell is 1), G35 (the group cell is `grp`), S5 (`need ≤ |rL.vals|`), and for the
sending at any state `dd` with the record's roots and any plan facts `PlanSend`: upstream's
`Send.Spec` on `rS rL` with the row's draws and answers, its roots after are the record's plus
`eR` (S6) and plus the trees laid (`Side.pre.send/took_le/trees/roots_eq`'s source) — or a
BLAKE2b collision. -/
theorem guard_facts {s : S} {rs : List Fmt.RoundView}
    (h : GdR Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 bf s rs)
    (hgP : grp < P) (heR : eR < 2 ^ 32) (hnr : Pl.need + nr < 2 ^ 32) (hnp : e2.poss < 2 ^ 32) :
    (∃ rS rL, rs = [rS, rL] ∧ (bf.cells s).getD iS.val 0 = 1 ∧
      ((bf.cells s).getD iG.val 0).val = grp ∧ Pl.need ≤ rL.vals.length ∧
      ∃ drawn answers, ∀ {L : Type} (gp : Desc.Plain.GPar) (dd : Desc.Plain.DState L)
        (sent : Array OnBytes.OracleNotice),
        dd.roots = ((bf.cells s).getD iR.val 0).val → Pl.own = false →
        (pl : Send.PlanSend Pl gp dd sent) →
        ∃ d₂ : Desc.Plain.DState L, Nonempty (Send.Spec Desc.Plain.groundG gp false dd sent rS rL
          (pl.ids, drawn, answers, Pl.need, d₂)) ∧
          d₂.roots = ((bf.cells s).getD iR.val 0).val + eR ∧
          d₂.roots = ((bf.cells s).getD iR.val 0).val + Pl.trees) ∨ HashCollision := by
  obtain ⟨a, o, hT, hs, rfl⟩ := h
  rcases guards bf Pl nr e2.poss Lr iR iS iG grp eR T iF stateHashI_inStatement
      (inner Pl nr Lr nR e1 e2 a) o hT.2.2.2 s hs
      (fun s => ((bf.cells s).getD iR.val 0).val) (fun s => decide ((bf.cells s).getD iS.val 0 = 1))
      (fun s => ((bf.cells s).getD iG.val 0).val) (fun _ => rfl) (fun _ h => by simpa using h) (fun _ => rfl)
      hgP heR hnr hnp with ⟨rS, rL, e, -, hS, hG, hN, hsend⟩ | c
  · left
    exact ⟨rS, rL, e, of_decide_eq_true hS, hG, hN, _, _, hsend⟩
  · exact Or.inr c

/-- **G34 from the guard** (`hfit`'s range part): every position the LOC round drew lies below
`2 ^ logN`. -/
theorem guard_inRange (hE2 : e2.drawE = 0) (ht2 : e2.trits = 0) (hz2 : e2.drawNZ = 0)
    {s : S} {rs : List Fmt.RoundView}
    (h : GdR Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 bf s rs)
    (pK : First.K2.P2) (hL : pK.logN = e2.logN) : First.K2.inRange pK rs = true := by
  obtain ⟨a, o, hT, -, rfl⟩ := h
  exact g34 Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hE2 ht2 hz2 a o hT pK hL

/-- **The rounds are the transcript's** (from the guard): both round facts hold for the row's
cells, and the rounds are the seed round's and the LOC round's views. -/
theorem guard_tied (hp1 : e1.poss = 0) (ht1 : e1.trits = 0) (hE2 : e2.drawE = 0) (ht2 : e2.trits = 0)
    {s : S} {rs : List Fmt.RoundView}
    (h : GdR Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 bf s rs) :
    ∃ a : TI Pl nr Lr nR e1 e2 (F P),
      RoundOK .seeds w1 K1 (m1 Pl nr Lr lab r0 nR e1 e2 a) ∧
      RoundOK .positions w2 K2 (m2 Pl nr Lr lab r0 nR e1 e2 a) ∧
      rs = [⟨[], drawnOf a.h.d1⟩, ⟨ansItems a.h.msg2, drawnOf a.h.d2⟩] := by
  obtain ⟨a, o, hT, -, rfl⟩ := h
  obtain ⟨h1, h2, -, e⟩ := tied Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hp1 ht1 hE2 ht2 a o hT
  exact ⟨a, h1, h2, e⟩

end Facts

/-- The guard, read off the carried relation. -/
theorem guard_of_rel {S : Type} {p : LeafParams} {encS : S → ByteArray}
    {encO : S × List Fmt.RoundView → ByteArray} {fr : S → ByteArray}
    {V : S → ProvableVector (fields 32) 3 (F P)} {Gd : S → List Fmt.RoundView → Prop}
    {x : Cut (F P)} {s : S} {rs : List Fmt.RoundView} {acc : List (List (F P))}
    (h : GuardRel p encS encO fr V Gd x (.opened s rs acc)) :
    Gd s rs ∧ ∀ c ∈ acc, ColBound p (V s) c := ⟨h.2, h.1.2⟩

/-! ## At K2's record split -/

section K2

open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Enc.K2RecordSplit
open FlashVerify.Lane.Enc.K2RecordInst (pA plK2 e1A e2A nRA K1A K2A labA r0A rvg)
open FlashVerify.Lane.Enc.K2Record (RV rv_assume rv_req)
open FlashVerify.Lane.Enc.SwitchState (CanonD)
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Enc.K2Chunk (sb)
open Air.Flat (SoundVmEnsemble)
open Air.Flat.WitnessGeneration (Cell)

variable (d0Blob : Ledger.BlobFor CanonD) (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
  (ts : Fin 3 → ℕ)

/-- K2's guard: the tied rounds row at A0:1 on the split record. -/
abbrev GdK : S → List Fmt.RoundView → Prop :=
  GdR plK2 0 LrK iRK iSK iGK pA.grp 1 3 iFK labA r0A nRA e1A e2A 0 K1A 20 K2A rfl (k2Parts d0Blob tailOf ts).form

/-- **K2's carried relation**: `positionRel` (cut, leaf log) and the guard. -/
abbrev guardRelK (p : LeafParams) :=
  gRel plK2 0 LrK iRK iSK iGK pA.grp 1 3 iFK labA r0A nRA e1A e2A 0 K1A 20 K2A rfl
    (k2Parts d0Blob tailOf ts).form p (rootsK ts)

variable {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {lay : List Slot}
  (cuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (i : Fin N) (h0 : cuts.pos i.val = 0)
  (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1) (hi : i.val ≠ 0)
  (stepHint : Var (Msg Cut) (F P) → TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A (Cell (F P)))
  (entryHint : Var (Msg Cut) (F P) → E0 LrK (Cell (F P)))
  (stepPad : StepIn Cut (TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A) (F P))
  (entryPad : EnIn (E0 LrK) (F P)) (exitPad : ExIn Cut unit (F P))
  (p : LeafParams)

/-- The rounds chunk's ensemble at A0:1, K2's record split and the guard relation. -/
def roundsEnsembleGK (balance : Balance (F P)) : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  ensembleRG plK2 0 LrK iRK iSK iGK pA.grp 1 3 iFK labA r0A nRA e1A e2A 0 K1A 20 K2A
    rfl (by norm_num) (by norm_num) (RV LrK) (k2Parts d0Blob tailOf ts).form (by norm_num)
    (by norm_num) (Or.inl rfl) (by norm_num) rfl rfl (by decide) (by decide)
    (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩) (by decide) rfl rfl rfl (by decide) (by decide)
    h21K hL1K h22K hL2K cuts i h0 hlen (rv_assume LrK) hi (rvg LrK) (rv_req LrK) stepHint entryHint stepPad
    entryPad exitPad p (rootsK ts) balance

/-- **K2-CT2 (1) at K2: the rounds chunk establishes the guard relation** (forward clause). -/
theorem rounds_guard_soundnessK (balance : Balance (F P)) :
    (roundsEnsembleGK d0Blob tailOf ts cuts i h0 hlen hi stepHint entryHint stepPad entryPad exitPad p
      balance (nP := nP) (nO := nO)).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (guardRelK d0Blob tailOf ts p) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  rounds_chunkSpec_guard plK2 0 LrK iRK iSK iGK pA.grp 1 3 iFK labA r0A nRA e1A e2A 0 K1A 20 K2A
    rfl (by norm_num) (by norm_num) (RV LrK) (k2Parts d0Blob tailOf ts).form (by norm_num)
    (by norm_num) (Or.inl rfl) (by norm_num) rfl rfl (by decide) (by decide)
    (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩) (by decide) rfl rfl rfl (by decide) (by decide)
    h21K hL1K h22K hL2K cuts i h0 hlen (rv_assume LrK) hi (rvg LrK) (rv_req LrK) stepHint entryHint stepPad
    entryPad exitPad p (rootsK ts) balance

/-- The same at every balance implementation. -/
theorem rounds_chunkSoundGK (b : Balance (F P)) : ∀ balance' : Balance (F P),
    (roundsEnsembleGK d0Blob tailOf ts cuts i h0 hlen hi stepHint entryHint stepPad entryPad exitPad p
      b (nP := nP) (nO := nO)).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (guardRelK d0Blob tailOf ts p) cuts sb (fun _ _ => True) (fun _ _ => True) i) := by
  intro balance'
  have e : (roundsEnsembleGK d0Blob tailOf ts cuts i h0 hlen hi stepHint entryHint stepPad entryPad exitPad p
      b (nP := nP) (nO := nO)).ensemble = (roundsEnsembleGK d0Blob tailOf ts cuts i h0 hlen hi stepHint entryHint
      stepPad entryPad exitPad p balance' (nP := nP) (nO := nO)).ensemble := rfl
  rw [e]
  exact rounds_guard_soundnessK d0Blob tailOf ts cuts i h0 hlen hi stepHint entryHint stepPad entryPad exitPad p
    balance'

variable (pcuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (j : Fin N) (n : ℕ)
  (pl : K2Chunk.Place pcuts e2A.poss n j)
  (leafHint : Var (Msg Cut) (F P) → p.Own (Cell (F P)))
  (pad : StepIn Cut (SH 319 3 p.Own) (F P))

/-- The position ensemble at K2's split record and the guard relation (`positionEnsemble`'s
circuits). -/
def positionEnsembleGK (balance : Balance (F P)) : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  ensemblePG p (encS (k2Parts d0Blob tailOf ts).form)
    (encO (k2Parts d0Blob tailOf ts).form plK2.sd plK2.need 0 e2A.poss)
    (frS (k2Parts d0Blob tailOf ts).form 3 iFK) (rootsK ts) (GdK d0Blob tailOf ts) (frS_k2 d0Blob tailOf ts)
    (encS_binds (k2Parts d0Blob tailOf ts).form) (encO_binds (k2Parts d0Blob tailOf ts).form)
    (fun _ _ => True) (fun _ _ => True) pcuts j n pl leafHint pad balance

/-- **K2-CT2 (3) at K2: position chunks keep the guard relation** (forward clause). -/
theorem ensemble_soundnessGK (balance : Balance (F P)) :
    (positionEnsembleGK d0Blob tailOf ts p pcuts j n pl leafHint pad balance (nP := nP) (nO := nO)).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR (guardRelK d0Blob tailOf ts p) pcuts sb (fun _ _ => True) (fun _ _ => True) j) :=
  chunkSpecPG p (encS (k2Parts d0Blob tailOf ts).form)
    (encO (k2Parts d0Blob tailOf ts).form plK2.sd plK2.need 0 e2A.poss)
    (frS (k2Parts d0Blob tailOf ts).form 3 iFK) (rootsK ts) (GdK d0Blob tailOf ts) (frS_k2 d0Blob tailOf ts)
    (encS_binds (k2Parts d0Blob tailOf ts).form) (encO_binds (k2Parts d0Blob tailOf ts).form)
    (fun _ _ => True) (fun _ _ => True) pcuts j n pl leafHint pad balance

/-- The same at every balance implementation. -/
theorem chunkSoundGK (balance : Balance (F P)) : ∀ balance' : Balance (F P),
    (positionEnsembleGK d0Blob tailOf ts p pcuts j n pl leafHint pad balance (nP := nP) (nO := nO)).ensemble.Soundness
      balance' (fun _ _ => True)
      (ChunkSpecR (guardRelK d0Blob tailOf ts p) pcuts sb (fun _ _ => True) (fun _ _ => True) j) := by
  intro balance'
  have e : (positionEnsembleGK d0Blob tailOf ts p pcuts j n pl leafHint pad balance (nP := nP) (nO := nO)).ensemble =
      (positionEnsembleGK d0Blob tailOf ts p pcuts j n pl leafHint pad balance' (nP := nP) (nO := nO)).ensemble := rfl
  rw [e]
  exact ensemble_soundnessGK d0Blob tailOf ts p pcuts j n pl leafHint pad balance'

/-- **K2's guard facts at the opened state** (for the close): the rounds are two; S4: the settled
cell is 1 (`cell_iSK`: `optEnc s.rowsOwed = 1`); G35: the group cell is `pA.grp`
(`cell_iGK`); S5; the sending's `Send.Spec` at the record's roots cell (`cell_iRK`) with roots
after `+ 1` (S6); G34 for `pA`; and every logged column opens under `rootsK ts s` — or a
BLAKE2b collision. -/
theorem guardK_facts {x : Cut (F P)} {s : S} {rs : List Fmt.RoundView} {acc : List (List (F P))}
    (h : (guardRelK d0Blob tailOf ts p).Rel x (.opened s rs acc)) :
    (First.K2.inRange pA rs = true ∧ (∀ c ∈ acc, ColBound p (rootsK ts s) c) ∧
      ∃ rS rL, rs = [rS, rL] ∧ ((k2Parts d0Blob tailOf ts).cells s).getD iSK.val 0 = 1 ∧
      (((k2Parts d0Blob tailOf ts).cells s).getD iGK.val 0).val = pA.grp ∧
      plK2.need ≤ rL.vals.length ∧
      ∃ drawn answers, ∀ {L : Type} (gp : Desc.Plain.GPar) (dd : Desc.Plain.DState L)
        (sent : Array OnBytes.OracleNotice),
        dd.roots = (((k2Parts d0Blob tailOf ts).cells s).getD iRK.val 0).val → plK2.own = false →
        (pl : Send.PlanSend plK2 gp dd sent) →
        ∃ d₂ : Desc.Plain.DState L, Nonempty (Send.Spec Desc.Plain.groundG gp false dd sent rS rL
          (pl.ids, drawn, answers, plK2.need, d₂)) ∧
          d₂.roots = (((k2Parts d0Blob tailOf ts).cells s).getD iRK.val 0).val + 1 ∧
          d₂.roots = (((k2Parts d0Blob tailOf ts).cells s).getD iRK.val 0).val + plK2.trees) ∨
      HashCollision := by
  obtain ⟨hg, hb⟩ := guard_of_rel h
  have hr := guard_inRange plK2 0 LrK iRK iSK iGK pA.grp 1 3 iFK labA r0A nRA e1A e2A 0 K1A 20 K2A rfl
    (k2Parts d0Blob tailOf ts).form rfl rfl rfl hg pA rfl
  rcases guard_facts plK2 0 LrK iRK iSK iGK pA.grp 1 3 iFK labA r0A nRA e1A e2A 0 K1A 20 K2A rfl
    (k2Parts d0Blob tailOf ts).form hg (by decide) (by norm_num) (by norm_num) (by decide) with hf | c
  · exact Or.inl ⟨hr, hb, hf⟩
  · exact Or.inr c

end K2

end FlashVerify.Lane.Enc.K2ChunkGuard
