import FlashVerify.Lane.Enc.K2ChunkRounds
import FlashVerify.Lane.Enc.K1ChunkSend
import FlashVerify.Lane.Enc.Loc
import FlashVerify.Lane.Enc.K2Chunk

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 6: the rounds row tied to the transcript, G34

`stepT`: the rounds row of `K2ChunkRounds` behind two round-channel pulls, as K1-C does
(`K1ChunkStep`): the `SEND seed` round fact (kind `seeds`, counter `r0`, at the hint chain value
`rho`) and the `LOC` round fact (kind `positions`, counter `r0 + 1`, at the seed round's next
chain value). The round cells of the inner row are no longer free hint cells:
* the seeds are the seed round's drawn elements as canonical limb words (`ExtW`, K1-C's adapter);
* the LOC answers are the LOC message's words, three per answer;
* the positions are the LOC round's drawn positions.

* `tied`: at a passing row, the two round facts hold (`RoundOK`: FlashProve's `Chain.queryW` at
  `formatHash` and `Fmt.drawRound` of its blocks), and the rounds the inner row opens are exactly
  the two rounds' views (`roundViewOf`: the seed round sends only roots, the LOC round its answers).
* `g34`: every position the LOC round drew lies below `2 ^ logN` (`K2C/Kind.lean` `inRange`), from
  the LOC round fact (`Loc.drawRound_loc`): no row needed.
* `stepOKT`: `ChunkVm.StepOK` as for the inner row (`K2ChunkRounds.stepOK`).
-/

namespace FlashVerify.Lane.Enc.K2ChunkRoundsInst

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepOK)
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkRounds
open FlashVerify.Lane.Enc.Send (BetaC)
open FlashVerify.Lane.Enc.K1Chunk.Inst (ExtW ExtOK)
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)

/-! ## The answers in the LOC message -/

variable {need nr : ℕ}

/-- Answer `k` of the LOC message: its words `3k, 3k+1, 3k+2`. -/
def ansAt {α : Type} (ws : Vector (Word α) (3 * (need + nr))) (k : ℕ) (hk : k < need + nr) : BetaC α :=
  ⟨ws[3 * k], ws[3 * k + 1], ws[3 * k + 2]⟩

/-- The sending's answers (the first `need`). -/
def ansSV {α : Type} (ws : Vector (Word α) (3 * (need + nr))) : Vector (BetaC α) need :=
  Vector.ofFn fun k => ansAt ws k.val (by omega)

/-- The other answers. -/
def ansRV {α : Type} (ws : Vector (Word α) (3 * (need + nr))) : Vector (BetaC α) nr :=
  Vector.ofFn fun k => ansAt ws (need + k.val) (by omega)

/-- The LOC message's answers as a view's items. -/
def ansItems (ws : Vector (Word (F P)) (3 * (need + nr))) : List Fmt.ItemValue :=
  List.ofFn fun k : Fin (need + nr) =>
    .answer ((ws[3 * k.val]).toU, (ws[3 * k.val + 1]).toU, (ws[3 * k.val + 2]).toU)

theorem eval_ansSV (env : Environment (F P)) (ws : Var (ProvableVector Word (3 * (need + nr))) (F P)) :
    eval env (ansSV (need := need) (nr := nr) ws : Var (ProvableVector BetaC need) (F P)) =
      ansSV (eval env ws) := by
  apply Vector.ext; intro k hk
  simp only [← getElem_eval_vector, ansSV, ansAt, Vector.getElem_ofFn]
  simp only [circuit_norm, explicit_provable_type]
  refine ⟨?_, ?_, ?_⟩ <;> rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]

theorem eval_ansRV (env : Environment (F P)) (ws : Var (ProvableVector Word (3 * (need + nr))) (F P)) :
    eval env (ansRV (need := need) (nr := nr) ws : Var (ProvableVector BetaC nr) (F P)) =
      ansRV (eval env ws) := by
  apply Vector.ext; intro k hk
  simp only [← getElem_eval_vector, ansRV, ansAt, Vector.getElem_ofFn]
  simp only [circuit_norm, explicit_provable_type]
  refine ⟨?_, ?_, ?_⟩ <;> rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]

/-- The answers the inner row reads are the message's. -/
theorem ans_items (ws : Vector (Word (F P)) (3 * (need + nr))) :
    ((ansSV ws).toList ++ (ansRV ws).toList).map (fun b => Fmt.ItemValue.answer b.toE.triple) =
      ansItems ws := by
  apply List.ext_getElem (by simp [ansItems])
  intro k h1 h2
  have hk : k < need + nr := by simpa [ansItems] using h2
  simp only [List.getElem_map, ansItems, List.getElem_ofFn]
  by_cases hs : k < need
  · rw [List.getElem_append_left (by simpa using hs)]
    simp [ansSV, ansAt, Send.BetaC.toE, OnBytes.E.triple]
  · rw [List.getElem_append_right (by simpa using hs)]
    simp only [Vector.getElem_toList, Vector.length_toList, ansRV, ansAt, Vector.getElem_ofFn]
    have e : need + (k - need) = k := by omega
    simp [Send.BetaC.toE, OnBytes.E.triple, e]

/-! ## The row -/

/-- The seed round's drawn elements at the sending's count (`e1.drawE = Pl.sd`). -/
def seedsV {α : Type} {n m : ℕ} (h : n = m) (v : Vector α n) : Vector α m :=
  Vector.ofFn fun k : Fin m => v[k.val]'(by rw [h]; exact k.isLt)

/-- The row's own cells: the record, the roots after, both rounds' chain values, messages, nonces
and draws. -/
structure TH (Lr sdN nR nW : ℕ) (e1 e2 : Fmt.Entry) (F : Type) where
  rc : Vector F Lr
  r' : F
  sd : Vector (BetaC F) sdN
  rho : Vector (Word F) 4
  msg1 : Vector (Word F) nR
  nonce1 : Word F
  nx1 : Vector (Word F) 4
  d1 : DrawnCells e1 false F
  msg2 : Vector (Word F) nW
  nonce2 : Word F
  nx2 : Vector (Word F) 4
  d2 : DrawnCells e2 false F
deriving ProvableStruct

variable (Pl : Send.SendPlan) (nr Lr : ℕ) (iR iS iG : Fin Lr) (grp eR : ℕ) (T iF : ℕ)
  (lab r0 nR : ℕ) (e1 e2 : Fmt.Entry) (w1 K1 w2 K2 : ℕ) (he1 : e1.drawE = Pl.sd)
  {H : CutHashI} (G1 : CutDigest.Gadget H (fields Lr))
  (G2 : CutDigest.Gadget H (OpenIn Lr Pl.sd Pl.need nr e2.poss))
  (Gr : CutDigest.Gadget H (ProvableVector (fields 32) T))
  (hnr : Pl.need + nr < 2 ^ 32) (heR : eR < 2 ^ 32)

abbrev TI := KX Cut (TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2)

/-- The seed round's fact. -/
def m1 (a : TI Pl nr Lr nR e1 e2 (F P)) : RoundMsg nR e1 false (F P) :=
  ⟨(lab : F P), (r0 : F P), a.h.rho, a.h.msg1, a.h.nonce1, a.h.nx1, a.h.d1⟩

/-- The LOC round's fact (at the seed round's next chain value). -/
def m2 (a : TI Pl nr Lr nR e1 e2 (F P)) : RoundMsg (3 * (Pl.need + nr)) e2 false (F P) :=
  ⟨(lab : F P), ((r0 + 1 : ℕ) : F P), a.h.nx1, a.h.msg2, a.h.nonce2, a.h.nx2, a.h.d2⟩

/-- The inner row's input: the seeds' words, the answers from the LOC message, the positions from
the LOC draws. -/
def inner (a : TI Pl nr Lr nR e1 e2 (F P)) : RI Pl nr e2.poss Lr (F P) :=
  ⟨a.k, a.x, ⟨a.h.rc, ⟨a.h.sd, ansSV a.h.msg2, ansRV a.h.msg2, a.h.d2.poss⟩, a.h.r'⟩⟩

def stepTMain (a : Var (TI Pl nr Lr nR e1 e2) (F P)) : Circuit (F P) (Var Cut (F P)) := do
  (roundChannel nR e1 false .seeds w1 K1).pull
    ⟨Expression.const (lab : F P), Expression.const (r0 : F P), a.h.rho, a.h.msg1, a.h.nonce1,
      a.h.nx1, a.h.d1⟩
  (roundChannel (3 * (Pl.need + nr)) e2 false .positions w2 K2).pull
    ⟨Expression.const (lab : F P), Expression.const ((r0 + 1 : ℕ) : F P), a.h.nx1, a.h.msg2,
      a.h.nonce2, a.h.nx2, a.h.d2⟩
  let sd ← Circuit.map (seedsV he1 a.h.d1.elems) fun y => ExtW y
  assertEquals (M := ProvableVector BetaC Pl.sd) sd a.h.sd
  step Pl nr e2.poss Lr iR iS iG grp eR T iF G1 G2 Gr hnr heR
    ⟨a.k, a.x, ⟨a.h.rc, ⟨a.h.sd, ansSV a.h.msg2, ansRV a.h.msg2, a.h.d2.poss⟩, a.h.r'⟩⟩

instance stepTElaborated : ElaboratedCircuit (F P) (TI Pl nr Lr nR e1 e2) Cut
    (stepTMain Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR) := by
  elaborate_circuit

/-- **What the tied row says**: both round facts, the seed words read the seed round's drawn
elements (`ExtOK`), and the inner rounds row passes. -/
def SpecT (a : TI Pl nr Lr nR e1 e2 (F P)) (o : Cut (F P)) : Prop :=
  RoundOK .seeds w1 K1 (m1 Pl nr Lr lab r0 nR e1 e2 a) ∧
  RoundOK .positions w2 K2 (m2 Pl nr Lr lab r0 nR e1 e2 a) ∧
  (∀ i : Fin Pl.sd, ExtOK (seedsV he1 a.h.d1.elems)[i.val] a.h.sd[i.val]) ∧
    K2ChunkRounds.Spec Pl nr e2.poss Lr iR iS iG grp eR T iF (H := H) (inner Pl nr Lr nR e1 e2 a) o

set_option maxHeartbeats 4000000 in
theorem stepTSoundness :
    GeneralFormalCircuit.Soundness (Input := TI Pl nr Lr nR e1 e2) (Output := Cut) (F P)
      (stepTMain Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR)
      (fun _ _ => True) (fun a o _ => SpecT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1
        (H := H) a o) := by
  circuit_proof_start [stepTMain, SpecT, roundChannel, step, ExtW]
  obtain ⟨h1, h2, hx, heq, hs⟩ := h_holds
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hd1e, -, -, -⟩, hm2, -⟩ := h_input
  rw [eval_ansSV, eval_ansRV, hm2] at hs
  refine ⟨h1, h2, fun i => ?_, hs⟩
  have := hx i
  rw [← heq, ← hd1e]
  simp only [seedsV, Vector.getElem_ofFn, ← getElem_eval_vector, Vector.getElem_mapIdx] at this ⊢
  simp only [circuit_norm, explicit_provable_type] at this ⊢
  exact this

/-- What the honest prover gives: the seed words are the drawn elements' canonical limbs, and the
inner row's honest facts. -/
def ProverOkT (a : TI Pl nr Lr nR e1 e2 (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) :
    Prop :=
  RoundOK .seeds w1 K1 (m1 Pl nr Lr lab r0 nR e1 e2 a) ∧
  RoundOK .positions w2 K2 (m2 Pl nr Lr lab r0 nR e1 e2 a) ∧
  (∀ i : Fin Pl.sd, a.h.sd[i.val] = betaOf (extWordsOf (seedsV he1 a.h.d1.elems)[i.val])) ∧
  K2ChunkRounds.ProverOk Pl nr e2.poss Lr iR iS iG grp eR T iF G1 G2 Gr (inner Pl nr Lr nR e1 e2 a) data hint

set_option maxHeartbeats 4000000 in
theorem stepTCompleteness :
    GeneralFormalCircuit.Completeness (Input := TI Pl nr Lr nR e1 e2) (Output := Cut) (F P)
      (stepTMain Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR)
      (fun a d h => ProverOkT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr a d h) (fun _ _ _ => True) := by
  circuit_proof_start [stepTMain, ProverOkT, roundChannel, step, ExtW]
  obtain ⟨hr1, hr2, hsd, hin⟩ := h_assumptions
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hd1e, -, -, -⟩, hm2, -⟩ := h_input
  refine ⟨hr1, hr2, ?_, ?_⟩
  · apply Vector.ext; intro k hk
    obtain ⟨hbok, hext⟩ := (h_env.1 ⟨k, hk⟩).2
    have e := hext hbok
    rw [hsd ⟨k, hk⟩, ← hd1e]
    simp only [seedsV, Vector.getElem_ofFn, ← getElem_eval_vector, Vector.getElem_mapIdx] at e ⊢
    simp only [circuit_norm, explicit_provable_type] at e ⊢
    rw [e]
    exact (betaOf_toE _ hbok).symm
  · rw [eval_ansSV, eval_ansRV, hm2]
    exact hin

/-! ## The rounds are the transcript's -/

/-- The drawn cells of a round with no elements and no trits (and no seal): its positions. -/
theorem drawnOf_loc {e : Fmt.Entry} (d : DrawnCells e false (F P)) (hE : e.drawE = 0)
    (ht : e.trits = 0) : drawnOf d = ⟨[], d.poss.toList.map posOf, [], none⟩ := by
  have h1 : d.elems.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hE])
  have h3 : d.trits.toList = [] := List.eq_nil_of_length_eq_zero (by simp [ht])
  have h4 : d.digest.toList = [] := List.eq_nil_of_length_eq_zero (by simp [sealCount])
  unfold drawnOf
  rw [h1, h3, h4]
  rfl

/-- **The rounds the row opens are the transcript's** (given the two round facts): the seed
round's view (no item: its message is roots) and the LOC round's view (its answers). -/
theorem tied (hp1 : e1.poss = 0) (ht1 : e1.trits = 0) (hE2 : e2.drawE = 0) (ht2 : e2.trits = 0)
    (a : TI Pl nr Lr nR e1 e2 (F P)) (o : Cut (F P))
    (h : SpecT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 (H := H) a o) :
    RoundOK .seeds w1 K1 (m1 Pl nr Lr lab r0 nR e1 e2 a) ∧
    RoundOK .positions w2 K2 (m2 Pl nr Lr lab r0 nR e1 e2 a) ∧
    K2ChunkRounds.Spec Pl nr e2.poss Lr iR iS iG grp eR T iF (H := H) (inner Pl nr Lr nR e1 e2 a) o ∧
      roundsOf (inner Pl nr Lr nR e1 e2 a).h.q =
        [⟨[], drawnOf a.h.d1⟩, ⟨ansItems a.h.msg2, drawnOf a.h.d2⟩] := by
  obtain ⟨h1, h2, hx, hs⟩ := h
  refine ⟨h1, h2, hs, ?_⟩
  have hok : ∀ i : Fin Pl.sd, (a.h.sd[i.val]).Ok := hs.2.2.1.2.1.1
  rw [K1Chunk.drawnOf_plain _ hp1 ht1, drawnOf_loc _ hE2 ht2]
  have hs1 : a.h.sd.toList.map (·.toE.triple) = a.h.d1.elems.toList.map extWordsOf := by
    apply List.ext_getElem (by simp [he1])
    intro k k1 k2
    have hk : k < Pl.sd := by simpa using k1
    simp only [List.getElem_map, Vector.getElem_toList]
    have := hx ⟨k, hk⟩ (hok ⟨k, hk⟩)
    simp only [seedsV, Vector.getElem_ofFn] at this
    exact this.symm
  have hs2 := ans_items a.h.msg2
  simp only [roundsOf, inner, hs1, hs2]
  try rfl

/-- **G34** for chunk A's rounds: every position the LOC round drew lies below `2 ^ logN`
(`K2C/Kind.lean` `inRange`, at `p.logN = e2.logN`), from the LOC round fact. -/
theorem g34 (hE2 : e2.drawE = 0) (ht2 : e2.trits = 0) (hz2 : e2.drawNZ = 0)
    (a : TI Pl nr Lr nR e1 e2 (F P)) (o : Cut (F P))
    (h : SpecT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 (H := H) a o)
    (p : First.K2.P2) (hL : p.logN = e2.logN) :
    First.K2.inRange p (roundsOf (inner Pl nr Lr nR e1 e2 a).h.q) = true := by
  obtain ⟨-, ⟨blocks, -, hd⟩, -, -⟩ := h
  rw [Loc.drawRound_loc e2 _ ht2 hE2 hz2, drawnOf_loc _ hE2 ht2] at hd
  have hp : a.h.d2.poss.toList.map posOf =
      List.ofFn (n := e2.poss) fun j => ((Fmt.rowOf blocks) j).toNat % 2 ^ e2.logN := by
    have := congrArg Fmt.Drawn.poss hd
    simpa using this
  simp only [First.K2.inRange, roundsOf, inner, List.drop_succ_cons, List.drop_zero, List.all_cons,
    List.all_nil, Bool.and_true, List.all_eq_true, decide_eq_true_eq]
  intro x hxm
  have hx : x ∈ a.h.d2.poss.toList.map posOf := hxm
  rw [hp, List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  rw [hL]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- **The tied row's duty** (`ChunkVm.StepOK`), as the inner row's. -/
theorem stepOKT {S : Type} (bf : RecForm H S) (hH : H.InStatement) {Cl : Type} {ft : ℕ}
    {b : Block S Cl} {lay : List Slot} {m N : ℕ}
    (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (h0 : cuts.pos i.val = 0) :
    ∀ a o (_ : ProverData (F P)),
      SpecT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 (H := H) a o →
      StepOK cuts i (Rel H (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF)) 1 1 a.k.val a.x o := by
  rintro a o d ⟨-, -, -, hs⟩
  exact K2ChunkRounds.stepOK bf Pl nr e2.poss Lr iR iS iG grp eR T iF hH cuts i h0
    (inner Pl nr Lr nR e1 e2 a) o d hs

/-- **The tied rounds row.** -/
def stepT : GeneralFormalCircuit (F P) (TI Pl nr Lr nR e1 e2) Cut where
  main := stepTMain Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR
  elaborated := stepTElaborated Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR
  Spec a o _ := SpecT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 (H := H) a o
  ProverAssumptions a d h := ProverOkT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr a d h
  channelsWithRequirements := G1.circuit.channelsWithRequirements ++ G2.circuit.channelsWithRequirements ++
    Gr.circuit.channelsWithRequirements
  soundness := stepTSoundness Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR
  completeness := stepTCompleteness Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR

/-- The tied row's guarantees: the two round channels and the inner row's (the hash gadgets'). -/
theorem stepT_guar (ch : RawChannel (F P))
    (h : ch ∈ (stepT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR).channelsWithGuarantees) :
    ch = (roundChannel nR e1 false .seeds w1 K1).toRaw ∨
      ch = (roundChannel (3 * (Pl.need + nr)) e2 false .positions w2 K2).toRaw ∨
      ch ∈ G1.circuit.channelsWithGuarantees ∨ ch ∈ G2.circuit.channelsWithGuarantees ∨
      ch ∈ Gr.circuit.channelsWithGuarantees := by
  revert h
  simp only [stepT, stepTElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil] at h
  aesop

theorem stepT_req :
    (stepT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR).channelsWithRequirements =
      G1.circuit.channelsWithRequirements ++ G2.circuit.channelsWithRequirements ++
        Gr.circuit.channelsWithRequirements := rfl

/-! ## The kind: an entry that opens the record, the tied row, the standard exit

The entry holds the record's cells, checks them with the layout's validity row `RV` (canonical
cells), hashes them with `G1` and checks the digest is the cut's record handle, at stage 0. The kind
is stated for chunks after the run's first (`hi : i.val ≠ 0`, lead 4.7): it proves `ChunkSpecR`'s
forward clause, and the start clause is vacuous (`startOK_after_first`); so the record's blob handles
need no preimage (formerly `entryOK0` with `hRV`). -/

open FlashVerify.Pilot.ChunkVm (Kind EOut XH StepIn EnIn ExIn Msg EntryOK name_ok)
open FlashVerify.Lane.Enc.K2Chunk (sb hsb)
open Air.Flat.WitnessGeneration (Cell)

/-- The entry's own cells: the first cut cells and the record's cells. -/
structure E0 (Lr : ℕ) (F : Type) where
  x : Cut F
  rc : Vector F Lr
deriving ProvableStruct

variable (RV : FormalAssertion (F P) (fields Lr)) (Gc : CutDigest.Gadget H Cut)

def entryMain (a : Var (E0 Lr) (F P)) : Circuit (F P) (Var (EOut Cut) (F P)) := do
  RV a.rc
  assertZero a.x.tag
  let d1 ← G1.circuit a.rc
  assertEquals (M := fields 32) d1 a.x.recH
  let d ← Gc.circuit a.x
  return ⟨d, a.x⟩

instance entryElaborated : ElaboratedCircuit (F P) (E0 Lr) (EOut Cut) (entryMain Lr G1 RV Gc) := by
  elaborate_circuit

/-- What the entry says. -/
def EntrySpec (a : E0 Lr (F P)) (o : EOut Cut (F P)) (data : ProverData (F P)) : Prop :=
  RV.Spec a.rc ∧ a.x.tag = 0 ∧
    digestOf a.x.recH = (Ledger.BlobFor.ofProvable (fields Lr)).handle H a.rc ∧
    Gc.circuit.Spec a.x o.d data ∧ o.x = a.x

/-- The honest entry. -/
def EntryHonest (a : E0 Lr (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  RV.Assumptions a.rc ∧ RV.Spec a.rc ∧ a.x.tag = 0 ∧ G1.circuit.ProverAssumptions a.rc data hint ∧
    (∀ o, G1.circuit.ProverSpec a.rc o hint → o = a.x.recH) ∧ Gc.circuit.ProverAssumptions a.x data hint

theorem entrySoundness (hRVA : ∀ r, RV.Assumptions r) :
    GeneralFormalCircuit.Soundness (Input := E0 Lr) (Output := EOut Cut) (F P)
      (entryMain Lr G1 RV Gc) (fun _ _ => True) (fun a o d => EntrySpec Lr RV Gc (H := H) a o d) := by
  circuit_proof_start [entryMain, EntrySpec]
  obtain ⟨hrv, ht, hg1, heq, hgc⟩ := h_holds
  exact ⟨⟨hrv (hRVA _), ht, by rw [← heq]; exact G1.sound _ _ _ (hg1 (G1.assume _ _)),
    hgc (Gc.assume _ _)⟩, Or.inr (hRVA _), Or.inr (G1.assume _ _), Or.inr (Gc.assume _ _)⟩

theorem entryCompleteness :
    GeneralFormalCircuit.Completeness (Input := E0 Lr) (Output := EOut Cut) (F P)
      (entryMain Lr G1 RV Gc) (fun a d h => EntryHonest Lr G1 RV Gc a d h)
      (fun a o h => Gc.circuit.ProverSpec a.x o.d h ∧ o.x = a.x) := by
  circuit_proof_start [entryMain, EntryHonest]
  obtain ⟨hra, hrs, ht, ha1, hp1, hac⟩ := h_assumptions
  exact ⟨⟨⟨hra, hrs⟩, ht, ha1, hp1 _ (h_env.1 ha1).2, hac⟩, (h_env.2 hac).2⟩

/-- **The rounds chunk's entry**: the record's validity, stage 0, the record handle, the cut digest. -/
def entry (hRVA : ∀ r, RV.Assumptions r) : GeneralFormalCircuit (F P) (E0 Lr) (EOut Cut) where
  main := entryMain Lr G1 RV Gc
  elaborated := entryElaborated Lr G1 RV Gc
  Spec a o d := EntrySpec Lr RV Gc (H := H) a o d
  ProverAssumptions a d h := EntryHonest Lr G1 RV Gc a d h
  ProverSpec a o h := Gc.circuit.ProverSpec a.x o.d h ∧ o.x = a.x
  channelsWithRequirements := RV.channelsWithRequirements ++ G1.circuit.channelsWithRequirements ++
    Gc.circuit.channelsWithRequirements
  soundness := entrySoundness Lr G1 RV Gc hRVA
  completeness := entryCompleteness Lr G1 RV Gc

variable {S : Type} (bf : RecForm H S) (hH : H.InStatement)

/-- The rounds chunk's state relation (`K2ChunkCells.rel` at the record's and the opened state's
one-to-one forms). -/
abbrev relR : StateRelR (St S) :=
  K2ChunkCells.rel H (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF) hH (encS_binds bf) (encO_binds bf)

/-- **No start clause after the run's first chunk** (lead, 4.7: only the run's first chunk, the
front, proves `ChunkSpecR`'s `i = 0` clause; every kind is stated for chunks after it). -/
theorem startOK_after_first {nP nO N : ℕ} {Q : SeqSpec} (R : StateRelR Q.σ) {L : ℕ} (sb : StateBytes R.Cells L)
    (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N) (hi : i.val ≠ 0)
    (pub : PubIn nP nO (F P)) (din : Digest32 (F P)) :
    FlashVerify.Pilot.ChunkVm.StartOK R sb Start i pub din :=
  fun h => absurd h hi

include hH in
/-- **The entry's duty, forward clause** (chunks after the run's first, `hi`): every state behind
the input digest is one the entry's cut cells stand for (or a collision); the start clause is
vacuous (`startOK_after_first`). No preimage of the record's blob handles is needed. -/
theorem entryOKF {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m : ℕ}
    (_cuts : Cuts (seq ft b lay m) N) (i : Fin N) (hHs : H.hash = stateHash) (hi : i.val ≠ 0) :
    ∀ a o (d : ProverData (F P)), EntrySpec Lr RV Gc (H := H) a o d →
      EntryOK (Q := seq ft b lay m) (K2ChunkCells.rel H (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF) hH (encS_binds bf) (encO_binds bf)) sb (fun _ _ => True) i (Rel H (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF))
        (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x := by
  rintro a ⟨od, ox⟩ d ⟨-, -, -, hgc, hx⟩
  simp only at hgc hx ⊢
  subst hx
  have hd : digestOf od = stateHash (sb.enc a.x) := by
    rw [Gc.sound _ _ _ hgc, hsb, Ledger.BlobFor.handle, hHs]
    rfl
  refine ⟨fun y s hy hr => ?_, fun h => absurd h hi⟩
  rcases eq_or_collision sb (hd.symm.trans hy) with rfl | hc
  · exact Or.inl hr
  · exact Or.inr hc

theorem p3 : 1 + 2 < P := by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num

/-- **The rounds chunk kind** (any hash `H` with `H.hash = stateHash` for the cut digest, any cap):
chunk `i` with `cuts.pos i = 0` (chunk 0 of `capCuts`, `place_cap0`), one row of one position, the
record-opening entry, the tied rounds row, the standard exit. -/
def kindR {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m : ℕ}
    (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (h0 : cuts.pos i.val = 0)
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1) (hHs : H.hash = stateHash)
    (hRVA : ∀ r, RV.Assumptions r) (hi : i.val ≠ 0)
    (name : String)
    (hsN : ∀ ch ∈ (stepT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR).channelsWithGuarantees ++
      (stepT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR).channelsWithRequirements,
      ch.name ≠ name)
    (heN : ∀ ch ∈ (entry Lr G1 RV Gc hRVA).channelsWithGuarantees ++ (entry Lr G1 RV Gc hRVA).channelsWithRequirements,
      ch.name ≠ name)
    (hGc : ∀ ch ∈ Gc.circuit.channelsWithGuarantees ++ Gc.circuit.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg Cut) (F P) → TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2 (Cell (F P)))
    (entryHint : Var (Msg Cut) (F P) → E0 Lr (Cell (F P)))
    (stepPad : StepIn Cut (TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2) (F P))
    (entryPad : EnIn (E0 Lr) (F P)) (exitPad : ExIn Cut unit (F P)) :
    Kind nP nO (K2ChunkCells.rel H (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF) hH (encS_binds bf) (encO_binds bf)) cuts sb (fun _ _ => True) (fun _ _ => True) i Cut
      (Rel H (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF)) 1 1 name where
  H := TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2
  HE := E0 Lr
  HX := unit
  step := stepT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 G1 G2 Gr hnr heR
  entry := entry Lr G1 RV Gc hRVA
  exit := ChunkVm.Std.exit (Q := seq ft b lay m) (K2ChunkCells.rel H (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF) hH (encS_binds bf) (encO_binds bf)) Gc
  hP := p3
  hlen := hlen
  stepA _ _ := trivial
  stepS := stepOKT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 bf hH cuts i h0
  stepN := name_ok _ name hsN
  entryA _ _ := trivial
  entryS := entryOKF Pl nr Lr T iF e2 RV Gc bf hH cuts i hHs hi
  entryN := name_ok _ name heN
  exitA _ _ := trivial
  exitS := ChunkVm.Std.exitOK (Q := seq ft b lay m) (K2ChunkCells.rel H (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF) hH (encS_binds bf) (encO_binds bf)) Gc sb hsb hHs (fun _ _ => True) i
    (fun _ _ _ => trivial)
  exitN := by
    refine name_ok _ name ?_
    intro ch hch
    rcases List.mem_append.mp hch with h | h
    · exact hGc ch (List.mem_append_left _
        (FlashVerify.Pilot.ChunkVmEx.std_exit_guar (Q := seq ft b lay m) (K2ChunkCells.rel H (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF) hH (encS_binds bf) (encO_binds bf)) Gc ch h))
    · exact hGc ch (List.mem_append_right _ h)
  stepHint := stepHint
  entryHint := entryHint
  exitHint _ := ()
  stepPad := stepPad
  entryPad := entryPad
  exitPad := exitPad

/-- The entry's guarantees: the validity gadget's and the two hash gadgets'. -/
theorem entry_guar (hRVA : ∀ r, RV.Assumptions r) (ch : RawChannel (F P))
    (h : ch ∈ (entry Lr G1 RV Gc hRVA).channelsWithGuarantees) :
    ch ∈ RV.channelsWithGuarantees ∨ ch ∈ G1.circuit.channelsWithGuarantees ∨
      ch ∈ Gc.circuit.channelsWithGuarantees := by
  revert h
  simp only [entry, entryElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil] at h
  aesop

/-! ## Today's hash (BLAKE2b, `stateHashI`) -/

theorem round_ne (s : String) : "round:" ++ s ≠ "k2a" := by
  intro h
  have h2 := congrArg (fun t : String => t.toList.head?) h
  simp only [String.toList_append] at h2
  have h3 : "round:".toList = ['r', 'o', 'u', 'n', 'd', ':'] := rfl
  have h4 : "k2a".toList = ['k', '2', 'a'] := rfl
  rw [h3, h4] at h2
  simp at h2

/-- The BLAKE2b gadgets' channels are not the chain `k2a` (its own ensemble: the name only has to differ from the chips'). -/
theorem blake_names (M : TypeMap) [ProvableType M] [NeZero (ProvableType.size M)]
    (h2 : 2 ≤ ProvableType.size M) (hL : 8 * (ProvableType.size M + 2) < 2 ^ 64) :
    ∀ ch ∈ (CutDigest.blake2b M h2 hL).circuit.channelsWithGuarantees ++
      (CutDigest.blake2b M h2 hL).circuit.channelsWithRequirements, ch.name ≠ "k2a" := by
  intro ch hch
  rcases List.mem_append.mp hch with h | h
  · exact K2Chunk.chan_name (K2Chunk.gChans _ _ _ h)
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

/-- **The rounds chunk kind at today's hash** (`stateHashI`, BLAKE2b for the record digest `G1`,
the opened handle `G2` and the cut digest `K2Chunk.gc`), chain `k2a` (its own ensemble: the name only has to differ from the chips'). The record's cell count
`Lr` and the round shapes are the plan's; `RV` is the carried-state layout's; `hi`: not the run's
first chunk. -/
def kindRB {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m : ℕ}
    (bf : RecForm stateHashI S) [NeZero T] (hT : T < 2 ^ 50)
    [NeZero (ProvableType.size (fields Lr))]
    [NeZero (ProvableType.size (OpenIn Lr Pl.sd Pl.need nr e2.poss))]
    (h21 : 2 ≤ ProvableType.size (fields Lr)) (hL1 : 8 * (ProvableType.size (fields Lr) + 2) < 2 ^ 64)
    (h22 : 2 ≤ ProvableType.size (OpenIn Lr Pl.sd Pl.need nr e2.poss))
    (hL2 : 8 * (ProvableType.size (OpenIn Lr Pl.sd Pl.need nr e2.poss) + 2) < 2 ^ 64)
    (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (h0 : cuts.pos i.val = 0)
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
    (hRVA : ∀ r, RV.Assumptions r) (hi : i.val ≠ 0)
    (hRVn : ∀ ch ∈ RV.channelsWithGuarantees ++ RV.channelsWithRequirements, ch.name ≠ "k2a")
    (stepHint : Var (Msg Cut) (F P) → TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2 (Cell (F P)))
    (entryHint : Var (Msg Cut) (F P) → E0 Lr (Cell (F P)))
    (stepPad : StepIn Cut (TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2) (F P))
    (entryPad : EnIn (E0 Lr) (F P)) (exitPad : ExIn Cut unit (F P)) :
    Kind nP nO (K2ChunkCells.rel stateHashI (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF) stateHashI_inStatement
      (encS_binds bf) (encO_binds bf)) cuts sb (fun _ _ => True) (fun _ _ => True) i
      Cut (Rel stateHashI (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF)) 1 1 "k2a" :=
  kindR Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1
    (CutDigest.blake2b (fields Lr) h21 hL1) (CutDigest.blake2b _ h22 hL2) (K2Chunk.gr T hT) hnr heR RV K2Chunk.gc bf
    stateHashI_inStatement cuts i h0 hlen rfl hRVA hi "k2a"
    (fun ch hch => by
      rcases List.mem_append.mp hch with h | h
      · rcases stepT_guar Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 _ _ _ hnr heR ch h
          with rfl | rfl | h | h | h
        · exact round_ne _
        · exact round_ne _
        · exact blake_names _ h21 hL1 ch (List.mem_append_left _ h)
        · exact blake_names _ h22 hL2 ch (List.mem_append_left _ h)
        · exact blake_names _ _ _ ch (List.mem_append_left _ h)
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact blake_names _ h21 hL1 ch (List.mem_append_right _ h)
          · exact blake_names _ h22 hL2 ch (List.mem_append_right _ h)
        · exact blake_names _ _ _ ch (List.mem_append_right _ h))
    (fun ch hch => by
      rcases List.mem_append.mp hch with h | h
      · rcases entry_guar Lr _ RV K2Chunk.gc hRVA ch h with h | h | h
        · exact hRVn ch (List.mem_append_left _ h)
        · exact blake_names _ h21 hL1 ch (List.mem_append_left _ h)
        · exact blake_names Cut _ _ ch (List.mem_append_left _ h)
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact hRVn ch (List.mem_append_right _ h)
          · exact blake_names _ h21 hL1 ch (List.mem_append_right _ h)
        · exact blake_names Cut _ _ ch (List.mem_append_right _ h))
    (blake_names Cut _ _) stepHint entryHint stepPad entryPad exitPad

end FlashVerify.Lane.Enc.K2ChunkRoundsInst
