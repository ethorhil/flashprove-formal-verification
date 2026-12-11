import FlashVerify.Lane.Prox.K12Duty
import FlashVerify.Lane.Prox.K12ArmLift
import FlashVerify.Lane.Prox.K12ChunkViewSound

/-!
# K12-LIFT (duty side): `K12ArmLift` at chain 1 and balance-uniform chunk ensembles

* `k12ArmLift_of`: K12-DUTY's named premise `K12ArmLift` for `proof_1_2` at chain 1, from the
  seat shape `SeatShape` ((c), owner 4.4) alone (route (A): the guarded `seqGR` run supplies the
  leaves, `opensOK` and `wordsOK`; no `OpensTie`), with the local start `init` keeping the carry and
  the context, and the end `SeatDone` (Prox design, (c)); `k12ArmLift_seatInitR` at `seatInitR`.
  Re-typed onto the run stack (Gate C): static `K : Arm.BCfg`, context in the state.
* `chainPost_back`, `seat_of_back`: the stored back slot `FD.first.back[1]? = some (inside …).retype`
  gives both `hb` and `SeatShape`.
* `assembly_indep`: K12-C's assembled chunk ensemble is the same data for every balance when the
  base's ensemble is (the uniform chip base + K12 tables, as Layers' `base1`).
* `viewSound_uniform`: so the ensemble built at one balance `b0` has K12-C's forward soundness at
  every balance (`K12ChunkViewSound.chunkSoundR` at that balance's base).
* `hK_of_family`: the duty's `hK` premise for `ens i := ensB i b0`.

**The context law `Ctx` (ruling 252 Q2, sharpened by ruling 261).** Because the K12-C kind's type
mentions `Ctx`, `Ctx` is in effect a CIRCUIT-FAMILY parameter, and it is sound only as the STATIC
relation `Ctx := fun x R => x.ctx.Holds E R` (the `ArmCut.RunCtxH` handle read from the cells,
`E : ArmCut.CtxEnc` the public context encoding). That is the instantiation obligation. `hCtx`
(injectivity) alone does NOT exclude a law that pins one proof's `R` (e.g. `fun _ R => R = R₀` is
injective and is forbidden: `R` is per-proof). **Paid by `K12ChunkValueLaw.ctxLaw`** (exactly that
form; `K12ChunkValueLaw.Cells` now carries the handle, `RecCut.ctx`) with `hCtx :=
K12ChunkValueLaw.ctxLaw_inj` (from `RunCtxH.holds_inj`, given `E.H.InStatement`); instantiated in
`K12Duty.relERctx` and `K12ChunkSoundG.k12Duty₁_sound_ctx`. Still open, at the CIRCUIT layer: that
K12-C's cells really carry the chain's handle (the `KC` rows' (a) duty: the handle cells are copied
from the cut, so `ctxLaw` holds at every cut), and which `CtxEnc` is used (ArmCut's instantiation
obligation on main).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K12DutyEns

open FlashVerify.Contract FlashVerify.Contract.ChainSeq FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVmM
open Air.Flat
open VerifiableInference.Desc VerifiableInference.Desc.K12
open FlashVerify.Lane.Prox.K12ArmLift (SeatShape SeatDone seatShape_inside armLift seatInitR
  seatInitR_chain seatInitR_ctx)

/-! ## 1. The lift at chain 1 -/

section Lift

variable {Xi : Type} (FD : FileDescription Xi) (K : Arm.BCfg) (lab : ℕ)

/-- **`K12ArmLift` at chain 1** (premise of `K12Duty.k12Duty₁`), from the seat shape (c, 4.4)
alone: the guarded local run supplies the leaves, `opensOK` and `wordsOK` (route (A)); the local
start keeps the chain carry and the context. -/
theorem k12ArmLift_of (b : Block FD.S₁ FD.Cl) (enter : FD.S₁ → Except String T12)
    (leave : FD.S₁ → T12 → Except String FD.S₁) (hS : SeatShape .proof_1_2 0 b enter leave)
    (init : (FD.S₁ × ChainCarry) × Arm.RunCtx → K12ChunkSeq.State × Arm.RunCtx)
    (hinit : ∀ s, (init s).1.chain = s.1.2) (hinitR : ∀ s, (init s).2 = s.2) :
    K12Duty.K12ArmLift FD K lab b init (SeatDone enter leave init) :=
  armLift K lab 0 .proof_1_2 b enter leave hS init hinit hinitR

/-- **`K12ArmLift` at chain 1 with the stored local start** `seatInitR enter d`. -/
theorem k12ArmLift_seatInitR (b : Block FD.S₁ FD.Cl) (enter : FD.S₁ → Except String T12)
    (leave : FD.S₁ → T12 → Except String FD.S₁) (hS : SeatShape .proof_1_2 0 b enter leave)
    (d : T12) :
    K12Duty.K12ArmLift FD K lab b (seatInitR enter d) (SeatDone enter leave (seatInitR enter d)) :=
  k12ArmLift_of FD K lab b enter leave hS (seatInitR enter d) (seatInitR_chain enter d)
    (seatInitR_ctx enter d)

/-- A back block's place in `chainPost`. -/
theorem chainPost_back {S Cl : Type} (c : Chain S Cl) (m : ℕ) (b : Block S Cl)
    (h : c.back[m]? = some b) : (chainPost c)[m]? = some (bare b) := by
  have hl : m < (c.back.map bare).length := by
    simpa using (List.getElem?_eq_some_iff.mp h).1
  rw [chainPost, List.getElem?_append_left hl, List.getElem?_map, h]
  rfl

/-- **The stored seat at chain 1's back slot 1 gives `hb` and the seat shape.** -/
theorem seat_of_back (enter : FD.S₁ → Except String T12)
    (leave : FD.S₁ → T12 → Except String FD.S₁)
    (hback : FD.first.back[1]? =
      some ((Block.inside enter (K12Kind.kind .proof_1_2) leave).retype : Block FD.S₁ FD.Cl)) :
    (chainPost FD.first)[1]? =
        some (bare ((Block.inside enter (K12Kind.kind .proof_1_2) leave).retype)) ∧
      SeatShape .proof_1_2 0
        (bare ((Block.inside enter (K12Kind.kind .proof_1_2) leave).retype : Block FD.S₁ FD.Cl))
        enter leave :=
  ⟨chainPost_back FD.first 1 _ hback, seatShape_inside .proof_1_2 0 enter leave⟩

end Lift

/-! ## 2. Balance-uniform ensembles -/

section Uniform

variable {nP nO : ℕ}

/-- A balance family of ensembles that is the same data everywhere: the member at `b0` is sound at
every balance. -/
theorem soundness_of_indep (E : Balance (F P) → Ensemble (F P) (ChunkPub nP nO))
    (hE : ∀ b b', E b = E b') {Spec : ChunkPub nP nO (F P) → Prop}
    (hS : ∀ b, (E b).Soundness b (fun _ _ => True) Spec) (b0 b : Balance (F P)) :
    (E b0).Soundness b (fun _ _ => True) Spec := by
  rw [hE b0 b]
  exact hS b

/-- **K12-C's assembled chunk ensemble does not depend on the balance** when its base's ensemble
does not (the uniform chip base + K12 tables: `rfl` for a concrete base). -/
theorem assembly_indep {Q : SeqSpec} {R : StateRelR Q.σ} {N L : Nat} {cuts : Cuts Q N}
    {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop}
    {i : Fin N} {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop}
    {ρ : Nat → Nat} {n : Nat} {name : String}
    (K : MKind nP nO R cuts sb Start Finish i C RC ρ n name 9 10)
    (base : ∀ balance : Balance (F P), SoundEnsemble (F P) (ChunkPub nP nO) balance)
    (hbase : ∀ b b', (base b).ensemble = (base b').ensemble)
    (cl : ∀ balance, K12ChunkAssembly.Closure K (base balance)) (b b' : Balance (F P)) :
    (K12ChunkAssembly.ensemble K (base b) (cl b)).ensemble =
      (K12ChunkAssembly.ensemble K (base b') (cl b')).ensemble := by
  have key : ∀ (e e' : Ensemble (F P) (ChunkPub nP nO)), e = e' →
      ∀ (f : K.vm.FitsInto e) (f' : K.vm.FitsInto e'), e.addVm K.vm f = e'.addVm K.vm f' := by
    intro e e' h f f'
    subst h
    rfl
  exact key _ _ (hbase b b')
    ((base b).vmFitsInto K.vm (cl b).fresh (cl b).guarantees (cl b).requirements (cl b).names)
    ((base b').vmFitsInto K.vm (cl b').fresh (cl b').guarantees (cl b').requirements (cl b').names)

/-- **Uniform forward soundness of a K12 chunk**: the ensemble assembled at balance `b0` has
`K12ChunkViewSound.chunkSoundR`'s raw forward clause at every balance. -/
theorem viewSound_uniform {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} (he : Equivalence E)
    (StoreOrder : Q.σ → Prop) (ci : K12ChunkViewSeq.StepView Q E StoreOrder)
    (R : K12ChunkViewRel.StateRelE Q.σ E)
    (order : ∀ x s, R.Rel x s → StoreOrder s)
    (closed : ∀ x s t, R.Rel x s → StoreOrder t → E s t → R.Rel x t)
    {N L : Nat} (cs : Cuts Q N) (sb : StateBytes R.Cells L)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    {C : TypeMap} [ProvableType C]
    {RC : C (F P) → (K12ChunkViewSeq.seq Q E he StoreOrder ci).σ → Prop}
    {ρ : Nat → Nat} {n : Nat} {name : String}
    (K : MKind nP nO (K12ChunkViewRel.quotientRel he StoreOrder R)
      (K12ChunkViewSeq.cuts Q E he StoreOrder ci cs) sb Start Finish i C RC ρ n name 9 10)
    (base : ∀ balance : Balance (F P), SoundEnsemble (F P) (ChunkPub nP nO) balance)
    (hbase : ∀ b b', (base b).ensemble = (base b').ensemble)
    (cl : ∀ balance, K12ChunkAssembly.Closure K (base balance)) (b0 balance : Balance (F P)) :
    (K12ChunkAssembly.ensemble K (base b0) (cl b0)).ensemble.Soundness balance (fun _ _ => True)
      (K12ChunkViewSound.Forward R cs sb Finish i) := by
  rw [assembly_indep K base hbase cl b0 balance]
  exact K12ChunkViewSound.chunkSoundR he StoreOrder ci R order closed cs sb Start Finish i K
    (base balance) (cl balance)

end Uniform

/-! ## 3. The duty's `hK` at chain 1 -/

section Chain1

variable (K : Arm.BCfg) (lab : ℕ)
variable {V : Type} {formVals : OnBytes.Form → V} (RB : Ledger.BlobFor T12)
  (HL : K12ChunkValueLaw.HistLaw formVals) (R : ℕ) (H : CutHashI) (hH : H.InStatement)
  {Lb : ℕ} (sb : StateBytes (K12ChunkValueLaw.Cells R) Lb)
variable {nP nO : ℕ}

/-- **The duty's `hK` for `ens i := ensB i b0`**: a per-chunk balance family that is the same data
everywhere and has K12-C's guarded forward clause at each balance. (`assembly_indep` gives the
first for K12-C's assembled chunks; the second is the guarded `chunkSoundR` twin over `seqGR`,
`K12ChunkSoundG.chunkFwdRG`. `K12ChunkSoundG.hK_of_twin` pays `hK` directly from both, ruling 252.) -/
theorem hK_of_family (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop) {N : ℕ}
    (cs : Cuts (K12Duty.Lloc₁₂ K lab) N)
    (Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop)
    (ensB : Fin N → Balance (F P) → Ensemble (F P) (ChunkPub nP nO))
    (hind : ∀ i b b', ensB i b = ensB i b')
    (hS : ∀ i b, (ensB i b).Soundness b (fun _ _ => True)
      (K12Duty.FwdR K lab RB HL R H hH sb Ctx cs Finish i))
    (b0 : Balance (F P)) :
    ∀ (i : Fin N) (balance : Balance (F P)), (ensB i b0).Soundness balance (fun _ _ => True)
      (K12Duty.FwdR K lab RB HL R H hH sb Ctx cs Finish i) :=
  fun i balance => soundness_of_indep (ensB i) (hind i) (hS i) b0 balance

/-- K12-C's raw forward clause at `relER` (the cell relation beside the context law) over the
guarded sequence is the duty's `FwdR`. -/
theorem fwdR_of_forward (Ctx : K12ChunkValueLaw.Cells R (F P) → Arm.RunCtx → Prop)
    (hCtx : ∀ x R₁ R₂, Ctx x R₁ → Ctx x R₂ → R₁ = R₂ ∨ HashCollision) {N : ℕ}
    (cs : Cuts (K12Duty.Lloc₁₂ K lab) N)
    (Finish : PubIn nP nO (F P) → K12ChunkValueLaw.Cells R (F P) → Prop) (i : Fin N)
    (c : ChunkPub nP nO (F P))
    (h : K12ChunkViewSound.Forward (K12Duty.relER RB HL R H hH Ctx hCtx) cs sb Finish i c) :
    K12Duty.FwdR K lab RB HL R H hH sb Ctx cs Finish i c :=
  h

end Chain1

end FlashVerify.Lane.Prox.K12DutyEns
