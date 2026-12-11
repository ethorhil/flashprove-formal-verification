import FlashVerify.Contract.Q
import FlashVerify.Contract.ChainSeq
import FlashVerify.Arm.Stored
import FlashVerify.Census.Link

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `qChains`: the run's seven chains with their slots (Front run stack (3), ruling 257)

`Q`'s chains (`Contract/Q.lean` `QChains`) were a parameter everywhere (`qSteps y C …`). This file
fixes their SHAPE: each chain is `ChainSeq.chainSeq K lab ft bs` (4.3's step at the state's context,
`Arm.armStepR`), and each sits in its arm's phase through a concrete `Slot`. Consumer: Lookup and
range's arm_lemma (`docs/lane-notes/arm-lemma-plan.md` §1, §5 item 5, lane/lookup 9b996eac).

**Provenance, field by field** (the circuit-family rule: a family parameter may be fixed only by
configuration (R4.9) or plan (R4.3) data, never per-proof or per-commitment data). The chains'
public parameters are the record `ChainsPub`:

| field | what | provenance |
|---|---|---|
| `KT`, `KL`, `KB` | each file's `Arm.BCfg` (`cfg`, `saltB`) | configuration / plan |
| `labT c`, `labL`, `labB c` | each chain's label (`readRounds`) | constants of the format |
| `ftT₃`, `ftL`, `ftB₃` | first own tree of chain 3 (chains 1, 2: `0`) | plan (`lastChainFirstTreeNumber`) |
| `bsT c`, `bsL`, `bsB c` | each chain's flat block list | **plan only** (the file description's chains) |

None of these is per-proof: each chain's run value, statement and taken trees are in the STATE's
`RunCtx` (the BCtx split, ruling 134), never in `K`. `Fd.run` (which reads the proof file's 32
random bytes) is a FUNCTION fixed by the description; the bytes are its run-time input and live in
`RunCtx` (provenance trace, seat (3), 15 Nov: upstream `pseat_name`, `ProofSeat.lean:26` takes only
the policy, layout and words files).

`ωT/ωL/ωB` are proofs (`ArmSeqR`'s witness is `BlockWit`), no data. `RT/RL/RB` and the slots are
static types and code: a slot only moves a chain state in and out of its phase constructor; no
per-proof value enters except through the chain state.

**What `qChains P` does NOT establish** (named; instantiation obligations, `ChainsPub.StoredB` and
the list below): that `P`'s fields ARE the stored files' values. For the proof file, `StoredB` states
it against `Arm.Stored.FdStored` with `HEq` (its state types are fields of a `.choose`'d description,
so `FdStored.S₁ = First.S` is itself a lemma still to prove, through `onlineDescription`'s `.ok`
value `fileDescBy …`). For the link chain against `Census.linkBlocks` (that the executable's link arm
walks these blocks is NOT traced). For the key file there is no stored key description yet (needs a
`.choose` of upstream `kseat_name`, as `FStored` of `pseat_name`). `saltB`'s source (binding salt or
plan salt) is not settled.
-/

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract
open FlashVerify.Contract.ChainSeq (chainSeq)
open VerifiableInference.Desc (Block)

/-! ## 1. Junk values (only ever reported outside a phase) -/

deriving instance Inhabited for FlashVerify.Contract.ChainCarry
deriving instance Inhabited for FlashVerify.Arm.RunCtx
deriving instance Inhabited for EndT
deriving instance Inhabited for XRec
deriving instance Inhabited for Sent₁

/-- **Junk values** for the slots' `dflt`/`dfltR` (reported only OUTSIDE a phase; never read in a
phase, so any values do). `Inhabited` cannot be derived for these types (measured: the deriving
handler fails on their fields), so they are an explicit argument. Static, no data. -/
structure ChainsJunk where
  fT₁ : VerifiableInference.Desc.Key.FirstState
  st₂ : _root_.Desc.K14.St
  s₃ : VerifiableInference.Desc.Third.S₃
  stL : _root_.Desc.K15.St
  s₁ : VerifiableInference.Desc.First.S
  endB : EndB
  dig : _root_.Iop.Dig 256

/-! ## 2. The public parameters of the seven chains -/

/-- **The chains' public parameters** (provenance: the module doc's table). `ClT`, `ClL`, `ClB`: the
block classes of the key file, the link chain and the proof file. -/
structure ChainsPub (ClT ClL ClB : Type) where
  KT : Arm.BCfg
  KL : Arm.BCfg
  KB : Arm.BCfg
  labT : Ch → ℕ
  labL : ℕ
  labB : Ch → ℕ
  ftT₃ : ℕ
  ftL : ℕ
  ftB₃ : ℕ
  bsT₁ : List (Block VerifiableInference.Desc.Key.FirstState ClT)
  bsT₂ : List (Block _root_.Desc.K14.St ClT)
  bsT₃ : List (Block VerifiableInference.Desc.Third.S₃ ClT)
  bsL : List (Block _root_.Desc.K15.St ClL)
  bsB₁ : List (Block VerifiableInference.Desc.First.S ClB)
  bsB₂ : List (Block _root_.Desc.K14.St ClB)
  bsB₃ : List (Block VerifiableInference.Desc.Third.S₃ ClB)

/-! ## 3. The slots -/

section Slots

variable (J : ChainsJunk)

/-- Key chain 1 in arm T's phase 1. -/
def slotT₁ : Slot ArmT ((VerifiableInference.Desc.Key.FirstState × ChainCarry) × Arm.RunCtx) Unit where
  get? a := match a with
    | .p1 s c ctx => some (((s, c), ctx), ())
    | _ => none
  build t _ := .p1 t.1.1 t.1.2 t.2
  dflt := ((J.fT₁, default), default)
  dfltR := ()
  get_mk _ _ := rfl
  mk_get a t r h := by
    cases a <;> (try simp only at h) <;> cases h <;> rfl

/-- The rest of arm T's phase 2 besides the shared chain's state, carry and context. -/
abbrev RestT2 : Type := EndT × _root_.Iop.Dig 256 × Sent₁ × ByteArray

/-- Key chain 2 in arm T's phase 2. -/
def slotT₂ : Slot ArmT ((_root_.Desc.K14.St × ChainCarry) × Arm.RunCtx) RestT2 where
  get? a := match a with
    | .p2 x => some (((x.st, x.carry), x.ctx), (x.e₁, x.cS, x.sent₁, x.seal₁))
    | _ => none
  build t r := .p2 ⟨r.1, r.2.1, t.1.1, t.1.2, r.2.2.1, r.2.2.2, t.2⟩
  dflt := ((J.st₂, default), default)
  dfltR := (default, J.dig, default, ByteArray.empty)
  get_mk _ _ := rfl
  mk_get a t r h := by
    cases a <;> (try simp only at h) <;> cases h <;> rfl

/-- Key chain 3 in arm T's phase 3. -/
def slotT₃ : Slot ArmT ((VerifiableInference.Desc.Third.S₃ × ChainCarry) × Arm.RunCtx) Unit where
  get? a := match a with
    | .p3 s c ctx => some (((s, c), ctx), ())
    | _ => none
  build t _ := .p3 t.1.1 t.1.2 t.2
  dflt := ((J.s₃, default), default)
  dfltR := ()
  get_mk _ _ := rfl
  mk_get a t r h := by
    cases a <;> (try simp only at h) <;> cases h <;> rfl

/-- The link chain in arm L's run phase. -/
def slotL : Slot ArmL ((_root_.Desc.K15.St × ChainCarry) × Arm.RunCtx) Unit where
  get? a := match a with
    | .run s c ctx => some (((s, c), ctx), ())
    | _ => none
  build t _ := .run t.1.1 t.1.2 t.2
  dflt := ((J.stL, default), default)
  dfltR := ()
  get_mk _ _ := rfl
  mk_get a t r h := by
    cases a <;> (try simp only at h) <;> cases h <;> rfl

/-- Proof chain 1 in arm B's phase 1 (the rest is the instance record). -/
def slotB₁ : Slot ArmB ((VerifiableInference.Desc.First.S × ChainCarry) × Arm.RunCtx) XRec where
  get? a := match a with
    | .p1 s c r ctx => some (((s, c), ctx), r)
    | _ => none
  build t r := .p1 t.1.1 t.1.2 r t.2
  dflt := ((J.s₁, default), default)
  dfltR := default
  get_mk _ _ := rfl
  mk_get a t r h := by
    cases a <;> (try simp only at h) <;> cases h <;> rfl

/-- The rest of arm B's phase 2 besides the shared chain's state, carry and context. -/
abbrev RestB2 : Type := EndB × _root_.Iop.Dig 256 × XRec × Sent₁ × ByteArray

/-- Proof chain 2 in arm B's phase 2. -/
def slotB₂ : Slot ArmB ((_root_.Desc.K14.St × ChainCarry) × Arm.RunCtx) RestB2 where
  get? a := match a with
    | .p2 x => some (((x.st, x.carry), x.ctx), (x.e₁, x.cS, x.xr, x.sent₁, x.seal₁))
    | _ => none
  build t r := .p2 ⟨r.1, r.2.1, t.1.1, t.1.2, r.2.2.1, r.2.2.2.1, r.2.2.2.2, t.2⟩
  dflt := ((J.st₂, default), default)
  dfltR := (J.endB, J.dig, default, default, ByteArray.empty)
  get_mk _ _ := rfl
  mk_get a t r h := by
    cases a <;> (try simp only at h) <;> cases h <;> rfl

/-- The rest of arm B's phase 3 besides chain 3's state, carry and context. -/
abbrev RestB3 : Type := XRec × Sent₁

/-- Proof chain 3 in arm B's phase 3. -/
def slotB₃ : Slot ArmB ((VerifiableInference.Desc.Third.S₃ × ChainCarry) × Arm.RunCtx) RestB3 where
  get? a := match a with
    | .p3 x => some (((x.s, x.carry), x.ctx), (x.xr, x.sent₁))
    | _ => none
  build t r := .p3 ⟨t.1.1, t.1.2, r.1, r.2, t.2⟩
  dflt := ((J.s₃, default), default)
  dfltR := (default, default)
  get_mk _ _ := rfl
  mk_get a t r h := by
    cases a <;> (try simp only at h) <;> cases h <;> rfl

end Slots

/-! ## 4. The chains -/

section Chains

variable (J : ChainsJunk) {ClT ClL ClB : Type} (P : ChainsPub ClT ClL ClB)

/-- Key chain `c` (first own tree `0`, `0`, `ftT₃`). -/
abbrev chainT : Ch → SeqSpec
  | .one => chainSeq P.KT (P.labT .one) 0 P.bsT₁
  | .two => chainSeq P.KT (P.labT .two) 0 P.bsT₂
  | .three => chainSeq P.KT (P.labT .three) P.ftT₃ P.bsT₃

/-- Proof chain `c` (first own tree `0`, `0`, `ftB₃`). -/
abbrev chainB : Ch → SeqSpec
  | .one => chainSeq P.KB (P.labB .one) 0 P.bsB₁
  | .two => chainSeq P.KB (P.labB .two) 0 P.bsB₂
  | .three => chainSeq P.KB (P.labB .three) P.ftB₃ P.bsB₃

/-- The rest types of the key arm's phases. -/
abbrev restT : Ch → Type
  | .one => Unit
  | .two => RestT2
  | .three => Unit

/-- The rest types of the proof arm's phases. -/
abbrev restB : Ch → Type
  | .one => XRec
  | .two => RestB2
  | .three => RestB3

/-- **The run's seven chains** at the public parameters `P` (provenance: module doc). -/
def qChains : QChains where
  LT := chainT P
  LL := chainSeq P.KL P.labL P.ftL P.bsL
  LB := chainB P
  ωT c _ := by cases c <;> rfl
  ωL _ := rfl
  ωB c _ := by cases c <;> rfl
  RT := restT
  RL := Unit
  RB := restB
  slT c := match c with
    | .one => slotT₁ J
    | .two => slotT₂ J
    | .three => slotT₃ J
  slL := slotL J
  slB c := match c with
    | .one => slotB₁ J
    | .two => slotB₂ J
    | .three => slotB₃ J

/-- Key chain 1 of `qChains P` is `chainSeq` at `bsT₁`. -/
theorem qChains_LT_one : (qChains J P).LT .one = chainSeq P.KT (P.labT .one) 0 P.bsT₁ := rfl
/-- The link chain of `qChains P`. -/
theorem qChains_LL : (qChains J P).LL = chainSeq P.KL P.labL P.ftL P.bsL := rfl
/-- Proof chain 1 of `qChains P` is `chainSeq` at `bsB₁`. -/
theorem qChains_LB_one : (qChains J P).LB .one = chainSeq P.KB (P.labB .one) 0 P.bsB₁ := rfl

end Chains

/-! ## 4b. Slot disjointness (ruling 264) -/

/-- **The chains that share an arm are never in phase at once**: key chains 1/2/3 on `armT`, proof
chains 1/2/3 on `armB` (the link chain is alone on `armL`). Needed by Composition's `keepOf`
(`composition-facts-keep-plan.md` item 5). Stated for any `QChains`; proved for `qChains P`. -/
def SlotsDisjoint (C : QChains) : Prop :=
  (∀ c c' : Ch, c ≠ c' → ∀ a : ArmT, (C.slT c).InPhase a → ¬ (C.slT c').InPhase a) ∧
    (∀ c c' : Ch, c ≠ c' → ∀ a : ArmB, (C.slB c).InPhase a → ¬ (C.slB c').InPhase a)

/-- Which key chain an arm-T value is in, if any. -/
def tagT : ArmT → Option Ch
  | .p1 .. => some .one
  | .p2 _ => some .two
  | .p3 .. => some .three
  | _ => none

/-- Which proof chain an arm-B value is in, if any. -/
def tagB : ArmB → Option Ch
  | .p1 .. => some .one
  | .p2 _ => some .two
  | .p3 _ => some .three
  | _ => none

/-- In key chain `c`'s phase, the tag is `c`. -/
theorem tagT_of_inPhase (J : ChainsJunk) {ClT ClL ClB : Type} (P : ChainsPub ClT ClL ClB) (c : Ch)
    (a : ArmT) (h : ((qChains J P).slT c).InPhase a) : tagT a = some c := by
  cases c <;> cases a <;> first | rfl | exact nomatch h

/-- In proof chain `c`'s phase, the tag is `c`. -/
theorem tagB_of_inPhase (J : ChainsJunk) {ClT ClL ClB : Type} (P : ChainsPub ClT ClL ClB) (c : Ch)
    (a : ArmB) (h : ((qChains J P).slB c).InPhase a) : tagB a = some c := by
  cases c <;> cases a <;> first | rfl | exact nomatch h

/-- **The concrete slots are disjoint**: each phase constructor belongs to one chain. -/
theorem slotsDisjoint (J : ChainsJunk) {ClT ClL ClB : Type} (P : ChainsPub ClT ClL ClB) :
    SlotsDisjoint (qChains J P) :=
  ⟨fun c c' hne a h h' => hne (Option.some.inj
      ((tagT_of_inPhase J P c a h).symm.trans (tagT_of_inPhase J P c' a h'))),
    fun c c' hne a h h' => hne (Option.some.inj
      ((tagB_of_inPhase J P c a h).symm.trans (tagB_of_inPhase J P c' a h')))⟩

/-! ## 5. The instantiation obligation at the stored files (proof file and link chain) -/

/-- **`P` is the stored files' proof file and link chain** (an INSTANTIATION OBLIGATION, not yet
discharged; owner Front run stack). The block lists are compared with `HEq` because
`FdStored.S₁/S₂/S₃/Cl` are fields of a `.choose`'d description (`Arm/Stored.lean:100,127`), equal to
`First.S`, `K14.St`, `Third.S₃`, `ProofFile.Cl` only by a lemma through `onlineDescription`'s `.ok` value
(not yet proved). The labels are the format's constants (upstream `Fmt/Parsed.lean:315,322`); that
`chainSeq`'s `lab` is the same label as `startChainW`'s is INFERRED. The key file's part waits for a
stored key description; `saltB`'s source is not settled, so `KB.saltB` is not constrained here. -/
structure ChainsPub.StoredB {ClT ClL ClB : Type} (P : ChainsPub ClT ClL ClB) : Prop where
  cfgB : P.KB.cfg = cStored
  bsB₁ : HEq P.bsB₁ Arm.Stored.FdStored.first.blocksInOrder
  bsB₂ : HEq P.bsB₂ Arm.Stored.FdStored.shared.blocksInOrder
  bsB₃ : HEq P.bsB₃ Arm.Stored.FdStored.second.blocksInOrder
  ftB₃ : P.ftB₃ = Arm.Stored.FdStored.lastChainFirstTreeNumber
  labB : P.labB .one = 0x46524d01 ∧ P.labB .two = 0x46524d03 ∧ P.labB .three = 0x46524d04
  bsL : HEq P.bsL FlashVerify.Census.linkBlocks

end FlashVerify.Front.RunSt
