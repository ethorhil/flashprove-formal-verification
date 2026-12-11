import FlashVerify.Contract.Q

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The concrete boundary steps of `Q`, proof side: `c12`, `c23` (ruling 186; no circuits)

`QSteps.bnd k` (`Contract/Q.lean` §3) was a parameter of `Q`. This file writes the proof file's
boundary steps as functions `RunSt → Option RunSt` with their `_eq_some` lemmas, for Composition (2)'s
boundary duties (ruling 166). Design notes: `docs/lane-notes/bnd-arm-steps.md` §2-3 (READ), with the
deviations stated below.

**Soundness rule (ruling 186 (1)).** `Q`, and so every step, is bound before `∀ pub`
(`JoinB.mainStatementB_ofList`). So a step's definition depends only on the **configuration and the
plan**: the record `ArmBPub` below, every field of which carries its provenance. Everything per proof
(the chain states, the carries, the contexts, chain 1's seal, the random bytes, the binding path) is
read from the STATE or the step's WITNESS, never a parameter.

**What is concrete and what is a named field.** The block-state parts call upstream directly:
`K14.ended`, `Third.start₃E` (at the first chain's end as `firstOfS` gave it, and `sharedOfEnd`),
`First.S.fin`, `First.S.finAsked`, `K14.first`, and the chain's head is `Fmt.startChainW` at the
format hash, so a chain's first carry and its context's `run` are upstream's. The context's
`taken` and `decl` are built here, explicitly (Head-5 RISK-3). The byte-level pieces that read a
round or a Merkle path (a chain's seal; the binding root; the join value `cS`; a chain's statement
bytes) are **function fields** of `ArmBPub`: each is a fixed function (so a family parameter is
sound), and **each is an INSTANTIATION OBLIGATION**: it must be instantiated by the upstream
definition named in its docstring. None is instantiated here.

**Deviation from `bnd-arm-steps.md` §3, stated.** Chain 3's statement is `Fmt.secondStm seal₁ seal₂`
(upstream `Fmt/ChainStm.lean:260`): the two seals. Neither was kept: chain 1's seal is read at `c12`
(the note's `closing`) and then dropped, and chain 2's seal is block 1 of its LAST round's row
(`sealOf`, upstream `OnBytes/TypedOracleCompiler/Run/ChainF.lean:146`), a round inside chain 2's last
block, which the carry does not keep. So: `c12` stores chain 1's seal in the new field
`ArmB2.seal₁`, and `c23` re-reads chain 2's last round from its witness against chain 2's carry
(`ArmBPub.seal₂Of`: recompute the last transition, check it ends at the carry, return the seal).
-/

namespace FlashVerify.Front.RunSt.Bnd

open FlashVerify.Contract (ChainCarry)
open FlashVerify.Arm (RunCtx Sent)
open VerifiableInference.Desc (Third.firstOfS)

/-- **The configuration and plan of arm B's boundaries** — the `ArmPub` of `bnd-arm-steps.md` (undefined on every
ref until now; ruling 189), arm B part. Every field is fixed by the configuration (R4.9) and the plan (R4.3), so it
may be a parameter of `Q`; each is an instantiation obligation (register rows, ruling 189). The steps here use no
`Fd` (`FileDescription`): they call the upstream pieces it is built from (`fileDescBy`, upstream
`Johnson/Desc/ProofFile/Frames1.lean:201-231`) directly.
`W₁` / `W₂` / `WJ` are the witness types of the byte-level readers. -/
structure ArmBPub (W₁ W₂ WJ : Type) where
  /-- the third chain's plan constants: codes and linear shape (plan, R4.3) -/
  p₁₄ : VerifiableInference.Desc.Third.P₁₄
  /-- the shared chain's codes, for `start₂ = K14.first codes key` (plan;
  upstream `Johnson/Desc/ProofFile/Lot/K14Seat.lean:60`) -/
  codes₂ : OnBytes.Codes
  /-- the chain labels (constants: chain 1, the shared chain, chain 3) -/
  lab₂ : ℕ
  lab₃ : ℕ
  /-- the parameters' digests `paramsDigestW formatHash params` of the shared chain and chain 3
  (plan bytes, R4.3; hash 169) -/
  pd₂ : ByteArray
  pd₃ : ByteArray
  /-- **chain 1's seal** from chain 1's end carry and the seal round's witness: the closing digest
  of the empty seal round (`withEmptySealRound`, upstream `Johnson/Desc/Block.lean:736-756`;
  `bnd-arm-steps.md` §2 `sO`, `closing`). INSTANTIATION OBLIGATION; not traced. -/
  seal₁Of : ChainCarry → W₁ → Option ByteArray
  /-- **the shared chain's statement and start** from chain 1's seal, the instance record and the
  binding witness: `ProofParsed.sharedStmW` (upstream `Fmt/ChainStm.lean:296`, the binding root
  computed by `sharedStmOfW`, `:274`) and the run's given random bytes (the binding root, R4.5 case
  (b)), and the join value `cS` (`whole_line`'s `sG`). Returns (statement, given bytes, `cS`).
  INSTANTIATION OBLIGATION; not traced. -/
  sharedOf : ByteArray → XRec → WJ → Option (ByteArray × ByteArray × _root_.Iop.Dig 256)
  /-- **chain 2's seal** from chain 2's end carry and its last round's witness: recompute the last
  transition (`nextOf`), check it ends at the carry, return `sealOf` (upstream
  `OnBytes/TypedOracleCompiler/Run/ChainF.lean:146`). INSTANTIATION OBLIGATION; not traced. -/
  seal₂Of : ChainCarry → W₂ → Option ByteArray

/-- A chain's head as upstream starts it: `Fmt.startChainW` at the format hash; its first carry
(round 0, no roots sent, work so far true) and its run value. Refuses where upstream refuses (label
not below `2^32`, random bytes not 32, a zero run value) and where the chain has no run value. -/
def headOf (lab : ℕ) (pd statement : ByteArray) (rnd : Option ByteArray) :
    Option (ChainCarry × ByteArray) :=
  match Id.run (Fmt.startChainW (m := Id) Fmt.formatHash lab pd statement rnd) with
  | none => none
  | some hd => hd.run.map fun r => (⟨hd.rho0, 0, [], true⟩, r)

/-! ## `c23`: chain 2 → chain 3 -/

/-- **`c23`'s witness**: chain 3's 32 random bytes (from the proof file, `rand = .inFile`), and the
witness of chain 2's last round (for its seal). -/
structure C23W (W₂ : Type) where
  run₃ : ByteArray
  last₂ : W₂

/-- **Chain 3's context**, made at `c23`: its run value, its statement (the two seals), two
senders (chain 1's trees, kept from `c12`; the shared chain's, with its run value and the roots it
sent, Omega's among them), no declared data. -/
def ctx₃ (x : ArmB2) (run statement : ByteArray) : RunCtx :=
  ⟨run, statement, [(1, ⟨x.sent₁.run, x.sent₁.roots⟩), (2, ⟨x.ctx.run, x.carry.roots⟩)],
    ByteArray.empty⟩

/-- **The `c23` step.** Provenance: `P` only (plan/configuration); everything else is state
(`armB = .p2 x`) or witness. Refusals: arm B not in phase 2; `K14.ended` none (upstream
`Johnson/Desc/ProofFile/Frames1.lean:221-222`); `start₃E` an error (`Third/State.lean:193-199`);
chain 2's seal not re-derived; `secondStm` none (a seal not 32 bytes); the head refused. -/
def stepC23 {W₁ W₂ WJ : Type} (P : ArmBPub W₁ W₂ WJ) (w : C23W W₂) (s : RunSt) : Option RunSt :=
  match s.armB with
  | .p2 x =>
    match _root_.Desc.K14.ended x.st with
    | none => none
    | some e₂ =>
      match VerifiableInference.Desc.Third.start₃E P.p₁₄.codes P.p₁₄.S x.e₁.first.st
          x.e₁.first.book x.e₁.first.roots x.e₁.first.w x.e₁.first.own x.e₁.first.mask
          x.e₁.first.pending (VerifiableInference.Desc.Third.sharedOfEnd e₂) with
      | .error _ => none
      | .ok s₃ =>
        match P.seal₂Of x.carry w.last₂ with
        | none => none
        | some seal₂ =>
          match Fmt.secondStm x.seal₁ seal₂ with
          | none => none
          | some st₃ =>
            (headOf P.lab₃ P.pd₃ st₃ (some w.run₃)).map fun cr =>
              s.putB (.p3 ⟨s₃, cr.1, x.xr, x.sent₁, ctx₃ x cr.2 st₃⟩)
  | _ => none

/-- **`c23` taken apart.** -/
theorem stepC23_eq_some {W₁ W₂ WJ : Type} (P : ArmBPub W₁ W₂ WJ) (w : C23W W₂) (s s' : RunSt) :
    stepC23 P w s = some s' ↔
      ∃ x e₂ s₃ seal₂ st₃ c₃ run₃, s.armB = .p2 x ∧ _root_.Desc.K14.ended x.st = some e₂ ∧
        VerifiableInference.Desc.Third.start₃E P.p₁₄.codes P.p₁₄.S x.e₁.first.st
          x.e₁.first.book x.e₁.first.roots x.e₁.first.w x.e₁.first.own x.e₁.first.mask
          x.e₁.first.pending (VerifiableInference.Desc.Third.sharedOfEnd e₂) = .ok s₃ ∧
        P.seal₂Of x.carry w.last₂ = some seal₂ ∧ Fmt.secondStm x.seal₁ seal₂ = some st₃ ∧
        headOf P.lab₃ P.pd₃ st₃ (some w.run₃) = some (c₃, run₃) ∧
        s' = s.putB (.p3 ⟨s₃, c₃, x.xr, x.sent₁, ctx₃ x run₃ st₃⟩) := by
  unfold stepC23
  constructor
  · intro h
    split at h
    · rename_i x hx
      split at h
      · exact absurd h (by simp)
      · rename_i e₂ he
        split at h
        · exact absurd h (by simp)
        · rename_i s₃ hs
          split at h
          · exact absurd h (by simp)
          · rename_i seal₂ hseal
            split at h
            · exact absurd h (by simp)
            · rename_i st₃ hst
              obtain ⟨⟨c₃, run₃⟩, hcr, rfl⟩ := Option.map_eq_some_iff.mp h
              exact ⟨x, e₂, s₃, seal₂, st₃, c₃, run₃, hx, he, hs, hseal, hst, hcr, rfl⟩
    · exact absurd h (by simp)
  · rintro ⟨x, e₂, s₃, seal₂, st₃, c₃, run₃, hx, he, hs, hseal, hst, hcr, rfl⟩
    rw [hx]
    simp only [he, hs, hseal, hst, hcr, Option.map_some]

/-! ## `c12`: chain 1 → chain 2 -/

/-- **`c12`'s witness**: the seal round's witness (chain 1's seal) and the binding/join witness. -/
structure C12W (W₁ WJ : Type) where
  sealW : W₁
  joinW : WJ

/-- **The shared chain's context**, made at `c12`: its run value, its statement, no taken trees,
no declared data. -/
def ctx₂ (run statement : ByteArray) : RunCtx := ⟨run, statement, [], ByteArray.empty⟩

/-- **The `c12` step.** Provenance: `P` only; the rest is state (`armB = .p1 s₁ c r ctx₁`) or
witness. Refusals: arm B not in phase 1; `S.fin` false (moved up from `start₃`, upstream
`Frames1.lean:219`); `firstOfS` none (`K14BatchLinearConstraintsSecondPart.lean:90`); `finAsked` or
the request words (moved up from `fin`, `Frames1.lean:229-231`; legal: `s₁` is final here); chain 1's
seal not read; the shared statement/start not made; the head refused. Writes: chain 1's end as
`firstOfS` gives it, `cS`, `start₂ = K14.first codes key`, the shared chain's first carry, the
instance record, chain 1's sent trees (its context's run value, its carry's roots), chain 1's seal,
the shared chain's context. -/
def stepC12 {W₁ W₂ WJ : Type} (P : ArmBPub W₁ W₂ WJ) (w : C12W W₁ WJ) (s : RunSt) : Option RunSt :=
  match s.armB with
  | .p1 s₁ c r ctx₁ =>
    if s₁.fin = true ∧ VerifiableInference.Desc.First.S.finAsked r.asked s₁ = true ∧ s₁.req = r.req then
      match EndB.of? s₁ with
      | none => none
      | some e₁ =>
        match P.seal₁Of c w.sealW with
        | none => none
        | some seal₁ =>
          match P.sharedOf seal₁ r w.joinW with
          | none => none
          | some (st₂, rnd₂, cS) =>
            (headOf P.lab₂ P.pd₂ st₂ (some rnd₂)).map fun cr =>
              s.putB (.p2 ⟨e₁, cS, _root_.Desc.K14.first P.codes₂ r.key, cr.1, r,
                ⟨ctx₁.run, c.roots⟩, seal₁, ctx₂ cr.2 st₂⟩)
    else none
  | _ => none

/-- **`c12` taken apart.** -/
theorem stepC12_eq_some {W₁ W₂ WJ : Type} (P : ArmBPub W₁ W₂ WJ) (w : C12W W₁ WJ) (s s' : RunSt) :
    stepC12 P w s = some s' ↔
      ∃ s₁ c r ctx₁ e₁ seal₁ st₂ rnd₂ cS c₂ run₂, s.armB = .p1 s₁ c r ctx₁ ∧
        s₁.fin = true ∧ VerifiableInference.Desc.First.S.finAsked r.asked s₁ = true ∧ s₁.req = r.req ∧
        EndB.of? s₁ = some e₁ ∧ P.seal₁Of c w.sealW = some seal₁ ∧
        P.sharedOf seal₁ r w.joinW = some (st₂, rnd₂, cS) ∧
        headOf P.lab₂ P.pd₂ st₂ (some rnd₂) = some (c₂, run₂) ∧
        s' = s.putB (.p2 ⟨e₁, cS, _root_.Desc.K14.first P.codes₂ r.key, c₂, r,
          ⟨ctx₁.run, c.roots⟩, seal₁, ctx₂ run₂ st₂⟩) := by
  unfold stepC12
  constructor
  · intro h
    split at h
    · rename_i s₁ c r ctx₁ hx
      split at h
      · rename_i hg
        split at h
        · exact absurd h (by simp)
        · rename_i e₁ he
          split at h
          · exact absurd h (by simp)
          · rename_i seal₁ hseal
            split at h
            · exact absurd h (by simp)
            · rename_i st₂ rnd₂ cS hsh
              obtain ⟨⟨c₂, run₂⟩, hcr, rfl⟩ := Option.map_eq_some_iff.mp h
              exact ⟨s₁, c, r, ctx₁, e₁, seal₁, st₂, rnd₂, cS, c₂, run₂, hx, hg.1, hg.2.1, hg.2.2,
                he, hseal, hsh, hcr, rfl⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rintro ⟨s₁, c, r, ctx₁, e₁, seal₁, st₂, rnd₂, cS, c₂, run₂, hx, hf, ha, hq, he, hseal, hsh,
      hcr, rfl⟩
    rw [hx]
    simp only [hf, ha, hq, and_self, if_true, he, hseal, hsh, hcr, Option.map_some]

/-! ## `lb`: end of arm L, start of arm B (chain 1) -/

/-- **The configuration and plan of `lb`** (the `ArmPub` of `bnd-arm-steps.md` §1, `lb` part; ruling 189).
Every field is fixed by the configuration (R4.9) or the plan (R4.3); each is an INSTANTIATION
OBLIGATION. `WLb` is the type of the byte-level part of `lb`'s witness (aux, front plains, the link
file's after-chain data, the parsed proof file's header). -/
structure ArmLbPub (WLb : Type) where
  /-- the proof file's public description (plan; upstream `Johnson/Desc/ProofFile/Pub.lean:59`),
  for `start₁ = startS Z (pub x)` (`:178`) -/
  Z : _root_.ProofFile.Pub
  /-- the file's vertex configuration (configuration digest, R4.9): RISK-3's `LbWit.cfg = K.cfg` -/
  cfgB : ByteArray
  /-- chain 1's label (constant) and parameters' digest (plan bytes, hash 169) -/
  lab₁ : ℕ
  pd₁ : ByteArray
  /-- **the instance** from the front record and the witness: `buildReq` for `aux`
  (upstream `Johnson/Flat/LedgerClaim.lean:182-183`), tokens below `V`. INSTANTIATION OBLIGATION. -/
  instOf : FrontRec → WLb → Option _root_.ProofFile.Inst
  /-- **`okStart`** of the proof file's description: `okBy o mk Z x && A.okInst x.pub`
  (`fileDescBy`, upstream `Johnson/Desc/ProofFile/Frames1.lean:216`). INSTANTIATION OBLIGATION. -/
  okStart : _root_.ProofFile.Inst → Bool
  /-- **the link chain's end tests** (strict 1-7, forests 1-2, after 1-5, `runOk`; upstream
  `OnBytes/Maker/ListedSteps.lean:67-105`, `Johnson/RunOne/StrictLinkWL.lean:68-80`) on the link
  chain's end state and carry, and the front plains `pF.answers = ansL leafRcd`
  (`OnBytes/Flat/FilesAt.lean:162`). INSTANTIATION OBLIGATION (no record for `lEnd` yet, A10). -/
  linkEndOk : FrontRec → _root_.Desc.K15.St → ChainCarry → WLb → Bool
  /-- **chain 1's statement bytes**: `ProofParsed.firstStm D x F` (upstream `Fmt/ChainStm.lean:255`).
  INSTANTIATION OBLIGATION. -/
  stmt₁Of : FrontRec → _root_.ProofFile.Inst → WLb → Option ByteArray

/-- **`lb`'s witness**: chain 1's 32 random bytes (`π.salt`, the file's `rand = .inFile`), the file's
`cfg` bytes, the encoded declared coins (ruling 158: `ctx₁.decl`; no tie to `pub` is needed, every
drawn coin is later checked against it, `ClaimTie.claimTie_close/_stage`), and the byte-level rest. -/
structure LbW (WLb : Type) where
  run₁ : ByteArray
  cfg : ByteArray
  decl : ByteArray
  rest : WLb

/-- **Chain 1's context**, made at `lb`: its run value, its statement, no taken trees, the declared
coins (ruling 158). -/
def ctx₁ (run statement decl : ByteArray) : RunCtx := ⟨run, statement, [], decl⟩

/-- **The `lb` step.** Provenance: `P` only (configuration/plan); everything else is state
(`armL = .run l c _` at the link chain's end, `armB = .pre`) or witness. Refusals: the arms not in
those phases; the link chain's end tests; the instance not made; `okStart`; the file's `cfg` not
the configuration's; the head refused (random bytes not 32, zero run value); chain 1's statement
not made. Writes `armB := .p1 (startS Z (pub x)) c₁ (XRec.of x) ctx₁`. `armL` is left as it is
(nothing reads it after `lb`). -/
def stepLb {WLb : Type} (P : ArmLbPub WLb) (w : LbW WLb) (s : RunSt) : Option RunSt :=
  match s.armL, s.armB with
  | .run l c _, .pre =>
    if P.linkEndOk s.front l c w.rest = true ∧ w.cfg = P.cfgB then
      match P.instOf s.front w.rest with
      | none => none
      | some x =>
        if P.okStart x = true then
          match P.stmt₁Of s.front x w.rest with
          | none => none
          | some st₁ =>
            (headOf P.lab₁ P.pd₁ st₁ (some w.run₁)).map fun cr =>
              s.putB (.p1 (_root_.ProofFile.startS P.Z x.pub) cr.1 (XRec.of x) (ctx₁ cr.2 st₁ w.decl))
        else none
    else none
  | _, _ => none

/-- **`lb` taken apart.** -/
theorem stepLb_eq_some {WLb : Type} (P : ArmLbPub WLb) (w : LbW WLb) (s s' : RunSt) :
    stepLb P w s = some s' ↔
      ∃ l c R x st₁ c₁ run₁, s.armL = .run l c R ∧ s.armB = .pre ∧
        P.linkEndOk s.front l c w.rest = true ∧ w.cfg = P.cfgB ∧
        P.instOf s.front w.rest = some x ∧ P.okStart x = true ∧
        P.stmt₁Of s.front x w.rest = some st₁ ∧ headOf P.lab₁ P.pd₁ st₁ (some w.run₁) = some (c₁, run₁) ∧
        s' = s.putB (.p1 (_root_.ProofFile.startS P.Z x.pub) c₁ (XRec.of x) (ctx₁ run₁ st₁ w.decl)) := by
  unfold stepLb
  constructor
  · intro h
    split at h
    · rename_i l c R hL hB
      split at h
      · rename_i hg
        split at h
        · exact absurd h (by simp)
        · rename_i x hx
          split at h
          · rename_i hok
            split at h
            · exact absurd h (by simp)
            · rename_i st₁ hst
              obtain ⟨⟨c₁, run₁⟩, hcr, rfl⟩ := Option.map_eq_some_iff.mp h
              exact ⟨l, c, R, x, st₁, c₁, run₁, hL, hB, hg.1, hg.2, hx, hok, hst, hcr, rfl⟩
          · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rintro ⟨l, c, R, x, st₁, c₁, run₁, hL, hB, hl, hc, hx, hok, hst, hcr, rfl⟩
    rw [hL, hB]
    simp only [hl, hc, and_self, if_true, hx, hok, hst, hcr, Option.map_some]

/-! ## The key side: `front`, `tc12`, `tc23`, `tl` (design `bnd-key-steps.md` §1-4, READ) -/

/-- A chain's head where the chain may have no random bytes: as `headOf`, but a chain with no run
value gets the empty run in its context (the leaf start of its own trees; R7.4). Whether any key
chain is such a chain is not traced. -/
def headOfO (lab : ℕ) (pd statement : ByteArray) (rnd : Option ByteArray) :
    Option (ChainCarry × ByteArray) :=
  (Id.run (Fmt.startChainW (m := Id) Fmt.formatHash lab pd statement rnd)).map fun hd =>
    (⟨hd.rho0, 0, [], true⟩, hd.run.getD ByteArray.empty)

/-- **The configuration and plan of the key file's boundaries** (the `ArmPub` of ruling 189, key
part). Every field is fixed by the configuration (R4.9) or the plan (R4.3); each is an
INSTANTIATION OBLIGATION. The witness types `WF`, `WS₁`, `WJ`, `WS₂`, `WTl` are the byte-level parts
of the steps' witnesses. -/
structure ArmTPub (WF WS₁ WJ WS₂ WTl : Type) where
  /-- the one-time chain's plan (`firstEndOk one s₁`, upstream `Johnson/Desc/Key/Chain1.lean:76`) -/
  one : OnBytes.Params.OneTime
  /-- the key file's codes and linear shape (`z.codes`, `z.once.shape`, upstream
  `Johnson/Desc/Key/Desc.lean:69-75`) -/
  codesT : OnBytes.Codes
  shapeT : OnBytes.Params.LinShape
  /-- the key chain 1's start state `chainStart Z.k.oneTime.codes {}` (a plan constant,
  `Desc.lean:68`) -/
  start₁T : VerifiableInference.Desc.Key.FirstState
  /-- the chain labels and parameters' digests of the key file's three chains (constants; plan
  bytes, hash 169) -/
  labT₁ : ℕ
  labT₂ : ℕ
  labT₃ : ℕ
  pdT₁ : ByteArray
  pdT₂ : ByteArray
  pdT₃ : ByteArray
  /-- whether key chains 1 and 3 read 32 random bytes from the file (the chain spec's
  `rand = .inFile`; plan) -/
  inFileT₁ : Bool
  inFileT₃ : Bool
  /-- **`front`'s checks** on the front record and witness: `idOk`, tokens below `V`, `seed0`, the
  key's `okStart` (`instanceOk`, `K14.okKey`), the front silent part (`bnd-key-steps.md` §1).
  INSTANTIATION OBLIGATION. -/
  frontOk : FrontRec → WF → Bool
  /-- **key chain 1's statement**: `KeyParsed.firstStm D F` (upstream `Fmt/ChainStm.lean:249`).
  INSTANTIATION OBLIGATION. -/
  stmtT₁ : FrontRec → WF → Option ByteArray
  /-- the table key of the key file's instance, for `start₂ = K14.first codes key`
  (`Desc.lean:69`). INSTANTIATION OBLIGATION. -/
  keyOf : FrontRec → OnBytes.TableKey
  /-- **key chain 1's seal** from its end carry and the sealing round's witness (`withEmptySealRound`,
  `Block.lean:745`). INSTANTIATION OBLIGATION. -/
  sealT₁Of : ChainCarry → WS₁ → Option ByteArray
  /-- **the key file's shared chain**: statement `KeyParsed.sharedStmW` (`Fmt/ChainStm.lean:286`),
  its given random bytes, the join value `cS`, after the join silent part `j.answers = ansL rcd`.
  INSTANTIATION OBLIGATION. -/
  sharedT : FrontRec → ByteArray → WJ → Option (ByteArray × ByteArray × _root_.Iop.Dig 256)
  /-- **key chain 2's seal** from its end carry and its last round's witness (`sealOf`).
  INSTANTIATION OBLIGATION. -/
  sealT₂Of : ChainCarry → WS₂ → Option ByteArray
  /-- **`seedJ`** on the leaf pair (`seedE … leafCm leafRcd.1`, upstream `Johnson/PV/KitWholeF.lean:63-64`).
  INSTANTIATION OBLIGATION. -/
  seedJOk : FrontRec → Bool
  /-- **the link chain's start** at `tl`: its first state, carry and context (`stagesWL`, upstream
  `Johnson/Top/Fire/Code/VerifyVFastStepsD.lean:56-64`; the link chain's `startChainW`).
  INSTANTIATION OBLIGATION; not traced. -/
  linkStart : FrontRec → WTl → Option (_root_.Desc.K15.St × ChainCarry × RunCtx)

/-- A key chain's context: run value, statement, senders, no declared data. -/
def ctxK (run statement : ByteArray) (taken : List (ℕ × Sent)) : RunCtx :=
  ⟨run, statement, taken, ByteArray.empty⟩

/-- **`front`'s witness**: key chain 1's 32 random bytes (read only if `inFileT₁`) and the rest. -/
structure FrontW (WF : Type) where
  run₁ : ByteArray
  rest : WF

/-- **The `front` step** (position 0). Provenance: `P` only. Refusals: arm T not `.pre`; the front
checks; key chain 1's statement not made; the head refused. Writes `armT := .p1 start₁ c₁ ctx₁`. -/
def stepFront {WF WS₁ WJ WS₂ WTl : Type} (P : ArmTPub WF WS₁ WJ WS₂ WTl) (w : FrontW WF)
    (s : RunSt) : Option RunSt :=
  match s.armT with
  | .pre =>
    if P.frontOk s.front w.rest = true then
      match P.stmtT₁ s.front w.rest with
      | none => none
      | some st₁ =>
        (headOfO P.labT₁ P.pdT₁ st₁ (if P.inFileT₁ then some w.run₁ else none)).map fun cr =>
          s.putT (.p1 P.start₁T cr.1 (ctxK cr.2 st₁ []))
    else none
  | _ => none

theorem stepFront_eq_some {WF WS₁ WJ WS₂ WTl : Type} (P : ArmTPub WF WS₁ WJ WS₂ WTl)
    (w : FrontW WF) (s s' : RunSt) :
    stepFront P w s = some s' ↔
      ∃ st₁ c₁ run₁, s.armT = .pre ∧ P.frontOk s.front w.rest = true ∧
        P.stmtT₁ s.front w.rest = some st₁ ∧
        headOfO P.labT₁ P.pdT₁ st₁ (if P.inFileT₁ then some w.run₁ else none) = some (c₁, run₁) ∧
        s' = s.putT (.p1 P.start₁T c₁ (ctxK run₁ st₁ [])) := by
  unfold stepFront
  constructor
  · intro h
    split at h
    · rename_i hT
      split at h
      · rename_i hok
        split at h
        · exact absurd h (by simp)
        · rename_i st₁ hst
          obtain ⟨⟨c₁, run₁⟩, hcr, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨st₁, c₁, run₁, hT, hok, hst, hcr, rfl⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rintro ⟨st₁, c₁, run₁, hT, hok, hst, hcr, rfl⟩
    rw [hT]
    simp only [hok, if_true, hst, hcr, Option.map_some]

/-- **The `tc12` step.** Provenance: `P` only. Refusals: arm T not in phase 1; `firstEndOk` (made
here, kept as `KeyFinFacts`); `s₁.lin = none` (earlier than upstream's `start₃`, sound: upstream
refuses there); key chain 1's seal; the shared chain not made; the head refused. Writes
`armT := .p2 ⟨e₁, cS, K14.first codes key, c₂, sent₁, seal₁, ctx₂⟩`. -/
def stepTc12 {WF WS₁ WJ WS₂ WTl : Type} (P : ArmTPub WF WS₁ WJ WS₂ WTl) (w : C12W WS₁ WJ)
    (s : RunSt) : Option RunSt :=
  match s.armT with
  | .p1 s₁ c ctx₁ =>
    if VerifiableInference.Desc.Key.firstEndOk P.one s₁ = true then
      match EndT.of? s₁ with
      | none => none
      | some e₁ =>
        match P.sealT₁Of c w.sealW with
        | none => none
        | some seal₁ =>
          match P.sharedT s.front seal₁ w.joinW with
          | none => none
          | some (st₂, rnd₂, cS) =>
            (headOfO P.labT₂ P.pdT₂ st₂ (some rnd₂)).map fun cr =>
              s.putT (.p2 ⟨e₁, cS, _root_.Desc.K14.first P.codesT (P.keyOf s.front), cr.1,
                ⟨ctx₁.run, c.roots⟩, seal₁, ctxK cr.2 st₂ []⟩)
    else none
  | _ => none

theorem stepTc12_eq_some {WF WS₁ WJ WS₂ WTl : Type} (P : ArmTPub WF WS₁ WJ WS₂ WTl)
    (w : C12W WS₁ WJ) (s s' : RunSt) :
    stepTc12 P w s = some s' ↔
      ∃ s₁ c ctx₁ e₁ seal₁ st₂ rnd₂ cS c₂ run₂, s.armT = .p1 s₁ c ctx₁ ∧
        VerifiableInference.Desc.Key.firstEndOk P.one s₁ = true ∧ EndT.of? s₁ = some e₁ ∧
        P.sealT₁Of c w.sealW = some seal₁ ∧ P.sharedT s.front seal₁ w.joinW = some (st₂, rnd₂, cS) ∧
        headOfO P.labT₂ P.pdT₂ st₂ (some rnd₂) = some (c₂, run₂) ∧
        s' = s.putT (.p2 ⟨e₁, cS, _root_.Desc.K14.first P.codesT (P.keyOf s.front), c₂,
          ⟨ctx₁.run, c.roots⟩, seal₁, ctxK run₂ st₂ []⟩) := by
  unfold stepTc12
  constructor
  · intro h
    split at h
    · rename_i s₁ c ctx₁ hT
      split at h
      · rename_i hf
        split at h
        · exact absurd h (by simp)
        · rename_i e₁ he
          split at h
          · exact absurd h (by simp)
          · rename_i seal₁ hseal
            split at h
            · exact absurd h (by simp)
            · rename_i st₂ rnd₂ cS hsh
              obtain ⟨⟨c₂, run₂⟩, hcr, rfl⟩ := Option.map_eq_some_iff.mp h
              exact ⟨s₁, c, ctx₁, e₁, seal₁, st₂, rnd₂, cS, c₂, run₂, hT, hf, he, hseal, hsh, hcr, rfl⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rintro ⟨s₁, c, ctx₁, e₁, seal₁, st₂, rnd₂, cS, c₂, run₂, hT, hf, he, hseal, hsh, hcr, rfl⟩
    rw [hT]
    simp only [hf, if_true, he, hseal, hsh, hcr, Option.map_some]

/-- Key chain 3's context: two senders (key chain 1's trees; the shared chain's with its roots). -/
def ctxT₃ (x : ArmT2) (run statement : ByteArray) : RunCtx :=
  ctxK run statement [(1, ⟨x.sent₁.run, x.sent₁.roots⟩), (2, ⟨x.ctx.run, x.carry.roots⟩)]

/-- **The `tc23` step.** Provenance: `P` only. Refusals: arm T not in phase 2; `K14.ended` none;
`start₃E` an error (upstream `Johnson/Desc/Key/Desc.lean:70-75`); key chain 2's seal; `secondStm`
none; the head refused. Writes `armT := .p3 s₃ c₃ ctx₃`. -/
def stepTc23 {WF WS₁ WJ WS₂ WTl : Type} (P : ArmTPub WF WS₁ WJ WS₂ WTl) (w : C23W WS₂)
    (s : RunSt) : Option RunSt :=
  match s.armT with
  | .p2 x =>
    match _root_.Desc.K14.ended x.st with
    | none => none
    | some e₂ =>
      match VerifiableInference.Desc.Third.start₃E P.codesT P.shapeT x.e₁.first.1 x.e₁.first.2.1
          x.e₁.first.2.2.1 x.e₁.lin.w x.e₁.lin.own x.e₁.lin.mask x.e₁.first.2.2.2
          (VerifiableInference.Desc.Third.sharedOfEnd e₂) with
      | .error _ => none
      | .ok s₃ =>
        match P.sealT₂Of x.carry w.last₂ with
        | none => none
        | some seal₂ =>
          match Fmt.secondStm x.seal₁ seal₂ with
          | none => none
          | some st₃ =>
            (headOfO P.labT₃ P.pdT₃ st₃ (if P.inFileT₃ then some w.run₃ else none)).map fun cr =>
              s.putT (.p3 s₃ cr.1 (ctxT₃ x cr.2 st₃))
  | _ => none

theorem stepTc23_eq_some {WF WS₁ WJ WS₂ WTl : Type} (P : ArmTPub WF WS₁ WJ WS₂ WTl)
    (w : C23W WS₂) (s s' : RunSt) :
    stepTc23 P w s = some s' ↔
      ∃ x e₂ s₃ seal₂ st₃ c₃ run₃, s.armT = .p2 x ∧ _root_.Desc.K14.ended x.st = some e₂ ∧
        VerifiableInference.Desc.Third.start₃E P.codesT P.shapeT x.e₁.first.1 x.e₁.first.2.1
          x.e₁.first.2.2.1 x.e₁.lin.w x.e₁.lin.own x.e₁.lin.mask x.e₁.first.2.2.2
          (VerifiableInference.Desc.Third.sharedOfEnd e₂) = .ok s₃ ∧
        P.sealT₂Of x.carry w.last₂ = some seal₂ ∧ Fmt.secondStm x.seal₁ seal₂ = some st₃ ∧
        headOfO P.labT₃ P.pdT₃ st₃ (if P.inFileT₃ then some w.run₃ else none) = some (c₃, run₃) ∧
        s' = s.putT (.p3 s₃ c₃ (ctxT₃ x run₃ st₃)) := by
  unfold stepTc23
  constructor
  · intro h
    split at h
    · rename_i x hx
      split at h
      · exact absurd h (by simp)
      · rename_i e₂ he
        split at h
        · exact absurd h (by simp)
        · rename_i s₃ hs
          split at h
          · exact absurd h (by simp)
          · rename_i seal₂ hseal
            split at h
            · exact absurd h (by simp)
            · rename_i st₃ hst
              obtain ⟨⟨c₃, run₃⟩, hcr, rfl⟩ := Option.map_eq_some_iff.mp h
              exact ⟨x, e₂, s₃, seal₂, st₃, c₃, run₃, hx, he, hs, hseal, hst, hcr, rfl⟩
    · exact absurd h (by simp)
  · rintro ⟨x, e₂, s₃, seal₂, st₃, c₃, run₃, hx, he, hs, hseal, hst, hcr, rfl⟩
    rw [hx]
    simp only [he, hs, hseal, hst, hcr, Option.map_some]

/-- **The `tl` step.** Provenance: `P` only. Refusals: arm T not in phase 3 or arm L not `.pre`;
`fin₃ s₃` (upstream `Johnson/Desc/Key/Desc.lean:79`; `firstEndOk` is not re-checked: it is the fact
`KeyFinFacts` made at `tc12`); `seedJ`; the link chain's start. Writes `armT := .done`,
`armL := .run l₀ c₀ ctxL`. -/
def stepTl {WF WS₁ WJ WS₂ WTl : Type} (P : ArmTPub WF WS₁ WJ WS₂ WTl) (w : WTl) (s : RunSt) :
    Option RunSt :=
  match s.armT, s.armL with
  | .p3 s₃ _ _, .pre =>
    if VerifiableInference.Desc.Third.fin₃ s₃ = true ∧ P.seedJOk s.front = true then
      (P.linkStart s.front w).map fun l => (s.putT .done).putL (.run l.1 l.2.1 l.2.2)
    else none
  | _, _ => none

theorem stepTl_eq_some {WF WS₁ WJ WS₂ WTl : Type} (P : ArmTPub WF WS₁ WJ WS₂ WTl) (w : WTl)
    (s s' : RunSt) :
    stepTl P w s = some s' ↔
      ∃ s₃ c R l₀ c₀ ctxL, s.armT = .p3 s₃ c R ∧ s.armL = .pre ∧
        VerifiableInference.Desc.Third.fin₃ s₃ = true ∧ P.seedJOk s.front = true ∧
        P.linkStart s.front w = some (l₀, c₀, ctxL) ∧
        s' = (s.putT .done).putL (.run l₀ c₀ ctxL) := by
  unfold stepTl
  constructor
  · intro h
    split at h
    · rename_i s₃ c R hT hL
      split at h
      · rename_i hg
        obtain ⟨⟨l₀, c₀, ctxL⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨s₃, c, R, l₀, c₀, ctxL, hT, hL, hg.1, hg.2, hl, rfl⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rintro ⟨s₃, c, R, l₀, c₀, ctxL, hT, hL, hf, hj, hl, rfl⟩
    rw [hT, hL]
    simp only [hf, hj, and_self, if_true, hl, Option.map_some]

/-! ## The two refusing identities and the assembled `QSteps.bnd` -/

/-- **The `lE` step**: the identity. The link chain's end tests that the design note put here
(`bnd-arm-steps.md` §1, "possible split") are made at `lb` (`ArmLbPub.linkEndOk`), which reads the
same state; `lE` keeps its position so `Layout` is unchanged. -/
def stepLE (s : RunSt) : Option RunSt := some s

/-- **The `fin` step**: a refusing identity. Upstream's `fin x s₁ s₂ s₃` (`Johnson/Desc/ProofFile/
Frames1.lean:229-231`) is `finAsked x.asked s₁ && s₁.req == words32 … && (ended s₂).isSome && fin₃ s₃`;
the first two are refused at `c12` (kept as `FinAskedFacts`), the third at `c23`; here `fin₃ s₃`
(`Third/State.lean:207`). -/
def stepFin (s : RunSt) : Option RunSt :=
  match s.armB with
  | .p3 x => if VerifiableInference.Desc.Third.fin₃ x.s = true then some s else none
  | _ => none

theorem stepFin_eq_some (s s' : RunSt) :
    stepFin s = some s' ↔ ∃ x, s.armB = .p3 x ∧ VerifiableInference.Desc.Third.fin₃ x.s = true ∧ s' = s := by
  unfold stepFin
  constructor
  · intro h
    split at h
    · rename_i x hx
      split at h
      · rename_i hf
        exact ⟨x, hx, hf, (Option.some.inj h).symm⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rintro ⟨x, hx, hf, rfl⟩
    rw [hx]
    simp only [hf, if_true]

/-- **The boundary witness**: one record for every boundary position (a position reads its own
field; the others are unread). -/
structure BndW (WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB : Type) where
  front : FrontW WF
  tc12 : C12W WS₁ WJ
  tc23 : C23W WS₂
  tl : WTl
  lb : LbW WLb
  c12 : C12W W₁ WJB
  c23 : C23W W₂

/-- **`QSteps.bnd`, concrete**: the step of each boundary position of `Layout`. A block position
never reaches `bnd` (`Q.stepAt` sends it to its chain), so its value here is never read. Provenance:
the three configuration records only. -/
def bndAt {WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB : Type} (y : Layout) (PT : ArmTPub WF WS₁ WJ WS₂ WTl)
    (PL : ArmLbPub WLb) (PB : ArmBPub W₁ W₂ WJB) (k : ℕ) (s : RunSt)
    (w : BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB) : Option RunSt :=
  match y.posAt k with
  | .front => stepFront PT w.front s
  | .tc12 => stepTc12 PT w.tc12 s
  | .tc23 => stepTc23 PT w.tc23 s
  | .tl => stepTl PT w.tl s
  | .lE => stepLE s
  | .lb => stepLb PL w.lb s
  | .c12 => stepC12 PB w.c12 s
  | .c23 => stepC23 PB w.c23 s
  | .fin => stepFin s
  | _ => none

/-- **The steps of `Q`, concrete at the boundaries**: the chains `C` and `bndAt`. -/
def qSteps {WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB : Type} (y : Layout) (C : QChains)
    (PT : ArmTPub WF WS₁ WJ WS₂ WTl) (PL : ArmLbPub WLb) (PB : ArmBPub W₁ W₂ WJB) :
    QSteps (fun _ => BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB) where
  C := C
  bnd k s w := bndAt y PT PL PB k s w

section Bnd

variable {WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB : Type} (y : Layout) (PT : ArmTPub WF WS₁ WJ WS₂ WTl)
  (PL : ArmLbPub WLb) (PB : ArmBPub W₁ W₂ WJB) (s : RunSt)
  (w : BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB)

theorem bndAt_front : bndAt y PT PL PB 0 s w = stepFront PT w.front s := by
  unfold bndAt; rw [Layout.posAt_front]
theorem bndAt_tc12 : bndAt y PT PL PB y.tc12 s w = stepTc12 PT w.tc12 s := by
  unfold bndAt; rw [Layout.posAt_tc12]
theorem bndAt_tc23 : bndAt y PT PL PB y.tc23 s w = stepTc23 PT w.tc23 s := by
  unfold bndAt; rw [Layout.posAt_tc23]
theorem bndAt_tl : bndAt y PT PL PB y.tl s w = stepTl PT w.tl s := by
  unfold bndAt; rw [Layout.posAt_tl]
theorem bndAt_lE : bndAt y PT PL PB y.lE s w = stepLE s := by
  unfold bndAt; rw [Layout.posAt_lE]
theorem bndAt_lb : bndAt y PT PL PB y.lb s w = stepLb PL w.lb s := by
  unfold bndAt; rw [Layout.posAt_lb]
theorem bndAt_c12 : bndAt y PT PL PB y.c12 s w = stepC12 PB w.c12 s := by
  unfold bndAt; rw [Layout.posAt_c12]
theorem bndAt_c23 : bndAt y PT PL PB y.c23 s w = stepC23 PB w.c23 s := by
  unfold bndAt; rw [Layout.posAt_c23]
theorem bndAt_fin : bndAt y PT PL PB y.fin s w = stepFin s := by
  unfold bndAt; rw [Layout.posAt_fin]

end Bnd

end FlashVerify.Front.RunSt.Bnd
