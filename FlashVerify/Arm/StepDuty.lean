import FlashVerify.Arm.SealTie
import FlashVerify.Arm.Chain
import FlashVerify.Arm.View

/-!
# Arm ties: the arm step's duty record

One record per kind of premise that the drafts leave for `armBAt_of_six`'s h1, h2 and h5:

* `ArmStepDuty` (kind a): every check the arm step (with `lb`/`c12`) must refuse on.
  - the witness-format refusals of `pi_of_file`: per-round item kinds (`k₁`–`k₃`), the seal round
    has no items (`sealEmpty`), run values, `pJ.run`, `p3`, `cfg` are 32 bytes, `pJ.answers =
    pF.answers`, the binding tree fits `sB` (`hslot`, `hpath`, `hplaces`, `hsalt`);
  - the opened leaves pass the slot plan (`hL`, the arm step's `opensOK`);
  - h2's refusals: opened leaves the reads don't want (`hw`), the opening salts' size (`hT`, `hEs`);
    `hsz` follows from `z₁` and the public `sFS = 256`;
  - h5's refusals: the closing value is the seal the first chain's last round drew (`hseal`, the
    `SealDuty` closing equation), the joining query passes `Qg` (`hQg`), the binding root is computed
    from the seal (`hroot`), the binding tree's sizes (`hcl`, `hp`; the rest are shared with
    `pi_of_file`'s).
* `ArmPublic` (kind c): public plan and family facts.
* `ArmFromChain` (kind b): facts the earlier chunks (chain replay, chain 1's `whole_line`) give.

`armDuty_bridge`: the three records give h1 (`chainBX … = some z`), h2 (`strictBBX … = true`) and
h5 (`reqPart … = true`) of `armBAt_of_six`, at the proof `π` typed from the witnesses
(`toBPrfW … = some π`, which exists by `pi_of_file`: `armDuty_pi`).
`armDuty_accept`: h6 (`accept` at the same `z`, via `accept_of_runs`) and the want/slot matching
(`wants_slots` per chain, under the public `RoundSlots`), from `ArmStepDuty6` (a: `carriesOf`,
`silent`, block rounds = rounds read, round counts, `WantHolds`), `ArmPublic6` (c: `RoundSlots`,
the blocks' declared rounds, `RoundMatch`) and `ArmFromChain6` (b: `glue = z`, `SentK` and per
stretch `SentLo`/`SentSh`, `passSL`, `fullOf`, draws = rounds read, the block runs and `ArmEnds`,
the slot zip's length/roots prefix). The three views come from `viewOf_chain` (stretch reads by
`readsTabs_of`, round views by `rvT_lo`/`rvT_sh` at `pi_of_tail`'s plain parts).
Not here: h3/h3n/h3w/h4 (forests, named inputs of `armBAt_of_six`).
**Stored openings.** `ArmWit` has no free stored list: it carries the opened `leaves`, and
`ArmWit.ext` builds the file's stored openings from `StoredZip.storedOf (wants.zip w.leaves)` (the
table wants' leaves at their own places; `wants` is `wantsAll … ρ`). `hL` is the (a) premise that
these leaves passed `opensOK`'s slot plan. Not yet done: `hL` still has to be instantiated at the
real run (`w.leaves` = the run's checked `BlockWit` leaves); that `ArmWit`/run tie does not exist yet.
`ArmWit.trees` (the opening tables) is still a free field, not covered by this.
`cfgB` (binding config) is kept apart from the file's `cfg`; an equation can be added as a public
fact.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Arm

namespace StoredZip

/-- The leaf of a zip pair if it is a table want's leaf at the want's own place. -/
def tableLeaf : OnBytes.Maker.Want × FlashVerify.Contract.OpenedLeaf →
    Option FlashVerify.Contract.OpenedLeaf
  | (.table _ x, l) => if x = l.pos then some l else none
  | (.tree _ _, _) => none

/-- **The file's stored leaves, derived from the checked zip**: the table wants' leaves, in the
zip's order (the slot plan's). The only definition; `StoredZip.lean` proves its laws. -/
def storedOf (z : List (OnBytes.Maker.Want × FlashVerify.Contract.OpenedLeaf)) :
    List FlashVerify.Contract.OpenedLeaf :=
  z.filterMap tableLeaf

end StoredZip

section StepDuty
open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Joined.K
  TypedOracleCompiler.Compile.Batch
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Iop (Dig)
open _root_.Run _root_.Run.PQ _root_.Compile.Joined
open TypedOracleCompiler.Run.PQ
open OnBytes.Maker OnBytes.Maker.Page
open OnBytes.Params (Rounds)
open OnBytes.Prover.Print (RootsFit)
open VerifiableInference.Desc (itemOf)

/-- **The arm step's witnesses**, as `pi_of_file` takes them, plus the closing value (the first
chain's seal). The stored openings are not a field: `leaves` are the opened leaves the arm step's
`opensOK` checks against the slot plan, and the stored list is derived from them (`ArmWit.ext`). -/
structure ArmWit where
  pF : FrontMsg (List OnBytes.E)
  pJ : JoinMsg (List OnBytes.E) ByteArray
  p3 : ByteArray
  trees : List (ℕ × List FlashVerify.Contract.OpenedLeaf)
  /-- the opened leaves, the list the arm step's `opensOK` checks (`ArmStepDuty.hL`) -/
  leaves : List FlashVerify.Contract.OpenedLeaf
  salt : ByteArray
  path : List ByteArray
  run₁ : ByteArray
  ros₁ : List Fmt.RoundOut
  ros₂ : List Fmt.RoundOut
  ros₃ : List Fmt.RoundOut
  sO : Fmt.RoundOut
  pl : OnBytes.Proof.Place
  cfg : ByteArray
  closing : ByteArray

/-- The opening tables made from the witnesses (`tabsOf`). -/
abbrev ArmWit.tabs (D : WholeD) (w : ArmWit) : List (ℕ × List (ℕ × Row3)) :=
  tabsOf (runOfTree D w.run₁ w.pJ.run w.p3) w.trees

/-- The stored openings made from the witnesses (`extOf`), at the stored list DERIVED from the
checked leaves: `storedOf (wants.zip w.leaves)`, the table wants' leaves at their own places. -/
abbrev ArmWit.ext (D : WholeD) (wants : List Want) (w : ArmWit) :
    (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX) :=
  extOf D.a w.cfg (StoredZip.storedOf (wants.zip w.leaves))

/-- The three chains as read (`tailOf`). -/
abbrev ArmWit.tail (w : ArmWit) : OnBytes.Proof.TailRead :=
  tailOf w.run₁ w.ros₁ w.ros₂ w.ros₃ w.sO w.pl

variable {I X : Type} {L : BatchProtocolWithLeafBody I X} (C : CK) (K : ℕ)
  (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (a : ℕ) (R₁ R₂ R₃ : Rounds)
  (tF : FrontMsg (List OnBytes.E)) (tJ : JoinMsg (List OnBytes.E) ByteArray) (t3 : ByteArray)
  {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)

local notation "Dw" => WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)
local notation "Dd" => wholeDesc C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3 silent run
local notation "Wq" => wqWhole C K chal (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3 silent run
local notation "Ch" => chainsOf C (WholeD.of a (OnBytes.Three.Whole.of R₁ R₂ R₃)) tF tJ t3

/-- **The arm step's refusal duties (kind a).** The arm step (with `lb`/`c12`) refuses unless all
of these hold of its witnesses `w`, at the binding shape `s` (`sB`), the binding config `cfgB`,
the opening salt size `sMT`, the carrier's listed leaves `keys`, the chain's end value `ρ`, and the
slot plan `plan` (in the block context `XB`) that `opensOK` checks the opened leaves against. -/
structure ArmStepDuty (g : Fam (typedOracleFamily 256 (K + 1) L))
    (embP : PlainPart (Ch).sh (Ch).ann → PlainPart (shapeOf L .onl) (annOf L .onl))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi) (π : OneProtocolProof 256 (Dd).batch)
    (Qg : JoiningRoundQuery 256 L .onl → Prop)
    (w : ArmWit) (s : OnBytes.Params.LinBindingShape) (cfgB : ByteArray) (sMT : ℕ)
    (keys : ℕ → List ℕ) (ρ : Rho (Ch).sh) (XB : BCtx) (plan : List Slot) : Prop where
  /-- item kinds per round, chain 1 (`readRound`) -/
  k₁ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) => o.vals.map itemOf = d.items)
    (toRDs (Dw).ds₁) w.ros₁
  /-- item kinds per round, chain 2 -/
  k₂ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) => o.vals.map itemOf = d.items)
    (toRDs (Dw).ds₂) w.ros₂
  /-- item kinds per round, chain 3 -/
  k₃ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) => o.vals.map itemOf = d.items)
    (toRDs (Dw).ds₃) w.ros₃
  /-- the seal round has no items -/
  sealEmpty : w.sO.vals = []
  /-- 32-byte run value of chain 1 -/
  z₁ : w.run₁.size = 32
  /-- 32-byte `pJ.run` -/
  z₂ : w.pJ.run.size = 32
  /-- 32-byte `p3` -/
  z₃ : w.p3.size = 32
  /-- 32-byte `cfg` -/
  zc : w.cfg.size = 32
  /-- the joining round repeats the front's answers -/
  hans : w.pJ.answers = w.pF.answers
  /-- binding tree fits `sB`: place -/
  hslot : w.pl.place < 2 ^ s.logLeaves
  /-- binding tree fits `sB`: path length -/
  hpath : w.path.length = s.logLeaves
  /-- binding tree fits `sB`: places -/
  hplaces : w.pl.places = 2 ^ s.logLeaves
  /-- binding tree fits `sB`: salt size -/
  hsalt : w.salt.size = s.saltBytes
  /-- binding tree fits `sB`: 32-byte path nodes -/
  hp : ∀ q ∈ w.path, q.size = 32
  /-- 32-byte closing value -/
  hcl : w.closing.size = 32
  /-- h5 (`SealDuty`): the closing value is the digest the first chain's seal round drew -/
  hseal : w.sO.drawn.digest = some w.closing
  /-- h5 (`SealDuty`): at each end value of chain 1 the joining query passes `Qg` -/
  hQg : ∀ (a' : Out 256 (Ch).c₁) (ρ₁ : Bits),
    (run₁ .onl (Dd) (Wq) embP xin cms x π).det g = some a' → a'.2.2 = .loc ρ₁ →
    Qg (qSeal₁ .onl (Dd) embP π ρ₁ (rtJ (Dd) (Wq) π a'))
  /-- h5: the binding root is computed from the seal -/
  hroot : w.pl.root =
    OnBytes.TieK.rootOf cfgB (Fmt.bindLeaf s.logLeaves w.pl.place cfgB w.closing w.salt) w.pl.place
      w.path
  /-- h2: opening-table salts have `sMT` bits -/
  hT : TabSaltLen sMT (w.tabs (Dw))
  /-- h2: stored openings' salts have `sMT` bits -/
  hEs : ∀ p op, w.ext (Dw) (wantsAll C (Dw) tF tJ t3 ρ) p = some op → op.salt.length = sMT
  /-- h2: refuse opened leaves that the reads don't want -/
  hw : ∀ n j, j ∈ keys n → (n, j) ∈ leafWants (wantsAll C (Dw) tF tJ t3 ρ)
  /-- (a) the arm step's `opensOK` (`opensOK_spec`): the opened leaves pass the slot plan. This is
  what makes the derived stored list (`ArmWit.ext`) checked data. -/
  hL : List.Forall₂ (fun p l => slotOK XB p l = true) plan w.leaves

/-- **The public facts (kind c)** the bridge uses. -/
structure ArmPublic (g : Fam (typedOracleFamily 256 (K + 1) L)) (O : ByteArray → ByteArray)
    (P₁ : Fmt.Plan) (F : FileJ L .onl) (Q : FbIn 256 L .onl → Prop)
    (Qg : JoiningRoundQuery 256 L .onl → Prop) (rs₁ : List Fmt.Round) (c₁ : Fmt.Chain)
    (PS : Fmt.Plan) (rS : Fmt.Round) (s : OnBytes.Params.LinBindingShape) (cfgB : ByteArray)
    (sFS : ℕ) (wl : WireELess (oneExternalString (2 ^ (Dw).a) SgX))
    (listed : List (oneExternalString (2 ^ (Dw).a) SgX).Pos)
    (rdE : List (oneExternalString (2 ^ (Dw).a) SgX).Pos) (w : ArmWit) (ρ : Rho (Ch).sh) : Prop where
  /-- the data's rounds have as many root items as trees -/
  hR : RootsFit (Dw)
  /-- the run value's bit size -/
  hsFS : sFS = 256
  hO : ∀ s, (O s).size = 32
  hkit₁ : KitFits P₁.field C K chal
  /-- the seal round's plan: sealed, no items, draws nothing else, no work -/
  hk : rS.kind = .sealed
  hi : rS.items = []
  h1 : rS.entry.poss = 0
  h2 : rS.entry.trits = 0
  h3 : rS.entry.drawE = 0
  h4 : rS.entry.drawNZ = 0
  hw0 : rS.entry.work = 0
  /-- the speaking family -/
  S : SpeaksQ g .onl F O Q Qg
  hlab : F.lab₁ = c₁.label
  hJ₁ : F.J = c₁.round + rs₁.length + 1
  hJ : F.J = 0 + (Ch).c₁.length
  /-- the request tree's laws at the family -/
  hN : NodeCoded g cfgB
  hL : LeafCoded g s.logLeaves cfgB s.saltBytes
    (fun place s' => OnBytes.Maker.rsOf (2 ^ s.logLeaves + place) s')
  /-- listed stored leaves with an opening are read -/
  hEr : ∀ p ∈ listed, w.ext (Dw) (wantsAll C (Dw) tF tJ t3 ρ) p ≠ none → (haveI := wl.dec; rdE.contains p) = true

/-- **The facts from the earlier chunks (kind b)**: the chain replay's value `z`, chain 1's
`whole_line` premises, the seal round's trace, the roots count and that the chain has joined. -/
structure ArmFromChain (g : Fam (typedOracleFamily 256 (K + 1) L)) (O : ByteArray → ByteArray)
    (P₁ : Fmt.Plan)
    (embP : PlainPart (Ch).sh (Ch).ann → PlainPart (shapeOf L .onl) (annOf L .onl))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi) (π : OneProtocolProof 256 (Dd).batch)
    (z : Out 256 (Ch).sh) (rs₁ : List Fmt.Round) (c₁ : Fmt.Chain) (ro₁ : Array ByteArray)
    (PS : Fmt.Plan) (rS : Fmt.Round) (rootsS : Array ByteArray) (w : ArmWit) : Prop where
  /-- the chain replay -/
  hz : (recomputeChainOfProof .onl (Dd).batch (Wq) embP xin cms x π).det g = some z
  F₁ : StretchFacts O P₁ C K (toRDs (Dw).ds₁) rs₁ w.ros₁ c₁ ro₁ (pls₁ (Dd) π).2
  R₁' : RowEnd (fun _ => L) C K g .onl O c₁.label (toRDs (Dw).ds₁)
      (fun z => embL₁ (rF := plainRS _ tF) (rJ := plainRS _ tJ) (r3 := plainRS _ t3)
        (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
        (ds₃ := toRDs (Dw).ds₃) embP (Sum.inr z)) (0 + 1) (c₁.round + 1)
  zρ : c₁.rho.size = 32
  s0 : (g (OracleName.fb .onl) (⟨0, .f1 cms ((xin x).map L.early) π.salt, [],
                embL₁ (rF := plainRS _ tF) (rJ := plainRS _ tJ) (r3 := plainRS _ t3)
                  (aJ := RAnn.ofShared .sh _) (ds₁ := toRDs (Dw).ds₁) (ds₂ := toRDs (Dw).ds₂)
                  (ds₃ := toRDs (Dw).ds₃) embP (Sum.inl (Sum.inr (pls₁ (Dd) π).1))⟩ :
                  FbIn 256 L .onl) :
      (Fin (K + 1) → Dig 256) × Dig 256).2 = bytesToDig c₁.rho
  hl₁ : xin x = none ∨ ∀ k, k < (toRDs (Dw).ds₁).length → L.late ≠ some (0 + 1 + k)
  /-- the seal round's trace behind the first stretch -/
  hTS : TraceL (Fmt.HO O) PS [rS] [w.sO] (endOf (Fmt.HO O) rs₁ w.ros₁ c₁) rootsS
  /-- the chain took enough roots -/
  hroots : π.roots.length ≤ RootsOfChain.count (Ch).sh z.2.1
  /-- the chain has joined -/
  hph : z.2.2.slotVal.isSome = true

/-- **The typed proof exists** where the arm step's witness-format duties hold (`pi_of_file`). -/
theorem armDuty_pi {g : Fam (typedOracleFamily 256 (K + 1) L)}
    {embP : PlainPart (Ch).sh (Ch).ann → PlainPart (shapeOf L .onl) (annOf L .onl)}
    {xin : Xi → Option X} {cms : List (Dig 256)} {x : Xi} {π₀ : OneProtocolProof 256 (Dd).batch}
    {Qg : JoiningRoundQuery 256 L .onl → Prop} {w : ArmWit} {s : OnBytes.Params.LinBindingShape}
    {cfgB : ByteArray} {sMT : ℕ} {keys : ℕ → List ℕ} {ρ : Rho (Ch).sh} {XB : BCtx}
    {plan : List Slot}
    (hR : RootsFit (Dw))
    (hd : ArmStepDuty C K chal a R₁ R₂ R₃ tF tJ t3 silent run g embP xin cms x π₀ Qg w s cfgB sMT
      keys ρ XB plan) :
    ∃ π, toBPrfW C (Dw) tF tJ t3 silent run w.pF w.pJ w.p3 (w.tabs (Dw))
        (w.ext (Dw) (wantsAll C (Dw) tF tJ t3 ρ)) w.salt w.path w.tail = some π ∧
      π.roots = rootsD w.ros₁ ++ (rootsD w.ros₂ ++ (rootsD w.ros₃ ++ [])) :=
  let ⟨π, hπ, hr, _⟩ := pi_of_file C (Dw) tF tJ t3 silent run hR w.cfg s w.pF w.pJ w.p3 w.trees
    (StoredZip.storedOf ((wantsAll C (Dw) tF tJ t3 ρ).zip w.leaves)) w.salt w.path w.run₁ w.ros₁ w.ros₂ w.ros₃ w.sO w.pl hd.sealEmpty hd.k₁ hd.k₂ hd.k₃
    hd.z₁ hd.z₂ hd.z₃ hd.zc hd.hans hd.hslot hd.hpath hd.hplaces hd.hsalt
  ⟨π, hπ, hr⟩

/-- **The bridge**: the arm step's duties, the public facts and the earlier chunks' facts give
h1, h2 and h5 of `armBAt_of_six` at the proof typed from the witnesses. -/
theorem armDuty_bridge (g : Fam (typedOracleFamily 256 (K + 1) L)) (O : ByteArray → ByteArray)
    (P₁ : Fmt.Plan)
    (embP : PlainPart (Ch).sh (Ch).ann → PlainPart (shapeOf L .onl) (annOf L .onl))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi) (w : ArmWit)
    (π : OneProtocolProof 256 (Dd).batch)
    (z : Out 256 (Ch).sh)
    (hπ : toBPrfW C (Dw) tF tJ t3 silent run w.pF w.pJ w.p3 (w.tabs (Dw))
      (w.ext (Dw) (wantsAll C (Dw) tF tJ t3 z.1)) w.salt w.path w.tail = some π)
    (rs₁ : List Fmt.Round) (c₁ : Fmt.Chain) (ro₁ : Array ByteArray)
    (PS : Fmt.Plan) (rS : Fmt.Round) (rootsS : Array ByteArray)
    (F : FileJ L .onl) (Q : FbIn 256 L .onl → Prop) (Qg : JoiningRoundQuery 256 L .onl → Prop)
    (s : OnBytes.Params.LinBindingShape) (cfgB : ByteArray) (sMT sFS : ℕ) (keys : ℕ → List ℕ)
    (wl : WireELess (oneExternalString (2 ^ (Dw).a) SgX))
    (listed : List (oneExternalString (2 ^ (Dw).a) SgX).Pos)
    (rdE : List (oneExternalString (2 ^ (Dw).a) SgX).Pos) (XB : BCtx) (plan : List Slot)
    (hd : ArmStepDuty C K chal a R₁ R₂ R₃ tF tJ t3 silent run g embP xin cms x π Qg w s cfgB sMT
      keys z.1 XB plan)
    (hc : ArmPublic C K chal a R₁ R₂ R₃ tF tJ t3 g O P₁ F Q Qg rs₁ c₁ PS rS s cfgB sFS wl listed
      rdE w z.1)
    (hb : ArmFromChain C K chal a R₁ R₂ R₃ tF tJ t3 silent run g O P₁ embP xin cms x π z rs₁ c₁
      ro₁ PS rS rootsS w) :
    (chainBX .onl cms (xin x) π.salt π.rtreq (Ch).sh (Ch).ann
      (lessWhole C K chal (Dw) tF tJ t3) embP 0 .first π.roots π.plains).det g = some z ∧
    strictBBX sMT sFS _ (lessWhole C K chal (Dw) tF tJ t3) wl s.logLeaves π (ownWhole (Dw) keys)
      listed (rdWhole C (Dw) tF tJ t3 z.1) rdE z.2.1 z.2.2 = true ∧
    (reqPart (K := K + 1) (L := L) s.logLeaves π z.2.2).det g = true := by
  have h1 := chainBX_of_recompute C K chal (Dw) tF tJ t3 silent run .onl embP xin cms x π g z hb.hz
  obtain ⟨π', hπ', hr⟩ := armDuty_pi C K chal a R₁ R₂ R₃ tF tJ t3 silent run hc.hR hd
  have e : π' = π := Option.some.inj (hπ'.symm.trans hπ)
  have hr : π.roots = _ := e ▸ hr
  have hrun : w.tail.first.out.run = some w.run₁ := rfl
  have hfirst : w.tail.first.out.rounds.toList = w.ros₁ ++ [w.sO] := by
    simp [ArmWit.tail, tailOf, chainReadOf]
  have hseal : (w.tail.first.out.rounds.toList.getLast?).bind (·.drawn.digest) = some w.closing := by
    rw [hfirst, List.getLast?_append, List.getLast?_singleton]
    exact hd.hseal
  refine ⟨h1, ?_, ?_⟩
  · have hRR := sbxrr_of_chain_kinds g .onl cms (xin x) π.salt π.rtreq (Ch).sh (Ch).ann
      (lessWhole C K chal (Dw) tF tJ t3) embP 0 .first π.roots π.plains z.1 z.2.1 z.2.2 h1
      π.opens (ownWhole (Dw) keys) (rdWhole C (Dw) tF tJ t3 z.1)
      (kindsFit_whole C (Dw) tF tJ t3 keys) (own_sub_rd C (Dw) tF tJ t3 keys z.1 hd.hw)
    exact strictBBX_of_laws C (Dw) tF tJ t3 silent run sMT sFS w.pF w.pJ w.p3 (w.tabs (Dw))
      (w.ext (Dw) (wantsAll C (Dw) tF tJ t3 z.1)) w.salt w.path w.tail w.run₁ hrun π hπ _ wl s.logLeaves (ownWhole (Dw) keys)
      listed (rdWhole C (Dw) tF tJ t3 z.1) rdE z.2.1 z.2.2 (by rw [hc.hsFS, hd.z₁]) hb.hroots
      hd.hT hRR hd.hEs hc.hEr hd.hslot hb.hph
  · exact reqPart_of_file_first C K chal a R₁ R₂ R₃ tF tJ t3 silent run g O hc.hO P₁ hc.hkit₁ embP
      xin cms x w.pF w.pJ w.p3 (w.tabs (Dw)) (w.ext (Dw) (wantsAll C (Dw) tF tJ t3 z.1)) w.salt
      w.path w.tail w.run₁ hrun π hπ
      hb.hz _ rs₁ w.ros₁ c₁ ro₁ hr hb.F₁ hb.R₁' hb.zρ hb.s0 hb.hl₁ PS rS w.sO rootsS hfirst hc.hk
      hc.hi hc.h1 hc.h2 hc.h3 hc.h4 hc.hw0 hb.hTS hseal hc.S hc.hlab hc.hJ₁ hc.hJ hd.hQg hc.hN
      hc.hL hd.hplaces hd.hcl hd.hsalt hd.hp hd.hslot hd.hpath hd.hroot

/-! ## h6 (`accept_of_runs`) and the want/slot matching (`wants_slots`)

The premises of `accept_of_runs`, sorted into three more records (same kinds), plus per chain the
data of `wants_slots`' zip (`ChainSlots`: the chain's context, roots, declared rounds, slot
choice and round values). The wants matched are the ones `accept`'s `carriesOf` reads. -/

/-- **One chain's slot data** for `wants_slots`. -/
structure ChainSlots where
  X : BCtx
  F : List ByteArray
  slotFor : Want → Slot
  roots : List ByteArray
  dsF : List Fmt.DeclaredRound
  wv : List (List Fmt.ItemValue × ℕ)

/-- **h6's refusal duties (kind a)**: the stored openings carry `y`'s values for the wants
(`carriesOf`) and the plain parts pass `silent`; for the three views (`viewOf_chain`): the block
witnesses' rounds are the rounds read (`hV₁–hV₃`), the round counts (`hn₁–hn₃`), and each want's
column holds in the opening tables (`hw₁–hw₃`, `WantHolds`; reduced further by `wantHolds_of`). -/
structure ArmStepDuty6 (Fd : VerifiableInference.Desc.FileDescription Xi)
    (o₁ : Out 256 (Ch).c₁) (o₂ : Out 256 (Ch).c₂) (o₃ : Out 256 (Ch).c₃)
    (π : OneProtocolProof 256 (wholeDesc C (Dw) tF tJ t3 silent Fd.run).batch)
    (y : (oneExternalString (2 ^ (Dw).a) SgX).Str) (x : Xi) (w : ArmWit)
    (ws₁ ws₂ ws₃ : List Compose.BWit) (V₁ : List Fmt.RoundView) (S₁ S₂ S₃ : ChainSlots) : Prop where
  hcar : carriesOf (Dw) y (wantsOf (Dw).a (Dw).depth (Dw).ds₁ (drawnSL C (toRDs (Dw).ds₁) o₁.1.2) ++
      (wantsOf (Dw).a (Dw).depth (Dw).ds₂ (drawnSL C (toRDs (Dw).ds₂) o₂.1.2) ++
        wantsOf (Dw).a (Dw).depth (Dw).ds₃ (drawnSL C (toRDs (Dw).ds₃) o₃.1.2))) = true
  hsil : silent x ((Ch).plF π.plains) ((Ch).plJ π.plains) ((Ch).pl3 π.plains) = true
  hV₁ : w.ros₁.map (fun r => (⟨Fmt.noRoots r.vals, r.drawn⟩ : Fmt.RoundView)) = V₁
  hV₂ : w.ros₂.map (fun r => (⟨Fmt.noRoots r.vals, r.drawn⟩ : Fmt.RoundView)) = Compose.roundsOf ws₂
  hV₃ : w.ros₃.map (fun r => (⟨Fmt.noRoots r.vals, r.drawn⟩ : Fmt.RoundView)) = Compose.roundsOf ws₃
  hn₁ : S₁.dsF.length = w.ros₁.length
  hn₂ : S₂.dsF.length = w.ros₂.length
  hn₃ : S₃.dsF.length = w.ros₃.length
  hw₁ : List.Forall₂ (fun wt c => WantHolds (Dw) y (w.tabs (Dw)) wt (c : VerifiableInference.Desc.OpenedColumn).2.2)
    (wantsOf (Dw).a (Dw).depth (Dw).ds₁ (drawnSL C (toRDs (Dw).ds₁) o₁.1.2)) (Compose.colsOf ws₁)
  hw₂ : List.Forall₂ (fun wt c => WantHolds (Dw) y (w.tabs (Dw)) wt (c : VerifiableInference.Desc.OpenedColumn).2.2)
    (wantsOf (Dw).a (Dw).depth (Dw).ds₂ (drawnSL C (toRDs (Dw).ds₂) o₂.1.2)) (Compose.colsOf ws₂)
  hw₃ : List.Forall₂ (fun wt c => WantHolds (Dw) y (w.tabs (Dw)) wt (c : VerifiableInference.Desc.OpenedColumn).2.2)
    (wantsOf (Dw).a (Dw).depth (Dw).ds₃ (drawnSL C (toRDs (Dw).ds₃) o₃.1.2)) (Compose.colsOf ws₃)

/-- **h6's public facts (kind c)**: per chain, the declared rounds match the typed rounds' slots
(`RoundSlots`); for the views: the blocks' declared rounds are `dsF` (chain 1: then the seal's
`tl₁`, which opens nothing), and each typed round matches its declared round (`RoundMatch`). -/
structure ArmPublic6 (Fd : VerifiableInference.Desc.FileDescription Xi)
    (tl₁ : List Fmt.DeclaredRound) (S₁ S₂ S₃ : ChainSlots) : Prop where
  rs₁ : List.Forall₂ (RoundSlots S₁.X S₁.F (Dw).a (Dw).depth S₁.slotFor) (Dw).ds₁ S₁.dsF
  rs₂ : List.Forall₂ (RoundSlots S₂.X S₂.F (Dw).a (Dw).depth S₂.slotFor) (Dw).ds₂ S₂.dsF
  rs₃ : List.Forall₂ (RoundSlots S₃.X S₃.F (Dw).a (Dw).depth S₃.slotFor) (Dw).ds₃ S₃.dsF
  hbs₁ : Fd.first.blocksInOrder.flatMap (·.rounds) = S₁.dsF ++ tl₁
  hbs₂ : Fd.shared.blocksInOrder.flatMap (·.rounds) = S₂.dsF
  hbs₃ : Fd.second.blocksInOrder.flatMap (·.rounds) = S₃.dsF
  htl₁ : (VerifiableInference.Desc.groupsOf 0 tl₁ ([Compose.sealRound].map (·.drawn))).flatten = []
  hm₁ : List.Forall₂ (RoundMatch (Dw).a (Dw).depth (Dw).key₁ 0) (Dw).ds₁ S₁.dsF
  hm₂ : List.Forall₂ (RoundMatch (Dw).a (Dw).depth (Dw).key₂ 0) (Dw).ds₂ S₂.dsF
  hm₃ : List.Forall₂ (RoundMatch (Dw).a (Dw).depth (Dw).key₃ Fd.lastChainFirstTreeNumber) (Dw).ds₃
    S₃.dsF

/-- **h6's facts from the earlier chunks (kind b)**: the three chain outputs glue to the replay's
value, the rounds send their roots (`SentK`; per stretch `SentLo`/`SentSh`), the stretches pass and
draw full, the draws are the rounds read (`whole_line_whole`), the arm's block runs
(`Compose.steps`, `ArmEnds`), and per chain the slot zip's length and roots prefix. The three views
are derived (`viewOf_chain`). -/
structure ArmFromChain6 (Fd : VerifiableInference.Desc.FileDescription Xi) (z : Out 256 (Ch).sh)
    (o₁ : Out 256 (Ch).c₁) (o₂ : Out 256 (Ch).c₂) (o₃ : Out 256 (Ch).c₃) (x : Xi) (w : ArmWit)
    (ws₁ ws₂ ws₃ : List Compose.BWit) (V₁ : List Fmt.RoundView)
    (e₁ : Fd.S₁) (e₂ : Fd.S₂) (s₃ e₃ : Fd.S₃) (S₁ S₂ S₃ : ChainSlots) : Prop where
  hglue : glue o₁ o₂ o₃ = z
  hK : SentK (Ch).sh (Ch).ann (glue o₁ o₂ o₃).2.1
  hS₁ : SentLo C (Dw).ds₁ o₁.2.1.2
  hS₂ : SentSh C (Dw).ds₂ o₂.2.1.2
  hS₃ : SentLo C (Dw).ds₃ o₃.2.1.2
  hp₁ : passSL C (toRDs (Dw).ds₁) o₁.1.2 = true
  hp₂ : passSL C (toRDs (Dw).ds₂) o₂.1.2 = true
  hp₃ : passSL C (toRDs (Dw).ds₃) o₃.1.2 = true
  hf₁ : fullOf (Dw).ds₁ (drawnSL C (toRDs (Dw).ds₁) o₁.1.2) = true
  hf₂ : fullOf (Dw).ds₂ (drawnSL C (toRDs (Dw).ds₂) o₂.1.2) = true
  hf₃ : fullOf (Dw).ds₃ (drawnSL C (toRDs (Dw).ds₃) o₃.1.2) = true
  hd₁ : drawnSL C (toRDs (Dw).ds₁) o₁.1.2 = w.ros₁.map (·.drawn)
  hd₂ : drawnSL C (toRDs (Dw).ds₂) o₂.1.2 = w.ros₂.map (·.drawn)
  hd₃ : drawnSL C (toRDs (Dw).ds₃) o₃.1.2 = w.ros₃.map (·.drawn)
  hsealR : Compose.roundsOf ws₁ = V₁ ++ [Compose.sealRound]
  hs₁ : Compose.steps 0 Fd.first.blocksInOrder ws₁ (Fd.start₁ (Fd.pub x)) = some e₁
  hs₂ : Compose.steps 0 Fd.shared.blocksInOrder ws₂ (Fd.start₂ (Fd.pub x)) = some e₂
  hs₃ : Compose.steps Fd.lastChainFirstTreeNumber Fd.second.blocksInOrder ws₃ s₃ = some e₃
  he : FlashVerify.Contract.ArmEnds Fd x e₁ e₂ s₃ e₃ ⟨V₁, Compose.colsOf ws₁⟩
    (Compose.viewOf ws₂) (Compose.viewOf ws₃)
  hl₁ : (drawnSL C (toRDs (Dw).ds₁) o₁.1.2).length ≤ S₁.wv.length
  hl₂ : (drawnSL C (toRDs (Dw).ds₂) o₂.1.2).length ≤ S₂.wv.length
  hl₃ : (drawnSL C (toRDs (Dw).ds₃) o₃.1.2).length ≤ S₃.wv.length
  hF₁ : (S₁.roots ++ S₁.wv.flatMap fun w => FlashVerify.Lane.Head.RoundChannel.rootsOf w.1) <+: S₁.F
  hF₂ : (S₂.roots ++ S₂.wv.flatMap fun w => FlashVerify.Lane.Head.RoundChannel.rootsOf w.1) <+: S₂.F
  hF₃ : (S₃.roots ++ S₃.wv.flatMap fun w => FlashVerify.Lane.Head.RoundChannel.rootsOf w.1) <+: S₃.F

/-- **h6 and the want/slot matching** from the three h6 records, at the proof typed from the
witnesses (`hπ`, the seal round empty `hsE`: both from `ArmStepDuty`/`armDuty_pi`): the three
views by `viewOf_chain` (stretch reads by `readsTabs_of`, round views by `rvT_lo`/`rvT_sh` at
`pi_of_tail`'s plain parts), then `accept` at the replay's value `z` (`accept_of_runs`), and per
chain the wants `carriesOf` reads pair up with `slotPlan`'s slots (`wants_slots`). -/
theorem armDuty_accept (Fd : VerifiableInference.Desc.FileDescription Xi) (z : Out 256 (Ch).sh)
    (o₁ : Out 256 (Ch).c₁) (o₂ : Out 256 (Ch).c₂) (o₃ : Out 256 (Ch).c₃)
    (π : OneProtocolProof 256 (wholeDesc C (Dw) tF tJ t3 silent Fd.run).batch)
    (y : (oneExternalString (2 ^ (Dw).a) SgX).Str) (x : Xi) (w : ArmWit)
    (hπ : toBPrfW C (Dw) tF tJ t3 silent Fd.run w.pF w.pJ w.p3 (w.tabs (Dw))
      (w.ext (Dw) (wantsAll C (Dw) tF tJ t3 z.1)) w.salt w.path w.tail = some π) (hsE : w.sO.vals = [])
    (ws₁ ws₂ ws₃ : List Compose.BWit) (V₁ : List Fmt.RoundView)
    (e₁ : Fd.S₁) (e₂ : Fd.S₂) (s₃ e₃ : Fd.S₃) (S₁ S₂ S₃ : ChainSlots) (tl₁ : List Fmt.DeclaredRound)
    (hd : ArmStepDuty6 C a R₁ R₂ R₃ tF tJ t3 silent Fd o₁ o₂ o₃ π y x w ws₁ ws₂ ws₃ V₁ S₁ S₂ S₃)
    (hc : ArmPublic6 a R₁ R₂ R₃ Fd tl₁ S₁ S₂ S₃)
    (hb : ArmFromChain6 C a R₁ R₂ R₃ tF tJ t3 Fd z o₁ o₂ o₃ x w ws₁ ws₂ ws₃ V₁
      e₁ e₂ s₃ e₃ S₁ S₂ S₃) :
    (wholeDesc C (Dw) tF tJ t3 silent Fd.run).batch.loc.accept x y
        (mkTrX (wholeDesc C (Dw) tF tJ t3 silent Fd.run).batch.loc.shape
          (wholeDesc C (Dw) tF tJ t3 silent Fd.run).batch.ann (lessWhole C K chal (Dw) tF tJ t3)
          z.2.1 π.plains z.1 π.opens) = true ∧
    List.Forall₂ (SlotTo S₁.X S₁.slotFor)
      (wantsOf (Dw).a (Dw).depth (Dw).ds₁ (drawnSL C (toRDs (Dw).ds₁) o₁.1.2))
      (slotPlan S₁.X S₁.roots S₁.dsF (drawnSL C (toRDs (Dw).ds₁) o₁.1.2) S₁.wv) ∧
    List.Forall₂ (SlotTo S₂.X S₂.slotFor)
      (wantsOf (Dw).a (Dw).depth (Dw).ds₂ (drawnSL C (toRDs (Dw).ds₂) o₂.1.2))
      (slotPlan S₂.X S₂.roots S₂.dsF (drawnSL C (toRDs (Dw).ds₂) o₂.1.2) S₂.wv) ∧
    List.Forall₂ (SlotTo S₃.X S₃.slotFor)
      (wantsOf (Dw).a (Dw).depth (Dw).ds₃ (drawnSL C (toRDs (Dw).ds₃) o₃.1.2))
      (slotPlan S₃.X S₃.roots S₃.dsF (drawnSL C (toRDs (Dw).ds₃) o₃.1.2) S₃.wv) := by
  refine ⟨?_, wants_slots S₁.X S₁.F _ _ S₁.slotFor _ _ _ _ _ hb.hl₁ hb.hF₁ hc.rs₁,
    wants_slots S₂.X S₂.F _ _ S₂.slotFor _ _ _ _ _ hb.hl₂ hb.hF₂ hc.rs₂,
    wants_slots S₃.X S₃.F _ _ S₃.slotFor _ _ _ _ _ hb.hl₃ hb.hF₃ hc.rs₃⟩
  have hfirst : w.tail.first.out.rounds.toList = w.ros₁ ++ [w.sO] := by
    simp [ArmWit.tail, tailOf, chainReadOf]
  have hsh : w.tail.shared.out.rounds.toList = w.ros₂ := by
    simp [ArmWit.tail, tailOf, chainReadOf]
  have hse : w.tail.second.out.rounds.toList = w.ros₃ := by
    simp [ArmWit.tail, tailOf, chainReadOf]
  obtain ⟨-, hq₁, hq₂, hq₃⟩ := pi_of_tail C (Dw) tF tJ t3 silent Fd.run w.pF w.pJ w.p3 (w.tabs (Dw))
    (w.ext (Dw) (wantsAll C (Dw) tF tJ t3 z.1)) w.salt w.path w.tail π hπ w.ros₁ w.ros₂ w.ros₃ w.sO hfirst hsE hsh hse
  obtain ⟨r₁, r₂, r₃⟩ := readsTabs_of C (Dw) tF tJ t3 silent Fd.run K chal w.pF w.pJ w.p3
    (w.tabs (Dw)) (w.ext (Dw) (wantsAll C (Dw) tF tJ t3 z.1)) w.salt w.path w.tail π hπ o₁ o₂ o₃ hb.hS₁ hb.hS₂ hb.hS₃
  have hr₁ : rvT C (Dw).ds₁ (trAt₁ C K chal (Dw) tF tJ t3 o₁ π.plains π.opens) = V₁ := by
    rw [← hd.hV₁]
    exact rvT_lo C K chal (Dw).ds₁ _ _ _ _ w.ros₁ hb.hS₁ hq₁ hb.hd₁
  have hr₂ : rvT C (Dw).ds₂ (trAt₂ C K chal (Dw) tF tJ t3 o₂ π.plains π.opens) =
      Compose.roundsOf ws₂ := by
    rw [← hd.hV₂]
    exact rvT_sh C K chal (Dw).ds₂ _ _ _ _ w.ros₂ hb.hS₂ hq₂ hb.hd₂
  have hr₃ : rvT C (Dw).ds₃ (trAt₃ C K chal (Dw) tF tJ t3 o₃ π.plains π.opens) =
      Compose.roundsOf ws₃ := by
    rw [← hd.hV₃]
    exact rvT_lo C K chal (Dw).ds₃ _ _ _ _ w.ros₃ hb.hS₃ hq₃ hb.hd₃
  have hD₁ : drawnSL C (toRDs (Dw).ds₁) o₁.1.2 = V₁.map (·.drawn) := by
    rw [hb.hd₁, ← hd.hV₁, List.map_map]; rfl
  have hD₂ : drawnSL C (toRDs (Dw).ds₂) o₂.1.2 = (Compose.roundsOf ws₂).map (·.drawn) := by
    rw [hb.hd₂, ← hd.hV₂, List.map_map]; rfl
  have hD₃ : drawnSL C (toRDs (Dw).ds₃) o₃.1.2 = (Compose.roundsOf ws₃).map (·.drawn) := by
    rw [hb.hd₃, ← hd.hV₃, List.map_map]; rfl
  have hw₁ := hd.hw₁
  have hw₂ := hd.hw₂
  have hw₃ := hd.hw₃
  rw [hD₁] at hw₁
  rw [hD₂] at hw₂
  rw [hD₃] at hw₃
  have hv₁ := viewOf_chain C (Dw) y _ _ _ (w.tabs (Dw)) r₁ r₂ r₃ (Dw).key₁ 0 Fd.first.blocksInOrder
    ws₁ _ _ (Dw).ds₁ S₁.dsF tl₁ V₁ [Compose.sealRound] _ hr₁ hb.hs₁ hc.hbs₁ hb.hsealR
    (by rw [← hd.hV₁, List.length_map]; exact hd.hn₁) hc.htl₁ hc.hm₁ hw₁
  have hv₂ := viewOf_chain C (Dw) y _ _ _ (w.tabs (Dw)) r₁ r₂ r₃ (Dw).key₂ 0 Fd.shared.blocksInOrder
    ws₂ _ _ (Dw).ds₂ S₂.dsF [] _ [] _ hr₂ hb.hs₂ (by rw [List.append_nil]; exact hc.hbs₂)
    (List.append_nil _).symm (by rw [← hd.hV₂, List.length_map]; exact hd.hn₂) rfl hc.hm₂ hw₂
  have hv₃ := viewOf_chain C (Dw) y _ _ _ (w.tabs (Dw)) r₁ r₂ r₃ (Dw).key₃
    Fd.lastChainFirstTreeNumber Fd.second.blocksInOrder ws₃ _ _ (Dw).ds₃ S₃.dsF [] _ [] _ hr₃
    hb.hs₃ (by rw [List.append_nil]; exact hc.hbs₃) (List.append_nil _).symm
    (by rw [← hd.hV₃, List.length_map]; exact hd.hn₃) rfl hc.hm₃ hw₃
  rw [← hD₁] at hv₁
  rw [← hD₂] at hv₂
  rw [← hD₃] at hv₃
  rw [← hb.hglue]
  exact accept_of_runs C K chal (Dw) tF tJ t3 silent Fd o₁ o₂ o₃ π y x hb.hK hb.hp₁ hb.hp₂ hb.hp₃
    hb.hf₁ hb.hf₂ hb.hf₃ hd.hcar hd.hsil ws₁ ws₂ ws₃ V₁ hb.hsealR hb.hs₁ hb.hs₂ hb.hs₃ hb.he hv₁
    hv₂ hv₃

end StepDuty

end FlashVerify.Arm
