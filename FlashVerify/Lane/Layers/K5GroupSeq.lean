import FlashVerify.Lane.Layers.HA.K5Use
import FlashVerify.Lane.Layers.K5Sum
import FlashVerify.Pilot.K3Log
import FlashVerify.Pilot.K3S
import FlashVerify.Pilot.ChunkVmM
import FlashVerify.Contract.Channels

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: a whole K5 group step as a sequence (the small-step `hear`)

One K5 group step is 162 rounds (`K5Chain.planStrS`). Here every round is one position of a
sequence `Q5G`, and its step is the chain round (upstream's `Fmt.Chain.queryW` at `formatHash`, then
`Fmt.drawRound`) followed by that round's part of K5's `hear` (upstream `K5AttentionKind.hear`),
done on the round alone: the **small-step hear**. Its equivalence with upstream's `hear` is in
`K5GroupHear`.

**Codes.** 17 codes (the 16 shapes of `K5Chain`; the batch shape `g` is split in two, since at
round 114 it also forms the key sum's target): `opC`, `entC` (the round's entry, renamed per code
so that each code has its own round channel, MS-1 Q3, `drawRound_rename`), `kindC`, `KbC`, `nWC`.
Each code runs one **op**:
* `rnd d` (PSC round, `.plain d`): the claim through the round; logs the challenge and the claim;
* `yr dY` (PSC Y): the claim through Y (read at 0), keeps β; logs β and the claim;
* `val n keep` (PSC values): the `n` end values written behind the sum's own slots with factor β;
  `keep`: the 20 odd ones ride on (the key sum's start form reads them two rounds later);
* `beg L ts tset` (PSC epsilon): `L` waiting scalars taken (written with factor 1), then the begin
  `claim = mu + eps · T`; `T` from a scalar of the round (`ts = .sent j`) or the carried target;
  `tset`: one taken scalar becomes the carried target (the next sum's `T`); logs `eps`, `T`;
* `bat L tk` (BAT-sigma): `L` scalars taken, one element `x` drawn; the carried target becomes 0,
  the key sum's target (over the carried end values) or atIndex's (over the scalars just taken);
  logs `x` and the target;
* `pt n` (ZERO): the `n` drawn coordinates logged.

**The log.** Every round appends its events (`K3Log.Ev`: writes 8 cells, values 5 cells) and then
`Ev.row` pads (7 + 4 k cells, `rowPad k`) so that each round adds a multiple of 10 cells
(`cells_mod`): the log's open tail is empty at every round boundary, and a code's log update has
one fixed length (`LC`). The pads are rows, so `K3Log.writesOf` and the value list skip them.

**Plan constants** (MS-1 `aux`, `q = 2`): the ledger counter at the round (`slotAt n0`, from the
group's first slot `n0`) and, for `val`, the sum's own slot count; for the key batch, the atIndex
sum's first end-value slot.

**The state** `GS`: the chain value, the running claim, β, the carried target, the 20 carried end
values and the event log. The cut cells `GCut` (86): chain value, claim, β, target, the 20 values,
the log's digest and closed-block count (`gLogState`, through `Log.splitOf`).
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff Fork)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev evOfW writesOf)
open FlashVerify.Pilot.K3Tie (W runW applyW)
open FlashVerify.Narrow (Word)
open FlashVerify.Draw (P)
open FlashVerify.Log (canonE eOfExt splitOf)
open FlashVerify.Transcript.Call (wordsBA)
open VerifiableInference.Desc.Part.MaskedSum (Var complete valueAt powersFrom)
open VerifiableInference.Desc.First.Att.P (batched)

/-! ## 1. Ops and codes -/

/-- Where a begin's target comes from. -/
inductive TSrc where
  | sent (j : ℕ)
  | carried
  deriving DecidableEq, Repr

/-- What a batch round leaves as the carried target. -/
inductive TK where
  | zero
  | vw
  | takes
  deriving DecidableEq, Repr

/-- A round's part of `hear`. -/
inductive Op where
  | rnd (d : ℕ)
  | yr (dY : ℕ)
  | val (n : ℕ) (keep : Bool)
  | beg (L : ℕ) (ts : TSrc) (tset : Option ℕ)
  | bat (L : ℕ) (tk : TK)
  | pt (n : ℕ)
  deriving DecidableEq, Repr

/-- The number of codes. -/
abbrev NC : ℕ := 17

/-- **The op of each code** (`a` … `p`, then `q` = the key sum's batch). -/
def opC : Fin NC → Op :=
  ![.beg 13 (.sent 12) none, .rnd 4, .yr 2, .val 40 true, .beg 7 (.sent 6) none,
    .beg 17 (.sent 1) none, .bat 0 .zero, .beg 2 (.sent 0) (some 1), .beg 0 .carried none, .pt 30,
    .bat 20 .takes, .rnd 3, .rnd 13, .rnd 12, .yr 11, .val 204 false, .bat 0 .vw]

/-- The code's tag (its table's and its round channel's suffix). -/
def tagC : Fin NC → String :=
  !["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q"]

/-- The scalars sent in a round of the op. -/
def Op.sent : Op → ℕ
  | .rnd d => d - 1
  | .yr dY => dY
  | .val n _ => n
  | .beg L _ _ => L + 1
  | .bat L _ => L
  | .pt _ => 0

/-- The elements drawn. -/
def Op.drawn : Op → ℕ
  | .val _ _ => 0
  | .pt n => n
  | _ => 1

/-- The never-0 draws (PSC Y's β). -/
def Op.nz : Op → ℕ
  | .yr _ => 1
  | _ => 0

/-- The upstream round name of the op. -/
def Op.name : Op → String
  | .rnd _ => "PSC round"
  | .yr _ => "PSC Y"
  | .val _ _ => "PSC values"
  | .beg _ _ _ => "PSC epsilon"
  | .bat _ _ => "BAT-sigma"
  | .pt _ => "ZERO"

/-- **The code's entry** (the counts of the declared entry; the name tagged by the code). -/
def entC (s : Fin NC) : Fmt.Entry :=
  { name := (opC s).name ++ "#" ++ tagC s, msg := 24 * (opC s).sent, drawE := (opC s).drawn,
    drawNZ := (opC s).nz }

/-- The kind (upstream reads it off the name: `K5Chain.kindOfName`). -/
def kindC (s : Fin NC) : Fmt.Kind := K5.kindOfName (opC s).name

/-- The verifier blocks (`K5Chain.shapesS`). -/
def KbC : Fin NC → ℕ := ![5, 5, 9, 0, 5, 5, 5, 5, 5, 135, 5, 5, 5, 5, 9, 0, 5]

/-- The message words. -/
def nWC (s : Fin NC) : ℕ := 3 * (opC s).sent

/-- The work bits (the policy's, on rounds that draw). -/
def workC (wk : ℕ) (s : Fin NC) : ℕ := if (opC s).drawn = 0 then 0 else wk

/-- **MS-1 Q3**: the draws do not read the entry's name, so renaming the entry per code changes no
draw (`rfl`). (`RoundOK` reads the entry only through `drawRound` and `DrawnCells`' counts.) -/
theorem drawRound_rename (f : Fmt.Fld) (e : Fmt.Entry) (t : String) (k : Fmt.Kind) (row : Fmt.Row) :
    Fmt.drawRound f { e with name := t } k row = Fmt.drawRound f e k row := rfl

/-! ## 2. The plan -/

/-- The plan, one letter per round (`K5Chain.planStrS` with the key sum's batch, round 114, as `q`). -/
def planStrG : String :=
  "abbbbbbbbbbbbbbbbbcdebbbbbbbbbbbbbbcdfbbbbbbbbbbbbbcdghbbbbbbbbbbbbbbbbcdibbbbbbbbbbbbbcdjkibbbbbbbbbbbbbbbbbbbbcdqillllllllllmmmnnnnnnnnnnopgibbbbbbbbbbbbbbbbbcd"

/-- The code at each round. -/
def codesG : List ℕ := planStrG.toList.map fun c => c.toNat - 97

theorem codesG_length : codesG.length = 162 := by decide +kernel

theorem codesG_lt : ∀ j ∈ codesG, j < NC := by decide +kernel

/-- **The codes are the shapes**: the key batch is shape `g`, every other code its own shape. -/
theorem codes_shapes : codesG.map (fun j => if j = 16 then 6 else j) = K5.planS := by decide +kernel

/-- The own slots of the eight sums, in order (`ownSlots` of each sum's variables with Y). -/
def ownsG : List ℕ := [54, 45, 42, 51, 42, 63, 178, 54]

/-- The ledger counter's move in a round of the op (its own slot count `own` for values). -/
def Op.moves (own : ℕ) : Op → ℕ
  | .val n _ => own + n
  | .beg L _ _ => L
  | .bat L _ => L
  | _ => 0

/-- The plan entries from round `p` on, with the counter `nx`, the values seen `kv` and the last
values' first slot `se`. -/
def planFrom : List ℕ → ℕ → ℕ → ℕ → List (ChunkVmM.PlanE NC 2)
  | [], _, _, _ => []
  | j :: l, nx, kv, se =>
    if h : j < NC then
      let o := opC ⟨j, h⟩
      match o with
      | .val _ _ =>
        let own := ownsG.getD kv 0
        (⟨j, h⟩, #v[nx, own]) :: planFrom l (nx + o.moves own) (kv + 1) (nx + own)
      | .bat _ .vw => (⟨j, h⟩, #v[nx, se]) :: planFrom l (nx + o.moves 0) kv se
      | _ => (⟨j, h⟩, #v[nx, 0]) :: planFrom l (nx + o.moves 0) kv se
    else []

/-- **The plan of a group** whose first ledger slot is `n0`: per round the code, the counter, and
the op's constant. -/
def planG (n0 : ℕ) : List (ChunkVmM.PlanE NC 2) := planFrom codesG n0 0 0

/-! ## 3. Values -/

/-- The public part of a form, the slots read through `look` (upstream's `Fork.publicPart` with
`Fork.shown` replaced). -/
def pubT (a : Aff) (look : ℕ → E) : E :=
  a.slots.foldl (fun v x => addE v (mulE x.2 (look x.1))) a.const

/-- The public part of `slot j` showing `v`. -/
def slotT (v : E) : E := addE zeroE (mulE oneE v)

/-- The batch's members: powers 1, x, …, x^(n-1). -/
def pw (x : E) (n : ℕ) : Array E := (powersFrom x n oneE).toArray

/-- The odd members of a list of 40 (the end values atIndex hands to the key sum). -/
def oddOf (l : List E) : List E := (List.range 20).map fun b => l.getD (2 * b + 1) zeroE

/-- Reading the carried odd values at their ledger slots (`se + 2 b + 1 ↦ vw[b]`). -/
def lookVW (se : ℕ) (vw : List E) (j : ℕ) : E := vw.getD ((j - se - 1) / 2) zeroE

/-- Reading the scalars just taken at their slots (`slot + b ↦ sent[b]`). -/
def lookT (slot : ℕ) (sent : List E) (j : ℕ) : E := sent.getD (j - slot) zeroE

/-! ## 4. The log: events, pads -/

/-- A row pad of `7 + 4 k` cells. -/
def rowPad (k : ℕ) : Ev := .row { slots := Array.replicate k (0, zeroE) }

theorem enc_E (x : E) : (Ser.enc x).length = 3 := rfl

theorem enc_slot (x : ℕ × E) : (Ser.enc x).length = 4 := rfl

theorem rowPad_enc (k : ℕ) : Ser.enc (rowPad k) =
    [1, 1, 0, k] ++ (List.replicate k ((0 : ℕ), zeroE)).flatMap Ser.enc ++ Ser.enc zeroE := by
  show (1 :: 1 :: (Ser.enc (#[] : Array OnBytes.Model.Ent) ++
    (Ser.enc (Array.replicate k ((0 : ℕ), zeroE)) ++ Ser.enc zeroE))) = _
  show (1 :: 1 :: ([0] ++ ((List.replicate k ((0 : ℕ), zeroE)).length ::
    (List.replicate k ((0 : ℕ), zeroE)).flatMap Ser.enc ++ Ser.enc zeroE))) = _
  simp

theorem rowPad_len (k : ℕ) : (Ser.enc (rowPad k)).length = 7 + 4 * k := by
  rw [rowPad_enc]
  simp only [List.length_append, List.length_cons, List.length_nil, enc_E, List.length_flatMap,
    List.map_replicate, enc_slot, List.sum_replicate, smul_eq_mul]
  omega

/-- The pads after `c` cells: row sizes `7 + 4 k` that fill up to the next multiple of 10. -/
def padsOf (c : ℕ) : List ℕ :=
  match (10 - c % 10) % 10 with
  | 0 => []
  | 1 => [1]
  | 2 => [0, 2]
  | 3 => [4]
  | 4 => [0, 0]
  | 5 => [2]
  | 6 => [0, 3]
  | 7 => [0]
  | 8 => [0, 1]
  | _ => [3]

/-- The pads' cells. -/
def padLen (c : ℕ) : ℕ := ((padsOf c).map fun k => 7 + 4 * k).sum

theorem cells_mod (c : ℕ) : (c + padLen c) % 10 = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 10 ∧ c = 10 * q + r :=
    ⟨c / 10, c % 10, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod c 10).symm⟩
  have e : (10 * q + r) % 10 = r := by omega
  unfold padLen padsOf
  rw [e]
  interval_cases r <;> simp <;> omega

/-- The pad events after `c` cells. -/
def padEv (c : ℕ) : List Ev := (padsOf c).map rowPad

/-- The real log cells of a round of the op (writes 8, values 5). -/
def Op.cellsR : Op → ℕ
  | .rnd _ => 10
  | .yr _ => 10
  | .val n _ => 8 * n
  | .beg L _ _ => 8 * L + 10
  | .bat L _ => 8 * L + 10
  | .pt n => 5 * n

/-- **The log cells of a code's round** (a multiple of 10). -/
def LC (s : Fin NC) : ℕ := (opC s).cellsR + padLen (opC s).cellsR

/-! ## 5. The state and the small-step hear -/

/-- **The hearing's state at a round boundary**: the running claim, β, the carried target, the 20
carried end values, the event log. -/
structure HS where
  claim : E
  beta : E
  tp : E
  vw : List E
  ev : List Ev

/-- **The group's state**: the chain value and the hearing's state. -/
structure GS where
  rho : ByteArray
  h : HS

/-- **A round's part of `hear`**: op `o`, plan constants `slot` (the ledger counter) and `cst`,
what the round sent and drew. -/
def hstep (o : Op) (slot cst : ℕ) (σ : HS) (sent drawn : List E) : Option HS :=
  if sent.length = o.sent then
    match o, drawn with
    | .rnd d, [r] =>
      let c := valueAt (complete (.plain d) sent σ.claim) r
      some { σ with claim := c, ev := σ.ev ++ [.chal r, .chal c] }
    | .yr dY, [b] =>
      let c := valueAt (complete (.point zeroE (dY + 1)) sent σ.claim) b
      some { σ with claim := c, beta := b, ev := σ.ev ++ [.chal b, .chal c] }
    | .val n keep, [] =>
      let vw' := if keep then oddOf sent else σ.vw
      let ev' := σ.ev ++ (runW (slot + cst) sent σ.beta).map evOfW ++ padEv (8 * n)
      some { σ with vw := vw', ev := ev' }
    | .beg L ts tset, [eps] =>
      let T := match ts with
        | .sent j => slotT (sent.getD j zeroE)
        | .carried => σ.tp
      let tp' := match tset with
        | some j => slotT (sent.getD j zeroE)
        | none => σ.tp
      let c := addE (sent.getD L zeroE) (mulE eps T)
      let ev' := σ.ev ++ (runW slot (sent.take L) oneE).map evOfW ++ [.chal eps, .chal T] ++
        padEv (8 * L + 10)
      some { σ with claim := c, tp := tp', ev := ev' }
    | .bat L tk, [x] =>
      let t := match tk with
        | .zero => zeroE
        | .vw => pubT (batched 20 (pw x 20) cst 2 1) (lookVW cst σ.vw)
        | .takes => pubT (batched L (pw x L) slot 1 0) (lookT slot sent)
      let ev' := σ.ev ++ (runW slot sent oneE).map evOfW ++ [.chal x, .chal t] ++ padEv (8 * L + 10)
      some { σ with tp := t, ev := ev' }
    | .pt n, ds =>
      if ds.length = n then some { σ with ev := σ.ev ++ ds.map Ev.chal ++ padEv (5 * n) } else none
    | _, _ => none
  else none

variable (lab r0 wk n0 : ℕ)

/-- **The chain round** of code `s` at round `p` (chain round `r0 + p`): upstream's query at
`formatHash` and the draws; the next chain value and the drawn elements. -/
def chainStep (s : Fin NC) (p : ℕ) (rho : ByteArray) (w : List UInt64 × ℕ) :
    Option (ByteArray × List E) :=
  match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, rho, r0 + p⟩ (wordsBA w.1) (kindC s)
      (workC wk s) w.2 (KbC s) with
  | none => none
  | some (c, blocks) =>
    some (c.rho, (Fmt.drawRound .two (entC s) (kindC s) (Fmt.rowOf blocks)).elems.map OnBytes.E.ofTriple)

/-- **One position of the group**: the plan's code at round `p`, the chain round, the round's part
of `hear`. The guard asks the round's word count AND that every sent word is below the prime
(ruling 297, 15 Nov): K5's chunk circuit already checks the latter for every sent word
(`K5C.ElemW.Spec`, via `DrawL`), so stating it here costs no row; it is what lets a run of `Q5G`
give upstream's `wordsOK` on the run's views (`K5GroupWords`). -/
def stepAt (p : ℕ) (σ : GS) (w : List UInt64 × ℕ) : Option GS :=
  match (planG n0)[p]? with
  | none => none
  | some (s, a) =>
    if w.1.length = nWC s ∧ ∀ x ∈ w.1, x.toNat < P then
      match chainStep lab r0 wk s p σ.rho w with
      | none => none
      | some (rho', ds) => (hstep (opC s) a[0] a[1] σ.h (K3S.elems3 w.1) ds).map fun h => ⟨rho', h⟩
    else none

/-- **The K5 group step as a sequence** of its 162 rounds (label `lab`, first chain round `r0`,
work `wk`, first ledger slot `n0`). -/
def Q5G : Contract.SeqSpec where
  σ := GS
  ω := fun _ => List UInt64 × ℕ
  step := stepAt lab r0 wk n0
  len := 162
  inh := fun _ => ⟨([], 0)⟩

/-! ## 6. The cut cells and the state they represent -/

/-- **The carried cells** (86): chain value, claim, β, target, the 20 values, the log's digest and
closed-block count. The log's open tail is empty at every round boundary. -/
structure GCut (F : Type) where
  rho : Vector (Word F) 4
  claim : E3.Ext F
  beta : E3.Ext F
  tp : E3.Ext F
  vw : Vector (E3.Ext F) 20
  dig : Vector (Word F) 4
  cnt : F
deriving ProvableStruct

theorem gCut_size : ProvableType.size GCut = 86 := rfl

/-- The core of the state (everything but the log). -/
structure Core where
  rho : ByteArray
  claim : E
  beta : E
  tp : E
  vw : List E

/-- The log's stream: the events' codes, one cell each. -/
def gStream (s : GS) : List (F P) := (s.h.ev.flatMap Ser.enc).map fun n => (n : F P)

/-- Every number of the state fits a cell. -/
abbrev gFits (s : GS) : Prop :=
  canonE s.h.claim ∧ canonE s.h.beta ∧ canonE s.h.tp ∧ (∀ e ∈ s.h.vw, canonE e) ∧
    ∀ n ∈ s.h.ev.flatMap Ser.enc, n < P

instance (s : GS) : Decidable (gFits s) := by unfold gFits; infer_instance

/-- The compact core, where every number fits a cell (decidable, so the relation is computable and
the kind can be exported). -/
def gCompact (s : GS) : Option Core :=
  if gFits s then some ⟨s.rho, s.h.claim, s.h.beta, s.h.tp, s.h.vw⟩ else none

theorem gCompact_inj (s s' : GS) (c : Core) (h : gCompact s = some c) (h' : gCompact s' = some c)
    (hs : gStream s = gStream s') : s = s' := by
  obtain ⟨rho, ⟨cl, b, t, v, ev⟩⟩ := s
  obtain ⟨rho', ⟨cl', b', t', v', ev'⟩⟩ := s'
  unfold gCompact at h h'
  split_ifs at h h' with c1 c2
  have e := (Option.some.inj h).trans (Option.some.inj h').symm
  simp only [Core.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  rw [K3Log.flat_inj ev ev' (K3Log.map_cast_inj _ _ c1.2.2.2.2 c2.2.2.2.2 hs)]

/-- The core the cells mean. -/
def coreOf (x : GCut (F P)) : Core :=
  ⟨wordsBA (x.rho.toList.map Word.toU), eOfExt x.claim, eOfExt x.beta, eOfExt x.tp,
    x.vw.toList.map eOfExt⟩

/-- **The group's `LogStateFor`**: core cells, one log (digest, closed blocks, empty tail). -/
def gLogState : Contract.Ledger.LogStateFor GS (Core ⊕ GS) 1 where
  Cells := GCut
  abs x := .inl (coreOf x)
  view x := ⟨fun _ => wordsBA (x.dig.toList.map Word.toU), fun _ => x.cnt.val, fun _ => []⟩
  split := splitOf gCompact gStream gCompact_inj

/-- The cut relation. -/
def R5G : Contract.StateRelR GS := gLogState.rel

end FlashVerify.Lane.Layers.K5G
