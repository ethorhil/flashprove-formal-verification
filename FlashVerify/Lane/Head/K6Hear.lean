import FlashVerify.Lane.Head.K6HearRun
import FlashVerify.Lane.Head.K6Chunk
import FlashVerify.Lane.Head.K11Chunk
import FlashVerify.Pilot.K3Cells
import FlashVerify.Field.Horner

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K6-D: K6's decision in cells (the `decides` duty of `K6Chunk.K6Row`)

`K6Chunk.K6Row`'s duty `decides`: for every record behind the in-handle, K6's decision
(`K6Decided`, = `K6Step.k6_decide`) accepts at the views and the out-handle is the new record's,
or the cut hash collides. This file builds the circuit (`hearC`) and proves the duty (`hear_sound`).

**Built here (cells, no premise)**, on one row:
* the level's target `T = 2^-lPd · Σ_{s<9} gam^s W_s` (`Horner 9`, one `Mul` by a constant);
* the four masked sumchecks of the hearing (`HaLocal.PointSum`: begin `mu + eps · T`, the point
  rounds, Y): the level on `halves lPd ++ pV` (`lPd + lt` rounds), the products on `pV` (`lt`), "normed"
  on `zt` (`lt`), the head's own on `zt ++ halves lPd` (`lt + lPd`); for the three sumchecks `T` is the
  claimed sum, a transcript cell;
* the hearing itself is run on values (`K6HearRun.hear_run`): the rounds read as the transcript cells
  make `Head.hear` return, and the four claims and the level's target are the cells (`agrees`).

**Premises** (named structures, each a `GeneralFormalCircuit` with its soundness as a field), shaped
like HA-1's G2 SlotRead / G14 Room / G13 Lay; each labelled with what it ends as ((a) a check in the
circuit, (b) a guarantee of an earlier chunk, (c) a public-file fact) and its owner:
* `TapeLink6 RG` (RC-1 2b): the rounds gadget's views read strictly as K6's declared rounds
  (`First.Tape.tapeT`, what K6's decision tests), with the transcript cells' values (`tape6`).
  **(a)**, owner Head lane: the K11-W pattern (`K11WireSound.tapeW` at `K11Wire.wired`) ported to
  K6's 82 rounds; not built yet.
* `FromK3Lay6` (what the incoming cut provides, 4.7 design: K3-C/lay exit conjuncts): the seat's
  letters (`given`) and `Room6` (the ledger well laid, room `41 + 8 lt + 4 lPd`). **(b)**, owner
  Lookup (K3-lay's exit conjunct, `Contract/LaneLens.lean` `K3LayOwes`), handed to K6's entry by the
  boundary record (`Contract/LaneBnd.lean` `Handover.posInv_of_bnd`); K6 takes it as the entry
  precondition of its chunk spec (`K6Pre.FwdPre`, `K6Pre.chunkSoundP`, `K6HearRow.chunkSoundR_hear`).
* `RecOpen6` (record blob, G2): at the seat's letters, the lookup point `zt` has `lt` coordinates and
  is the cells `zt`. **(a)**, owner HA-1 G2 (record blob reader). Its former field `lay` is dropped.
* `Lay6` (record blob, G13; the ledger's writes are absorbed into the record's log handle in `C`,
  never a table write): where the hearing returns `(H, G)` on the views and `H`'s four claims and the
  level's target are the cells, the ledger `G` and `H` are laid and the out-handle is the new
  record's (`setLedger`, `setHeard`, `setWeightClaim … forTheMerge`). **(a)**, owner HA-1 G13
  (HeardTable + Lay: the record blob writer hashing the updated record); not built yet.
-/

namespace FlashVerify.Lane.Head.K6Hear

open FlashVerify.E3 (Ext toE)
open FlashVerify.Contract
open FlashVerify.Round (tw tw_add tw_mul tw_zero tw_one roundM)
open FlashVerify.Log (eOfExt)
open FlashVerify.Pilot.K3Cells (tw_eOfExt)
open FlashVerify.Lane.Head.HaLocal (RndC PointSum PSumIn psumSpec zipM pointM cE toE_cE sum_tie)
open FlashVerify.Lane.Head.K11Chunk (Rounds)
open FlashVerify.Lane.Head.K6Chunk (K6Decided)
open VerifiableInference.Desc (noDigest)
open OnBytes.Model (Fork)
open VerifiableInference.Desc.Kinds.Head.Law (Fresh WellLaid)

/-! ## 1. A strict reading reads the rounds as values -/

theorem elemsOf_eq : ∀ l : List Fmt.ItemValue,
    VerifiableInference.Desc.First.Tape.elemsOf l = VerifiableInference.Desc.Part.MaskedSum.scalars l
  | [] => rfl
  | a :: l => by
    cases a <;> simp [VerifiableInference.Desc.First.Tape.elemsOf,
      VerifiableInference.Desc.Part.MaskedSum.scalars, elemsOf_eq l]

theorem ro_of_roundT {rule : VerifiableInference.Desc.First.Tape.TapeRule} {r : Fmt.RoundView}
    {e : Fmt.Entry} {x : OnBytes.K.Kc.FlatRound}
    (h : VerifiableInference.Desc.First.Tape.roundT rule r e = some x) : RO r (x.sent, x.drawn) := by
  unfold VerifiableInference.Desc.First.Tape.roundT at h
  split at h
  · cases h
  · rename_i sent hs
    split_ifs at h
    · simp only [Option.some.injEq] at h
      subst h
      unfold RO VerifiableInference.Desc.Part.MaskedSum.roundOf
      rw [← elemsOf_eq, hs]
      simp

/-- **A strict reading reads every round as the tape's values.** -/
theorem ro_of_tapeT (rule : VerifiableInference.Desc.First.Tape.TapeRule) :
    ∀ (rs : List Fmt.RoundView) (es : List Fmt.Entry) (t : OnBytes.K.Kc.Tape),
      VerifiableInference.Desc.First.Tape.tapeT rule rs es = some t →
      List.Forall₂ RO rs (t.map fun x => (x.sent, x.drawn))
  | [], [], t, h => by
    simp only [VerifiableInference.Desc.First.Tape.tapeT, Option.some.injEq] at h
    subst h; exact List.Forall₂.nil
  | r :: rs, e :: es, t, h => by
    unfold VerifiableInference.Desc.First.Tape.tapeT at h
    split at h
    · rename_i x t' hx ht
      cases h
      exact List.Forall₂.cons (ro_of_roundT hx) (ro_of_tapeT rule rs es t' ht)
    · cases h
  | [], _ :: _, _, h => by simp [VerifiableInference.Desc.First.Tape.tapeT] at h
  | _ :: _, [], _, h => by simp [VerifiableInference.Desc.First.Tape.tapeT] at h

/-! ## 2. The transcript cells -/

/-- One masked sumcheck's cells (`n` rounds, `m` end values); `cl` is the claimed sum (the lead of a
sumcheck; a level has none and does not read it). -/
structure SumC (n m : ℕ) (F : Type) where
  cl : Ext F
  mu : Ext F
  eps : Ext F
  rs : Vector (RndC F) n
  y : Vector (Ext F) 2
  beta : Ext F
  vals : Vector (Ext F) m
deriving ProvableStruct

/-- The values the cells stand for (canonical elements). -/
def sumOf {n m : ℕ} (lead : Bool) (x : SumC n m (F P)) : SumTr where
  lead := if lead then [eOfExt x.cl] else []
  mu := eOfExt x.mu
  eps := eOfExt x.eps
  rs := x.rs.toList.map fun r => (r.sent.toList.map eOfExt, eOfExt r.r)
  y := x.y.toList.map eOfExt
  beta := eOfExt x.beta
  vals := x.vals.toList.map eOfExt

/-- **K6's transcript cells** (82 rounds at lt = 10, lPd = 13). -/
structure TrC (lt nS nL : ℕ) (F : Type) where
  pV : Vector (Ext F) lt
  W : Vector (Ext F) 9
  gam : Ext F
  sq : SumC nS 2 F
  down : Ext F
  Pv : Vector (Ext F) 7
  om : Ext F
  pr : SumC lt 4 F
  nm : SumC lt 2 F
  lg : SumC nL 2 F
deriving ProvableStruct

/-- The transcript the cells stand for. -/
def trOf {lt nS nL : ℕ} (x : TrC lt nS nL (F P)) : Tr6 where
  pV := x.pV.toList.map eOfExt
  W := x.W.toList.map eOfExt
  gam := eOfExt x.gam
  sq := sumOf false x.sq
  down := eOfExt x.down
  Pv := x.Pv.toList.map eOfExt
  om := eOfExt x.om
  pr := sumOf true x.pr
  nm := sumOf true x.nm
  lg := sumOf true x.lg

theorem sent_two {n : ℕ} (rs : Vector (RndC (F P)) n) :
    ∀ x ∈ rs.toList.map (fun r => (r.sent.toList.map eOfExt, eOfExt r.r)), x.1.length = 2 := by
  intro x hx
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
  simp

theorem trOf_ok {lt lPd : ℕ} (x : TrC lt (lPd + lt) (lt + lPd) (F P)) : (trOf x).Ok lt lPd where
  pV := by simp [trOf]
  W := by simp [trOf]
  Pv := by simp [trOf]
  sqL := by simp [trOf, sumOf]
  sqR := by simp [trOf, sumOf]
  sqS := sent_two _
  sqY := by simp [trOf, sumOf]
  sqV := by simp [trOf, sumOf]
  prL := by simp [trOf, sumOf]
  prR := by simp [trOf, sumOf]
  prS := sent_two _
  prY := by simp [trOf, sumOf]
  prV := by simp [trOf, sumOf]
  nmL := by simp [trOf, sumOf]
  nmR := by simp [trOf, sumOf]
  nmS := sent_two _
  nmY := by simp [trOf, sumOf]
  nmV := by simp [trOf, sumOf]
  lgL := by simp [trOf, sumOf]
  lgR := by simp [trOf, sumOf]
  lgS := sent_two _
  lgY := by simp [trOf, sumOf]
  lgV := by simp [trOf, sumOf]

/-! ## 2b. Values the cells stand for, in the field -/

theorem given_sizes {S : Type} {p : VerifiableInference.Desc.Kinds.Head.Par}
    {L : VerifiableInference.Desc.Kinds.Head.Seat S} {s : S} {g : VerifiableInference.Desc.Kinds.Head.Given}
    (h : VerifiableInference.Desc.Kinds.Head.given p L s = .ok g) : g.sizes = p.sizes := by
  unfold VerifiableInference.Desc.Kinds.Head.given at h
  obtain ⟨z, -, h⟩ := K6Step.ex_bind_ok.mp h
  obtain ⟨y, -, h⟩ := K6Step.ex_bind_ok.mp h
  obtain ⟨_, -, h⟩ := K6Step.ex_bind_ok.mp h
  rw [K6Step.ex_pure_ok] at h
  rw [← h]

theorem zip_eq : ∀ (l : List (RndC (F P))) (zl : List (Ext (F P))) (zv : List OnBytes.E),
    zl.map toE = zv.map tw →
    (l.zip zl).map (fun x => (x.1.sent.toList.map toE, toE x.1.r, toE x.2)) =
      ((l.map fun r => (r.sent.toList.map eOfExt, eOfExt r.r)).zip zv).map
        (fun x => (x.1.1.map tw, tw x.1.2, tw x.2))
  | [], _, _, _ => by simp
  | _ :: _, [], zv, h => by cases zv with | nil => simp | cons => simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | r :: l, z :: zl, v :: zv, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.map_cons]
    rw [zip_eq l zl zv h.2]
    simp only [List.map_map, Function.comp_def, tw_eOfExt, h.1]

theorem zt_list {lt : ℕ} (zt : Vector (Ext (F P)) lt) (Z : VerifiableInference.Desc.Kinds.Point)
    (hs : Z.size = lt) (hc : ∀ k (hk : k < lt), toE zt[k] = tw (Z.getD k OnBytes.zeroE)) :
    zt.toList.map toE = Z.toList.map tw := by
  apply List.ext_getElem (by simp [hs])
  intro k h1 h2
  have hk : k < lt := by simpa using h1
  simp only [List.getElem_map, Vector.getElem_toList, Array.getElem_toList]
  rw [hc k hk]
  simp [Array.getD, hs, hk]

/-- **A sumcheck's claim is its cell**: where `PointSum`'s spec holds at the sumcheck's cells, the
coordinates' cells mean `z` and the target's cell means the record's target, the record's claim (the
fold from `mu + eps · T`) means the output cell. -/
theorem claim_agrees {n m : ℕ} [NeZero n] (b : Bool) (x : SumC n m (F P))
    (z : VerifiableInference.Desc.Kinds.Point) (zs : Vector (Ext (F P)) n)
    (hz : zs.toList.map toE = z.toList.map tw) (Tc c : Ext (F P))
    (hc : (PointSum n).Spec ⟨⟨x.mu, x.eps, Tc⟩, x.rs, zs, x.y, x.beta⟩ c)
    (h : VerifiableInference.Desc.Part.MaskedSum.Heard) (lead m' : ℕ)
    (hcl : h.claim = VerifiableInference.Desc.Part.MaskedSum.after
      (VerifiableInference.Desc.Kinds.Head.Law.callOf lead z m').all (sumOf b x).read.rounds
      (OnBytes.addE (sumOf b x).mu (OnBytes.mulE (sumOf b x).eps h.target)))
    (hT : tw h.target = toE Tc) : tw h.claim = toE c := by
  have hlen : z.toList.length = n := by
    have := congrArg List.length hz
    simpa using this.symm
  rw [hcl]
  show tw (VerifiableInference.Desc.Part.MaskedSum.after
    (z.toList.map (VerifiableInference.Desc.Part.MaskedSum.Var.point · 3) ++
      [VerifiableInference.Desc.Part.MaskedSum.Var.point OnBytes.zeroE 3])
    ((sumOf b x).rs ++ [((sumOf b x).y, (sumOf b x).beta)])
    (OnBytes.addE (sumOf b x).mu (OnBytes.mulE (sumOf b x).eps h.target))) = _
  rw [sum_tie z.toList (sumOf b x).rs (sumOf b x).y (sumOf b x).beta (sumOf b x).mu (sumOf b x).eps
    h.target (by simp [sumOf, hlen]) (sent_two x.rs) (by simp [sumOf])]
  have hc' : toE c = roundM 0 (1 :: List.replicate 2 0) (x.y.toList.map toE)
      (pointM (zipM x.rs zs) (toE x.mu + toE x.eps * toE Tc)) (toE x.beta) := hc
  rw [hc', hT]
  unfold zipM
  rw [zip_eq x.rs.toList zs.toList z.toList hz]
  simp only [sumOf, List.map_map, Function.comp_def, tw_eOfExt]

/-! ## 3. The premises -/

section Premises

variable {S : Type} (H : CutHashI) (RF : K6Chunk.RecH6 S) (p : VerifiableInference.Desc.Kinds.Head.Par)
  (L : VerifiableInference.Desc.Kinds.Head.Seat S) (lt lPd nsP : ℕ)

/-- `TapeLink6`'s input: the rounds gadget's cells, the transcript cells, its own. -/
structure TlIn (Hr Ht Tr : TypeMap) (F : Type) where
  rd : Hr F
  tr : Tr F
  h : Ht F
deriving ProvableStruct

/-- **Premise (RC-1 2b): the views read strictly as K6's rounds, with the transcript's values.** -/
structure TapeLink6 {lab : ℕ} {ds : List Fmt.DeclaredRound} (RG : Rounds lab ds) where
  Ht : TypeMap
  [iHt : ProvableType Ht]
  circuit : GeneralFormalCircuit (F P) (TlIn RG.Hr Ht (TrC lt (lPd + lt) (lt + lPd))) unit
  assume : ∀ i d, circuit.Assumptions i d
  sound : ∀ i o d, circuit.Spec i o d → ∃ t : OnBytes.K.Kc.Tape,
    VerifiableInference.Desc.First.Tape.tapeT { rows := fun e => e.name == "BAT-sigma" }
      ((RG.viewsOf i.rd).map noDigest)
      ((p.declare (let _ := p.sizes; VerifiableInference.Desc.Kinds.Head.rounds)).map (·.entry)) =
        some t ∧
    t.map (fun x => (x.sent, x.drawn)) = tape6 (trOf i.tr)

attribute [instance] TapeLink6.iHt

/-- `RecOpen6`'s input: the record handle, the lookup point's cells, its own. -/
structure RoIn (Ho : TypeMap) (lt : ℕ) (F : Type) where
  recH : Digest32 F
  zt : Vector (Ext F) lt
  h : Ho F
deriving ProvableStruct

/-- What K6's hearing reads of the lookup's point (at the letters `g`): `zt` has `lt` coordinates,
and they are the cells `zt`. -/
def ZtOpen6 (g : VerifiableInference.Desc.Kinds.Head.Given) (zt : Vector (Ext (F P)) lt) : Prop :=
  VerifiableInference.Desc.Kinds.FinalNorm.zt.size = lt ∧
    (∀ k (hk : k < lt), toE zt[k] = tw (VerifiableInference.Desc.Kinds.FinalNorm.zt.getD k OnBytes.zeroE))

/-- **`Room` for K6's hearing**: the ledger is well laid and has room `41 + 8 lt + 4 lPd` from `next`
on (upstream's count). -/
def Room6 (F0 : Fork) : Prop := WellLaid F0 ∧ Fresh F0 (41 + 8 * lt + 4 * lPd)

/-- **What the incoming cut provides of the record at K6** (4.7 design §3/§5, lead 9 Nov: K3-C/lay
exit conjuncts, proved by the producer at its exit; the form Lookup targets):
* `seat`: the seat's letters are given (`given p L s = .ok g`: the lookup's points are laid, a next
  token was heard, the calls' key points end in the lookup's point);
* `room`: `Room6` of the record's ledger;
* `ns`: the ledger's slot count is `nsP` (head-4 with Lookup, 14 Nov: Lookup's K3-lay exit produces it
  at `nsP := X.H.ns` from `calls_ns_in_scope`/`open_ns` and `Frame4`; Head composes `X.H.ns ≤ P` from
  Batch's `plan_in_scope` for `K6HearRead.hearAt6_room`'s `hns`). An equality, not `≤ P`, so the
  producer owes no Batch fact. -/
structure FromK3Lay6 (s : S) : Prop where
  seat : ∃ g, VerifiableInference.Desc.Kinds.Head.given p L s = .ok g
  room : Room6 lt lPd (L.ledger s)
  ns : (L.ledger s).ns = nsP

/-- **Premise (record blob, G2): the lookup point's cells.** `sound`: at the seat's letters, the
cells `zt` are the lookup's point. (Its former field `lay` is gone: `FromK3Lay6` comes from the
incoming cut, `K6Pre.chunkSoundP`.) -/
structure RecOpen6 where
  Ho : TypeMap
  [iHo : ProvableType Ho]
  circuit : GeneralFormalCircuit (F P) (RoIn Ho lt) unit
  assume : ∀ i d, circuit.Assumptions i d
  sound : ∀ i o d, circuit.Spec i o d → ∀ s : S, digestOf i.recH = RF.hdl (s) →
    ∀ g, VerifiableInference.Desc.Kinds.Head.given p L s = .ok g → ZtOpen6 lt g i.zt ∨ H.Collision

attribute [instance] RecOpen6.iHo

/-- The hearing's record has the cells' four claims and the level's target (read in the field). -/
def Agrees (Hd : VerifiableInference.Desc.Kinds.Head.HeardAll) (cS cP cN cL tS : Ext (F P)) : Prop :=
  (∃ h : VerifiableInference.Desc.Part.MaskedSum.Heard, Hd.1.squares.psc = some h ∧
    tw h.claim = toE cS ∧ tw h.target = toE tS) ∧
  (∃ h : VerifiableInference.Desc.Part.MaskedSum.Heard, Hd.1.products.psc = some h ∧
    tw h.claim = toE cP) ∧
  (∃ h : VerifiableInference.Desc.Part.MaskedSum.Heard, Hd.2.1.normed.psc = some h ∧
    tw h.claim = toE cN) ∧
  (∃ h : VerifiableInference.Desc.Part.MaskedSum.Heard, Hd.2.2.logits.psc = some h ∧
    tw h.claim = toE cL)

/-- `Lay6`'s input: the record handle, the rounds gadget's cells, the transcript cells, the four
claims, the level's target, its own. -/
structure LyIn (Hr Hl Tr : TypeMap) (F : Type) where
  recH : Digest32 F
  rd : Hr F
  tr : Tr F
  cS : Ext F
  cP : Ext F
  cN : Ext F
  cL : Ext F
  tS : Ext F
  h : Hl F
deriving ProvableStruct

/-- **Premise (record blob, G13 with the ledger's writes absorbed): the new record's handle.** -/
structure Lay6 {lab : ℕ} {ds : List Fmt.DeclaredRound} (RG : Rounds lab ds) where
  Hl : TypeMap
  [iHl : ProvableType Hl]
  circuit : GeneralFormalCircuit (F P) (LyIn RG.Hr Hl (TrC lt (lPd + lt) (lt + lPd))) Digest32
  /-- the blob writer's row has a fixed number of cells (its layout is plan data) -/
  len : ℕ
  hlen : ∀ x, circuit.localLength x = len
  assume : ∀ i d, circuit.Assumptions i d
  sound : ∀ i o d, circuit.Spec i o d → ∀ (s : S) (g : VerifiableInference.Desc.Kinds.Head.Given)
    (Hd : VerifiableInference.Desc.Kinds.Head.HeardAll) (G : Fork),
    digestOf i.recH = RF.hdl (s) → VerifiableInference.Desc.Kinds.Head.given p L s = .ok g →
    VerifiableInference.Desc.Kinds.Head.hear (L.ledger s) ((RG.viewsOf i.rd).map noDigest) =
      some (Hd, G, []) →
    Agrees Hd i.cS i.cP i.cN i.cL i.tS →
    (∃ s1 s2, L.setLedger s G = .ok s1 ∧ L.setHeard s1 Hd = .ok s2 ∧
      digestOf o = RF.hdl ((L.setWeightClaim s2
        ((fun (_ : VerifiableInference.Desc.Kinds.Head.Given)
            (_ : VerifiableInference.Desc.Kinds.Head.Behind) =>
            VerifiableInference.Desc.Kinds.Head.forTheMerge) g ⟨Hd.1, Hd.2.1, Hd.2.2⟩)))) ∨
      H.Collision

attribute [instance] Lay6.iHl

end Premises

/-! ## 4. The decision circuit -/

instance neZero_add_left (a b : ℕ) [NeZero b] : NeZero (a + b) := ⟨by have := NeZero.ne b; omega⟩
instance neZero_add_right (a b : ℕ) [NeZero a] : NeZero (a + b) := ⟨by have := NeZero.ne a; omega⟩

/-- An element of E as the value of three cells. -/
def cV (x : Cb.Gl.E) : Ext (F P) := ⟨x.c0, x.c1, x.c2⟩

theorem peval_cE (env : Environment (F P)) (x : Cb.Gl.E) : ProvableStruct.eval env (cE x) = cV x := by
  unfold cE cV
  simp [circuit_norm, explicit_provable_type]

theorem eval_cE (env : Environment (F P)) (x : Cb.Gl.E) : eval env (cE x) = cV x := by
  rw [ProvableStruct.eval_eq_eval (α := Ext)]
  exact peval_cE env x

theorem toE_cV (x : Cb.Gl.E) : toE (cV x) = x := rfl

/-- 1/2, and `2^-lPd`, read in the field. -/
def halfE : Cb.Gl.E := tw VerifiableInference.Desc.Kinds.half
def hlE (lPd : ℕ) : Cb.Gl.E := tw (OnBytes.powE VerifiableInference.Desc.Kinds.half lPd)

/-- The level's coordinates: `lPd` halves, then `pV`; the head's own: `zt`, then `lPd` halves. -/
def zsS (lPd : ℕ) {lt : ℕ} (pV : ProvableVector Ext lt (Expression (F P))) :
    ProvableVector Ext (lPd + lt) (Expression (F P)) := Vector.replicate lPd (cE halfE) ++ pV
def zsL (lPd : ℕ) {lt : ℕ} (zt : ProvableVector Ext lt (Expression (F P))) :
    ProvableVector Ext (lt + lPd) (Expression (F P)) := zt ++ Vector.replicate lPd (cE halfE)
def zvS (lPd : ℕ) {lt : ℕ} (pV : Vector (Ext (F P)) lt) : Vector (Ext (F P)) (lPd + lt) :=
  Vector.replicate lPd (cV halfE) ++ pV
def zvL (lPd : ℕ) {lt : ℕ} (zt : Vector (Ext (F P)) lt) : Vector (Ext (F P)) (lt + lPd) :=
  zt ++ Vector.replicate lPd (cV halfE)

theorem eval_zsS (env : Environment (F P)) (lPd : ℕ) {lt : ℕ} (pV : ProvableVector Ext lt (Expression (F P))) :
    eval env (zsS lPd pV) = zvS lPd (eval env pV) := by
  rw [eval_vector, eval_vector]
  unfold zsS zvS
  rw [Vector.map_append, Vector.map_replicate, eval_cE]

theorem eval_zsL (env : Environment (F P)) (lPd : ℕ) {lt : ℕ} (zt : ProvableVector Ext lt (Expression (F P))) :
    eval env (zsL lPd zt) = zvL lPd (eval env zt) := by
  rw [eval_vector, eval_vector]
  unfold zsL zvL
  rw [Vector.map_append, Vector.map_replicate, eval_cE]

/-- The decision's input: the record handle, the rounds gadget's cells, its own. -/
structure MIn6 (Hr Hm : TypeMap) (F : Type) where
  recH : Digest32 F
  rd : Hr F
  h : Hm F
deriving ProvableStruct

/-- The decision's own cells: the transcript, the lookup point, the premise gadgets' cells. -/
structure Hm6 (Ht Ho Hl Tr : TypeMap) (lt : ℕ) (F : Type) where
  tr : Tr F
  zt : Vector (Ext F) lt
  tl : Ht F
  ro : Ho F
  ly : Hl F
deriving ProvableStruct

section Circuit

variable {S : Type} {H : CutHashI} {RF : K6Chunk.RecH6 S} {p : VerifiableInference.Desc.Kinds.Head.Par}
  {L : VerifiableInference.Desc.Kinds.Head.Seat S} {lt lPd nsP : ℕ} [NeZero lt] {lab : ℕ}
  {ds : List Fmt.DeclaredRound} {RG : Rounds lab ds}
  (TL : TapeLink6 p lt lPd RG) (RC : RecOpen6 H RF p L lt) (LY : Lay6 H RF p L lt lPd RG)

/-- The decision's own cells at the premises. -/
abbrev HmT := Hm6 TL.Ht RC.Ho LY.Hl (TrC lt (lPd + lt) (lt + lPd)) lt

/-- **K6's decision row**: the tape link, the record's reads, the level's target (Horner, one
product), the four masked sumchecks, the lay. -/
def hearMain (i : Var (MIn6 RG.Hr (HmT TL RC LY)) (F P)) : Circuit (F P) (Var Digest32 (F P)) := do
  TL.circuit ⟨i.rd, i.h.tr, i.h.tl⟩
  RC.circuit ⟨i.recH, i.h.zt, i.h.ro⟩
  let g9 ← FlashVerify.E3.Horner 9 ⟨i.h.tr.W, i.h.tr.gam⟩
  let tS ← FlashVerify.E3.Mul ⟨cE (hlE lPd), g9⟩
  let cS ← PointSum (lPd + lt) ⟨⟨i.h.tr.sq.mu, i.h.tr.sq.eps, tS⟩, i.h.tr.sq.rs, zsS lPd i.h.tr.pV,
    i.h.tr.sq.y, i.h.tr.sq.beta⟩
  let cP ← PointSum lt ⟨⟨i.h.tr.pr.mu, i.h.tr.pr.eps, i.h.tr.pr.cl⟩, i.h.tr.pr.rs, i.h.tr.pV,
    i.h.tr.pr.y, i.h.tr.pr.beta⟩
  let cN ← PointSum lt ⟨⟨i.h.tr.nm.mu, i.h.tr.nm.eps, i.h.tr.nm.cl⟩, i.h.tr.nm.rs, i.h.zt,
    i.h.tr.nm.y, i.h.tr.nm.beta⟩
  let cL ← PointSum (lt + lPd) ⟨⟨i.h.tr.lg.mu, i.h.tr.lg.eps, i.h.tr.lg.cl⟩, i.h.tr.lg.rs,
    zsL lPd i.h.zt, i.h.tr.lg.y, i.h.tr.lg.beta⟩
  LY.circuit ⟨i.recH, i.rd, i.h.tr, cS, cP, cN, cL, tS, i.h.ly⟩

/-- The decision row's elaboration (by hand: the lay's input holds computed cells; K11-D's
pitfall). -/
instance hearElaborated : ElaboratedCircuit (F P) (MIn6 RG.Hr (HmT TL RC LY)) Digest32
    (hearMain TL RC LY) where
  localLength i := (hearMain TL RC LY i).localLength 0
  localLength_eq i off := by
    simp only [hearMain, circuit_norm, LY.hlen]
    rfl
  channelsWithGuarantees := TL.circuit.channelsWithGuarantees ++ RC.circuit.channelsWithGuarantees ++
    (FlashVerify.E3.Horner 9).channelsWithGuarantees ++ FlashVerify.E3.Mul.channelsWithGuarantees ++
    (PointSum (lPd + lt)).channelsWithGuarantees ++ (PointSum lt).channelsWithGuarantees ++
    (PointSum lt).channelsWithGuarantees ++ (PointSum (lt + lPd)).channelsWithGuarantees ++
    LY.circuit.channelsWithGuarantees
  channelsLawful := by
    dsimp only [ElaboratedCircuit.ChannelsLawful]
    intro i off
    simp only [hearMain, circuit_norm, seval]

/-- **What the decision row says**: every gadget's spec at the row's cells. -/
def MSpec6 (i : MIn6 RG.Hr (HmT TL RC LY) (F P)) (o : Digest32 (F P)) (d : ProverData (F P)) :
    Prop :=
  TL.circuit.Spec ⟨i.rd, i.h.tr, i.h.tl⟩ () d ∧ RC.circuit.Spec ⟨i.recH, i.h.zt, i.h.ro⟩ () d ∧
  ∃ g9 tS cS cP cN cL : Ext (F P),
    (FlashVerify.E3.Horner 9).Spec ⟨i.h.tr.W, i.h.tr.gam⟩ g9 ∧ FlashVerify.E3.Mul.Spec ⟨cV (hlE lPd), g9⟩ tS ∧
    (PointSum (lPd + lt)).Spec ⟨⟨i.h.tr.sq.mu, i.h.tr.sq.eps, tS⟩, i.h.tr.sq.rs, zvS lPd i.h.tr.pV,
      i.h.tr.sq.y, i.h.tr.sq.beta⟩ cS ∧
    (PointSum lt).Spec ⟨⟨i.h.tr.pr.mu, i.h.tr.pr.eps, i.h.tr.pr.cl⟩, i.h.tr.pr.rs, i.h.tr.pV,
      i.h.tr.pr.y, i.h.tr.pr.beta⟩ cP ∧
    (PointSum lt).Spec ⟨⟨i.h.tr.nm.mu, i.h.tr.nm.eps, i.h.tr.nm.cl⟩, i.h.tr.nm.rs, i.h.zt,
      i.h.tr.nm.y, i.h.tr.nm.beta⟩ cN ∧
    (PointSum (lt + lPd)).Spec ⟨⟨i.h.tr.lg.mu, i.h.tr.lg.eps, i.h.tr.lg.cl⟩, i.h.tr.lg.rs,
      zvL lPd i.h.zt, i.h.tr.lg.y, i.h.tr.lg.beta⟩ cL ∧
    LY.circuit.Spec ⟨i.recH, i.rd, i.h.tr, cS, cP, cN, cL, tS, i.h.ly⟩ o d

set_option maxHeartbeats 1000000 in
/-- **K6's decision row as a general circuit.** -/
def hearC : GeneralFormalCircuit (F P) (MIn6 RG.Hr (HmT TL RC LY)) Digest32 where
  main := hearMain TL RC LY
  elaborated := hearElaborated TL RC LY
  Spec := MSpec6 TL RC LY
  ProverAssumptions i data hint :=
    TL.circuit.ProverAssumptions ⟨i.rd, i.h.tr, i.h.tl⟩ data hint ∧
    RC.circuit.ProverAssumptions ⟨i.recH, i.h.zt, i.h.ro⟩ data hint ∧
    (∀ a b c e f, LY.circuit.ProverAssumptions ⟨i.recH, i.rd, i.h.tr, a, b, c, e, f, i.h.ly⟩ data hint)
  channelsWithRequirements := TL.circuit.channelsWithRequirements ++
    RC.circuit.channelsWithRequirements ++ LY.circuit.channelsWithRequirements
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [hearMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [List.subset_def, FlashVerify.E3.MAdd, FlashVerify.E3.Mul, FlashVerify.E3.Horner, PointSum]
    all_goals first | done | tauto
  soundness := by
    circuit_proof_start [hearMain, MSpec6, eval_cE, peval_cE, eval_zsS, eval_zsL]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h_holds
    exact ⟨⟨h1 (TL.assume _ _), h2 (RC.assume _ _), _, _, _, _, _, _, h3 trivial, h4 trivial,
      h5 trivial, h6 trivial, h7 trivial, h8 trivial, h9 (LY.assume _ _)⟩,
      Or.inr (TL.assume _ _), Or.inr (RC.assume _ _), Or.inr trivial, Or.inr trivial,
      Or.inr trivial, Or.inr trivial, Or.inr trivial, Or.inr (LY.assume _ _)⟩
  completeness := by
    circuit_proof_start [hearMain, eval_cE, peval_cE, eval_zsS, eval_zsL]
    obtain ⟨p1, p2, p4⟩ := h_assumptions
    and_intros
    all_goals first | exact p1 | exact p2 | exact p4 _ _ _ _ _ | trivial

theorem tS_eq {lt nS nL lPd : ℕ} (x : TrC lt nS nL (F P)) (g9 tS : Ext (F P))
    (hG : (FlashVerify.E3.Horner 9).Spec ⟨x.W, x.gam⟩ g9) (hM : FlashVerify.E3.Mul.Spec ⟨cV (hlE lPd), g9⟩ tS) :
    toE tS = tTS lPd (trOf x) := by
  have hG' : toE g9 = ∑ k ∈ Finset.range 9, toE (x.W.toList.getD k ⟨0, 0, 0⟩) * toE x.gam ^ k := hG
  have hM' : toE tS = toE (cV (hlE lPd)) * toE g9 := hM
  rw [hM', hG', toE_cV]
  unfold tTS hlE trOf
  refine congrArg (fun t => tw (OnBytes.powE VerifiableInference.Desc.Kinds.half lPd) * t) ?_
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Finset.sum_range_succ,
    Finset.sum_range_zero]
  have e : ∀ k, k < 9 → tw ((x.W.toList.map eOfExt).getD k OnBytes.zeroE) =
      toE (x.W.toList.getD k ⟨0, 0, 0⟩) := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_map, tw_eOfExt]
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num),
    e 5 (by norm_num), e 6 (by norm_num), e 7 (by norm_num), e 8 (by norm_num), tw_eOfExt]
  ring

/-- **The decision row's spec, at a record the incoming cut provides for** (`FromK3Lay6`: seat and
`Room`): if the in-handle is record `s`'s, K6's decision accepts at the rounds gadget's views
(without digest) and the out-handle is the new record's, or the cut hash collides. -/
theorem hear_soundL (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd)
    (i : MIn6 RG.Hr (HmT TL RC LY) (F P)) (o : Digest32 (F P)) (d : ProverData (F P))
    (h : MSpec6 TL RC LY i o d) (s : S) (hs : digestOf i.recH = RF.hdl (s))
    (hlay : FromK3Lay6 p L lt lPd nsP s) :
    (∃ s', K6Decided L p s ((RG.viewsOf i.rd).map noDigest) s' ∧ digestOf o = RF.hdl (s')) ∨
      H.Collision := by
  obtain ⟨hTL, hRO, g9, tS, cS, cP, cN, cL, hG, hM, hS, hP, hN, hL, hLY⟩ := h
  obtain ⟨⟨g, hg⟩, hroom⟩ := hlay
  obtain ⟨hWL, hFr⟩ : WellLaid (L.ledger s) ∧ Fresh (L.ledger s) (41 + 8 * lt + 4 * lPd) := hroom
  rcases RC.sound _ _ _ hRO s hs g hg with ⟨hztS, hztC⟩ | hc
  swap; · exact Or.inr hc
  obtain ⟨t, ht, htm⟩ := TL.sound _ _ _ hTL
  have hsz : g.sizes = p.sizes := given_sizes hg
  have elt : VerifiableInference.Desc.Kinds.Norm.lt = lt := by
    show g.sizes.lt = lt
    rw [hsz]; exact hlt
  have elPd : VerifiableInference.Desc.Kinds.Norm.lPd = lPd := by
    show VerifiableInference.Desc.Kinds.clog2 g.sizes.d = lPd
    rw [hsz]; exact hlPd
  have hRO6 : List.Forall₂ RO ((RG.viewsOf i.rd).map noDigest) (tape6 (trOf i.h.tr)) := by
    rw [← htm]; exact ro_of_tapeT _ _ _ t ht
  obtain ⟨Hd, G, hhear, sS, sP, sN, sL⟩ := hear_run hWL (by rw [elt, elPd]; exact hFr)
    (by rw [elt]; exact hztS) (trOf i.h.tr) (by rw [elt, elPd]; exact trOf_ok _) hRO6
  have hztL : i.h.zt.toList.map toE = VerifiableInference.Desc.Kinds.FinalNorm.zt.toList.map tw :=
    zt_list _ _ hztS hztC
  have htS := tS_eq i.h.tr g9 tS hG hM
  have hag : Agrees Hd cS cP cN cL tS := by
    obtain ⟨h1, e1, c1, t1⟩ := sS
    obtain ⟨h2, e2, c2, t2⟩ := sP
    obtain ⟨h3, e3, c3, t3⟩ := sN
    obtain ⟨h4, e4, c4, t4⟩ := sL
    refine ⟨⟨h1, e1, ?_, by rw [t1, elPd, htS]⟩, ⟨h2, e2, ?_⟩, ⟨h3, e3, ?_⟩, ⟨h4, e4, ?_⟩⟩
    · refine claim_agrees false i.h.tr.sq _ (zvS lPd i.h.tr.pV) ?_ tS cS hS h1 0 2 c1
        (by rw [t1, elPd, htS])
      rw [elPd]
      simp [zvS, VerifiableInference.Desc.Kinds.halves, toE_cV, halfE, trOf, List.map_map,
        Function.comp_def, tw_eOfExt]
    · refine claim_agrees true i.h.tr.pr _ i.h.tr.pV ?_ i.h.tr.pr.cl cP hP h2 1 4 c2
        (by rw [t2]; simp [trOf, sumOf, tw_eOfExt])
      simp [trOf, List.map_map, Function.comp_def, tw_eOfExt]
    · exact claim_agrees true i.h.tr.nm _ i.h.zt hztL i.h.tr.nm.cl cN hN h3 1 2 c3
        (by rw [t3]; simp [trOf, sumOf, tw_eOfExt])
    · refine claim_agrees true i.h.tr.lg _ (zvL lPd i.h.zt) ?_ i.h.tr.lg.cl cL hL h4 1 2 c4
        (by rw [t4]; simp [trOf, sumOf, tw_eOfExt])
      rw [elPd]
      simp only [zvL, Vector.toList_append, List.map_append, hztL, Array.toList_append]
      simp [VerifiableInference.Desc.Kinds.halves, toE_cV, halfE]
  rcases LY.sound _ _ _ hLY s g Hd G hs hg hhear hag with ⟨s1, s2, h1, h2, hd⟩ | hc
  · refine Or.inl ⟨_, ⟨g, t, Hd, G, [], s1, s2, hg, ?_, hhear, rfl, h1, h2, rfl⟩, hd⟩
    rw [hsz]
    exact ht
  · exact Or.inr hc

/-- **The decision row's spec gives `K6RowP`'s `decides`** at a record with `FromK3Lay6` (the
precondition the incoming cut provides: K3 → K6 handover, `Contract/LaneBnd.lean`
`Handover.posInv_of_bnd`; taken by `K6Pre.chunkSoundP`). Same statement as `hear_soundL`. -/
theorem hear_sound (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd)
    (i : MIn6 RG.Hr (HmT TL RC LY) (F P)) (o : Digest32 (F P)) (d : ProverData (F P))
    (h : MSpec6 TL RC LY i o d) (s : S) (hs : digestOf i.recH = RF.hdl (s))
    (hlay : FromK3Lay6 p L lt lPd nsP s) :
    (∃ s', K6Decided L p s ((RG.viewsOf i.rd).map noDigest) s' ∧ digestOf o = RF.hdl (s')) ∨
      H.Collision :=
  hear_soundL TL RC LY hlt hlPd i o d h s hs hlay

end Circuit

end FlashVerify.Lane.Head.K6Hear
