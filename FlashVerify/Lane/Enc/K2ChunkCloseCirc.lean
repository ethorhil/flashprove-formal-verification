import FlashVerify.Lane.Enc.K2ChunkCloseRow
import FlashVerify.Lane.Enc.K2ChunkRounds
import FlashVerify.Lane.Enc.ReadOldLive
import FlashVerify.Lane.Enc.K2RowCheck
import FlashVerify.Lane.Enc.K2Record
import FlashVerify.Lane.Enc.K2LimbRange
import FlashVerify.Lane.Enc.K2ColsBelow

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 7: the close circuit (position `m + 1` of chunk A), meeting `CloseG`

Section 1: the close step's semantics. Section 2: the column log read again. Section 3: sub-circuits on
rewired cells (`Wire`, `comapG`/`comapA`/`comapC`; each switch row enters the close row on its own, so no
proof unfolds all their cells at once). Section 4: the close row (`close`, `close_soundness`,
`close_completeness`), its ties (`Ties`), `close_sound`, the close gadget `closeG : CloseG` and the fused
close `stepOK_fused`.

## 1. The close step from rows, with `staticOk`/`g16Ok`/`placesOf` from the SW-3d cells
* `Side`: what the instance's own checks give (link 23×, head `H:2`, finish `F:1`): the sending's
  rest without its behind part (`K2ChunkClose.RestPre`) and the step from a full rest to the record
  behind (`fin`). `side_link`, `side_head`, `side_fin` build it from K2-3/4/5's rows less `rest`.
* `BehindRest i L`: `K2RowCheck.behind_of_rows'`'s premises **less** `hpl`, `hS`, `hG`.
* `close_core`: SW-3d's spec on the live cells (`LiveSpec`) and `LiveRep` give `placesOf`,
  `staticOk`, `g16Ok` (`ReadOld.Live.ok_of_spec`); with `BehindRest` and `Side`, `Block.step` of the
  K2 block says yes (`behind_of_rows'` → `rest_of_behind` → `Side.fin` → `block_of_decide`).
-/

namespace FlashVerify.Lane.Enc.K2ChunkCloseCirc

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Lane.Enc.K2ChunkSeq
open OnBytes
open Tw.K2 (Par9 S9 Front SwOut SwIn switchNotices sendByL8 switchBehind)
open VerifiableInference.Desc.First (S HeadOwn FinOwn)
open VerifiableInference.Desc.First.K2 (P2 par9 rounds flat behindArgs codeSwitchKind decideWith)
open FlashVerify.Lane.Enc.K2ChunkClose (RestPre rest_of_behind ColsOk close_of_decide)
open FlashVerify.Lane.Enc.K2Join (JCells JSpec JTie S1 S3 stAt pairs id0 keptIds)
open FlashVerify.Lane.Enc.ReadOld (placesOf treesOf widthAt keyAt bookOf)
open FlashVerify.Lane.Enc.ReadOld.Sym (g16Ok)
open FlashVerify.Lane.Enc.ReadOld.SymC (RowsOut RowsSpec)
open FlashVerify.Lane.Enc.ReadOld.Glue (selOf rowAt)
open FlashVerify.Lane.Enc.K2RowCheck (RowLSpec RowLTie)

/-! ## 1. Semantics -/

/-- **The instance's own side of the close** at the opened state `s` (rounds `r₁ r₂`, columns
regrouped `gs`): the sending's rest without its behind part, and the step from a full rest (behind
the record `w`) to the record `out w` (K2-3/4/5's rows less `rest`). -/
structure Side (p : P2) (s : S) (r₁ r₂ : Fmt.RoundView) (gs : List (List (Nat × List UInt64))) where
  s9 : S9
  x : Front
  roots : ℕ
  K : ℕ
  pre : RestPre (par9 p) s9 x r₁ r₂ roots K
  out : SwOut → S
  fin : ∀ w, K2Common.Rest (par9 p) s9 x r₁ r₂ (flat p gs) w roots K →
    decideWith sendByL8 p s [r₁, r₂] gs = .ok (out w)

open FlashVerify.Lane.Enc.K2ChainFirst (linkOut) in
/-- **The side at a link** (`chainFirstEW`, 23 instances), from K2-3's rows less `rest`; the parts
that read the behind record `w` (F7–F9 `firstBehind`, B1, G35) for every `w` a rest is behind. -/
def side_link {p : P2} {s : S} {r₁ r₂ : Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    {x : Front} {roots K : ℕ} (hfit : roundsFit (rounds p) [r₁, r₂] = true)
    (stands : p.stands = .link) (here : s.here = .between) (due : Johnson.Desc.First.Walk.firstDue s.check = true)
    (front : Tw.K2.firstFront s.st s.check.frame = .ok x) (plain : x.plain = 0)
    (settled : s.noneWaits = true)
    (nz : p.nonZero = Desc.Plain.answersMax (switchNotices x.T x.others))
    (pre : RestPre (par9 p) (K2ChainFirst.s9 s) x (noDigest r₁) (noDigest r₂) roots K)
    (beh : SwOut → Statement × ReqFrame × Array ℕ)
    (behindF : ∀ w, K2Common.Rest (par9 p) (K2ChainFirst.s9 s) x (noDigest r₁) (noDigest r₂)
      (flat p gs) w roots K → Tw.K2.firstBehind w.st x w.out [] = .ok (beh w) ∧ w.opened = [] ∧
        (beh w).2.1.group = p.grp)
    (groups : gs.length = p.read.length) :
    Side p s (noDigest r₁) (noDigest r₂) gs where
  s9 := K2ChainFirst.s9 s
  x := x
  roots := roots
  K := K
  pre := pre
  out w := linkOut s (beh w).1 w roots (beh w).2.1
  fin w r := by
    obtain ⟨hb, ht, hg⟩ := behindF w r
    exact K2ChainFirst.step_of_rows hfit (S' := (beh w).1) (f := (beh w).2.1) (mine := (beh w).2.2)
      ⟨stands, here, due, front, plain, settled, nz, r, hb, ht, groups, hg⟩

/-- **The side at the head** (`headSwitchEW`, `H:2`), from K2-4's rows less `rest`. -/
def side_head {p : P2} {s : S} {r₁ r₂ : Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    {a : HeadOwn} {G : ReqGroup} {roots K : ℕ} (hfit : roundsFit (rounds p) [r₁, r₂] = true)
    (stands : p.stands = .head) (here : s.here = .head a) (grp : a.fr.group = p.grp)
    (group : s.check.frame.groups[s.check.frame.link]? = some G) (settled : s.noneWaits = true)
    (nz : p.nonZero = Desc.Plain.answersMax (switchNotices G.target (K2HeadSwitch.headNotices s)))
    (pre : RestPre (par9 p) (K2HeadSwitch.s9 s a) (VerifiableInference.Desc.First.K2.headFrontOf s a G.target)
      (noDigest r₁) (noDigest r₂) roots K)
    (taken : ∀ w, K2Common.Rest (par9 p) (K2HeadSwitch.s9 s a) (VerifiableInference.Desc.First.K2.headFrontOf s a G.target)
      (noDigest r₁) (noDigest r₂) (flat p gs) w roots K → w.opened = [])
    (groups : gs.length = p.read.length) :
    Side p s (noDigest r₁) (noDigest r₂) gs where
  s9 := K2HeadSwitch.s9 s a
  x := VerifiableInference.Desc.First.K2.headFrontOf s a G.target
  roots := roots
  K := K
  pre := pre
  out w := K2HeadSwitch.headOut s a w roots
  fin w r := K2HeadSwitch.step_of_rows hfit
    ⟨stands, here, grp, group, settled, nz, r, taken w r, groups⟩

/-- **The side at the finish** (`finishSwitchEW`, `F:1`), from K2-5's rows less `rest`. -/
def side_fin {p : P2} {s : S} {r₁ r₂ : Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    {a : FinOwn} {G : ReqGroup} {roots K : ℕ} (hfit : roundsFit (rounds p) [r₁, r₂] = true)
    (stands : p.stands = .finish) (here : s.here = .fin a) (grp : a.fr.group = p.grp)
    (laid : a.G = some G) (settled : s.noneWaits = true)
    (nz : p.nonZero = Desc.Plain.answersMax (switchNotices G.target #[]))
    (pre : RestPre (par9 p) (K2FinishSwitch.s9 s a) (VerifiableInference.Desc.First.K2.finFrontOf s a G)
      (noDigest r₁) (noDigest r₂) roots K)
    (taken : ∀ w, K2Common.Rest (par9 p) (K2FinishSwitch.s9 s a) (VerifiableInference.Desc.First.K2.finFrontOf s a G)
      (noDigest r₁) (noDigest r₂) (flat p gs) w roots K → w.opened = [])
    (groups : gs.length = p.read.length) :
    Side p s (noDigest r₁) (noDigest r₂) gs where
  s9 := K2FinishSwitch.s9 s a
  x := VerifiableInference.Desc.First.K2.finFrontOf s a G
  roots := roots
  K := K
  pre := pre
  out w := K2FinishSwitch.finOut s a w roots
  fin w r := K2FinishSwitch.step_of_rows hfit
    ⟨stands, here, grp, laid, settled, nz, r, taken w r, groups⟩

/-- **`behind_of_rows'`'s premises less `hpl`, `hS`, `hG`** (those three come from the SW-3d cells),
at the switch input `i`, the LOC entry's `logN` being SW-3d's plan parameter `L`. The readOld items
are at the places `plOf i` (what `ok_of_spec` gives). -/
structure BehindRest (i : SwIn) (L : ℕ) where
  e : Fmt.Entry
  hk : e.logN ≤ 32
  hL : e.logN = L
  mL : ℕ
  nE : ℕ
  nTr : ℕ
  r : Fmt.Row
  xl : Loc.LocIn mL (F P)
  ys : fields mL (F P)
  hLoc : Loc.Spec e mL nE nTr xl ys
  hRep : Loc.Rep e mL nE nTr r xl i
  hcode : (i.st.codes.base.getD i.old.code default).logN = e.logN
  cnt : ℕ
  av : ℕ → ℕ
  w : ℕ → ℕ → List UInt64
  left : List Tw.K2.Col
  hc : (List.range cnt).map av = OnBytes.listOfT i.drawn.poss
  hw : ∀ t ∈ treesOf (ReadOld.Live.plOf i), ∀ k, k < cnt → (w t k).length = widthAt i.book t
  ho : i.opened = (treesOf (ReadOld.Live.plOf i)).flatMap (fun t =>
    (List.range cnt).map fun k => (keyAt i.firstTree i.book t, av k, w t k)) ++ left
  idx : ℕ → ℕ → ℕ
  NW : ℕ
  xw : ℕ → Vector (F P) NW
  hx : ∀ slot, slot < cnt → ∀ t ∈ treesOf (ReadOld.Live.plOf i), ∀ q, q < widthAt i.book t →
    ∃ h : idx t q < NW, (xw slot)[idx t q] = OnBytes.Slice.toF ((w t slot).getD q 0)
  out : ℕ → RowsOut i.old.keptRows (F P)
  hout : ∀ slot, slot < cnt → RowsSpec (selOf i (ReadOld.Live.plOf i) idx)
    (OnBytes.Slice.readL i.old.gamma) (OnBytes.Slice.readL (i.old.gamma.take i.old.layout.h))
    (xw slot) (out slot)
  a : F P
  b : F P
  hLt : 0 < i.T.shape.maskRows → Rows.LtSpec ⟨a, b⟩ ∧ a = ((id0 i : ℕ) : F P) ∧
    b = ((i.st.oracles.size : ℕ) : F P) ∧ id0 i < P ∧ i.st.oracles.size < P
  xg : JCells 0 (F P)
  hJg : JSpec xg
  tJg : JTie xg (S1 i) i.grp (id0 i) false
  nM : ℕ → ℕ
  xk : (k : ℕ) → JCells (nM k) (F P)
  hJk : ∀ k (hk : k < (pairs i).length), JSpec (xk k) ∧
    JTie (xk k) (stAt i k) i.grp ((pairs i)[k]).1 ((pairs i)[k]).2.keptAgain
  nK : ℕ
  nC : ℕ
  nPr : ℕ
  nPt : ℕ
  xr : Rows.Cells nK nC nPr nPt (F P)
  hR : Rows.Spec xr
  hTie : ∀ y : Array E, y.size = cnt * i.old.rows → Rows.Tie xr (S3 i) i.old i.T i.grp
    (keptIds i) (OnBytes.Positions.ofDraws e.logN i.drawn.poss) y
  nR : ℕ
  cR : Vector (F P) nR
  hcR : RowLSpec cR
  hRowL : ∀ (y : Array E) (rows : List Row), y.size = cnt * i.old.rows →
    (∀ slot, slot < cnt → ∀ q, q < i.old.rows →
      OnBytes.Slice.readV y (slot * i.old.rows + q) = FlashVerify.E3.toE (rowAt (out slot) q)) →
    VerifiableInference.Desc.Own.swRows (S3 i) i.old i.T (id0 i) (keptIds i)
      (OnBytes.Positions.ofDraws e.logN i.drawn.poss) y = some rows →
    RowLTie cR (S3 i) i.grp rows

/-- **`switchBehind` says yes** from `BehindRest` and the SW-3d cells (spec and `LiveRep`). -/
theorem behind_of_live {i : SwIn} {m nT NP G kp hp L : ℕ} (hm : m < 2 ^ 31) (hkp : kp < 32)
    (hNP : NP < 2 ^ 32) (hG : G < 2 ^ 32) (hLP : L < P)
    {lv : ReadOld.Live.LiveIn m nT NP G (F P)} (hRep : ReadOld.Live.LiveRep lv i)
    (hS : ReadOld.Live.LiveSpec m nT NP G kp hp L lv) (B : BehindRest i L) :
    ∃ w, switchBehind i = .ok w := by
  obtain ⟨hpl, hst, hg⟩ := ReadOld.Live.ok_of_spec hm hkp hNP hG hLP hRep hS
  rw [← B.hL] at hst
  obtain ⟨y, rows, -, hb⟩ := K2RowCheck.behind_of_rows' B.hk B.hLoc B.hRep B.hcode B.av B.w B.left
    B.hc hpl hst hg B.hw B.ho B.idx B.xw B.hx B.out B.hout B.hLt B.hJg B.tJg B.nM B.xk B.hJk B.hR
    B.hTie B.hcR B.hRowL
  exact ⟨_, hb⟩

/-- **The close step from the rows and the SW-3d cells**: the round fit, the column test and the
regrouped columns (`Block.step`'s own checks), the instance's side, the SW-3d cells (`LiveRep`,
`LiveSpec`) and the rest of `behind_of_rows'`'s premises at the switch input give a yes of
`Block.step` of the K2 block. No `staticOk`/`g16Ok`/`placesOf` hypothesis. -/
theorem close_core {Cl : Type} {ft : ℕ} {p : P2} {lay : List K2ChunkSeq.Slot} {s : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))} {gs : List (List (Nat × List UInt64))}
    (hfit : roundsFit (rounds p) [r₁, r₂] = true) (hcols : ColsOk ft p [r₁, r₂] lay acc)
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (sd : Side p s (noDigest r₁) (noDigest r₂) gs)
    {m nT NP G kp hp L : ℕ} (hm : m < 2 ^ 31) (hkp : kp < 32) (hNP : NP < 2 ^ 32) (hG : G < 2 ^ 32)
    (hLP : L < P) {lv : ReadOld.Live.LiveIn m nT NP G (F P)}
    (hRep : ReadOld.Live.LiveRep lv (sd.pre.args (flat p gs)))
    (hS : ReadOld.Live.LiveSpec m nT NP G kp hp L lv) (B : BehindRest (sd.pre.args (flat p gs)) L) :
    ∃ s', blockStep ft (codeSwitchKind (Cl := Cl) p) s ([r₁, r₂], colsOf lay acc) = some s' := by
  obtain ⟨w, hb⟩ := behind_of_live hm hkp hNP hG hLP hRep hS B
  have hd := sd.fin w (rest_of_behind sd.pre (flat p gs) hb)
  exact ⟨_, K2ChunkClose.block_of_decide (Cl := Cl) hfit hcols hgs hd⟩


/-! ## 2. The column log, read again

The close holds the columns of the positions logged before it (`nP`, re-read) as cells and checks
that the log over them is the cut's log: one link per position, `ds[j+1] = H(ds[j], col j)`, each
link's digest checked to be bytes (so the next link hashes the digest's bytes, as `logOf` does).
-/

open FlashVerify.Pilot
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkStep (LogIn cells_logIn p8 byteCells_digestOf)

/-- One link of the log: previous digest, the position's cells, the new digest. -/
structure LinkIn (Lc : ℕ) (F : Type) where
  prev : Vector F 32
  c : Vector F Lc
  d : Vector F 32
deriving ProvableStruct

section Log
variable (Lc : ℕ) {H : CutHashI} (G : CutDigest.Gadget H (LogIn Lc))

def linkMain (x : Var (LinkIn Lc) (F P)) : Circuit (F P) Unit := do
  let o ← G.circuit ⟨x.prev, x.c⟩
  assertEquals (M := fields 32) o x.d
  Circuit.forEach x.d fun c => Gadgets.ToBits.rangeCheck 8 p8 c

instance linkElaborated : ElaboratedCircuit (F P) (LinkIn Lc) unit (linkMain Lc G) := by
  elaborate_circuit

/-- What a link says: the new digest is the hash of the previous one and the cells, and is bytes. -/
def LinkSpec (x : LinkIn Lc (F P)) : Prop :=
  digestOf x.d = (Ledger.BlobFor.ofProvable (LogIn Lc)).handle H ⟨x.prev, x.c⟩ ∧
    ∀ j : Fin 32, x.d[j.val].val < 2 ^ 8

/-- What the honest prover gives a link. -/
def LinkHonest (x : LinkIn Lc (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  G.circuit.ProverAssumptions ⟨x.prev, x.c⟩ data hint ∧
    (∀ o, G.circuit.ProverSpec ⟨x.prev, x.c⟩ o hint → o = x.d) ∧ ∀ j : Fin 32, x.d[j.val].val < 2 ^ 8

def Link : GeneralFormalCircuit (F P) (LinkIn Lc) unit where
  main := linkMain Lc G
  elaborated := linkElaborated Lc G
  Spec x _ _ := LinkSpec Lc (H := H) x
  ProverAssumptions x d h := LinkHonest Lc G x d h
  channelsWithRequirements := G.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [linkMain, LinkSpec, Gadgets.ToBits.rangeCheck]
    obtain ⟨hg, he, hb⟩ := h_holds
    refine ⟨⟨?_, fun j => ?_⟩, Or.inr (G.assume _ _)⟩
    · rw [← he]; exact G.sound _ _ _ (hg (G.assume _ _))
    · have e := h_input.2.2; subst e; simpa using hb j
  completeness := by
    circuit_proof_start [linkMain, LinkHonest, Gadgets.ToBits.rangeCheck]
    obtain ⟨ha, hp, hb⟩ := h_assumptions
    have e := h_input.2.2; subst e
    exact ⟨ha, hp _ (h_env ha).2, fun j => by simpa using hb j⟩

theorem link_eval (env : Environment (F P)) (v : Var (LinkIn Lc) (F P)) :
    eval env v = ⟨v.prev.map (Expression.eval env), v.c.map (Expression.eval env),
      v.d.map (Expression.eval env)⟩ := by
  obtain ⟨a, b, c⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

/-- The log's cells: the re-read positions, the empty log's digest and the `nP` digests along the
chain. -/
structure LogReIn (nP Lc : ℕ) (F : Type) where
  cols : ProvableVector (fields Lc) nP F
  hd : Vector F 32
  tl : ProvableVector (fields 32) nP F
deriving ProvableStruct

theorem logRe_eval (env : Environment (F P)) {nP : ℕ} (v : Var (LogReIn nP Lc) (F P)) :
    eval env v = ⟨v.cols.map (eval env), v.hd.map (Expression.eval env), v.tl.map (eval env)⟩ := by
  obtain ⟨a, b, c⟩ := v
  first
    | rfl
    | (simp only [circuit_norm, eval_vector, ProvableType.eval_fields]; done)
    | (simp only [circuit_norm, eval_vector]; done)
    | simp only [circuit_norm, explicit_provable_type, eval_vector]

instance linkInh : Inhabited (Var (LinkIn Lc) (F P)) :=
  ⟨⟨Vector.replicate 32 0, Vector.replicate Lc 0, Vector.replicate 32 0⟩⟩

/-- The digest after `j` positions (`hd` before any). -/
def dAt {α : Type} {nP : ℕ} (x : LogReIn nP Lc α) (j : ℕ) (hj : j ≤ nP) : Vector α 32 :=
  if h : j = 0 then x.hd else x.tl[j - 1]'(by omega)

/-- The links of the chain. -/
def linksOf {α : Type} {nP : ℕ} (x : LogReIn nP Lc α) : Vector (LinkIn Lc α) nP :=
  Vector.ofFn fun j => ⟨dAt Lc x j.val (le_of_lt j.isLt), x.cols[j.val], x.tl[j.val]⟩

variable (hGc : ∀ a b : Var (LogIn Lc) (F P), G.circuit.localLength a = G.circuit.localLength b)

include hGc in
/-- A link's witness count does not depend on its cells (the gadget's does not). -/
@[reducible] def linkConst : Circuit.ConstantLength (fun l : Var (LinkIn Lc) (F P) => Link Lc G l) :=
  Circuit.ConstantLength.fromConstantLength fun a n => by
    simp only [circuit_norm]
    change (linkElaborated Lc G).localLength a = (linkElaborated Lc G).localLength default
    rw [← (linkElaborated Lc G).localLength_eq a 0, ← (linkElaborated Lc G).localLength_eq default 0]
    simp only [linkMain, circuit_norm]
    rw [hGc]

include hGc in
def logReMain {nP : ℕ} (x : Var (LogReIn nP Lc) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach (linksOf Lc x) (fun l => Link Lc G l) (linkConst Lc G hGc)

instance logReElaborated (nP : ℕ) :
    ElaboratedCircuit (F P) (LogReIn nP Lc) unit (logReMain Lc G hGc) := by
  elaborate_circuit

/-- **What the re-read says**: every link of the chain. -/
def LogReSpec {nP : ℕ} (x : LogReIn nP Lc (F P)) : Prop :=
  ∀ j : Fin nP, LinkSpec Lc (H := H) (linksOf Lc x)[j]

def LogReHonest {nP : ℕ} (x : LogReIn nP Lc (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) :
    Prop :=
  ∀ j : Fin nP, LinkHonest Lc G (linksOf Lc x)[j] data hint

theorem linksOf_eval (env : Environment (F P)) {nP : ℕ} (v : Var (LogReIn nP Lc) (F P)) (j : Fin nP) :
    eval env (linksOf Lc v)[j] = (linksOf Lc (eval env v))[j] := by
  rw [link_eval, logRe_eval]
  simp only [linksOf, dAt, Vector.getElem_ofFn]
  by_cases h : j.val = 0 <;> simp [h, ProvableType.eval_fields]

theorem linksOf_evalN (env : Environment (F P)) {nP : ℕ} (v : Var (LogReIn nP Lc) (F P)) (j : ℕ)
    (hj : j < nP) : eval env (linksOf Lc v)[j] = (linksOf Lc (eval env v))[j] :=
  linksOf_eval Lc env v ⟨j, hj⟩

theorem logRe_soundness (nP : ℕ) :
    GeneralFormalCircuit.Soundness (Input := LogReIn nP Lc) (Output := unit) (F P) (logReMain Lc G hGc)
      (fun _ _ => True) (fun x _ _ => LogReSpec Lc (H := H) x) := by
  circuit_proof_start [logReMain, Link]
  intro j
  obtain ⟨h1, h2, h3⟩ := h_input
  rw [eval_vector] at h1 h3
  have hj := h_holds j
  rw [← ProvableStruct.eval_eq_eval, linksOf_evalN Lc env _ j.val j.isLt, logRe_eval] at hj
  simp only [h1, h2, h3] at hj
  exact hj

theorem logRe_completeness (nP : ℕ) :
    GeneralFormalCircuit.Completeness (Input := LogReIn nP Lc) (Output := unit) (F P) (logReMain Lc G hGc)
      (fun x d h => LogReHonest Lc G x d h) (fun _ _ _ => True) := by
  circuit_proof_start [logReMain, Link]
  intro j
  obtain ⟨h1, h2, h3⟩ := h_input
  rw [eval_vector] at h1 h3
  rw [← ProvableStruct.eval_eq_eval, linksOf_evalN Lc env.toEnvironment _ j.val j.isLt, logRe_eval]
  simp only [h1, h2, h3]
  exact h_assumptions j

/-- **The log re-read** (`nP` links). -/
def LogRe (nP : ℕ) : GeneralFormalCircuit (F P) (LogReIn nP Lc) unit where
  main := logReMain Lc G hGc
  elaborated := logReElaborated Lc G hGc nP
  Spec x _ _ := LogReSpec Lc (H := H) x
  ProverAssumptions x d h := LogReHonest Lc G x d h
  channelsWithRequirements := (List.ofFn fun _ : Fin nP => G.circuit.channelsWithRequirements).flatten
  soundness := logRe_soundness Lc G hGc nP
  completeness := logRe_completeness Lc G hGc nP

end Log

/-! ## 2b. The close row's facts against the opened state -/

open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Contract.Ledger (cellListBytes cellListBytes_inj)

theorem log_next' {Lc : ℕ} {H : CutHashI} (d : Vector (F P) 32) (c : Vector (F P) Lc)
    (acc : List (List (F P))) (hl : digestOf d = logOf H acc) (hv : ∀ j : Fin 32, d[j.val].val < 2 ^ 8) :
    (Ledger.BlobFor.ofProvable (K2ChunkStep.LogIn Lc)).handle H ⟨d, c⟩ = logOf H (acc ++ [c.toList]) := by
  rw [logOf_append, ← hl, K2ChunkStep.byteCells_digestOf _ hv]
  unfold Ledger.BlobFor.handle Ledger.BlobFor.bytes
  rw [K2ChunkStep.cells_logIn]

theorem emptyD_bytes (H : CutHashI) : ∀ j : Fin 32, (K2ChunkRounds.emptyD H)[j.val].val < 2 ^ 8 := by
  intro j
  simp only [K2ChunkRounds.emptyD, Vector.getElem_ofFn]
  have hb := UInt8.toNat_lt ((H.hash ByteArray.empty).data.getD j.val 0)
  rw [ZMod.val_cast_of_lt (by have := p32; omega)]
  exact hb

/-- **The re-read log is the logged positions' log**: link by link, the digest after `j` positions
is the log of the first `j` columns (and is bytes). -/
theorem chain {nP Lc : ℕ} {H : CutHashI} (x : LogReIn nP Lc (F P)) (h : LogReSpec Lc (H := H) x)
    (h0 : x.hd = K2ChunkRounds.emptyD H) :
    ∀ j (hj : j ≤ nP), digestOf (dAt Lc x j hj) = logOf H ((x.cols.toList.take j).map Vector.toList) ∧
      ∀ i : Fin 32, (dAt Lc x j hj)[i.val].val < 2 ^ 8
  | 0, _ => by
    simp only [dAt, dif_pos, h0]
    exact ⟨by simpa using K2ChunkRounds.digestOf_emptyD H, emptyD_bytes H⟩
  | j + 1, hj => by
    obtain ⟨ih1, ih2⟩ := chain x h h0 j (by omega)
    obtain ⟨l1, l2⟩ := h ⟨j, by omega⟩
    simp only [linksOf, Fin.getElem_fin, Vector.getElem_ofFn] at l1 l2
    have e : dAt Lc x (j + 1) hj = x.tl[j] := by
      unfold dAt
      rw [dif_neg (by omega)]
      simp only [Nat.add_sub_cancel]
      try rfl
    rw [e]
    refine ⟨l1.trans ?_, l2⟩
    rw [log_next' _ _ _ ih1 ih2, List.take_succ, List.getElem?_eq_getElem (by simp; omega)]
    simp

/-- The logged columns as lists. -/
def colsL {n Lc : ℕ} (v : Vector (Vector (F P) Lc) n) : List (List (F P)) := v.toList.map Vector.toList

/-- **The opened handle**: the record's and the rounds' cells are the opened state's, or a
collision. -/
theorem open_of {S' : Type} {H : CutHashI} (bf : RecForm H S') (hH : H.InStatement)
    {sd need nr np Lr : ℕ} {q : K2ChunkRounds.RoundsC sd need nr np (F P)} {rc : Vector (F P) Lr}
    {d : Vector (F P) 32} (hq : q.Ok)
    (hd : digestOf d = (Ledger.BlobFor.ofProvable (K2ChunkRounds.OpenIn Lr sd need nr np)).handle
      H ⟨0, q, rc⟩)
    {s : S'} {rs : List Fmt.RoundView}
    (hr : digestOf d = H.hash (K2ChunkRounds.encO bf sd need nr np (s, rs))) :
    (rc.toList = bf.cells s ∧ K2ChunkRounds.roundsOf q = rs) ∨ HashCollision := by
  have e : H.hash (cellListBytes (0 :: ((ProvableType.toElements q).toList ++ rc.toList))) =
      H.hash (cellListBytes (K2ChunkRounds.rForm sd need nr np rs ++ bf.cells s)) := by
    rw [← K2ChunkRounds.cells_openIn]; exact hd.symm.trans hr
  rcases H.eq_or_collision (f := cellListBytes) (fun _ _ h => cellListBytes_inj h) e with e | c
  · rw [← List.cons_append, ← K2ChunkRounds.rForm_roundsOf q hq] at e
    obtain ⟨e1, e2⟩ := K2ChunkRounds.rForm_append_inj e
    exact Or.inl ⟨e2, e1⟩
  · exact Or.inr (hH c)

/-- **The live cells with blobs** (`K2Record.Parts`): past the handles (`off`, e.g. `Parts.cells_core`),
record cell `off + k` is core cell `k`. -/
theorem cell_core {H : CutHashI} {S' : Type} (pt : K2Record.Parts H S') {s : S'} {Lr off : ℕ}
    (hoff : (pt.cells s).drop off = pt.coreOf s)
    {rc : Vector (F P) Lr} (hrc : rc.toList = pt.cells s) (k : ℕ) (hk : off + k < Lr) :
    rc[off + k] = (pt.coreOf s).getD k 0 := by
  rw [← hoff, List.getD_eq_getElem?_getD, List.getElem?_drop, ← hrc]
  simp [hk]

/-- The digest after `j` positions, evaluated. -/
theorem dAt_map (env : Environment (F P)) {Lc nP : ℕ} (c : ProvableVector (fields Lc) nP (Expression (F P)))
    (d : Vector (Expression (F P)) 32) (t : ProvableVector (fields 32) nP (Expression (F P))) (j : ℕ)
    (hj : j ≤ nP) :
    (dAt Lc ⟨c, d, t⟩ j hj).map (Expression.eval env) =
      dAt Lc ⟨eval env c, d.map (Expression.eval env), eval env t⟩ j hj := by
  unfold dAt
  by_cases h : j = 0
  · simp only [h, dif_pos]
  · simp only [h, dif_neg, not_false_eq_true, eval_vector, Vector.getElem_map, ProvableType.eval_fields]


/-! ## 3. Sub-circuits on rewired cells

`circuit_proof_start` on one circuit whose input holds all the switch rows' cells (LOC, joins, guard
row, …) together times out (lean-pitfalls, K2-C close circuit). So each switch row enters the close
as its own sub-circuit on the close row's cells, through a **wire** (`Wire J I`: the `I` cells as a
function of the `J` cells, on variables and on values, commuting with `eval`). `comapG`/`comapA`/
`comapC` turn a general circuit / an assertion / a circuit on `I` into a general circuit on `J`
whose spec is the original's at the wired cells; their proofs are generic (no struct unfolds), and
the close's proof sees only their specs. -/

/-- A wiring from `J` cells to `I` cells. -/
structure Wire (J I : TypeMap) [ProvableType J] [ProvableType I] where
  fV : Var J (F P) → Var I (F P)
  fE : J (F P) → I (F P)
  hf : ∀ (env : Environment (F P)) v, eval env (fV v) = fE (eval env v)

section Comap
variable {I J O : TypeMap} [ProvableType I] [ProvableType J] [ProvableType O] (w : Wire J I)

/-- A general circuit on wired cells. -/
def comapG (C : GeneralFormalCircuit (F P) I O) : GeneralFormalCircuit (F P) J O where
  main v := C (w.fV v)
  Assumptions v d := C.Assumptions (w.fE v) d
  Spec v o d := C.Spec (w.fE v) o d
  ProverAssumptions v d h := C.ProverAssumptions (w.fE v) d h
  ProverSpec v o h := C.ProverSpec (w.fE v) o h
  channelsWithRequirements := C.channelsWithRequirements
  soundness := by
    circuit_proof_start
    rw [w.hf, h_input] at h_holds ⊢
    exact ⟨h_holds h_assumptions, Or.inr h_assumptions⟩
  completeness := by
    circuit_proof_start
    rw [w.hf, h_input] at h_env ⊢
    exact ⟨h_assumptions, (h_env h_assumptions).2⟩

/-- An assertion on wired cells. -/
def comapA (C : FormalAssertion (F P) I) : GeneralFormalCircuit (F P) J unit where
  main v := C (w.fV v)
  Assumptions v _ := C.Assumptions (w.fE v)
  Spec v _ _ := C.Spec (w.fE v)
  ProverAssumptions v _ _ := C.Assumptions (w.fE v) ∧ C.Spec (w.fE v)
  channelsWithRequirements := C.channelsWithRequirements
  soundness := by
    circuit_proof_start
    rw [w.hf, h_input] at h_holds ⊢
    exact ⟨h_holds h_assumptions, Or.inr h_assumptions⟩
  completeness := by
    circuit_proof_start
    rw [w.hf, h_input]
    exact h_assumptions

/-- A circuit on wired cells. -/
def comapC (C : FormalCircuit (F P) I O) : GeneralFormalCircuit (F P) J O where
  main v := C (w.fV v)
  Assumptions v _ := C.Assumptions (w.fE v)
  Spec v o _ := C.Spec (w.fE v) o
  ProverAssumptions v _ _ := C.Assumptions (w.fE v)
  channelsWithRequirements := C.channelsWithRequirements
  soundness := by
    circuit_proof_start
    rw [w.hf, h_input] at h_holds ⊢
    exact ⟨h_holds h_assumptions, Or.inr h_assumptions⟩
  completeness := by
    circuit_proof_start
    rw [w.hf, h_input]
    exact h_assumptions

end Comap

/-- Flat cells read as a structure. -/
def dec {I : TypeMap} [ProvableType I] {n : ℕ} (h : ProvableType.size I = n) {α : Type}
    (v : Vector α n) : I α :=
  ProvableType.fromElements (v.cast h.symm)

theorem dec_eval (env : Environment (F P)) {I : TypeMap} [ProvableType I] {n : ℕ}
    (h : ProvableType.size I = n) (v : Vector (Expression (F P)) n) :
    eval env (dec h v : Var I (F P)) = dec h (v.map (Expression.eval env)) := by
  unfold dec
  rw [ProvableType.eval_fromElements]
  congr 1
  all_goals (ext i hi; simp)

/-! ### The LOC row with its words checked, and the kept joins -/

section Rows2
variable (e : Fmt.Entry) (hk : e.logN ≤ 32) (mL nE nTr : ℕ)

def locMain (x : Var (Loc.LocIn mL) (F P)) : Circuit (F P) (Var (fields mL) (F P)) := do
  Circuit.forEach x.words fun w => Send.WordOk.circuit w
  Loc.circuit e hk mL nE nTr x

instance locElaborated : ElaboratedCircuit (F P) (Loc.LocIn mL) (fields mL) (locMain e hk mL nE nTr) := by
  elaborate_circuit

/-- LOC with canonical words. -/
def LocOkSpec (x : Loc.LocIn mL (F P)) (ys : fields mL (F P)) : Prop :=
  (∀ j : Fin mL, (x.words[j.val]).Ok) ∧ Loc.Spec e mL nE nTr x ys

theorem locOk_soundness :
    GeneralFormalCircuit.Soundness (Input := Loc.LocIn mL) (Output := fields mL) (F P)
      (locMain e hk mL nE nTr) (fun _ _ => True) (fun x o _ => LocOkSpec e mL nE nTr x o) := by
  circuit_proof_start [locMain, Send.WordOk.circuit, Loc.circuit]
  obtain ⟨hW, hLoc⟩ := h_holds
  have hw := h_input.1
  have hW' : ∀ j : Fin mL, (input_words[j.val]).Ok := fun j => by
    have h1 := hW j
    rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, hw] at h1
    exact h1
  exact ⟨hW', hLoc hW'⟩

theorem locOk_completeness :
    GeneralFormalCircuit.Completeness (Input := Loc.LocIn mL) (Output := fields mL) (F P)
      (locMain e hk mL nE nTr) (fun x _ _ => Loc.ProverReq e mL nE nTr x) (fun _ _ _ => True) := by
  circuit_proof_start [locMain, Send.WordOk.circuit, Loc.circuit]
  have hw := h_input.1
  refine ⟨fun j => ?_, h_assumptions⟩
  rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, hw]
  exact h_assumptions.1 j

def LocOk : GeneralFormalCircuit (F P) (Loc.LocIn mL) (fields mL) where
  main := locMain e hk mL nE nTr
  elaborated := locElaborated e hk mL nE nTr
  Spec x o _ := LocOkSpec e mL nE nTr x o
  ProverAssumptions x _ _ := Loc.ProverReq e mL nE nTr x
  soundness := locOk_soundness e hk mL nE nTr
  completeness := locOk_completeness e hk mL nE nTr

end Rows2

/-- A flat field read as a structure. -/
def wFlat {I : TypeMap} [ProvableType I] {n : ℕ} (h : ProvableType.size I = n) : Wire (fields n) I where
  fV := dec h
  fE := dec h
  hf env v := by rw [dec_eval, ProvableType.eval_fields]

section Joins
variable (nJ nXk nKp : ℕ) (hXk : ProvableType.size (JCells nJ) = nXk)

/-- One join row on flat cells. -/
def JoinF := comapA (wFlat hXk) (K2Join.Join.circuit nJ)

def joinsMain (x : Var (ProvableVector (fields nXk) nKp) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach x fun j => JoinF nJ nXk hXk j

instance joinsElaborated : ElaboratedCircuit (F P) (ProvableVector (fields nXk) nKp) unit
    (joinsMain nJ nXk nKp hXk) := by
  elaborate_circuit

theorem joins_soundness :
    GeneralFormalCircuit.Soundness (Input := ProvableVector (fields nXk) nKp) (Output := unit) (F P)
      (joinsMain nJ nXk nKp hXk) (fun _ _ => True)
      (fun x _ _ => ∀ j : Fin nKp, JSpec (dec hXk x[j.val] : JCells nJ (F P))) := by
  circuit_proof_start [joinsMain]
  have e : ∀ i : Fin nKp, Vector.map (Expression.eval env) input_var[i.val] = input[i.val] := fun i => by
    rw [← h_input, eval_vector, Vector.getElem_map, ProvableType.eval_fields]
  refine ⟨fun j => ?_, fun i => Or.inr trivial⟩
  have h1 := h_holds j trivial
  rw [e j] at h1
  exact h1

theorem joins_completeness :
    GeneralFormalCircuit.Completeness (Input := ProvableVector (fields nXk) nKp) (Output := unit) (F P)
      (joinsMain nJ nXk nKp hXk) (fun x _ _ => ∀ j : Fin nKp, JSpec (dec hXk x[j.val] : JCells nJ (F P)))
      (fun _ _ _ => True) := by
  circuit_proof_start [joinsMain]
  intro i
  have e : Vector.map (Expression.eval env.toEnvironment) input_var[i.val] = input[i.val] := by
    rw [← h_input, eval_vector, Vector.getElem_map, ProvableType.eval_fields]
  rw [e]
  exact ⟨trivial, h_assumptions i⟩

@[circuit_norm] theorem joinF_req : (JoinF nJ nXk hXk).channelsWithRequirements = [] := rfl

@[circuit_norm] theorem flatten_ofFn_nil (n : ℕ) :
    (List.ofFn fun _ : Fin n => ([] : List (RawChannel (F P)))).flatten = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.flatten_cons, ih]; rfl

/-- The kept join rows (flat cells, one join row each). -/
def Joins : GeneralFormalCircuit (F P) (ProvableVector (fields nXk) nKp) unit where
  main := joinsMain nJ nXk nKp hXk
  elaborated := joinsElaborated nJ nXk nKp hXk
  Spec x _ _ := ∀ j : Fin nKp, JSpec (dec hXk x[j.val] : JCells nJ (F P))
  ProverAssumptions x _ _ := ∀ j : Fin nKp, JSpec (dec hXk x[j.val] : JCells nJ (F P))
  soundness := joins_soundness nJ nXk nKp hXk
  completeness := joins_completeness nJ nXk nKp hXk

end Joins

/-! ## Route (A), sites (ii)/(iii): below-prime words, read at the rounds' views

General lemmas, outside every `variable` block; `CSpec.rounds_wordsBelow` (section 4) applies them
to the close row. -/

/-- A range-checked limb word whose value is below `P` reads as a word below `fieldPrimeWord`. -/
theorem toU_lt_fieldPrimeWord {w : FlashVerify.Narrow.Word (F P)} (h : w.Ok) (hv : w.value < P) :
    w.toU < fieldPrimeWord := by
  have hP : P = 18446744069414584321 := Code.pGold_eq
  have hf : fieldPrimeWord.toNat = 18446744069414584321 := by decide +kernel
  rw [UInt64.lt_iff_toNat_lt_toNat, FlashVerify.Transcript.Query.toU_toNat_word h, hf]
  simp only [FlashVerify.Narrow.Word.value] at hv
  omega

/-- An element that is `Ok` and `Below` passes upstream's per-element test. -/
theorem triple_below {b : Send.BetaC (F P)} (h : b.Ok) (hb : b.Below) :
    (decide (b.toE.triple.1 < fieldPrimeWord) && decide (b.toE.triple.2.1 < fieldPrimeWord) &&
      decide (b.toE.triple.2.2 < fieldPrimeWord)) = true := by
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨b0, b1, b2⟩ := hb
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨toU_lt_fieldPrimeWord h0 b0, toU_lt_fieldPrimeWord h1 b1⟩, toU_lt_fieldPrimeWord h2 b2⟩

theorem vec_mem_below {m : ℕ} {xs : Vector (Send.BetaC (F P)) m}
    (h : ∀ i : Fin m, (xs[i.val]).Ok) (hb : ∀ i : Fin m, (xs[i.val]).Below) :
    ∀ b ∈ xs.toList, b.Ok ∧ b.Below := by
  intro b hm
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
  have hi' : i < m := by simpa using hi
  simp only [Vector.getElem_toList]
  exact ⟨h ⟨i, hi'⟩, hb ⟨i, hi'⟩⟩

/-- **The rounds' words are below the prime** — the `rounds` part of `viewWordsBelowPrime`, stated
with upstream's own test, on the views the cells spell. From `RoundsC.Ok` and `RoundsC.Below`, both
of which the close row gives (`CSpec.qok`, `CSpec.qbelow`). -/
theorem roundsOf_wordsBelow {sd need nr np : ℕ} {x : K2ChunkRounds.RoundsC sd need nr np (F P)}
    (h : x.Ok) (hb : x.Below) :
    (K2ChunkRounds.roundsOf x).all (fun r =>
      (r.drawn.elems.all fun x =>
        x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord) &&
      r.vals.all fun g =>
        match g with
        | .f x => x < fieldPrimeWord
        | .e x => x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord
        | .answer x => x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord
        | .word _ => true
        | .root _ => true) = true := by
  obtain ⟨hs, ha, hr⟩ := h
  obtain ⟨bs, ba, br⟩ := hb
  have S := vec_mem_below hs bs
  have A := vec_mem_below ha ba
  have R := vec_mem_below hr br
  rw [List.all_eq_true]
  intro r hm
  simp only [K2ChunkRounds.roundsOf, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simp only [List.all_nil, Bool.and_true, List.all_eq_true, List.mem_map]
    rintro t ⟨b, hbm, rfl⟩
    exact triple_below (S b hbm).1 (S b hbm).2
  · simp only [List.all_nil, Bool.true_and, List.all_eq_true, List.mem_map, List.mem_append]
    rintro g ⟨b, hbm, rfl⟩
    rcases hbm with hbm | hbm
    · exact triple_below (A b hbm).1 (A b hbm).2
    · exact triple_below (R b hbm).1 (R b hbm).2


/-! ## 4. The close row

One row: the cut cells of an opened state in (`tag = 1`), of the closed state out (`tag = 2`).
* the rounds' cells are canonical limbs below the prime (three `VecOkB` rows), the opened handle is the hash (`Go`)
  of `0`, the rounds' cells and the record's `Lr` cells (K2ChunkRounds' form `encO`), so the record's
  and the rounds' cells are the opened state's, or the hash collides;
* the log re-read (section 2) over the `nP` logged positions, from the empty log's digest to the
  cut's log; the `nR` positions not logged (the close fused into the last position chunk) as cells;
* the switch rows, each its own sub-circuit on the row's cells (section 3): SW-3d's live circuit on
  the record's live cells (at `lo`, see `Lay`) and the advice; LOC (words range-checked); SW-5's
  `Lt` row (G31); g's join row and `nKp` kept join rows; SW-5's guard row; the rowL cells (K2-Cw);
  G16 with the gamma cells (record cells at `gam`) and each slot's word cells
  (`lo + 2^32·hi` of the position's limb cells at `wl`/`wh`, the `idx` layout);
* the out record's cells hashed (`Gr`): the closed state's handle.

The row's hint cells hold the switch rows' cells flat (`dec` reads them), so no proof unfolds a
structure of all of them. -/

open FlashVerify.Lane.Enc.ReadOld.Live (LiveIn LiveSpec ScalC MemC SlotC TreeC MemA TreeA)
open FlashVerify.Lane.Enc.ReadOld.SymC (G16In Sel g16Spec Words)
open FlashVerify.Narrow (Word)
open FlashVerify.Pilot.ChunkVm (KX StepOK)

/-- **The close's sizes** (plan parameters; `cnt = nP + nR` is the block's opening positions). -/
structure Sz where
  -- the rounds' cells (as K2ChunkRounds)
  sd : ℕ
  need : ℕ
  nr : ℕ
  np : ℕ
  -- the record's cells, a position's cells, positions re-read from the log / fused into the close
  Lr : ℕ
  Lc : ℕ
  nP : ℕ
  nR : ℕ
  -- SW-3d (members, tree slots, part slots, groups; plan numbers kp, hp, L); advice cells
  mM : ℕ
  nT : ℕ
  NP : ℕ
  G : ℕ
  kp : ℕ
  hp : ℕ
  L : ℕ
  nAdv : ℕ
  -- LOC (cells `nXl`)
  mL : ℕ
  nE : ℕ
  nTr : ℕ
  nXl : ℕ
  -- joins: g's (cells `nXg`), kept (members `nJ`, cells `nXk` each, `nKp` rows)
  nXg : ℕ
  nJ : ℕ
  nXk : ℕ
  nKp : ℕ
  -- SW-5's guard row (cells `nXr`)
  nK : ℕ
  nC : ℕ
  nPr : ℕ
  nPt : ℕ
  nXr : ℕ
  -- rowL: made rows
  nRw : ℕ
  -- G16: k, h, kept rows, words per slot
  kk : ℕ
  hh : ℕ
  nKs : ℕ
  NW : ℕ

/-- The block's opening positions. -/
abbrev Sz.cnt (z : Sz) : ℕ := z.nP + z.nR

/-- **The close row's own cells** (the switch rows' cells flat). -/
structure CH (sd need nr np Lr nP Lc nR nAdv nXl nXg nXk nKp nXr nRw : ℕ) (F : Type) where
  q : K2ChunkRounds.RoundsC sd need nr np F
  rc : Vector F Lr
  lg : LogReIn nP Lc F
  rest : ProvableVector (fields Lc) nR F
  adv : Vector F nAdv
  xl : Vector F nXl
  lt : Rows.LtIn F
  xg : Vector F nXg
  xk : ProvableVector (fields nXk) nKp F
  xr : Vector F nXr
  cR : Vector F nRw
  rc' : Vector F Lr
deriving ProvableStruct

abbrev CHz (z : Sz) := CH z.sd z.need z.nr z.np z.Lr z.nP z.Lc z.nR z.nAdv z.nXl z.nXg z.nXk z.nKp
  z.nXr z.nRw

abbrev CI (z : Sz) := KX Cut (CHz z)

/-- SW-3d's record part of the live cells (the advice is not in the record). -/
structure LiveR (mM nT NP G : ℕ) (F : Type) where
  s : ScalC F
  mem : Vector (MemC F) mM
  slot : Vector (SlotC F) mM
  fresh : SlotC F
  tree : Vector (TreeC NP G F) nT
deriving ProvableStruct

/-- SW-3d's advice cells. -/
structure LiveA (mM nT G : ℕ) (F : Type) where
  madv : Vector (MemA F) mM
  tadv : Vector (TreeA G F) nT
deriving ProvableStruct

/-- The live cells from the record part and the advice. -/
def liveOf {α : Type} {mM nT NP G : ℕ} (r : LiveR mM nT NP G α) (a : LiveA mM nT G α) :
    LiveIn mM nT NP G α :=
  ⟨r.s, r.mem, r.slot, r.fresh, r.tree, a.madv, a.tadv⟩

/-- **The record layout the close reads**: SW-3d's record part sits at the record's cells from
`lo` on (with `K2Record.Parts`: `lo = 32 + 32·nG + c`, in the core, `cell_core`); gamma's `kk`
points at `gam`; a position's word `j` (of the `NW` G16 reads) has its limbs at `wl j`, `wh j`. The
flat cell counts are the structures' sizes. -/
structure Lay (z : Sz) where
  lo : ℕ
  hLive : lo + ProvableType.size (LiveR z.mM z.nT z.NP z.G) ≤ z.Lr
  hAdv : ProvableType.size (LiveA z.mM z.nT z.G) = z.nAdv
  hXl : ProvableType.size (Loc.LocIn z.mL) = z.nXl
  hXg : ProvableType.size (JCells 0) = z.nXg
  hXk : ProvableType.size (JCells z.nJ) = z.nXk
  hXr : ProvableType.size (Rows.Cells z.nK z.nC z.nPr z.nPt) = z.nXr
  hhk : z.hh ≤ z.kk
  gam : Fin z.kk → Fin 3 → Fin z.Lr
  wl : Fin z.NW → Fin z.Lc
  wh : Fin z.NW → Fin z.Lc
  -- SW-3d's bounds on its plan numbers
  hm : z.mM < 2 ^ 31
  hkp : z.kp < 32
  hNP : z.NP < 2 ^ 32
  hG : z.G < 2 ^ 32
  hLP : z.L < P

variable {z : Sz} (Ly : Lay z)

/-- The record part of the live cells. -/
def liveR {α : Type} (rc : Vector α z.Lr) : LiveR z.mM z.nT z.NP z.G α :=
  ProvableType.fromElements (Vector.ofFn fun j => rc[Ly.lo + j.val]'(by have := Ly.hLive; omega))

/-- The live cells of the row. -/
def liveC {α : Type} (h : CHz z α) : LiveIn z.mM z.nT z.NP z.G α :=
  liveOf (liveR Ly h.rc) (dec Ly.hAdv h.adv)

/-- The gamma cells. -/
def gkOf {α : Type} (rc : Vector α z.Lr) : Vector (FlashVerify.E3.Ext α) z.kk :=
  Vector.ofFn fun t => ⟨rc[(Ly.gam t 0).val], rc[(Ly.gam t 1).val], rc[(Ly.gam t 2).val]⟩

/-- G16's input: gamma (its first `hh` points again) and each slot's word cells. -/
def g16Of {α : Type} [Add α] [Mul α] (c32 : α) (rc : Vector α z.Lr)
    (cs : Vector (Vector α z.Lc) z.cnt) : G16In z.kk z.hh z.cnt z.NW α :=
  ⟨gkOf Ly rc, Vector.ofFn fun j => (gkOf Ly rc)[j.val]'(lt_of_lt_of_le j.isLt Ly.hhk),
    Vector.ofFn fun slot => ⟨Vector.ofFn fun j =>
      cs[slot.val][(Ly.wl j).val] + c32 * cs[slot.val][(Ly.wh j).val]⟩⟩

/-- G16's input of the row (positions: the logged ones, then the fused ones). -/
def g16C {α : Type} [Add α] [Mul α] (c32 : α) (h : CHz z α) : G16In z.kk z.hh z.cnt z.NW α :=
  g16Of Ly c32 h.rc (h.lg.cols.append h.rest)

/-! ### Evaluating the wiring -/

theorem ext_eval (env : Environment (F P)) (v : Var FlashVerify.E3.Ext (F P)) :
    eval env v = ⟨Expression.eval env v.c0, Expression.eval env v.c1, Expression.eval env v.c2⟩ := by
  obtain ⟨a, b, c⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type]

theorem wordsE_eval (env : Environment (F P)) {NW : ℕ} (v : Var (Words NW) (F P)) :
    eval env v = ⟨v.w.map (Expression.eval env)⟩ := by
  obtain ⟨w⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem g16In_eval (env : Environment (F P)) {k h m NW : ℕ} (v : Var (G16In k h m NW) (F P)) :
    eval env v = ⟨v.gk.map (eval env), v.gh.map (eval env), v.x.map (eval env)⟩ := by
  obtain ⟨a, b, c⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem liveR_eval (env : Environment (F P)) {mM nT NP G : ℕ} (v : Var (LiveR mM nT NP G) (F P)) :
    eval env v = ⟨eval env v.s, v.mem.map (eval env), v.slot.map (eval env), eval env v.fresh,
      v.tree.map (eval env)⟩ := by
  obtain ⟨a, b, c, d, f⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem liveA_eval (env : Environment (F P)) {mM nT G : ℕ} (v : Var (LiveA mM nT G) (F P)) :
    eval env v = ⟨v.madv.map (eval env), v.tadv.map (eval env)⟩ := by
  obtain ⟨a, b⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem liveOf_eval (env : Environment (F P)) {mM nT NP G : ℕ} (r : Var (LiveR mM nT NP G) (F P))
    (a : Var (LiveA mM nT G) (F P)) : eval env (liveOf r a) = liveOf (eval env r) (eval env a) := by
  rw [ReadOld.Live.live_eval, liveR_eval, liveA_eval]
  rfl

set_option maxHeartbeats 4000000 in
theorem liveR_eval' (env : Environment (F P)) (rc : Vector (Expression (F P)) z.Lr) :
    eval env (liveR Ly rc) = liveR Ly (rc.map (Expression.eval env)) := by
  simp only [liveR]
  rw [ProvableType.eval_fromElements]
  congr 1
  ext j hj
  simp only [Vector.getElem_map, Vector.getElem_ofFn]

theorem gkOf_eval (env : Environment (F P)) (rc : Vector (Expression (F P)) z.Lr) :
    (gkOf Ly rc).map (eval env) = gkOf Ly (rc.map (Expression.eval env)) := by
  ext t ht
  simp only [gkOf, Vector.getElem_map, Vector.getElem_ofFn]
  exact ext_eval env _

set_option maxHeartbeats 4000000 in
theorem g16Of_eval (env : Environment (F P)) (c : F P) (rc : Vector (Expression (F P)) z.Lr)
    (cs : Vector (Vector (Expression (F P)) z.Lc) z.cnt) :
    eval env (g16Of Ly (Expression.const c) rc cs) =
      g16Of Ly c (rc.map (Expression.eval env)) (cs.map (fun v => v.map (Expression.eval env))) := by
  rw [g16In_eval]
  simp only [g16Of]
  congr 1
  · exact gkOf_eval Ly env rc
  · ext j hj
    simp only [Vector.getElem_map, Vector.getElem_ofFn]
    rw [← Vector.getElem_map (eval env), gkOf_eval]
  · ext j hj
    simp only [Vector.getElem_map, Vector.getElem_ofFn]
    rw [wordsE_eval]
    congr 1
    ext q hq
    simp [Expression.eval]

set_option maxHeartbeats 4000000 in
theorem ch_eval (env : Environment (F P)) (v : Var (CHz z) (F P)) :
    eval env v = ⟨eval env v.q, eval env v.rc, eval env v.lg, eval env v.rest, eval env v.adv,
      eval env v.xl, eval env v.lt, eval env v.xg, eval env v.xk, eval env v.xr, eval env v.cR,
      eval env v.rc'⟩ := by
  obtain ⟨a, b, c, d, f, g, h, i, j, k, l, m⟩ := v
  simp only [circuit_norm]

/-! ### The wires and the switch rows as sub-circuits -/

/-- SW-3d's live cells. -/
def wLive : Wire (CHz z) (LiveIn z.mM z.nT z.NP z.G) where
  fV := liveC Ly
  fE := liveC Ly
  hf env v := by
    simp only [liveC]
    rw [liveOf_eval, liveR_eval', dec_eval]
    simp only [ch_eval, ProvableType.eval_fields]

/-- A flat field of the row read as a structure. -/
def wDec {I : TypeMap} [ProvableType I] {n : ℕ} (h : ProvableType.size I = n)
    (sel : ∀ {α : Type}, CHz z α → Vector α n)
    (hsel : ∀ (env : Environment (F P)) (v : Var (CHz z) (F P)),
      sel (eval env v) = (sel v).map (Expression.eval env)) : Wire (CHz z) I where
  fV v := dec h (sel v)
  fE v := dec h (sel v)
  hf env v := by rw [dec_eval, hsel]

/-- G16's input. -/
def wG16 : Wire (CHz z) (G16In z.kk z.hh z.cnt z.NW) where
  fV := g16C Ly (Expression.const ((2 : F P) ^ 32))
  fE := g16C Ly ((2 : F P) ^ 32)
  hf env v := by
    simp only [g16C]
    rw [g16Of_eval]
    simp only [ch_eval, ProvableType.eval_fields, eval_vector]
    congr 1
    ext k hk
    simp only [Vector.getElem_map, Vector.append, Vector.getElem_mk, Array.getElem_append,
      Vector.getElem_toArray, ProvableType.eval_fields]
    split <;> rename_i h <;> simp only [Vector.size_toArray] at h
    · rw [logRe_eval]; simp [h, eval_vector, ProvableType.eval_fields]
    · simp [h, eval_vector, ProvableType.eval_fields]

variable [NeZero z.nT] (e : Fmt.Entry) (hk : e.logN ≤ 32) (Sl : Sel (2 ^ z.kk) (2 ^ z.hh) z.nKs)

def SwLive := comapG (wLive Ly) (ReadOld.Live.circuit z.mM z.nT z.NP z.G z.kp z.hp z.L)
def SwLoc := comapG (wDec Ly.hXl (fun h => h.xl) (fun env v => by simp only [ch_eval, ProvableType.eval_fields]))
  (LocOk e hk z.mL z.nE z.nTr)
def SwJg := comapA (wDec Ly.hXg (fun h => h.xg) (fun env v => by simp only [ch_eval, ProvableType.eval_fields]))
  (K2Join.Join.circuit 0)
def wJk : Wire (CHz z) (ProvableVector (fields z.nXk) z.nKp) where
  fV h := h.xk
  fE h := h.xk
  hf env v := by simp only [ch_eval]

def SwJk := comapG wJk (Joins z.nJ z.nXk z.nKp Ly.hXk)
def SwRows := comapG (wDec Ly.hXr (fun h => h.xr) (fun env v => by simp only [ch_eval, ProvableType.eval_fields]))
  (Rows.circuit z.nK z.nC z.nPr z.nPt)
def SwG16 := comapC (wG16 Ly) (ReadOld.SymC.circuit z.kk z.hh z.nKs z.cnt z.NW Sl)

@[circuit_norm] theorem swLive_req : (SwLive Ly).channelsWithRequirements = [] := rfl
@[circuit_norm] theorem swLoc_req : (SwLoc Ly e hk).channelsWithRequirements = [] := rfl
@[circuit_norm] theorem swJg_req : (SwJg Ly).channelsWithRequirements = [] := rfl
@[circuit_norm] theorem swJk_req : (SwJk Ly).channelsWithRequirements = [] := rfl
@[circuit_norm] theorem swRows_req : (SwRows Ly).channelsWithRequirements = [] := rfl
@[circuit_norm] theorem swG16_req : (SwG16 Ly Sl).channelsWithRequirements = [] := rfl

/-- **What the switch rows say** on the row's cells (each sub-row's spec), with LOC's positions
`ys` and G16's rows per slot `outs`. -/
structure SwSpec (h : CHz z (F P)) (ys : Vector (F P) z.mL) (outs : Vector (RowsOut z.nKs (F P)) z.cnt) :
    Prop where
  live : LiveSpec z.mM z.nT z.NP z.G z.kp z.hp z.L (liveC Ly h)
  loc : LocOkSpec e z.mL z.nE z.nTr (dec Ly.hXl h.xl) ys
  lt : Rows.LtSpec h.lt
  jg : JSpec (dec Ly.hXg h.xg : JCells 0 (F P))
  jk : ∀ j : Fin z.nKp, JSpec (dec Ly.hXk h.xk[j.val] : JCells z.nJ (F P))
  rows : Rows.Spec (dec Ly.hXr h.xr : Rows.Cells z.nK z.nC z.nPr z.nPt (F P))
  rowL : RowLSpec h.cR
  g16 : g16Spec z.kk z.hh z.nKs z.cnt z.NW Sl (g16C Ly ((2 : F P) ^ 32) h) outs

/-- What the honest prover gives the switch rows. -/
structure SwHonest (h : CHz z (F P)) : Prop where
  live : LiveSpec z.mM z.nT z.NP z.G z.kp z.hp z.L (liveC Ly h)
  loc : Loc.ProverReq e z.mL z.nE z.nTr (dec Ly.hXl h.xl)
  lt : Rows.LtSpec h.lt ∧ h.lt.b.val ≤ 2 ^ 32
  jg : JSpec (dec Ly.hXg h.xg : JCells 0 (F P))
  jk : ∀ j : Fin z.nKp, JSpec (dec Ly.hXk h.xk[j.val] : JCells z.nJ (F P))
  rows : Rows.Spec (dec Ly.hXr h.xr : Rows.Cells z.nK z.nC z.nPr z.nPt (F P)) ∧
    (dec Ly.hXr h.xr : Rows.Cells z.nK z.nC z.nPr z.nPt (F P)).baseSize.val ≤ 2 ^ 32 ∧
    (dec Ly.hXr h.xr : Rows.Cells z.nK z.nC z.nPr z.nPt (F P)).maskSize.val ≤ 2 ^ 32
  rowL : RowLSpec h.cR

variable {H : CutHashI} (Go : CutDigest.Gadget H (K2ChunkRounds.OpenIn z.Lr z.sd z.need z.nr z.np))
  (Gl : CutDigest.Gadget H (K2ChunkStep.LogIn z.Lc)) (Gr : CutDigest.Gadget H (fields z.Lr))
  (hGc : ∀ a b : Var (K2ChunkStep.LogIn z.Lc) (F P), Gl.circuit.localLength a = Gl.circuit.localLength b)

def closeMain (a : Var (CI z) (F P)) : Circuit (F P) (Var Cut (F P)) := do
  assertZero (a.x.tag - 1)
  -- Route (A), sites (ii)/(iii): the rounds' elements are range checked AND below the prime
  -- (`wordsOK` conjuncts (1) and (2)); `VecOkB` is `VecOk` plus `K2LimbRange.Below` per word.
  Send.VecOkB.circuit z.sd a.h.q.seeds
  Send.VecOkB.circuit z.need a.h.q.ansS
  Send.VecOkB.circuit z.nr a.h.q.ansR
  let d ← Go.circuit ⟨0, a.h.q, a.h.rc⟩
  assertEquals (M := fields 32) d a.x.recH
  LogRe z.Lc Gl hGc z.nP a.h.lg
  assertEquals (M := fields 32) a.h.lg.hd ((K2ChunkRounds.emptyD H).map Expression.const)
  assertEquals (M := fields 32) (dAt z.Lc a.h.lg z.nP le_rfl) a.x.logH
  SwLive Ly a.h
  let _ ← SwLoc Ly e hk a.h
  Rows.Lt a.h.lt
  SwJg Ly a.h
  SwJk Ly a.h
  SwRows Ly a.h
  K2RowCheck.RowL.circuit z.nRw a.h.cR
  let _ ← SwG16 Ly Sl a.h
  -- K2-CT2r / CT6 step 1: the G16 limb cells are below `2^32` AND their words below `P`
  -- (route (A), lead's ruling 14 Nov). Logged positions and fused positions are checked
  -- separately, as `K2LimbRange.rowSpec_append` expects.
  K2LimbRange.LimbRows.circuit Ly.wl Ly.wh z.nP a.h.lg.cols
  K2LimbRange.LimbRows.circuit Ly.wl Ly.wh z.nR a.h.rest
  let d' ← Gr.circuit a.h.rc'
  return ⟨2, d', Vector.replicate 32 0, a.x.frH⟩

instance closeElaborated : ElaboratedCircuit (F P) (CI z) Cut (closeMain Ly e hk Sl Go Gl Gr hGc) := by
  elaborate_circuit

/-- **What the close row says.** -/
structure CSpec (a : CI z (F P)) (o : Cut (F P)) : Prop where
  tag : a.x.tag = 1
  qok : a.h.q.Ok
  /-- Sites (ii)/(iii): every seed and answer element is below the prime, word by word. -/
  qbelow : a.h.q.Below
  recH : digestOf a.x.recH = (Ledger.BlobFor.ofProvable (K2ChunkRounds.OpenIn z.Lr z.sd z.need z.nr z.np)).handle
    H ⟨0, a.h.q, a.h.rc⟩
  log : LogReSpec z.Lc (H := H) a.h.lg
  hd : a.h.lg.hd = K2ChunkRounds.emptyD H
  logH : dAt z.Lc a.h.lg z.nP le_rfl = a.x.logH
  sw : ∃ ys outs, SwSpec Ly e Sl a.h ys outs
  otag : o.tag = 2
  orecH : digestOf o.recH = (Ledger.BlobFor.ofProvable (fields z.Lr)).handle H a.h.rc'
  /-- CT6 step 2: the logged positions' limb cells are below `2^32` and their words below `P`. -/
  l1 : K2LimbRange.RowSpec Ly.wl Ly.wh a.h.lg.cols
  /-- The same for the fused positions. -/
  l2 : K2LimbRange.RowSpec Ly.wl Ly.wh a.h.rest

/-- What the honest prover gives the close row. -/
structure CHonest (a : CI z (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop where
  tag : a.x.tag = 1
  qok : a.h.q.Ok
  /-- An honest prover's elements are real elements of E: each word below the prime. -/
  qbelow : a.h.q.Below
  goA : Go.circuit.ProverAssumptions ⟨0, a.h.q, a.h.rc⟩ data hint
  goS : ∀ o, Go.circuit.ProverSpec ⟨0, a.h.q, a.h.rc⟩ o hint → o = a.x.recH
  log : LogReHonest z.Lc Gl a.h.lg data hint
  hd : a.h.lg.hd = K2ChunkRounds.emptyD H
  logH : dAt z.Lc a.h.lg z.nP le_rfl = a.x.logH
  sw : SwHonest Ly e a.h
  grA : Gr.circuit.ProverAssumptions a.h.rc' data hint
  /-- CT6 step 3: an honest prover's limbs are the 32-bit halves of real words below `P`. -/
  pl1 : K2LimbRange.ProverReqLimbs Ly.wl Ly.wh a.h.lg.cols
  /-- The same for the fused positions. -/
  pl2 : K2LimbRange.ProverReqLimbs Ly.wl Ly.wh a.h.rest

set_option maxHeartbeats 4000000 in
theorem close_soundness :
    GeneralFormalCircuit.Soundness (Input := CI z) (Output := Cut) (F P)
      (closeMain Ly e hk Sl Go Gl Gr hGc) (fun _ _ => True) (fun a o _ => CSpec Ly e Sl (H := H) a o) := by
  circuit_proof_start [closeMain, Send.VecOkB.circuit, Rows.Lt, K2RowCheck.RowL.circuit, LogRe]
  obtain ⟨ht, hv1, hv2, hv3, hgo, hgoe, hlog, hhd, hN, hLive, hLoc, hLt, hJg, hJk, hRows, hRL, hG16,
    hl1, hl2, hgr⟩ := h_holds
  have hc1 := h_input.2.2.2.2.1.1
  have hc2 := h_input.2.2.2.2.1.2.1
  have hc3 := h_input.2.2.2.2.1.2.2
  rw [dAt_map, hc1, hc2, hc3] at hN
  refine ⟨⟨sub_eq_zero.1 ht, ⟨fun i => (hv1 i).1, fun i => (hv2 i).1, fun i => (hv3 i).1⟩,
    ⟨fun i => (hv1 i).2, fun i => (hv2 i).2, fun i => (hv3 i).2⟩, ?_, hlog, ?_, hN,
    ⟨_, _, ⟨hLive trivial, hLoc trivial, hLt, hJg trivial, hJk trivial, hRows trivial, hRL, hG16 trivial⟩⟩,
    rfl, Gr.sound _ _ _ (hgr (Gr.assume _ _)), hl1 trivial, hl2 trivial⟩, ?_⟩
  · rw [← hgoe]; exact Go.sound _ _ _ (hgo (Go.assume _ _))
  · exact hhd.trans (by ext i hi; simp [Expression.eval])
  -- The requirements side, split off as its own goal. Lean prints it as exactly
  --   `(Go.circuit.channelsWithRequirements = [] ∨ Go.circuit.Assumptions …) ∧
  --    (Gr.circuit.channelsWithRequirements = [] ∨ Gr.circuit.Assumptions …)`
  -- — TWO components, Go and Gr, which is what it was BEFORE CT6. **The two `LimbRows`
  -- conjuncts are not here at all**, because `K2LimbRange.rows_guar`/`rows_req` are tagged
  -- `@[circuit_norm]` and `circuit_proof_start` discharges them before this point. Adding two
  -- sub-circuits to `closeMain` therefore did NOT add obligations here; adding those two lemmas
  -- REMOVED the ones it would have added.
  · exact ⟨Or.inr (Go.assume _ _), Or.inr (Gr.assume _ _)⟩

set_option maxHeartbeats 4000000 in
theorem close_completeness :
    GeneralFormalCircuit.Completeness (Input := CI z) (Output := Cut) (F P)
      (closeMain Ly e hk Sl Go Gl Gr hGc) (fun a d h => CHonest Ly e Go Gl Gr a d h)
      (fun _ _ _ => True) := by
  circuit_proof_start [closeMain, Send.VecOkB.circuit, Rows.Lt, K2RowCheck.RowL.circuit, LogRe]
  obtain ⟨ht, hq, hqb, ha1, hp1, hlg, hhd, hN, hsw, hgr, hpl1, hpl2⟩ := h_assumptions
  have hc1 := h_input.2.2.2.2.1.1
  have hc2 := h_input.2.2.2.2.1.2.1
  have hc3 := h_input.2.2.2.2.1.2.2
  refine ⟨sub_eq_zero.2 ht, fun i => ⟨hq.1 i, hqb.1 i⟩, fun i => ⟨hq.2.1 i, hqb.2.1 i⟩,
    fun i => ⟨hq.2.2 i, hqb.2.2 i⟩, ha1, hp1 _ ((h_env.1 ha1).2), hlg, ?_, ?_, hsw.live,
    hsw.loc, hsw.lt, ⟨trivial, hsw.jg⟩, hsw.jk, hsw.rows, hsw.rowL, trivial,
    hpl1, hpl2, hgr⟩
  · exact hhd.trans (by ext i hi; simp [Expression.eval])
  · rw [dAt_map, hc1, hc2, hc3]; exact hN

set_option maxHeartbeats 4000000 in
/-- **The close row.** -/
def close : GeneralFormalCircuit (F P) (CI z) Cut where
  main := closeMain Ly e hk Sl Go Gl Gr hGc
  elaborated := closeElaborated Ly e hk Sl Go Gl Gr hGc
  Spec a o _ := CSpec Ly e Sl (H := H) a o
  ProverAssumptions a d h := CHonest Ly e Go Gl Gr a d h
  channelsWithRequirements := Go.circuit.channelsWithRequirements ++
    (List.ofFn fun _ : Fin z.nP => Gl.circuit.channelsWithRequirements).flatten ++
    Gr.circuit.channelsWithRequirements
  soundness := close_soundness Ly e hk Sl Go Gl Gr hGc
  completeness := close_completeness Ly e hk Sl Go Gl Gr hGc

/-! ### Sites (ii)/(iii): `CSpec.qbelow` read at the rounds' views

**Layer.** These state what the close row PERFORMS, on the round views its cells spell
(`K2ChunkRounds.roundsOf`): the `rounds` part of upstream's `viewWordsBelowPrime`
(`Johnson/Desc/Block.lean:681`), i.e. `wordsOK` conjuncts (1) drawn elements and (2) `vals` items.
They do NOT state the exit-level `wordsOK` (`K2ChunkSeqC:507`, on `lane/arm-ties`, not `main`), and
they say nothing about the `opened` third (route (A) site (i), `K2ColsBelow`). -/

omit [NeZero z.nT] in
/-- **What the close row performs, at the rounds' views**: its spec gives the `rounds` part of
`viewWordsBelowPrime` for the rounds it opens. This is the discharge of `wordsOK` conjuncts (1)
and (2) at the CLOSE-ROW layer; wiring it into the exit-level `wordsOK` rides with arm-ties. -/
theorem CSpec.rounds_wordsBelow {a : CI z (F P)} {o : Cut (F P)} (hS : CSpec Ly e Sl (H := H) a o) :
    (K2ChunkRounds.roundsOf a.h.q).all (fun r =>
      (r.drawn.elems.all fun x =>
        x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord) &&
      r.vals.all fun g =>
        match g with
        | .f x => x < fieldPrimeWord
        | .e x => x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord
        | .answer x => x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord
        | .word _ => true
        | .root _ => true) = true :=
  roundsOf_wordsBelow hS.qok hS.qbelow

/-! ### The close row's facts against the opened state -/

/-! ### The ties: what the close's cells stand for, not yet checked in this row

`Ties` lists, for an opened state (record `s`, rounds `r₁ r₂`, all columns `acc`), what the row's
cells must stand for so that the in-circuit facts give the close step. Each field is named; the
fields that read only the opened state are facts of the state and the record layout, the others tie
hint cells that this row does not yet compute from the opened cells. -/

/-- The switch input of a side. -/
abbrev Side.inp {p : P2} {s : S} {r₁ r₂ : Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (sd : Side p s r₁ r₂ gs) : SwIn := sd.pre.args (flat p gs)

/-- A slot's word cells as G16 reads them (0 past the slots). -/
def xwOf (h : CHz z (F P)) (slot : ℕ) : Vector (F P) z.NW :=
  if hs : slot < z.cnt then ((g16C Ly ((2 : F P) ^ 32) h).x[slot]).w else Vector.replicate z.NW 0

/-- **The ties of the close** (named; see above). -/
structure Ties {Cl : Type} (ft : ℕ) (p : P2) (lay : List K2ChunkSeq.Slot) (bf : RecForm H S)
    (h : CHz z (F P)) (outs : Vector (RowsOut z.nKs (F P)) z.cnt) (s : S) (r₁ r₂ : Fmt.RoundView)
    (acc : List (List (F P))) where
  -- `Block.step`'s own checks (round fit, column test) and the regrouped columns
  gs : List (List (Nat × List UInt64))
  hfit : roundsFit (rounds p) [r₁, r₂] = true
  hcols : ColsOk ft p [r₁, r₂] lay acc
  hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
    (colsOf lay acc) = gs
  -- the instance's own checks (K2-3/4/5 rows less `rest`, the sending's rest less behind)
  sd : Side p s (noDigest r₁) (noDigest r₂) gs
  -- SW-3d: the record's live cells hold the live record at the switch (record layout)
  live : ReadOld.Live.LiveRep (liveC Ly h) sd.inp
  -- LOC (SW-1/SW-2): the entry's `logN` is SW-3d's `L`; the LOC cells are the switch's
  hL : e.logN = z.L
  row : Fmt.Row
  hRep : Loc.Rep e z.mL z.nE z.nTr row (dec Ly.hXl h.xl) sd.inp
  hcode : (sd.inp.st.codes.base.getD sd.inp.old.code default).logN = e.logN
  -- readOld (SW-3/3b): the columns read per tree, the `idx` layout on the wired word cells
  av : ℕ → ℕ
  w : ℕ → ℕ → List UInt64
  left : List Tw.K2.Col
  hc : (List.range z.cnt).map av = OnBytes.listOfT sd.inp.drawn.poss
  hw : ∀ t ∈ treesOf (ReadOld.Live.plOf sd.inp), ∀ k, k < z.cnt → (w t k).length = widthAt sd.inp.book t
  ho : sd.inp.opened = (treesOf (ReadOld.Live.plOf sd.inp)).flatMap (fun t =>
    (List.range z.cnt).map fun k => (keyAt sd.inp.firstTree sd.inp.book t, av k, w t k)) ++ left
  idx : ℕ → ℕ → ℕ
  hx : ∀ slot, slot < z.cnt → ∀ t ∈ treesOf (ReadOld.Live.plOf sd.inp), ∀ q, q < widthAt sd.inp.book t →
    ∃ hq : idx t q < z.NW, (xwOf Ly h slot)[idx t q] = OnBytes.Slice.toF ((w t slot).getD q 0)
  -- G16: the gamma cells and the selection `Sl` are the live record's (`selOf … idx`)
  out : ℕ → RowsOut sd.inp.old.keptRows (F P)
  hout : ∀ slot (hs : slot < z.cnt),
    RowsSpec Sl (ReadOld.SymC.pt (g16C Ly ((2 : F P) ^ 32) h).gk)
      (ReadOld.SymC.pt (g16C Ly ((2 : F P) ^ 32) h).gh) ((g16C Ly ((2 : F P) ^ 32) h).x[slot]).w
      outs[slot] →
    RowsSpec (selOf sd.inp (ReadOld.Live.plOf sd.inp) idx) (OnBytes.Slice.readL sd.inp.old.gamma)
      (OnBytes.Slice.readL (sd.inp.old.gamma.take sd.inp.old.layout.h)) (xwOf Ly h slot) (out slot)
  -- G31 (SW-5's `Lt` row): its cells are g's number and the statement's size
  hLt : 0 < sd.inp.T.shape.maskRows → h.lt.a = ((id0 sd.inp : ℕ) : F P) ∧
    h.lt.b = ((sd.inp.st.oracles.size : ℕ) : F P) ∧ id0 sd.inp < P ∧ sd.inp.st.oracles.size < P
  -- the joins (K2-2b): the cells hold what `joinL` reads
  tJg : JTie (dec Ly.hXg h.xg : JCells 0 (F P)) (S1 sd.inp) sd.inp.grp (id0 sd.inp) false
  hKp : (pairs sd.inp).length ≤ z.nKp
  tJk : ∀ k (hk : k < (pairs sd.inp).length),
    JTie (dec Ly.hXk (h.xk[k]'(Nat.lt_of_lt_of_le hk hKp)) : JCells z.nJ (F P)) (stAt sd.inp k)
      sd.inp.grp ((pairs sd.inp)[k]).1 ((pairs sd.inp)[k]).2.keptAgain
  -- G32/G33 (SW-5)
  hTie : ∀ y : Array E, y.size = z.cnt * sd.inp.old.rows →
    Rows.Tie (dec Ly.hXr h.xr : Rows.Cells z.nK z.nC z.nPr z.nPt (F P)) (S3 sd.inp) sd.inp.old
      sd.inp.T sd.inp.grp (keptIds sd.inp) (OnBytes.Positions.ofDraws e.logN sd.inp.drawn.poss) y
  -- G23–G29: **the rowL slot** (K2-Cw `RowL.circuit` is in the row; the evaluation of `rowL` per
  -- made row is a separate card, so this tie stays named)
  hRowL : ∀ (y : Array E) (rows : List Row), y.size = z.cnt * sd.inp.old.rows →
    (∀ slot, slot < z.cnt → ∀ q, q < sd.inp.old.rows →
      OnBytes.Slice.readV y (slot * sd.inp.old.rows + q) = FlashVerify.E3.toE (rowAt (out slot) q)) →
    VerifiableInference.Desc.Own.swRows (S3 sd.inp) sd.inp.old sd.inp.T (id0 sd.inp) (keptIds sd.inp)
      (OnBytes.Positions.ofDraws e.logN sd.inp.drawn.poss) y = some rows →
    RowLTie h.cR (S3 sd.inp) sd.inp.grp rows
  -- the out record: its cells are the record `Block.step` returns (the record update in cells;
  -- Batch's BX-3 carried row and `cut.bits ≤ rowBits` enter its proof, see the lane note)
  outRec : ∀ s', blockStep ft (codeSwitchKind (Cl := Cl) p) s ([r₁, r₂], colsOf lay acc) = some s' →
    h.rc'.toList = bf.cells s'
  -- the opened columns' words below the prime (route (A) site (i), the `v.opened` third of
  -- `wordsOK`): from the row's limb checks `CSpec.l1`/`l2` through the layout (`K2ColsBelow`)
  hbelow : K2ColsBelow.ColWordsBelow lay acc

instance jInh (n : ℕ) : Inhabited (JCells n (F P)) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Vector.replicate n 0⟩⟩

/-- **The ties and the switch rows' spec give `BehindRest`.** -/
def behindRest {Cl : Type} {ft : ℕ} {p : P2} {lay : List K2ChunkSeq.Slot} {bf : RecForm H S}
    {h : CHz z (F P)} {ys : Vector (F P) z.mL} {outs : Vector (RowsOut z.nKs (F P)) z.cnt} {s : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))}
    (T : Ties Ly e Sl (Cl := Cl) ft p lay bf h outs s r₁ r₂ acc)
    (hS : SwSpec Ly e Sl h ys outs) : BehindRest T.sd.inp z.L where
  e := e
  hk := hk
  hL := T.hL
  mL := z.mL
  nE := z.nE
  nTr := z.nTr
  r := T.row
  xl := dec Ly.hXl h.xl
  ys := ys
  hLoc := hS.loc.2
  hRep := T.hRep
  hcode := T.hcode
  cnt := z.cnt
  av := T.av
  w := T.w
  left := T.left
  hc := T.hc
  hw := T.hw
  ho := T.ho
  idx := T.idx
  NW := z.NW
  xw := xwOf Ly h
  hx := T.hx
  out := T.out
  hout slot hs := T.hout slot hs (hS.g16 slot hs)
  a := h.lt.a
  b := h.lt.b
  hLt hm := ⟨hS.lt, T.hLt hm⟩
  xg := dec Ly.hXg h.xg
  hJg := hS.jg
  tJg := T.tJg
  nM _ := z.nJ
  xk k := if hk : k < z.nKp then dec Ly.hXk h.xk[k] else default
  hJk k hk := by
    have hk' : k < z.nKp := Nat.lt_of_lt_of_le hk T.hKp
    rw [dif_pos hk']
    exact ⟨hS.jk ⟨k, hk'⟩, T.tJk k hk⟩
  nK := z.nK
  nC := z.nC
  nPr := z.nPr
  nPt := z.nPt
  xr := dec Ly.hXr h.xr
  hR := hS.rows
  hTie := T.hTie
  nR := z.nRw
  cR := h.cR
  hcR := hS.rowL
  hRowL := T.hRowL

/-- The hypothesis form of the ties for a row (every passing row whose record and rounds cells are
the opened state's, and whose logged columns are its columns, has its ties). -/
def TiesFor {Cl : Type} (ft : ℕ) (p : P2) (lay : List K2ChunkSeq.Slot) (bf : RecForm H S) (a : CI z (F P))
    (s : S) (acc : List (List (F P))) : Type :=
  ∀ ys outs, SwSpec Ly e Sl a.h ys outs → ∀ r₁ r₂,
    K2ChunkRounds.roundsOf a.h.q = [r₁, r₂] → a.h.rc.toList = bf.cells s → acc = colsL a.h.lg.cols →
    Ties Ly e Sl (Cl := Cl) ft p lay bf a.h outs s r₁ r₂ (acc ++ colsL a.h.rest)

variable {Ly e Sl} in
include hk in
/-- **The close row is sound against the opened state**: where the row's spec holds and its cells
stand for `opened s rs acc`, and the ties hold, the block's words are below the prime
(`Arm.wordsOK`: the rounds' part from the row's `qok`/`qbelow` via `CSpec.rounds_wordsBelow`, the
opened columns' part from the tie `hbelow`), and `Block.step` of the K2 block on the rounds and all
columns (the logged ones, then the `nR` fused ones) says yes, and the out cells stand for the record
it returns; or the hash collides. -/
theorem close_sound {Cl : Type} {ft : ℕ} {p : P2} {lay : List K2ChunkSeq.Slot} (bf : RecForm H S)
    (fr : S → ByteArray) (hH : H.InStatement) (a : CI z (F P)) (o : Cut (F P)) (hS : CSpec Ly e Sl (H := H) a o)
    (s : S) (rs : List Fmt.RoundView) (acc : List (List (F P)))
    (hs : Rel H (K2ChunkRounds.encS bf) (K2ChunkRounds.encO bf z.sd z.need z.nr z.np) fr a.x
      (.opened s rs acc))
    (hT : TiesFor Ly e Sl (Cl := Cl) ft p lay bf a s acc) :
    (FlashVerify.Arm.wordsOK rs (colsOf lay (acc ++ colsL a.h.rest)) = true ∧
      ∃ s', blockStep ft (codeSwitchKind (Cl := Cl) p) s (rs, colsOf lay (acc ++ colsL a.h.rest)) = some s' ∧
      Rel H (K2ChunkRounds.encS bf) (K2ChunkRounds.encO bf z.sd z.need z.nr z.np) fr o (.post s')) ∨
      HashCollision := by
  have hrw := CSpec.rounds_wordsBelow (Ly := Ly) (e := e) (Sl := Sl) hS
  obtain ⟨-, hq, -, hd, hlog, h0, hN, ⟨ys, outs, hso⟩, ho1, ho2⟩ := hS
  rcases open_of bf hH hq hd hs.2.1 with ⟨hrc, hrs⟩ | c
  · have hl := (chain a.h.lg hlog h0 z.nP le_rfl).1
    simp only at hl
    rw [hN, hs.2.2.1, List.take_of_length_le (by simp)] at hl
    rcases logOf_inj H hl with hacc | c
    · obtain ⟨r₁, r₂, h12⟩ : ∃ r₁ r₂, K2ChunkRounds.roundsOf a.h.q = [r₁, r₂] := ⟨_, _, rfl⟩
      have T := hT ys outs hso r₁ r₂ h12 hrc hacc
      obtain ⟨s', hb⟩ := close_core (Cl := Cl) T.hfit T.hcols T.hgs T.sd Ly.hm Ly.hkp Ly.hNP Ly.hG
        Ly.hLP T.live hso.live (behindRest Ly e hk Sl T hso)
      refine Or.inl ⟨?_, s', by rw [← hrs, h12]; exact hb, ho1, ?_⟩
      · rw [← hrs]
        exact K2ColsBelow.wordsOK_of_parts hrw (K2ColsBelow.colsOf_belowPrime T.hbelow)
      rw [ho2, K2ChunkRounds.handle_fields, T.outRec s' hb]
      rfl
    · exact Or.inr (hH c)
  · exact Or.inr c

/-- **The close gadget** (`K2ChunkCloseRow.CloseG`) at the unfused close (`nR = 0`: every
position was logged), given the ties. -/
def closeG {Cl : Type} (ft : ℕ) (p : P2) (lay : List K2ChunkSeq.Slot) (bf : RecForm H S)
    (fr : S → ByteArray) (hH : H.InStatement) (hR0 : z.nR = 0)
    (hT : ∀ (a : CI z (F P)) s acc, TiesFor Ly e Sl (Cl := Cl) ft p lay bf a s acc) :
    K2ChunkCloseRow.CloseG ft (codeSwitchKind (Cl := Cl) p) lay H (K2ChunkRounds.encS bf)
      (K2ChunkRounds.encO bf z.sd z.need z.nr z.np) fr (CHz z) where
  circuit := close Ly e hk Sl Go Gl Gr hGc
  assume _ _ := trivial
  tag _ _ _ h := h.tag
  sound a o _ h s rs acc hs := by
    have e0 : colsL a.h.rest = [] := List.eq_nil_of_length_eq_zero (by simp [colsL, hR0])
    have := close_sound (Cl := Cl) (ft := ft) (p := p) (lay := lay) hk bf fr hH a o h s rs acc hs (hT a s acc)
    rw [e0, List.append_nil] at this
    exact this

/-! ### The fused close: positions `nP + 1 … m` and the close in one row

When the positions left after the last full position chunk and the close fit under the cap (a plan
decision on the cap parameter), the close row takes those `nR` positions as cells (`rest`) and logs
none of them: one row covers `nR + 1` positions of the sequence (`w = nR + 1`). Only the `nP` logged
positions are read again. At `nR = 0` this is the unfused close (`closeG`). -/

/-- **The fused segment**: from the opened state after `nP` positions, the `nR` positions with the
cells `rest` and the close reach the record `Block.step` returns on all columns. -/
theorem segment_fused {S' Cl : Type} {ft : ℕ} {b : Block S' Cl} {lay : List K2ChunkSeq.Slot}
    {m nP nR : ℕ} (hm : m = nP + nR) {s s' : S'} {rs : List Fmt.RoundView}
    {acc rest : List (List (F P))} (hl : rest.length = nR)
    (hwd : FlashVerify.Arm.wordsOK rs (colsOf lay (acc ++ rest)) = true)
    (hb : blockStep ft b s (rs, colsOf lay (acc ++ rest)) = some s') :
    (seq ft b lay m).Segment (nP + 1) (nP + 1 + (nR + 1)) (.opened s rs acc) (.post s') := by
  let ws : ∀ j, (seq ft b lay m).ω j := fun j => ([], rest.getD (j - (nP + 1)) [])
  refine ⟨ws, ?_⟩
  rw [show nP + 1 + (nR + 1) - (nP + 1) = nR + 1 by omega, SeqSpec.runFrom_add,
    run_mid ft b lay m ws s rs nR (nP + 1) acc (by omega) (by omega), Option.bind_some]
  have hr : (List.range nR).map (fun i => (ws (nP + 1 + i)).2) = rest := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, ws, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ h2]
  rw [hr]
  show ((seq ft b lay m).step (nP + 1 + nR) _ (ws (nP + 1 + nR))).bind _ = _
  rw [step_close ft b lay m (by omega) _ _ _ _ hwd, hb]
  rfl

include hk in
/-- **The fused close row's duty** (`ChunkVm.StepOK`, one row of `nR + 1` positions) for the chunk
that starts after the `nP` logged positions, given the ties. -/
theorem stepOK_fused {Cl : Type} (ft : ℕ) (p : P2) (lay : List K2ChunkSeq.Slot) (bf : RecForm H S)
    (fr : S → ByteArray) (hH : H.InStatement) {N : ℕ}
    (cuts : Cuts (k2Seq (Cl' := Cl) ft p lay (z.nP + z.nR)) N) (i : Fin N)
    (hpos : cuts.pos i.val = z.nP + 1)
    (hT : ∀ (a : CI z (F P)) s acc, TiesFor Ly e Sl (Cl := Cl) ft p lay bf a s acc) :
    ∀ a o (_ : ProverData (F P)), CSpec Ly e Sl (H := H) a o →
      StepOK cuts i (Rel H (K2ChunkRounds.encS bf) (K2ChunkRounds.encO bf z.sd z.need z.nr z.np) fr)
        (z.nR + 1) 1 a.k.val a.x o := by
  intro a o _ h hk1 hkn st hs
  obtain ⟨t2, t21, t10⟩ := two_ne
  have ht := h.tag
  have hk' : a.k.val = 1 := by omega
  cases st with
  | pre s => exact absurd (hs.1.symm.trans ht) (Ne.symm t10)
  | post s => exact absurd (hs.1.symm.trans ht) t21
  | opened s rs acc =>
    rcases close_sound (Cl := Cl) (ft := ft) (p := p) (lay := lay) hk bf fr hH a o h s rs acc hs
      (hT a s acc) with ⟨hwd, s', hb, hr⟩ | c
    · refine Or.inl ⟨.post s', hr, ?_⟩
      rw [hk', hpos, show z.nP + 1 + (1 - 1) * (z.nR + 1) = z.nP + 1 by omega,
        show z.nP + 1 + 1 * (z.nR + 1) = z.nP + 1 + (z.nR + 1) by omega]
      exact segment_fused rfl (by simp [colsL]) hwd hb
    · exact Or.inr c

end FlashVerify.Lane.Enc.K2ChunkCloseCirc
