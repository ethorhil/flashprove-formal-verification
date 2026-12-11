import FlashVerify.Lane.Enc.BookTie
import FlashVerify.Lane.Enc.Loc
import Johnson.AtFull.Shape.LeafOkLinks
import Johnson.AtFull.Shape.LeafOkArms
import Johnson.Desc.K2.Honest.Returns.UnopenedFinish
import Johnson.Top.H0.K2Hears.SentKeeps
import Johnson.Top.H0.Tw.K2C.SendsOpen
import Johnson.Top.H0.Tw.K2C.BookKept
import Johnson.Desc.Book.BookFitsGround
import Johnson.Desc.K2.Honest.Returns.ColsFit
import Johnson.P1K2R.HT1Tight

/-!
# K2-Ct: static read checks at the actual sending

The six upstream clause payers assemble the column-free projection of `ReadFits`,
`BookTie.StaticFits`. This suffices for both checks, without assuming that the opening loop
or the switch behind the sending succeeds. Each `readFits_of_run` also assembles the full
`ReadFits` from the plan/tree ties, LOC range and the block's column test and regrouping.

`older_of_send` uses the actual `sendByL8` success, not the honest `sentAt` term and not
`AtYes`: `sent_ok.old` pays the messages, and `sendP_book` / `recvP_seat` pay the book.
The other three `Older` fields hold by construction of `behindArgs`.

`Run` names the arm's public-file, opening and plan facts. The three end-point namespaces
take only those facts, the reached state, its plan-number/look-up facts, and the sending's
success. No `staticOk`, `g16Ok`, `ReadFits`, `Older`, or depth test remains an end-point premise.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Enc.K2ReadFits
open OnBytes
open VerifiableInference.Desc (Block Chain FileDescription OpenedColumn)
open VerifiableInference.Desc.First (S HeadOwn FinOwn)
open VerifiableInference.Desc.First.K2 (behindArgs headFrontOf finFrontOf finishFrontQ)
open VerifiableInference.Desc.First.K2Hands (shW)
open VerifiableInference.Desc.K12.Door (snAt sendsAreB laidAtCodes)
open VerifiableInference.Desc.K13.Law (LFull)
open VerifiableInference.Desc.Sound (below)
open VerifiableInference.PlanWritten (cutOf cutFirstFull madeRow)
open Johnson.Desc.First.Walk.Tied (Reach)
open P1K2 (Prep Nums prepOf numsAt)
open _root_.Tw.K2 (Par9 Front Sent SwIn sendByL8 switchNotices)
open ProofFile (Cl)
open VerifiableInference.Desc.K2.Honest.Returns
open ReadOld.BookTie (StaticFits)

/-- Older facts for the actual sending, independent of the step behind it. -/
theorem older_of_send {Q : Par9} {x : Front} {B : TreeBook} {roots : Nat}
    {settled : Bool} {rS rL : Fmt.RoundView} {y : Sent} (cols : List OpenedColumn)
    (hs : sendByL8 Q x.st B roots settled (switchNotices x.T x.others) rS rL = .ok y) :
    Older (inFront Q x B y rL cols) (behindArgs Q x y rL cols) := by
  have hm := VerifiableInference.Desc.First.K2.sent_ok hs
  obtain ⟨ids, took, d, ho, he⟩ :=
    (VerifiableInference.Desc.First.K2.sendByL8_iff _ _ _ _ _ _ _ _ _).1 hs
  obtain ⟨_, _, sd, an, hp⟩ :=
    (VerifiableInference.Desc.First.K2.sendOpen_iff _ _ _ _ _ _ _ _ _ _ _).1 ho
  obtain ⟨d₁, hr, hb, _⟩ := VerifiableInference.Desc.First.K2.sendP_book hp
  obtain ⟨_, lay, _, seat⟩ := VerifiableInference.Desc.Book.recvP_seat _ _ _ _ _ hr
  refine
    { old := rfl, firstTree := rfl, opened := rfl, msgs := hm.old,
      places := ?_, trees := ?_ }
  · intro o hlt
    change y.book.place[o]? = B.place[o]?
    rw [he, hb]
    exact seat.places o hlt
  · intro t hlt
    change y.book.trees[t]? = B.trees[t]?
    rw [he, hb]
    exact seat.trees t hlt

/-- Full upstream `ReadFits`: the static payers plus the column-opening clause.
`Returns.reads_give` pays `ho` from `Block.step`'s column test and the plan/tree ties. -/
theorem readFits_of_static {i : SwIn} {L : Nat} {pos : OnBytes.Positions}
    (F : StaticFits i L)
    (ho : AllOpen i.st i.firstTree pos i.book (treesOf i) i.opened) : ReadFits i pos :=
  { masks := F.masks, challenges := F.challenges, maskVars := F.maskVars,
    keptSize := F.keptSize, mainSize := F.mainSize, maskSize := F.maskSize,
    placed := F.placed, stated := F.stated, own := F.own, opens := ho,
    fits := F.fits, keptRows := F.keptRows, fresh := F.fresh }

/-- Assemble the six upstream payers, retaining only the static projection. -/
theorem staticFits_of_clauses {i : SwIn} {L : Nat}
    (hm : i.old.masks = 2) (hl : LayFits i.st i.old)
    (hb : (∀ o ∈ (idsOf i).toList, o < i.book.place.size) ∧
      ∀ o ∈ (idsOf i).toList, o < i.st.oracles.size)
    (hw : ∀ t ∈ treesOf i, ∀ tree, i.book.trees[t]? = some tree →
      ∀ q ∈ tree.parts.toList, q ∈ (idsOf i).toList)
    (hd : ∀ t ∈ treesOf i, ∃ tree, i.book.trees[t]? = some tree ∧ tree.shape.logN = L)
    (hf : ∀ t ∈ treesOf i, ∀ tree, i.book.trees[t]? = some tree →
      _root_.Tw.K2.leafOk i.st tree = true)
    (hu : ∀ t ∈ treesOf i, ∀ tree, i.book.trees[t]? = some tree → tree.lists = 0) :
    StaticFits i L := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := hl.reads (i := i) rfl rfl
  refine
    { masks := hm, challenges := l1, maskVars := l2, keptSize := l3,
      mainSize := l4, maskSize := l5, placed := hb.1, stated := hb.2, own := hw,
      trees := ?_, fits := l6, keptRows := l7, fresh := l8 }
  intro t ht
  obtain ⟨tree, he, hL⟩ := hd t ht
  exact ⟨tree, he, hf t ht tree he, fun _ => hu t ht tree he, hL⟩

/-- SW-2b's missing range tie. The arm's code table and old-code ties, followed by a LOC
success (provided by `Loc.loc_sound_code`), fix the positions' range to `logW`. -/
theorem pos_logN_of_loc {i : SwIn} {cd : Code} {pos : OnBytes.Positions}
    (hcs : i.st.codes = VerifiableInference.Desc.First.K2Hands.csW)
    (hj : i.old.code = shW.code) (hc : i.st.codes.base[i.old.code]? = some cd)
    (hl : _root_.Tw.K2.locPositions i cd.logN = .ok pos) : pos.logN = logW := by
  have hcd : cd.logN = logW := logW_of (by simpa only [hcs, hj] using hc)
  have hp := (VerifiableInference.Desc.First.K2.locPositions_iff i cd.logN pos).1 hl
  rw [hp.2]
  exact hcd

/-- Add the leaf and once clauses to the plan/tree ties, without touching column values. -/
theorem allTied_of_five {S : Statement} {ft L : Nat} {pos : OnBytes.Positions} {B : TreeBook}
    (hp : pos.logN = L) :
    ∀ (ts : List Nat) (rd : List (Nat × Nat × Nat)), AllFive ft L B ts rd →
      (∀ t ∈ ts, ∀ tree, B.trees[t]? = some tree →
        _root_.Tw.K2.leafOk S tree = true ∧ (tree.oneList = true → tree.lists = 0)) →
      AllTied S ft pos B ts rd
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | t :: ts, r :: rd, h, hf => by
    obtain ⟨⟨tree, ht, hL, hnum, hd, hw⟩, hrest⟩ := h
    obtain ⟨hl, ho⟩ := hf t List.mem_cons_self tree ht
    exact ⟨⟨tree, ht, hl, ho, by rwa [hp], hnum, hd, hw⟩,
      allTied_of_five hp ts rd hrest fun t' ht' => hf t' (List.mem_cons_of_mem _ ht')⟩

/-- Full `ReadFits` from the static payers, upstream's five plan/tree ties, LOC range,
and the block's column-shape test. The columns are regrouped exactly as `Block.step` does.
At the three places `*_five_reached` pays `h5`; no `AllOpen` is assumed. -/
theorem readFits_of_columns {i : SwIn} {L : Nat}
    (F : StaticFits i L) (p : VerifiableInference.Desc.First.K2.P2) (ft : Nat)
    (d₁ d₂ : Fmt.Drawn) (cols : List OpenedColumn)
    (hft : i.firstTree = p.firstTree)
    (h5 : AllFive p.firstTree L i.book (treesOf i) p.read)
    (hin : ∀ q ∈ d₂.poss, q < 2 ^ L)
    (hc : cols.map (fun c => (c.1, c.2.1, c.2.2.length)) =
      (VerifiableInference.Desc.groupsOf ft (VerifiableInference.Desc.First.K2.rounds p)
        [d₁, d₂]).flatMap id)
    (ho : i.opened = VerifiableInference.Desc.First.K2.flat p
      (VerifiableInference.Desc.regroup
        ((VerifiableInference.Desc.groupsOf ft (VerifiableInference.Desc.First.K2.rounds p)
          [d₁, d₂]).map (·.length)) cols)) :
    ReadFits i (OnBytes.Positions.ofDraws L d₂.poss) := by
  apply readFits_of_static F
  rw [hft, ho]
  apply (reads_give i.st p ft L d₁ d₂ hin i.book (treesOf i) cols ?_ hc).1
  exact allTied_of_five rfl _ _ h5 fun t ht tree he => by
    obtain ⟨tree', he', hl, honce, _⟩ := F.trees t ht
    rw [he] at he'
    cases he'
    exact ⟨hl, honce⟩

variable {P : VerifierAndGoals.PublicFiles} {pp : Inst.Model.ScalesAndPolicy}
  {lay : ByteArray} {F : FileDescription ProofFile.Inst} {Z : ProofFile.Pub}
  {Bs : ProofFile.PureBase} {base : List (Block S Cl)} {c : Chain S Cl}
  {A : ProofFile.SharedSeat} {B : ProofFile.SecondSeat} {z : ProofFile.InstPub}

/-- Common facts provided by the arm's head and the opening, listed rather than hidden
behind `ReadFits`. None asserts successful execution of the switch being proved. -/
structure Run (P : VerifierAndGoals.PublicFiles) (pp : Inst.Model.ScalesAndPolicy)
    (lay : ByteArray) (F : FileDescription ProofFile.Inst) (Z : ProofFile.Pub)
    (Bs : ProofFile.PureBase) (base : List (Block S Cl)) (c : Chain S Cl)
    (A : ProofFile.SharedSeat) (B : ProofFile.SecondSeat) : Prop where
  scope : VerifierAndGoals.InScope P = true
  reads : VerifierAndGoals.readFiles P = .ok pp
  opening : IM.Open OnBytes.secondHashFunction P.pol lay P.KL F Z Bs base c A B
  online : ProofFile.onlineDescription OnBytes.secondHashFunction P.pol lay P.KL = .ok F
  plan : F.planOk = true
  cut : cutOf c.blocksInOrder = cutFirstFull
  shape : Z.first.shape = shW
  made : madeRow Z = true
  sends : sendsAreB Z.made.proof.1 358 (snAt Z Bs.G₀ IM.placesW) = true
  laid : laidAtCodes Z.first.codes Z.made.proof.1 = some LFull

/-- The range tie directly from the reached run. The frame's code lookup is supplied by
the arm's look-ups; `Loc.loc_sound_code` supplies `hl`. The code table/shape ties are derived
here from `RecAll` and `madeRow`, so they are not new caller premises. -/
theorem pos_logN_of_run (R : Run P pp P.lay F Z Bs base c A B) {k : Nat}
    (h2 : 2 ≤ k) (hk : k ≤ 353) {s : S}
    (hr : Reach 0 (c.blocksInOrder.map below) (ProofFile.startS Z) k (z, s))
    {cd : Code} (hc : s.st.codes.base[s.check.frame.shape.code]? = some cd)
    {i : SwIn} {pos : OnBytes.Positions}
    (hl : _root_.Tw.K2.locPositions i cd.logN = .ok pos) : pos.logN = logW := by
  have RA := Meaning.K2.recAll_reached R.scope R.reads R.opening
    (Johnson.Desc.First.Walk.Tied.reach_raw hr) h2
    (by rw [Meaning.K2.front_len R.scope R.reads R.opening]; exact hk)
  have hp := VerifiableInference.PlanWritten.pinnedAt_of_row (Z := Z) (by simp [R.made])
  have hcs := (P1K2.written3 R.scope R.opening.pub hp).1
  have hcd : cd.logN = logW := logW_of
    (by simpa only [RA.codes, RA.walk.shape, hcs, R.shape] using hc)
  have hx := (VerifiableInference.Desc.First.K2.locPositions_iff i cd.logN pos).1 hl
  rw [hx.2]
  exact hcd

namespace Link
variable (R : Run P pp lay F Z Bs base c A B)
  {m : Nat} (h23 : m < 23) {Pp : Prep} {n : Nums}
  (hP : prepOf Z Bs.G₀ = some Pp) (hn : numsAt Pp (some (m + 1)) = some n) {s : S}
  (hr : Reach 0 (c.blocksInOrder.map below) (ProofFile.startS Z) (14 * (m + 1) + 2) (z, s))
  {L : Params.ReqLink} {Q : ReqGroup}
  (hL : s.check.frame.shape.link[s.check.frame.link]? = some L)
  (hQ : s.check.frame.groups[s.check.frame.link]? = some Q)
  (P9 : Par9) (y : Sent) (rL : Fmt.RoundView) (cols : List OpenedColumn)
include R h23 hP hn hr hL hQ

/-- All static `ReadFits` clauses in front of each of the 23 link sendings. -/
theorem staticFits_of_run : StaticFits (inFront P9 (frontAt s L Q) s.book y rL cols) logW := by
  obtain ⟨L', Q', c₀, z₀, _, _, _, hl, hq, _, _, _, _, _, _, hm, _⟩ :=
    link_fields_reached R.scope R.reads R.opening R.online R.plan h23 hP hn hr default ""
  obtain rfl : L = L' := Option.some.inj (hL.symm.trans hl)
  obtain rfl : Q = Q' := Option.some.inj (hQ.symm.trans hq)
  exact staticFits_of_clauses (hm y rL cols)
    (link_lay_reached R.scope R.reads R.opening h23 hr L Q)
    (link_book_reached R.scope R.reads R.opening h23 hr L Q P9 y rL cols)
    (link_own_all R.scope R.reads R.opening h23 hr L Q P9 y rL cols)
    (ReadOld.BookTie.AtPlan.link_depth_reached R.scope R.reads R.opening R.plan R.cut R.shape
      R.made R.sends R.laid h23 hP hn hr L Q P9 y rL cols)
    (Johnson.AtFull.Shape.link_leafOk_all R.scope R.reads R.opening h23 hr L Q P9 y rL cols)
    (link_unopened_all R.scope R.reads R.opening R.plan R.cut R.shape h23 hr L Q P9 y rL cols)

/-- Full `ReadFits` at a link. `planRead`/`firstTree` are plan constants (`IM.k2P`,
`pub_firstTree`); `hin` is LOC's draw bound; `hc`/`ho` are the block's column test/regrouping. -/
theorem readFits_of_run (p : VerifiableInference.Desc.First.K2.P2)
    (planRead : p.read = n.read) (firstTree : p.firstTree = 0)
    (ft : Nat) (d₁ d₂ : Fmt.Drawn) (rawCols : List OpenedColumn)
    (hin : ∀ q ∈ d₂.poss, q < 2 ^ logW)
    (hc : rawCols.map (fun c => (c.1, c.2.1, c.2.2.length)) =
      (VerifiableInference.Desc.groupsOf ft (VerifiableInference.Desc.First.K2.rounds p)
        [d₁, d₂]).flatMap id)
    (ho : cols = VerifiableInference.Desc.First.K2.flat p
      (VerifiableInference.Desc.regroup
        ((VerifiableInference.Desc.groupsOf ft (VerifiableInference.Desc.First.K2.rounds p)
          [d₁, d₂]).map (·.length)) rawCols)) :
    ReadFits (inFront (VerifiableInference.Desc.First.K2.par9 p) (frontAt s L Q)
      s.book y rL cols) (OnBytes.Positions.ofDraws logW d₂.poss) := by
  apply readFits_of_columns
    (staticFits_of_run R h23 hP hn hr hL hQ _ y rL cols) p ft d₁ d₂ rawCols rfl ?_ hin hc ho
  rw [firstTree, planRead]
  exact link_five_reached R.scope R.reads R.opening R.plan R.cut R.shape R.made R.sends
    R.laid h23 hP hn hr L Q _ y rL cols

/-- `staticOk` for the actual link sending, ready for `K2Join.behind_of_rows`. -/
theorem staticOk_of_run {roots : Nat} {settled : Bool} {rS : Fmt.RoundView}
    (hs : sendByL8 P9 (frontAt s L Q).st s.book roots settled
      (switchNotices (frontAt s L Q).T (frontAt s L Q).others) rS rL = .ok y) :
    ReadOld.staticOk (behindArgs P9 (frontAt s L Q) y rL cols) logW = true :=
  ((staticFits_of_run R h23 hP hn hr hL hQ P9 y rL cols).older
    (older_of_send cols hs)).static_ok

/-- `g16Ok` at the places used by `Glue.readOld_eq'`, for the actual link sending. -/
theorem g16Ok_of_run {roots : Nat} {settled : Bool} {rS : Fmt.RoundView}
    (hs : sendByL8 P9 (frontAt s L Q).st s.book roots settled
      (switchNotices (frontAt s L Q).T (frontAt s L Q).others) rS rL = .ok y)
    {pl : Array (Nat × Nat)}
    (hpl : ReadOld.placesOf (behindArgs P9 (frontAt s L Q) y rL cols) = some pl) :
    ReadOld.Sym.g16Ok (behindArgs P9 (frontAt s L Q) y rL cols) pl = true :=
  ((staticFits_of_run R h23 hP hn hr hL hQ P9 y rL cols).older
    (older_of_send cols hs)).g16_ok hpl
end Link

namespace Head
variable (R : Run P pp lay F Z Bs base c A B)
  {Pp : Prep} {n : Nums} (hP : prepOf Z Bs.G₀ = some Pp)
  (hn : numsAt Pp (some 24) = some n) {s : S}
  (hr : Reach 0 (c.blocksInOrder.map below) (ProofFile.startS Z) 339 (z, s))
  {a : HeadOwn} (here : s.here = .head a) {G : ReqGroup}
  (group : s.check.frame.groups[s.check.frame.link]? = some G)
  (T : SwitchTarget) (P9 : Par9) (y : Sent) (rL : Fmt.RoundView) (cols : List OpenedColumn)
include R hP hn hr here group

/-- All static `ReadFits` clauses in front of the output-head sending. -/
theorem staticFits_of_run : StaticFits (inFront P9 (headFrontOf s a T) s.book y rL cols) logW := by
  obtain ⟨owed, f, S₀, es, rs, x, hx, hf, _⟩ :=
    head_closed_reached R.scope R.reads R.opening hr here
  have hm : (headFrontOf s a T).f.rows.masks = 2 := by
    change a.fr.rows.masks = 2
    rw [hf]
    obtain ⟨_, _, hm, _⟩ := VerifiableInference.Desc.LinkJoin.closeFrame_sizes hx
    exact hm
  exact staticFits_of_clauses hm
    (head_lay_reached R.scope R.reads R.opening hr here T)
    (head_book_reached R.scope R.reads R.opening hr here T P9 y rL cols)
    (head_own_reached R.scope R.reads R.opening hr here group T P9 y rL cols)
    (ReadOld.BookTie.AtPlan.head_depth_reached R.scope R.reads R.opening R.plan R.cut R.shape
      R.made R.sends R.laid hP hn hr here group T P9 y rL cols)
    (Johnson.AtFull.Shape.head_leafOk R.scope R.reads R.opening hr here group T P9 y rL cols)
    (head_unopened_reached R.scope R.reads R.opening R.plan R.cut R.shape hr here group
      T P9 y rL cols)

/-- Full `ReadFits` at the head, with only plan constants, LOC range and block-column facts. -/
theorem readFits_of_run (p : VerifiableInference.Desc.First.K2.P2)
    (planRead : p.read = n.read) (firstTree : p.firstTree = 0)
    (ft : Nat) (d₁ d₂ : Fmt.Drawn) (rawCols : List OpenedColumn)
    (hin : ∀ q ∈ d₂.poss, q < 2 ^ logW)
    (hc : rawCols.map (fun c => (c.1, c.2.1, c.2.2.length)) =
      (VerifiableInference.Desc.groupsOf ft (VerifiableInference.Desc.First.K2.rounds p)
        [d₁, d₂]).flatMap id)
    (ho : cols = VerifiableInference.Desc.First.K2.flat p
      (VerifiableInference.Desc.regroup
        ((VerifiableInference.Desc.groupsOf ft (VerifiableInference.Desc.First.K2.rounds p)
          [d₁, d₂]).map (·.length)) rawCols)) :
    ReadFits (inFront (VerifiableInference.Desc.First.K2.par9 p) (headFrontOf s a T)
      s.book y rL cols) (OnBytes.Positions.ofDraws logW d₂.poss) := by
  apply readFits_of_columns
    (staticFits_of_run R hP hn hr here group T _ y rL cols) p ft d₁ d₂ rawCols rfl ?_ hin hc ho
  rw [firstTree, planRead]
  exact head_five_reached R.scope R.reads R.opening R.plan R.cut R.shape R.made R.sends
    R.laid hP hn hr here group T _ y rL cols

/-- `staticOk` for the actual output-head sending. -/
theorem staticOk_of_run {roots : Nat} {settled : Bool} {rS : Fmt.RoundView}
    (hs : sendByL8 P9 (headFrontOf s a T).st s.book roots settled
      (switchNotices (headFrontOf s a T).T (headFrontOf s a T).others) rS rL = .ok y) :
    ReadOld.staticOk (behindArgs P9 (headFrontOf s a T) y rL cols) logW = true :=
  ((staticFits_of_run R hP hn hr here group T P9 y rL cols).older
    (older_of_send cols hs)).static_ok

/-- `g16Ok` for the actual output-head sending. -/
theorem g16Ok_of_run {roots : Nat} {settled : Bool} {rS : Fmt.RoundView}
    (hs : sendByL8 P9 (headFrontOf s a T).st s.book roots settled
      (switchNotices (headFrontOf s a T).T (headFrontOf s a T).others) rS rL = .ok y)
    {pl : Array (Nat × Nat)}
    (hpl : ReadOld.placesOf (behindArgs P9 (headFrontOf s a T) y rL cols) = some pl) :
    ReadOld.Sym.g16Ok (behindArgs P9 (headFrontOf s a T) y rL cols) pl = true :=
  ((staticFits_of_run R hP hn hr here group T P9 y rL cols).older
    (older_of_send cols hs)).g16_ok hpl
end Head

namespace Finish
variable (R : Run P pp lay F Z Bs base c A B)
  {Pp : Prep} {n : Nums} (hP : prepOf Z Bs.G₀ = some Pp) (hn : numsAt Pp none = some n)
  {s t : S} (hr : Reach 0 (c.blocksInOrder.map below) (ProofFile.startS Z) 353 (z, s))
  (hq : finishFrontQ s = .ok t) {a : FinOwn} (here : t.here = .fin a)
  (Q : ReqGroup) (P9 : Par9) (y : Sent) (rL : Fmt.RoundView) (cols : List OpenedColumn)
include R hP hn hr hq here

/-- All static `ReadFits` clauses in front of the finish sending. -/
theorem staticFits_of_run : StaticFits (inFront P9 (finFrontOf t a Q) t.book y rL cols) logW := by
  obtain ⟨owed, f, S₀, es, rs, x, hx, hf, _⟩ :=
    fin_closed_reached R.scope R.reads R.opening hr hq here
  have hm : (finFrontOf t a Q).f.rows.masks = 2 := by
    change a.fr.rows.masks = 2
    rw [hf]
    obtain ⟨_, _, hm, _⟩ := VerifiableInference.Desc.LinkJoin.closeFrame_sizes hx
    exact hm
  exact staticFits_of_clauses hm
    (fin_lay_reached R.scope R.reads R.opening hr hq here Q)
    (fin_book_reached R.scope R.reads R.opening hr hq here Q P9 y rL cols)
    (fin_own_reached R.scope R.reads R.opening hr hq here Q P9 y rL cols)
    (ReadOld.BookTie.AtPlan.fin_depth_reached R.scope R.reads R.opening R.plan R.cut R.shape
      R.made R.sends R.laid hP hn hr hq here Q P9 y rL cols)
    (Johnson.AtFull.Shape.fin_leafOk R.scope R.reads R.opening hr hq here Q P9 y rL cols)
    (fin_unopened_reached R.scope R.reads R.opening R.plan R.cut R.shape hr hq here
      Q P9 y rL cols)

/-- Full `ReadFits` at the finish, with only plan constants, LOC range and block-column facts. -/
theorem readFits_of_run (p : VerifiableInference.Desc.First.K2.P2)
    (planRead : p.read = n.read) (firstTree : p.firstTree = 0)
    (ft : Nat) (d₁ d₂ : Fmt.Drawn) (rawCols : List OpenedColumn)
    (hin : ∀ q ∈ d₂.poss, q < 2 ^ logW)
    (hc : rawCols.map (fun c => (c.1, c.2.1, c.2.2.length)) =
      (VerifiableInference.Desc.groupsOf ft (VerifiableInference.Desc.First.K2.rounds p)
        [d₁, d₂]).flatMap id)
    (ho : cols = VerifiableInference.Desc.First.K2.flat p
      (VerifiableInference.Desc.regroup
        ((VerifiableInference.Desc.groupsOf ft (VerifiableInference.Desc.First.K2.rounds p)
          [d₁, d₂]).map (·.length)) rawCols)) :
    ReadFits (inFront (VerifiableInference.Desc.First.K2.par9 p) (finFrontOf t a Q)
      t.book y rL cols) (OnBytes.Positions.ofDraws logW d₂.poss) := by
  apply readFits_of_columns
    (staticFits_of_run R hP hn hr hq here Q _ y rL cols) p ft d₁ d₂ rawCols rfl ?_ hin hc ho
  rw [firstTree, planRead]
  exact fin_five_reached R.scope R.reads R.opening R.plan R.cut R.shape R.made R.sends
    R.laid hP hn hr hq here Q _ y rL cols

/-- `staticOk` for the actual finish sending. -/
theorem staticOk_of_run {roots : Nat} {settled : Bool} {rS : Fmt.RoundView}
    (hs : sendByL8 P9 (finFrontOf t a Q).st t.book roots settled
      (switchNotices (finFrontOf t a Q).T (finFrontOf t a Q).others) rS rL = .ok y) :
    ReadOld.staticOk (behindArgs P9 (finFrontOf t a Q) y rL cols) logW = true :=
  ((staticFits_of_run R hP hn hr hq here Q P9 y rL cols).older
    (older_of_send cols hs)).static_ok

/-- `g16Ok` for the actual finish sending. -/
theorem g16Ok_of_run {roots : Nat} {settled : Bool} {rS : Fmt.RoundView}
    (hs : sendByL8 P9 (finFrontOf t a Q).st t.book roots settled
      (switchNotices (finFrontOf t a Q).T (finFrontOf t a Q).others) rS rL = .ok y)
    {pl : Array (Nat × Nat)}
    (hpl : ReadOld.placesOf (behindArgs P9 (finFrontOf t a Q) y rL cols) = some pl) :
    ReadOld.Sym.g16Ok (behindArgs P9 (finFrontOf t a Q) y rL cols) pl = true :=
  ((staticFits_of_run R hP hn hr hq here Q P9 y rL cols).older
    (older_of_send cols hs)).g16_ok hpl
end Finish

end FlashVerify.Lane.Enc.K2ReadFits
