import FlashVerify.Lane.Prox.K15Point
import FlashVerify.Lane.Prox.K15LaysRec
import FlashVerify.Lane.Prox.K15Link
import FlashVerify.Lane.Prox.K15Phi
import FlashVerify.Lane.Prox.K12Stages
import FlashVerify.Lane.Head.RoundChannel.Facts
import Johnson.Desc.Link.LinkDesc

/-! The five pre-test blocks, including K1, as whole-block steps (K12Stages style).
This is the pre-test prefix of a OneChainFileDescription, not a three-chain arm.
K12 and the unsealed end remain outside this prefix.
RC-1 supplies Fits/ColsMatch and stepOfReady. LINK's two stored reads retain
their separate roots, forest proofs, draw slices and column groups.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace FlashVerify.Lane.Prox.K15Blocks
open Desc.K15
open FlashVerify.Contract FlashVerify.Compose
open VerifiableInference.Desc
open FlashVerify.Lane.Head

/-- Exactly the source's plain constructor, made public for the step adapters. -/
def plain (_P : P15) (es : List Fmt.Entry) (name : String) (i first n : Nat)
    (os : List (List Oracle)) (before : List (Nat × Nat))
    (clauses : St → Ground.Clauses) (f : St → List Fmt.RoundView → Option St) : Block St Unit :=
  { name := name, place := ⟨1, none, i, .K15⟩, planOk := true
    rounds := ((es.drop first).take n).map fun e => { entry := e }
    oracles := os, before := before, decide := fun d rs _ => why (clauses d) (f d rs)
    claims := [], after := [] }

def pointBlock (P : P15) (es : List Fmt.Entry) : Block St Unit :=
  plain P es "LINK point" 1 0 1 [[]] [] (fun _ => []) (point P.par)

def recBlock (P : P15) (es : List Fmt.Entry) : Block St Unit :=
  plain P es "(rec_gamma), twice" 3 0 0 [] [] (fun d => laysRecL P.par d.loc) (laysRec P.par)

def linkBlock (P : P15) (es : List Fmt.Entry) : Block St Unit :=
  { name := "LINK", place := ⟨1, none, 4, .K15⟩, planOk := true
    rounds := ((es.drop 3).take 1).map fun e => { entry := e, stored := readsAtLink P.S }
    oracles := [[]], before := [(1, 0)], decide := fun d rs gs => why [] (link P.par d rs gs)
    claims := [], after := [] }

def phiBlock (P : P15) (es : List Fmt.Entry) : Block St Unit :=
  plain P es "LINK phi" 5 4 1 [[]] [(1, 0)] (fun _ => []) (phi P.par)

def parts (P : P15) (es : List Fmt.Entry) : List (Block St Unit) :=
  [pointBlock P es, sendK1 P, recBlock P es, linkBlock P es, phiBlock P es]

/-- A definitional tie to the named upstream list, not a new verifier. -/
theorem linkBlocksBeforeTest_eq (P : P15) (es : List Fmt.Entry) (he : entries P = some es) :
    linkBlocksBeforeTest P = some (parts P es) := by
  simp only [linkBlocksBeforeTest, he]
  rfl

theorem blocksOrV_eq (P : P15) (es : List Fmt.Entry) (he : entries P = some es) :
    blocksOrV P = parts P es := by
  simp [blocksOrV, linkBlocksBeforeTest_eq P es he]

def body (P : P15) (es : List Fmt.Entry) : Block St Unit :=
  ((((pointBlock P es).andThen "link sending" (sendK1 P)).andThen
    "link records" (recBlock P es)).andThen "link columns" (linkBlock P es)).andThen
    "link equality" (phiBlock P es)

theorem composed (P : P15) (es : List Fmt.Entry) :
    K12Stages.Composed (body P es) (parts P es) :=
  .join _ (.join _ (.join _ (.join _ (.leaf _) (.leaf _)) (.leaf _)) (.leaf _)) (.leaf _)

theorem prefix_steps (ft : Nat) (P : P15) (es : List Fmt.Entry)
    (he : entries P = some es) (ws : List BWit) (s t : St)
    (h : steps ft (blocksOrV P) ws s = some t) :
    blockStep ft (body P es) s (K12Stages.flatten ws) = some t := by
  rw [blocksOrV_eq P es he] at h
  exact (composed P es).steps h

theorem prefix_steps_inv (ft : Nat) (P : P15) (es : List Fmt.Entry)
    (he : entries P = some es) (w : BWit) (s t : St)
    (h : blockStep ft (body P es) s w = some t) :
    ∃ ws, K12Stages.flatten ws = w ∧ steps ft (blocksOrV P) ws s = some t := by
  rw [blocksOrV_eq P es he]
  exact (composed P es).steps_inv h

/-- Separate whole-block witnesses retain K1's rounds and both stored groups. -/
structure PartSteps (ft : Nat) (P : P15) (es : List Fmt.Entry)
    (s0 s1 s2 s3 s4 s5 : St) (w0 w1 w2 w3 w4 : BWit) : Prop where
  point : blockStep ft (pointBlock P es) s0 w0 = some s1
  send : blockStep ft (sendK1 P) s1 w1 = some s2
  records : blockStep ft (recBlock P es) s2 w2 = some s3
  link : blockStep ft (linkBlock P es) s3 w3 = some s4
  phi : blockStep ft (phiBlock P es) s4 w4 = some s5

theorem PartSteps.steps {ft : Nat} {P : P15} {es : List Fmt.Entry}
    {s0 s1 s2 s3 s4 s5 : St} {w0 w1 w2 w3 w4 : BWit}
    (h : PartSteps ft P es s0 s1 s2 s3 s4 s5 w0 w1 w2 w3 w4) :
    steps ft (parts P es) [w0, w1, w2, w3, w4] s0 = some s5 := by
  simp [Compose.steps, parts, h.point, h.send, h.records, h.link, h.phi]

theorem prefix_of_parts {ft : Nat} {P : P15} {es : List Fmt.Entry}
    {s0 s1 s2 s3 s4 s5 : St} {w0 w1 w2 w3 w4 : BWit}
    (he : entries P = some es)
    (h : PartSteps ft P es s0 s1 s2 s3 s4 s5 w0 w1 w2 w3 w4) :
    steps ft (blocksOrV P) [w0, w1, w2, w3, w4] s0 = some s5 ∧
      blockStep ft (body P es) s0 (K12Stages.flatten [w0, w1, w2, w3, w4]) = some s5 := by
  exact ⟨by rw [blocksOrV_eq P es he]; exact h.steps, (composed P es).steps h.steps⟩

theorem why_some (cs : Ground.Clauses) (x : Option St) (s : St) (h : x = some s) :
    why cs x = .ok s := by simp [why, h]

/-- Adapter from this card's named point refinement to the actual block's decide. -/
theorem point_decide (P : P15) (es : List Fmt.Entry) (s : St) (r : Fmt.RoundView)
    (cs : List (List (Nat × List UInt64)))
    (h : Ground.ok (Ground.groupL s.st.codes P.S.code P.S.maskCode) = true) :
    (pointBlock P es).decide s [r] cs = .ok (K15Point.next P.par s r) :=
  why_some _ _ _ (K15Point.point_eq P.par s r h)

/-- phi's state guard is PX-R's named RecordOk, with no supplied check cell. -/
theorem phi_decide (P : P15) (es : List Fmt.Entry) (s : St) (r : Fmt.RoundView)
    (cs : List (List (Nat × List UInt64)))
    (hz : (Desc.K14.drawn r).length = P.S.entryBits)
    (hc : P.S.cut ≤ 2 ^ P.S.entryBits) (hr : K15Phi.RecordOk P.par s r) :
    (phiBlock P es).decide s [r] cs = .ok (K15Phi.next P.par s r) :=
  why_some _ _ _ (K15Phi.phi_eq P.par s r hz hc hr)

/-- The shared RC-1 bridge, with named readiness rather than predicate cells. -/
theorem blockStep_of_ready (ft : Nat) (b : Block St Unit) (s t : St) (w : BWit)
    (h : RoundChannel.StepReady ft b.rounds w)
    (hd : b.decide s (w.1.map noDigest)
      (RoundChannel.groupedCols ft b.rounds w.1 w.2) = .ok t) :
    blockStep ft b s w = some t :=
  RoundChannel.stepOfReady ft b s t w h hd

/-- Compatibility adapter using RC-1's named Fits and ColsMatch tests. -/
theorem blockStep_of_decide (ft : Nat) (b : Block St Unit) (s t : St) (w : BWit)
    (hf : RoundChannel.Fits b.rounds w.1)
    (hc : RoundChannel.ColsMatch ft b.rounds w.1 w.2)
    (hd : b.decide s (w.1.map noDigest)
      (RoundChannel.groupedCols ft b.rounds w.1 w.2) = .ok t) :
    blockStep ft b s w = some t :=
  blockStep_of_ready ft b s t w ⟨hf, hc⟩ hd

theorem point_blockStep (ft : Nat) (p : P15) (es : List Fmt.Entry) (s : St)
    (w : BWit) (r : Fmt.RoundView)
    (hf : RoundChannel.Fits (pointBlock p es).rounds w.1)
    (hc : RoundChannel.ColsMatch ft (pointBlock p es).rounds w.1 w.2)
    (hv : w.1.map noDigest = [r])
    (hg : Ground.ok (Ground.groupL s.st.codes p.S.code p.S.maskCode) = true) :
    blockStep ft (pointBlock p es) s w = some (K15Point.next p.par s r) := by
  apply blockStep_of_decide ft _ _ _ w hf hc
  rw [hv]
  exact point_decide p es s r _ hg

theorem phi_blockStep (ft : Nat) (p : P15) (es : List Fmt.Entry) (s : St)
    (w : BWit) (r : Fmt.RoundView)
    (hf : RoundChannel.Fits (phiBlock p es).rounds w.1)
    (hc : RoundChannel.ColsMatch ft (phiBlock p es).rounds w.1 w.2)
    (hv : w.1.map noDigest = [r])
    (hz : (Desc.K14.drawn r).length = p.S.entryBits)
    (hcut : p.S.cut ≤ 2 ^ p.S.entryBits) (hr : K15Phi.RecordOk p.par s r) :
    blockStep ft (phiBlock p es) s w = some (K15Phi.next p.par s r) := by
  apply blockStep_of_decide ft _ _ _ w hf hc
  rw [hv]
  exact phi_decide p es s r _ hz hcut hr

/-- The actual LINK block reads the fourth planned entry, with both stored descriptors. -/
theorem link_rounds (p : P15) (es : List Fmt.Entry) (e : Fmt.Entry)
    (he : es[3]? = some e) :
    (linkBlock p es).rounds = [{ entry := e, stored := readsAtLink p.S }] := by
  simp [linkBlock, List.take_one, he]

/-- RC-1 stored readers for both tables. The configuration and statement are
shared, while each root, salt family, slot vector and forest message is independent. -/
structure StoredPair (S : OnBytes.Params.LinkShape) (cfg statement : ByteArray)
    (dr : Fmt.Drawn) where
  n0 : Nat
  n1 : Nat
  root0 : ByteArray
  root1 : ByteArray
  slots0 : Vector (ColCells (K15Link.stored S false).sh.W (F FlashVerify.E3.P)) n0
  slots1 : Vector (ColCells (K15Link.stored S true).sh.W (F FlashVerify.E3.P)) n1
  salts0 : Fin n0 → ByteArray
  salts1 : Fin n1 → ByteArray
  msg0 : RoundChannel.OpenMsgOf n0 (K15Link.stored S false).sh.a (F FlashVerify.E3.P)
  msg1 : RoundChannel.OpenMsgOf n1 (K15Link.stored S true).sh.a (F FlashVerify.E3.P)
  read0 : RoundChannel.StoredRead cfg statement root0 (K15Link.stored S false)
    dr slots0 salts0 msg0
  read1 : RoundChannel.StoredRead cfg statement root1 (K15Link.stored S true)
    dr slots1 salts1 msg1

def StoredPair.cols0 {S : OnBytes.Params.LinkShape} {cfg statement : ByteArray}
    {dr : Fmt.Drawn} (h : StoredPair S cfg statement dr) : List OpenedColumn := colsOf h.slots0.toList

def StoredPair.cols1 {S : OnBytes.Params.LinkShape} {cfg statement : ByteArray}
    {dr : Fmt.Drawn} (h : StoredPair S cfg statement dr) : List OpenedColumn := colsOf h.slots1.toList

def StoredPair.group0 {S : OnBytes.Params.LinkShape} {cfg statement : ByteArray}
    {dr : Fmt.Drawn} (h : StoredPair S cfg statement dr) : List (Nat × List UInt64) :=
  h.cols0.map (fun c => (c.2.1, c.2.2))

def StoredPair.group1 {S : OnBytes.Params.LinkShape} {cfg statement : ByteArray}
    {dr : Fmt.Drawn} (h : StoredPair S cfg statement dr) : List (Nat × List UInt64) :=
  h.cols1.map (fun c => (c.2.1, c.2.2))

/-- Both authenticated reads give the full match and the exact groups supplied
to decide. Fits remains RC-1's round-reader obligation. -/
theorem link_stored_ready (ft : Nat) (p : P15) (es : List Fmt.Entry)
    (e : Fmt.Entry) (he : es[3]? = some e) (r : Fmt.RoundView)
    (cfg statement : ByteArray) (h : StoredPair p.S cfg statement r.drawn)
    (hf : RoundChannel.Fits (linkBlock p es).rounds [r]) :
    RoundChannel.StepReady ft (linkBlock p es).rounds ([r], h.cols0 ++ h.cols1) ∧
      RoundChannel.groupedCols ft (linkBlock p es).rounds [r] (h.cols0 ++ h.cols1) =
        [h.group0, h.group1] := by
  have h0 := (K15Link.stored_read_facts p.S false cfg statement h.root0 r.drawn
    h.slots0 h.salts0 h.msg0 h.read0).1
  have h1 := (K15Link.stored_read_facts p.S true cfg statement h.root1 r.drawn
    h.slots1 h.salts1 h.msg1 h.read1).1
  rw [link_rounds p es e he] at hf ⊢
  exact ⟨⟨hf, K15Link.stored_colsMatch ft p.S _ r _ _ rfl rfl h0 h1⟩,
    K15Link.stored_groupedCols ft p.S _ r _ _ rfl rfl h0 h1⟩

/-- Direct LINK refinement on the two RC-1 stored reads and the two computed
LOC specifications. PX-R owns record admission; K15-C owns decoded word/gamma bindings. -/
theorem link_blockStep_of_stored {k m0 m1 : Nat} (ft : Nat) (p : P15)
    (es : List Fmt.Entry) (e : Fmt.Entry) (he : es[3]? = some e) (s : St) (r : Fmt.RoundView)
    (cfg statement : ByteArray) (h : StoredPair p.S cfg statement r.drawn)
    (hf : RoundChannel.Fits (linkBlock p es).rounds [r])
    (i0 : K14Loc.Inputs k m0 (F FlashVerify.E3.P))
    (o0 : Vector (FlashVerify.E3.Ext (F FlashVerify.E3.P)) m0)
    (i1 : K14Loc.Inputs k m1 (F FlashVerify.E3.P))
    (o1 : Vector (FlashVerify.E3.Ext (F FlashVerify.E3.P)) m1)
    (hb0 : K15Link.Bindings s (K15Link.positions p.par (noDigest r) false) h.group0 i0)
    (hs0 : K14Loc.Spec i0 o0)
    (hr0 : K15Link.RecordOk p.par s false (K15Link.positions p.par (noDigest r) false)
      h.group0 s.loc.o0)
    (hb1 : K15Link.Bindings (K15Link.nextOne p.par s false
      (K15Link.positions p.par (noDigest r) false) h.group0 s.loc.o0)
      (K15Link.positions p.par (noDigest r) true) h.group1 i1)
    (hs1 : K14Loc.Spec i1 o1)
    (hr1 : K15Link.RecordOk p.par (K15Link.nextOne p.par s false
      (K15Link.positions p.par (noDigest r) false) h.group0 s.loc.o0)
      true (K15Link.positions p.par (noDigest r) true) h.group1 s.loc.o1) :
    blockStep ft (linkBlock p es) s ([r], h.cols0 ++ h.cols1) =
      some (K15Link.next p.par s (noDigest r) h.group0 h.group1) := by
  obtain ⟨hready, hgroups⟩ := link_stored_ready ft p es e he r cfg statement h hf
  apply blockStep_of_ready ft _ _ _ _ hready
  change why [] (link p.par s [noDigest r]
    (RoundChannel.groupedCols ft (linkBlock p es).rounds [r] (h.cols0 ++ h.cols1))) = _
  rw [hgroups]
  exact why_some _ _ _ (K15Link.link_of_specs p.par s (noDigest r)
    h.group0 h.group1 i0 o0 i1 o1 hb0 hs0 hr0 hb1 hs1 hr1)

theorem no_claims_after (P : P15) (es : List Fmt.Entry) :
    ∀ b ∈ [pointBlock P es, recBlock P es, linkBlock P es, phiBlock P es],
      b.claims = [] ∧ b.after = [] := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

end FlashVerify.Lane.Prox.K15Blocks
