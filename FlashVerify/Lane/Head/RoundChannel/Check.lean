import FlashVerify.Lane.Head.RoundChannel.Tree

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-1, stage 2b (3): a K12-shaped block read by the gadgets ends in `StepReady`

Card RC-1 stage 2b (Head lane). Three rounds, as a K12 stage: two `FOLD round`s (the first sends a
root, both send elements and draw one element), then a `CS` round that draws 4 positions and opens
two own trees. The rounds are read by three `RoundReader` rows chained by the carry, the trees by
two `TreeReader`s whose drawn-position cells are the `CS` row's drawn cells.

* `ready_of_gadgets` (generic in the gadgets and in rounds of this shape): the circuits' specs give
  `StepReady` through `readsOfChain` and `readyOfReads`, the column match through `treeMatch`.
* `k12Ready`: the same at the concrete plan `k12Rounds`, with `reader` and `tree` as the gadgets;
  the plan's side conditions (kinds, word counts, draw counts, no stored parts) by `decide`.
-/

namespace FlashVerify.Lane.Head.RoundChannel

open FlashVerify.Contract
open VerifiableInference.Desc (groupsOf OpenedColumn)
open FlashVerify.Transcript.Call (wordsBA)

/-! ## Generic: three rounds, the last opening two trees -/

theorem colsMatch3 (ft : ℕ) {d1 d2 d3 : Fmt.DeclaredRound} {o1 o2 : Fmt.Shape × Fmt.TreeSource}
    (h1 : d1.stored = [] ∧ d1.opens = []) (h2 : d2.stored = [] ∧ d2.opens = [])
    (h3 : d3.stored = [] ∧ d3.opens = [o1, o2]) (r1 r2 r3 : Fmt.RoundView)
    (c1 : List OpenedColumn) (c2 : List OpenedColumn)
    (m1 : c1.map colShape = treeWant ft o1 r3.drawn) (m2 : c2.map colShape = treeWant ft o2 r3.drawn) :
    ColsMatch ft [d1, d2, d3] [r1, r2, r3] (c1 ++ c2) := by
  unfold ColsMatch wantCols
  simp only [List.map_cons, List.map_nil]
  rw [groupsCons, groupsCons, groupsCons, groupsOf_nil]
  simp only [roundGroups, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, List.map_nil, List.map_cons,
    List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, id, List.map_append, m1, m2]


/-- **Gadgets to `StepReady`.** Three chained round-reader rows (the second and third start from
the carry the one before left) and two tree readers on the third round's drawn positions: the
block is ready for `decide` at the readers' views and the trees' columns. -/
theorem ready_of_gadgets {lab ft : ℕ} {d1 d2 d3 : Fmt.DeclaredRound} {k1 k2 k3 : Fmt.Kind}
    {o1 o2 : Fmt.Shape × Fmt.TreeSource}
    (h1 : d1.stored = [] ∧ d1.opens = []) (h2 : d2.stored = [] ∧ d2.opens = [])
    (h3 : d3.stored = [] ∧ d3.opens = [o1, o2])
    (hcount : DrawsCounted d1 ∧ DrawsCounted d2 ∧ DrawsCounted d3)
    (R1 : RoundReader lab d1 k1) (R2 : RoundReader lab d2 k2) (R3 : RoundReader lab d3 k3)
    {cfg1 st1 cfg2 st2 : ByteArray} {N1 N2 : ℕ}
    (T1 : TreeReader cfg1 st1 o1.1 (o1.1.tree - ft) N1) (T2 : TreeReader cfg2 st2 o2.1 (o2.1.tree - ft) N2)
    (data : ProverData (F P))
    (i1 : R1.In (F P)) (i2 : R2.In (F P)) (i3 : R3.In (F P)) (y1 y2 y3 : CarryC (F P))
    (s1 : R1.circuit.Spec i1 y1 data) (s2 : R2.circuit.Spec i2 y2 data)
    (s3 : R3.circuit.Spec i3 y3 data) (l12 : R2.carryIn i2 = y1) (l23 : R3.carryIn i3 = y2)
    (t1 : T1.In (F P)) (t2 : T2.In (F P)) (u1 u2 : unit (F P))
    (q1 : T1.circuit.Spec t1 u1 data) (q2 : T2.circuit.Spec t2 u2 data)
    (p1 : T1.possOf t1 = (R3.msgOf i3).drawn.poss.toList.map posOf)
    (p2 : T2.possOf t2 = (R3.msgOf i3).drawn.poss.toList.map posOf)
    (c : ChainCarry) (hc : (R1.carryIn i1).Holds c) :
    StepReady ft [d1, d2, d3]
      ([viewOf (R1.valsOf i1) (R1.msgOf i1), viewOf (R2.valsOf i2) (R2.msgOf i2),
          viewOf (R3.valsOf i3) (R3.msgOf i3)],
        Contract.colsOf (T1.slotsOf t1).toList ++ Contract.colsOf (T2.slotsOf t2).toList) := by
  have r1 := R1.sound i1 y1 data s1
  have r2 := R2.sound i2 y2 data s2
  have r3 := R3.sound i3 y3 data s3
  rw [l12] at r2
  rw [l23] at r3
  have hch := chain_cons lab r1 (chain_cons lab r2 (chain_cons lab r3
    (show ReadChain lab y3 [] [] [] y3 from rfl)))
  obtain ⟨c', hread, -⟩ := readsOfChain lab _ _ _ _ _ c hch hc
  refine readyOfReads lab ft _ c _ _ c' ⟨hread, ?_⟩ ?_
  · obtain ⟨a1, -⟩ := T1.sound t1 u1 data q1
    obtain ⟨a2, -⟩ := T2.sound t2 u2 data q2
    rw [p1] at a1
    rw [p2] at a2
    exact colsMatch3 ft h1 h2 h3 _ _ _ _ _ (treeMatch ft o1 _ _ a1) (treeMatch ft o2 _ _ a2)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact hcount.1
    · exact hcount.2.1
    · exact hcount.2.2

/-! ## The concrete K12-shaped plan -/

/-- A fold round that sends a root and one element, and draws one element. -/
def eSend : Fmt.Entry := { name := "FOLD round", msg := 32 + 24, roots := 1, drawE := 1 }

/-- A fold round that sends two elements and draws one. -/
def eFold : Fmt.Entry := { name := "FOLD round", msg := 48, drawE := 1 }

/-- The check round: 4 positions below `2^13`. -/
def eCS : Fmt.Entry := { name := "CS", poss := 4, logN := 13 }

/-- The two trees the check round opens (depth 13; widths 3 and 12; own trees 0 and 1). -/
def shA : Fmt.Shape := { a := 13, W := 3, tree := 0 }
def shB : Fmt.Shape := { a := 13, W := 12, tree := 1 }

def dSend : Fmt.DeclaredRound := { entry := eSend }
def dFold : Fmt.DeclaredRound := { entry := eFold }
def dCS : Fmt.DeclaredRound := { entry := eCS, opens := [(shA, .own 0), (shB, .own 1)] }

/-- **The plan**: send, fold, check. -/
def k12Rounds : List Fmt.DeclaredRound := [dSend, dFold, dCS]

theorem kind_send : KindOf dSend .elems := by unfold KindOf; decide
theorem kind_fold : KindOf dFold .elems := by unfold KindOf; decide
theorem kind_cs : KindOf dCS .positions := by unfold KindOf; decide
theorem words_send : itemWords dSend.items = msgWords dSend := by decide
theorem words_fold : itemWords dFold.items = msgWords dFold := by decide
theorem words_cs : itemWords dCS.items = msgWords dCS := by decide

/-- The chain's label (any below `P`). -/
def labK : ℕ := 7
theorem labK_lt : labK < P := by unfold labK; rw [P_eq]; norm_num

def rSend : RoundReader labK dSend .elems := reader labK dSend .elems kind_send labK_lt words_send
def rFold : RoundReader labK dFold .elems := reader labK dFold .elems kind_fold labK_lt words_fold
def rCS : RoundReader labK dCS .positions := reader labK dCS .positions kind_cs labK_lt words_cs

/-- The tree readers: 4 slots, salts of 2 words, drawn positions of 13 bits. -/
def tA (sw : Vector UInt64 4) (cv : Vector UInt8 32) : TreeReader (baOf cv) (wordsBA sw.toList) shA 0 4 :=
  tree shA 2 0 13 4 sw cv (by decide) (by decide) (by decide) (by rw [P_eq]; norm_num)
    (by decide) (by rw [P_eq]; norm_num) (by rw [P_eq]; simp only [shA]; norm_num)
    (by rw [P_eq]; norm_num)
def tB (sw : Vector UInt64 4) (cv : Vector UInt8 32) : TreeReader (baOf cv) (wordsBA sw.toList) shB 1 4 :=
  tree shB 2 1 13 4 sw cv (by decide) (by decide) (by decide) (by rw [P_eq]; norm_num)
    (by decide) (by rw [P_eq]; norm_num) (by rw [P_eq]; simp only [shB]; norm_num)
    (by rw [P_eq]; norm_num)

/-- **The K12-shaped check.** The three reader rows (chained by the carry) and the two tree
readers (on the `CS` row's drawn positions), at their circuits' specs, make the block
`k12Rounds` ready for `decide` (first own tree 0). -/
theorem k12Ready (sw : Vector UInt64 4) (cv : Vector UInt8 32) (data : ProverData (F P))
    (i1 : rSend.In (F P)) (i2 : rFold.In (F P)) (i3 : rCS.In (F P)) (y1 y2 y3 : CarryC (F P))
    (s1 : rSend.circuit.Spec i1 y1 data) (s2 : rFold.circuit.Spec i2 y2 data)
    (s3 : rCS.circuit.Spec i3 y3 data) (l12 : rFold.carryIn i2 = y1) (l23 : rCS.carryIn i3 = y2)
    (t1 : (tA sw cv).In (F P)) (t2 : (tB sw cv).In (F P)) (u1 u2 : unit (F P))
    (q1 : (tA sw cv).circuit.Spec t1 u1 data) (q2 : (tB sw cv).circuit.Spec t2 u2 data)
    (p1 : (tA sw cv).possOf t1 = (rCS.msgOf i3).drawn.poss.toList.map posOf)
    (p2 : (tB sw cv).possOf t2 = (rCS.msgOf i3).drawn.poss.toList.map posOf)
    (c : ChainCarry) (hc : (rSend.carryIn i1).Holds c) :
    StepReady 0 k12Rounds
      ([viewOf (rSend.valsOf i1) (rSend.msgOf i1), viewOf (rFold.valsOf i2) (rFold.msgOf i2),
          viewOf (rCS.valsOf i3) (rCS.msgOf i3)],
        Contract.colsOf ((tA sw cv).slotsOf t1).toList ++
          Contract.colsOf ((tB sw cv).slotsOf t2).toList) :=
  ready_of_gadgets (lab := labK) (ft := 0) (o1 := (shA, .own 0)) (o2 := (shB, .own 1)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (by simp only [DrawsCounted]; decide) rSend rFold rCS (tA sw cv) (tB sw cv) data i1 i2 i3 y1 y2 y3 s1 s2 s3 l12 l23
    t1 t2 u1 u2 q1 q2 p1 p2 c hc


/-! ## Stored reads through a tree reader -/

/-- **A stored read from a tree reader** (Prox's Q6, value level): a `TreeReader` at the stored
part's key, whose leaf start is the configuration, whose drawn-position cells are the part's
positions (`Fmt.partOf s dr.poss`, a run of the round's drawn cells) and whose root cells are the
statement item's root, meets `StoredRead`; so `storedMatch` and `storedIdx` apply. -/
theorem storedRead_of_tree {cfg start : ByteArray} {s : Fmt.Stored} {N : ℕ}
    (T : TreeReader cfg start s.sh (Fmt.storedKey s.item) N) (i : T.In (F P)) (o : unit (F P))
    (data : ProverData (F P)) (h : T.circuit.Spec i o data) (statement : ByteArray)
    (dr : Fmt.Drawn) (hst : start = cfg) (hp : T.possOf i = Fmt.partOf s dr.poss)
    (hroot : Fmt.itemRoot statement s.item = some (T.rootIn i)) :
    StoredRead cfg statement (T.rootIn i) s dr (T.slotsOf i) (T.saltsOf i) (T.msgOf i) := by
  subst hst
  obtain ⟨hs, ho⟩ := T.sound i o data h
  rw [hp] at hs
  exact ⟨hs, hroot, ho⟩

end FlashVerify.Lane.Head.RoundChannel
