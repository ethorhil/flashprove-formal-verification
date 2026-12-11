import FlashVerify.Lane.Prox.K12Front
import Johnson.Desc.Third.K14BatchLinearConstraintsSecondPart

/-!
# K14-9: the roundless second part on chain 3

The assertion checks the plan, root/tree counts, the incoming/outgoing border flags,
the adopted oracle number, and the negative equality tensor on W. Structural clauses
are supplied as Boolean cells, with explicit bindings to the actual carried state.
`second_of_circuit` proves the exact upstream decision, including adoption, copying
the sample rows/pad, joining the own group, adding Dot, and consuming the border.

This is a conditional refinement: the state lookups, structural predicate evaluation,
and tensor-cut computation in `Bindings` are not implemented as lookup/bit circuits.
Neither `takeOver` nor `linDotRow` success is assumed. No transcript is read here.
-/

namespace FlashVerify.Lane.Prox.K14Second

open FlashVerify.E3
open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.Third
open Desc.Plain (DState)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev bit := K12Front.bit

/-- The exact singleton notice used by upstream, including the Omega leaf class. -/
def notice (S : Params.LinShape) (y : OnBytes.Oracle) : OracleNotice :=
  { shape := y.shape, leafClass := S.omegaLeafClass }

/-- Total state update in the successful branch of `adoptP`. The tree's number
and source are copied from the shared book, not replaced by this chain's root. -/
def adopted (S : Params.LinShape) (d : DState Loc₃) (t : Tree) (y : OnBytes.Oracle)
    (lay : TreeLay) : DState Loc₃ :=
  { d with
    st := OnBytes.Slice.stSent d.st #[notice S y]
    book :=
      { trees := (d.book.trees.push
          { shape := lay.shapes.getD 0 {}, number := t.number, src := t.src }).modify
            (d.book.trees.size + lay.tree.getD 0 0) fun x =>
              { x with parts := x.parts.push d.st.oracles.size }
        place := d.book.place ++ #[(d.book.trees.size + lay.tree.getD 0 0,
          lay.part.getD 0 0)] } }

def sampled (d : DState Loc₃) (mine : Nat) (y : OnBytes.Oracle) : DState Loc₃ :=
  { d with st := { d.st with oracles := d.st.oracles.modify mine fun x =>
      { x with sampled := true, sampleRows := y.sampleRows.map (·.renamed mine), pad := y.pad } } }

def joined (d : DState Loc₃) (own mine : Nat) (G : Group) : DState Loc₃ :=
  { d with st := OnBytes.Slice.withMessageInGroup d.st own mine false G }

theorem adoptP_eq (S : Params.LinShape) (d : DState Loc₃) (t : Tree) (y : OnBytes.Oracle)
    (lay : TreeLay)
    (hc : Ground.ok (Ground.adoptL d.st d.book #[notice S y] #[(t.number, t.src)]) = true)
    (hl : Own.treesMade d.st.codes #[notice S y] = some lay) :
    Ground.adoptP d #[notice S y] #[(t.number, t.src)] =
      some (#[d.st.oracles.size], adopted S d t y lay) := by
  simp [Ground.adoptP, hc, hl, adopted, List.range_succ,
    show Array.range 1 = #[0] from rfl]

theorem elsewhereP_eq (d : DState Loc₃) (mine : Nat) (o : SharedOut) (y : OnBytes.Oracle)
    (hy : o.st.oracles[o.omega]? = some y)
    (hc : Ground.ok (Ground.elsewhereL d.st mine o.st o.omega) = true) :
    Ground.elsewhereP d mine o.st o.omega = some (sampled d mine y) := by
  simp [Ground.elsewhereP, hc, hy, sampled]

theorem joinP_eq (d : DState Loc₃) (own mine : Nat) (G : Group)
    (hg : d.st.groups[own]? = some G)
    (hc : Ground.ok (Ground.joinL d.st own mine false) = true) :
    Ground.joinP d own mine false = some (joined d own mine G) := by
  simp [Ground.joinP, hc, hg, joined]

/-- Every intermediate lookup is named. These are data bindings, not assumptions
that the ground calls or the block accept. -/
structure Context (s : S₃) where
  border : Border
  place : Nat × Nat
  tree : Tree
  oracle : OnBytes.Oracle
  layout : TreeLay
  group : Group

def Context.d0 {s : S₃} (_c : Context s) : DState Loc₃ := s.withCols []
def Context.mine {s : S₃} (_c : Context s) : Nat := s.st.oracles.size
def Context.d1 {s : S₃} (c : Context s) (S : Params.LinShape) : DState Loc₃ :=
  adopted S c.d0 c.tree c.oracle c.layout
def Context.d2 {s : S₃} (c : Context s) (S : Params.LinShape) : DState Loc₃ :=
  sampled (c.d1 S) c.mine c.oracle
def Context.d3 {s : S₃} (c : Context s) (S : Params.LinShape) : DState Loc₃ :=
  joined (c.d2 S) s.loc.own c.mine c.group

/-- Total cut recipe; acceptance requires every Option below to be present. -/
def cuts (S : Params.LinShape) (gs : List Tensor) : List (List Tensor) :=
  gs.map fun g => (tensorBelow g 0 S.kRow S.matrixRows).getD []

def cutChecks (S : Params.LinShape) (gs : List Tensor) : Bool :=
  gs.all fun g => (tensorBelow g 0 S.kRow S.matrixRows).isSome

theorem cuts_eq (S : Params.LinShape) (gs : List Tensor)
    (h : cutChecks S gs = true) :
    gs.mapM (fun g => tensorBelow g 0 S.kRow S.matrixRows) = some (cuts S gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [cutChecks, List.all_cons, Bool.and_eq_true] at h
    cases he : tensorBelow g 0 S.kRow S.matrixRows with
    | none => simp [he] at h
    | some xs =>
      have ht := ih h.2
      simp [List.mapM_cons, he, ht, cuts]

def dotRow (S : Params.LinShape) (gs : List Tensor) (psi : List E)
    (omega : Nat) (omegaLay : VectorLay) (w : Nat) (wLay : VectorLay) : Row :=
  addLaid (addLaid {} omega omegaLay (cuts S gs).flatten)
    w wLay [Tensor.eq psi (negE oneE)]

theorem linDotRow_eq (S : Params.LinShape) (gs : List Tensor) (psi : List E)
    (omega : Nat) (omegaLay : VectorLay) (w : Nat) (wLay : VectorLay)
    (hp : psi.length = S.kCol) (hg : gs.all (·.vars == S.kRow) = true)
    (hc : cutChecks S gs = true) :
    linDotRow S gs psi omega omegaLay w wLay =
      some (dotRow S gs psi omega omegaLay w wLay) := by
  simp [linDotRow, hp, hg, cuts_eq S gs hc, dotRow]

def Context.dot {s : S₃} (c : Context s) (S : Params.LinShape) : Row :=
  dotRow S c.border.g c.border.shared.psi c.mine (linLayOmega (c.d3 S).st.codes S)
    s.loc.w (linLayW (c.d3 S).st.codes S)

def next (p : P₁₄) (s : S₃) (c : Context s) : S₃ :=
  { st := OnBytes.Slice.withRow (c.d3 p.S).st s.loc.own (c.dot p.S)
    book := (c.d3 p.S).book, roots := (c.d3 p.S).roots
    loc := { s.loc with border := none, omega := c.mine } }

/-- All residual guards, at their actual intermediate states. In particular the
last clause includes the value-dependent no-coefficient-on-pad check. -/
def checks (p : P₁₄) (s : S₃) (c : Context s) : List Bool :=
  [decide (c.oracle.shape = p.S.omega),
   Ground.ok (Ground.adoptL c.d0.st c.d0.book #[notice p.S c.oracle]
     #[(c.tree.number, c.tree.src)]),
   Ground.ok (Ground.elsewhereL (c.d1 p.S).st c.mine c.border.shared.st c.border.shared.omega),
   Ground.ok (Ground.joinL (c.d2 p.S).st s.loc.own c.mine false),
   c.border.g.all (·.vars == p.S.kRow), cutChecks p.S c.border.g,
   Ground.ok (Ground.rowL (c.d3 p.S).st s.loc.own (c.dot p.S))]

structure Inputs (k : Nat) (F : Type) where
  roots : F
  trees : F
  firstTree : F
  parts : F
  oracleCount : F
  omegaOut : F
  borderIn : F
  borderOut : F
  checks : Vector F 7
  psi : Vector (Ext F) k
  low : Vector (Ext F) k
  scalar : Ext F
deriving ProvableStruct

def pairMain (i : Var Pair (F P)) : Circuit (F P) Unit := do
  i.a.c0 + i.b.c0 === 1
  i.a.c1 + i.b.c1 === 0
  i.a.c2 + i.b.c2 === 0

instance pairElaborated : ElaboratedCircuit (F P) Pair unit pairMain := by
  elaborate_circuit

def PairOK (i : Pair (F P)) : Prop := toE i.b = 1 - toE i.a

theorem pair_soundness : FormalAssertion.Soundness (F P) pairMain (fun _ => True) PairOK := by
  circuit_proof_start [pairMain]
  obtain ⟨⟨ha0, ha1, ha2⟩, hb0, hb1, hb2⟩ := h_input
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · dsimp [toE]; linear_combination h0
  · dsimp [toE]; linear_combination h1
  · dsimp [toE]; linear_combination h2

theorem pair_completeness : FormalAssertion.Completeness (F P) pairMain (fun _ => True) PairOK := by
  circuit_proof_start [pairMain]
  have h0 := congrArg Code.Cubic.c0 h_spec
  have h1 := congrArg Code.Cubic.c1 h_spec
  have h2 := congrArg Code.Cubic.c2 h_spec
  obtain ⟨⟨ha0, ha1, ha2⟩, hb0, hb1, hb2⟩ := h_input
  dsimp [toE] at h0 h1 h2
  subst_vars
  constructor
  · linear_combination h0
  constructor
  · linear_combination h1
  · linear_combination h2

def pair : FormalAssertion (F P) Pair where
  main := pairMain
  Spec := PairOK
  soundness := pair_soundness
  completeness := pair_completeness

def main (p : P₁₄) (i : Var (Inputs p.S.kCol) (F P)) : Circuit (F P) Unit := do
  (.const (bit (batchLinearConstraintsSecondPart (Cl := Unit) p).planOk) : Expression (F P)) === 1
  i.roots === 0
  i.trees + 1 === i.firstTree
  i.parts === 1
  i.omegaOut === i.oracleCount
  i.borderIn === 1
  i.borderOut === 0
  K12Front.values 7 1 i.checks
  Circuit.forEach (i.psi.zip i.low) fun z => pair ⟨z.1, z.2⟩
  i.scalar.c0 === -1
  i.scalar.c1 === 0
  i.scalar.c2 === 0

instance elaborated (p : P₁₄) : ElaboratedCircuit (F P) (Inputs p.S.kCol) unit (main p) := by
  elaborate_circuit

def Spec (p : P₁₄) (i : Inputs p.S.kCol (F P)) : Prop :=
  bit (batchLinearConstraintsSecondPart (Cl := Unit) p).planOk = 1 ∧
  i.roots = 0 ∧ i.trees + 1 = i.firstTree ∧ i.parts = 1 ∧
  i.omegaOut = i.oracleCount ∧ i.borderIn = 1 ∧ i.borderOut = 0 ∧
  (∀ j : Fin 7, i.checks[j] = 1) ∧
  (∀ j : Fin p.S.kCol, toE i.low[j] = 1 - toE i.psi[j]) ∧
  i.scalar.c0 = -1 ∧ i.scalar.c1 = 0 ∧ i.scalar.c2 = 0

theorem soundness (p : P₁₄) :
    FormalAssertion.Soundness (F P) (main p) (fun _ => True) (Spec p) := by
  circuit_proof_start [main, K12Front.values, pair, PairOK]
  rcases h_input with ⟨hr, ht, hf, hp, hn, ho, hb, he, hc, hpsi, hlo, hs0, hs1, hs2⟩
  simpa [Spec, hr, ht, hf, hp, hn, ho, hb, he, hc, hs0, hs1, hs2,
    ← hpsi, ← hlo, eval_vector, ProvableStruct.eval_eq_eval] using h_holds

theorem completeness (p : P₁₄) :
    FormalAssertion.Completeness (F P) (main p) (fun _ => True) (Spec p) := by
  circuit_proof_start [main, K12Front.values, pair, PairOK]
  rcases h_input with ⟨hr, ht, hf, hp, hn, ho, hb, he, hc, hpsi, hlo, hs0, hs1, hs2⟩
  simpa [Spec, hr, ht, hf, hp, hn, ho, hb, he, hc, hs0, hs1, hs2,
    ← hpsi, ← hlo, eval_vector, ProvableStruct.eval_eq_eval] using h_spec

def circuit (p : P₁₄) : FormalAssertion (F P) (Inputs p.S.kCol) where
  main := main p
  Spec := Spec p
  soundness := soundness p
  completeness := completeness p

def tw (x : E) : Cb.Gl.E := OnBytes.Slice.toE x.triple

theorem tw_sub_one (x : E) : tw (subE oneE x) = 1 - tw x := by
  simp [tw, subE_triple, OnBytes.Slice.toE_subE, oneE_triple, OnBytes.Slice.toE_oneE]

theorem tw_neg_one : tw (negE oneE) = -1 := by
  simp [tw, negE_triple, OnBytes.Slice.toE_negE, oneE_triple, OnBytes.Slice.toE_oneE]

structure Lookups (p : P₁₄) (s : S₃) (c : Context s) : Prop where
  border : s.loc.border = some c.border
  place : c.border.shared.book.place[c.border.shared.omega]? = some c.place
  tree : c.border.shared.book.trees[c.place.1]? = some c.tree
  oracle : c.border.shared.st.oracles[c.border.shared.omega]? = some c.oracle
  layout : Own.treesMade c.d0.st.codes #[notice p.S c.oracle] = some c.layout
  group : (c.d2 p.S).st.groups[s.loc.own]? = some c.group

/-- Range bounds are needed for the natural-number equalities, not for E3
arithmetic. The checks bind to seven *actual predicates*, not free success flags.
This does not yet circuit evaluation of those structural predicates or cuts. -/
structure Bindings (p : P₁₄) (s : S₃) (c : Context s)
    (i : Inputs p.S.kCol (F P)) : Prop extends Lookups p s c where
  roots : i.roots = (s.roots : F P)
  trees : i.trees = (s.book.trees.size : F P)
  firstTree : i.firstTree = (s.loc.firstTree : F P)
  parts : i.parts = (c.tree.parts.size : F P)
  oracleCount : i.oracleCount = (s.st.oracles.size : F P)
  borderIn : i.borderIn = bit s.loc.border.isSome
  roots_lt : s.roots < P
  trees_lt : s.book.trees.size + 1 < P
  firstTree_lt : s.loc.firstTree < P
  parts_lt : c.tree.parts.size < P
  checks : i.checks.toList = (checks p s c).map bit
  psi : i.psi.toList.map toE = c.border.shared.psi.map tw

theorem takeOver_eq (p : P₁₄) (s : S₃) (c : Context s) (h : Lookups p s c)
    (hp : c.tree.parts.size = 1) (hs : c.oracle.shape = p.S.omega)
    (ha : Ground.ok (Ground.adoptL c.d0.st c.d0.book #[notice p.S c.oracle]
      #[(c.tree.number, c.tree.src)]) = true)
    (he : Ground.ok (Ground.elsewhereL (c.d1 p.S).st c.mine
      c.border.shared.st c.border.shared.omega) = true)
    (hj : Ground.ok (Ground.joinL (c.d2 p.S).st s.loc.own c.mine false) = true) :
    takeOver p.S s.loc.own c.border.shared (s.withCols []) = .ok (c.mine, c.d3 p.S) := by
  have had := adoptP_eq p.S c.d0 c.tree c.oracle c.layout ha h.layout
  have hel := elsewhereP_eq (c.d1 p.S) c.mine c.border.shared c.oracle h.oracle he
  have hjo := joinP_eq (c.d2 p.S) s.loc.own c.mine c.group h.group hj
  change Ground.adoptP (s.withCols []) #[notice p.S c.oracle]
    #[(c.tree.number, c.tree.src)] = some (#[c.mine], c.d1 p.S) at had
  change Ground.elsewhereP (c.d1 p.S) c.mine c.border.shared.st
    c.border.shared.omega = some (c.d2 p.S) at hel
  change Ground.joinP (c.d2 p.S) s.loc.own c.mine false = some (c.d3 p.S) at hjo
  simp only [notice, hs] at had
  simp [takeOver, h.place, h.tree, h.oracle, hp, hs, had, hel, hjo,
    named, need, bind, Except.bind, pure, Except.pure]

/-- A value-level bridge for arbitrary carried tensors, including partial cuts.
Every refusal condition of this block is accounted for. -/
theorem second_eq (p : P₁₄) (s : S₃) (c : Context s) (h : Lookups p s c)
    (hplan : (batchLinearConstraintsSecondPart (Cl := Unit) p).planOk = true)
    (hr : s.roots = 0) (ht : s.book.trees.size + 1 = s.loc.firstTree)
    (hp : c.tree.parts.size = 1) (hpsi : c.border.shared.psi.length = p.S.kCol)
    (hc : (checks p s c).all id = true) :
    (batchLinearConstraintsSecondPart (Cl := Unit) p).decide s [] [] = .ok (next p s c) := by
  simp only [checks, List.all_cons, List.all_nil, Bool.and_eq_true, and_true,
    id_eq, decide_eq_true_eq] at hc
  obtain ⟨hs, ha, he, hj, hg, hcut, hrow⟩ := hc
  have htake := takeOver_eq p s c h hp hs ha he hj
  have hdot := linDotRow_eq p.S c.border.g c.border.shared.psi c.mine
    (linLayOmega (c.d3 p.S).st.codes p.S) s.loc.w
    (linLayW (c.d3 p.S).st.codes p.S) hpsi hg hcut
  change linDotRow p.S c.border.g c.border.shared.psi c.mine
    (linLayOmega (c.d3 p.S).st.codes p.S) s.loc.w
    (linLayW (c.d3 p.S).st.codes p.S) = some (c.dot p.S) at hdot
  have hplain : plainArm p.S = true := by
    simp only [batchLinearConstraintsSecondPart, Bool.and_eq_true] at hplan
    exact hplan.2
  have hfirst : firstStepB s.roots s.loc.firstTree s.book = true := by
    simp [firstStepB, hr, ht]
  simp [batchLinearConstraintsSecondPart, h.border, hplain, hfirst, htake, hdot,
    Ground.addRowP, hrow, named, need, next, bind, Except.bind, pure, Except.pure]

/-- These are the scalar and both halves of every pair of the tensor actually
passed to `addLaid` for W, before the deterministic VectorLay transformation. -/
def TensorRep (p : P₁₄) (i : Inputs p.S.kCol (F P)) (psi : List E) : Prop :=
  i.low.toList.map toE = (Tensor.eq psi (negE oneE)).pairs.map (fun z => tw z.1) ∧
  i.psi.toList.map toE = (Tensor.eq psi (negE oneE)).pairs.map (fun z => tw z.2) ∧
  toE i.scalar = tw (Tensor.eq psi (negE oneE)).scalar

theorem tensorRep_of_spec (p : P₁₄) (i : Inputs p.S.kCol (F P)) (psi : List E)
    (hpsi : i.psi.toList.map toE = psi.map tw) (h : Spec p i) : TensorRep p i psi := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hl, hs0, hs1, hs2⟩
  have hv : i.low.map toE = i.psi.map (fun z => 1 - toE z) := by
    apply Vector.ext
    intro j hj
    simpa using hl ⟨j, hj⟩
  have hv' := congrArg Vector.toList hv
  simp only [Vector.toList_map] at hv'
  refine ⟨?_, ?_, ?_⟩
  · change i.low.toList.map toE = (psi.map fun x => (subE oneE x, x)).map (fun z => tw z.1)
    rw [hv']
    have hp := congrArg (List.map (fun z : Cb.Gl.E => 1 - z)) hpsi
    simpa [List.map_map, Function.comp_def, tw_sub_one] using hp
  · simpa [Tensor.eq, List.map_map] using hpsi
  · simp only [Tensor.eq, tw_neg_one]
    apply Code.Cubic.ext <;> simp [toE, hs0, hs1, hs2]

def Represents (p : P₁₄) (i : Inputs p.S.kCol (F P)) (s' : S₃) (psi : List E) : Prop :=
  i.omegaOut = (s'.loc.omega : F P) ∧ i.borderOut = bit s'.loc.border.isSome ∧
    TensorRep p i psi

theorem second_of_spec (p : P₁₄) (s : S₃) (c : Context s)
    (i : Inputs p.S.kCol (F P)) (b : Bindings p s c i) (h : Spec p i) :
    (batchLinearConstraintsSecondPart (Cl := Unit) p).planOk = true ∧
    (batchLinearConstraintsSecondPart (Cl := Unit) p).decide s [] [] = .ok (next p s c) ∧
    Represents p i (next p s c) c.border.shared.psi := by
  have tensor := tensorRep_of_spec p i c.border.shared.psi b.psi h
  rcases h with ⟨hplan, hr, ht, hp, ho, _, hb, hc, _⟩
  have plan := (K12Front.bit_eq_one _).mp hplan
  have roots : s.roots = 0 := K12Front.nat_eq_of_cast_eq b.roots_lt (by decide)
    (by simpa [b.roots] using hr)
  have trees : s.book.trees.size + 1 = s.loc.firstTree :=
    K12Front.nat_eq_of_cast_eq b.trees_lt b.firstTree_lt
      (by simpa [b.trees, b.firstTree] using ht)
  have parts : c.tree.parts.size = 1 := K12Front.nat_eq_of_cast_eq b.parts_lt (by decide)
    (by simpa [b.parts] using hp)
  have plen : c.border.shared.psi.length = p.S.kCol := by
    have hh := congrArg List.length b.psi
    simpa using hh.symm
  have allChecks := K12Front.bits_all i.checks b.checks hc
  refine ⟨plan, second_eq p s c b.toLookups plan roots trees parts plen allChecks,
    ?_, ?_, tensor⟩
  · simpa [next, Context.mine, b.oracleCount] using ho
  · simpa [next, bit, K12Front.bit] using hb

/-- The final circuit theorem targets upstream's named executable and its exact
state, rather than a replacement spec. Lookups and structural bindings remain open. -/
theorem second_of_circuit (p : P₁₄) (s : S₃) (c : Context s) :
    FormalAssertion.Soundness (F P) (main p) (Bindings p s c)
      (fun i =>
        (batchLinearConstraintsSecondPart (Cl := Unit) p).planOk = true ∧
        (batchLinearConstraintsSecondPart (Cl := Unit) p).decide s [] [] = .ok (next p s c) ∧
        Represents p i (next p s c) c.border.shared.psi) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hreq⟩ := soundness p offset env input_var input hi trivial hh
  exact ⟨second_of_spec p s c input hb hs, hreq⟩

theorem next_frame (p : P₁₄) (s : S₃) (c : Context s) :
    (next p s c).loc.border = none ∧ (next p s c).loc.omega = c.mine ∧
    (next p s c).loc.w = s.loc.w ∧ (next p s c).loc.own = s.loc.own ∧
    (next p s c).loc.mask = s.loc.mask ∧ (next p s c).loc.firstTree = s.loc.firstTree ∧
    (next p s c).roots = s.roots := by
  simp [next, Context.d3, Context.d2, Context.d1, Context.d0, joined, sampled, adopted,
    S₃.withCols]

theorem second_refuses_without_border (p : P₁₄) (s : S₃) (h : s.loc.border = none) :
    (batchLinearConstraintsSecondPart (Cl := Unit) p).decide s [] [] =
      .error "the two ends are at hand" := by
  simp [batchLinearConstraintsSecondPart, h, named, bind, Except.bind]

theorem second_cannot_repeat (p : P₁₄) (s : S₃) (c : Context s) :
    (batchLinearConstraintsSecondPart (Cl := Unit) p).decide (next p s c) [] [] =
      .error "the two ends are at hand" :=
  second_refuses_without_border p (next p s c) rfl

theorem roundless (p : P₁₄) :
    (batchLinearConstraintsSecondPart (Cl := Unit) p).rounds = [] ∧
    (batchLinearConstraintsSecondPart (Cl := Unit) p).oracles = [] ∧
    (batchLinearConstraintsSecondPart (Cl := Unit) p).before = [] ∧
    (batchLinearConstraintsSecondPart (Cl := Unit) p).claims = [] ∧
    (batchLinearConstraintsSecondPart (Cl := Unit) p).after = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end FlashVerify.Lane.Prox.K14Second
