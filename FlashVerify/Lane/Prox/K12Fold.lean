import FlashVerify.Lane.Prox.K12FoldRound
import FlashVerify.Lane.Prox.K12Base

/-!
# K12-4: epsilon and the complete fold stretch

The arithmetic assertion checks a trace of `k + 1` claims, starting with epsilon and
then applying K12-3 exactly `k` times. Every link is constrained; `k` is generic.
The interpreter bridge targets `H2K.foldE`, then the deployed guarded `foldJ`.
Ground/record guards and transcript bindings are explicit hypotheses, not circuit facts.
-/

namespace FlashVerify.Lane.Prox.K12Fold

open FlashVerify.E3
open FlashVerify.Round
open VerifiableInference.Desc
open OnBytes (E)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure Step (F : Type) where
  claim : Ext F
  c0 : Ext F
  c2 : Ext F
  g : Ext F
  next : Ext F
deriving ProvableStruct

def stepMain (i : Var Step (F P)) : Circuit (F P) Unit := do
  let o ← K12FoldRound.circuit ⟨i.claim, i.c0, i.c2, i.g⟩
  i.next.c0 === o.c0
  i.next.c1 === o.c1
  i.next.c2 === o.c2

instance stepElaborated : ElaboratedCircuit (F P) Step unit stepMain := by
  elaborate_circuit

def StepOK (i : Step (F P)) : Prop :=
  K12FoldRound.Spec ⟨i.claim, i.c0, i.c2, i.g⟩ i.next

theorem step_soundness :
    FormalAssertion.Soundness (F P) stepMain (fun _ => True) StepOK := by
  circuit_proof_start [stepMain, K12FoldRound.circuit]
  obtain ⟨hs, h0, h1, h2⟩ := h_holds
  simpa only [StepOK, h0, h1, h2] using hs

theorem step_completeness :
    FormalAssertion.Completeness (F P) stepMain (fun _ => True) StepOK := by
  circuit_proof_start [stepMain, K12FoldRound.circuit]
  have he := h_spec.trans h_env.symm
  exact ⟨congrArg Code.Cubic.c0 he, congrArg Code.Cubic.c1 he,
    congrArg Code.Cubic.c2 he⟩

def step : FormalAssertion (F P) Step where
  main := stepMain
  Spec := StepOK
  soundness := step_soundness
  completeness := step_completeness

/-- Intermediate claims are supplied trace cells, and every consecutive pair is checked. -/
structure InputsRaw (k s : Nat) (F : Type) where
  sum : Ext F
  eps : Ext F
  target : Ext F
  c0 : Vector (Ext F) k
  c2 : Vector (Ext F) k
  g : Vector (Ext F) k
  claims : Vector (Ext F) s
deriving ProvableStruct

abbrev Inputs (k : Nat) := InputsRaw k (k + 1)

def main (k : Nat) (i : Var (Inputs k) (F P)) : Circuit (F P) Unit := do
  K12Base.row ⟨i.sum, i.eps, i.target, i.claims[0]⟩
  Circuit.forEach (Vector.ofFn fun j : Fin k =>
    (⟨i.claims[j.val], i.c0[j], i.c2[j], i.g[j], i.claims[j.val + 1]⟩ : Var Step (F P)))
    fun r => step r

instance elaborated (k : Nat) : ElaboratedCircuit (F P) (Inputs k) unit (main k) := by
  elaborate_circuit

def Spec {k : Nat} (i : Inputs k (F P)) : Prop :=
  toE i.claims[0] = toE i.sum + toE i.eps * toE i.target ∧
  ∀ j : Fin k, StepOK ⟨i.claims[j.val], i.c0[j], i.c2[j], i.g[j], i.claims[j.val + 1]⟩

theorem soundness (k : Nat) :
    FormalAssertion.Soundness (F P) (main k) (fun _ => True) Spec := by
  circuit_proof_start [main, K12Base.row, step]
  obtain ⟨hsum, heps, htarget, hc0, hc2, hg, hclaims⟩ := h_input
  obtain ⟨hfirst, hsteps⟩ := h_holds
  refine ⟨?_, ?_⟩
  · simpa only [K12Base.RowOK, circuit_norm, explicit_provable_type,
      K12Base.eval_ext_at env _ _ hclaims 0 (by omega)] using hfirst
  · intro j
    have h := hsteps j
    simpa only [Vector.getElem_ofFn, StepOK, circuit_norm, explicit_provable_type,
      ← K12Base.eval_ext_at env _ _ hc0 j.val j.isLt,
      ← K12Base.eval_ext_at env _ _ hc2 j.val j.isLt,
      ← K12Base.eval_ext_at env _ _ hg j.val j.isLt,
      ← K12Base.eval_ext_at env _ _ hclaims j.val (by omega),
      ← K12Base.eval_ext_at env _ _ hclaims (j.val + 1) (by omega)] using h

theorem completeness (k : Nat) :
    FormalAssertion.Completeness (F P) (main k) (fun _ => True) Spec := by
  circuit_proof_start [main, K12Base.row, step]
  obtain ⟨hsum, heps, htarget, hc0, hc2, hg, hclaims⟩ := h_input
  obtain ⟨hfirst, hsteps⟩ := h_spec
  refine ⟨?_, ?_⟩
  · simpa only [K12Base.RowOK, circuit_norm, explicit_provable_type,
      K12Base.eval_ext_at env.toEnvironment _ _ hclaims 0 (by omega)] using hfirst
  · intro j
    have h := hsteps j
    simpa only [Vector.getElem_ofFn, StepOK, circuit_norm, explicit_provable_type,
      ← K12Base.eval_ext_at env.toEnvironment _ _ hc0 j.val j.isLt,
      ← K12Base.eval_ext_at env.toEnvironment _ _ hc2 j.val j.isLt,
      ← K12Base.eval_ext_at env.toEnvironment _ _ hg j.val j.isLt,
      ← K12Base.eval_ext_at env.toEnvironment _ _ hclaims j.val (by omega),
      ← K12Base.eval_ext_at env.toEnvironment _ _ hclaims (j.val + 1) (by omega)] using h

def circuit (k : Nat) : FormalAssertion (F P) (Inputs k) where
  main := main k
  Spec := Spec
  soundness := soundness k
  completeness := completeness k

/-- Induction over the actual interpreter, including the empty stretch. `cells` is
only a proof-side trace projection; no function-valued state is stored in the circuit. -/
theorem rounds_of_steps (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    (cells : Nat → Ext (F P)) (draws : Nat → E)
    (hlen : rs.length = es.length)
    (hsteps : ∀ j (hj : j < es.length), ∃ c0 c2,
      First.Close.heard "FOLD round" 2 es[j] rs[j] = .ok ([c0, c2], draws j) ∧
      toE (cells (j + 1)) = tw (OnBytes.foldClaimRound
        (K12FoldRound.word (cells j)) c0 c2 (draws j)))
    (claim : E) (hclaim : toE (cells 0) = tw claim) :
    ∃ out, First.Close.rounds es rs claim =
      .ok (List.ofFn (fun j : Fin es.length => draws j), out) ∧
      toE (cells es.length) = tw out := by
  induction es generalizing rs cells draws claim with
  | nil =>
    have hr : rs = [] := by simpa using hlen
    subst rs
    exact ⟨claim, rfl, hclaim⟩
  | cons e es ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      obtain ⟨c0, c2, heard, hnext⟩ := hsteps 0 (by simp)
      change First.Close.heard "FOLD round" 2 e r = .ok ([c0, c2], draws 0) at heard
      have hn : toE (cells (0 + 1)) = tw (OnBytes.foldClaimRound claim c0 c2 (draws 0)) := by
        simpa only [K12FoldRound.tw_foldClaimRound, K12FoldRound.tw_word, hclaim] using hnext
      obtain ⟨out, hout, hlast⟩ := ih rs (fun j => cells (j + 1))
        (fun j => draws (j + 1)) (by simpa using hlen)
        (fun j hj => by simpa [Nat.add_assoc] using hsteps (j + 1) (by simpa using hj))
        (OnBytes.foldClaimRound claim c0 c2 (draws 0)) hn
      refine ⟨out, ?_, hlast⟩
      simp only [First.Close.rounds, heard, bind, Except.bind, hout, pure, Except.pure,
        List.length_cons, List.ofFn_succ]
      rfl

/-- The decoded round words bind to cells by field value, not by a canonical-word assumption. -/
structure RoundBindings {k : Nat} (i : Inputs k (F P))
    (es : List Fmt.Entry) (rs : List Fmt.RoundView) (draws : Nat → E) : Prop where
  entries : es.length = k
  rounds : rs.length = k
  values : ∀ j : Fin k, ∃ c0 c2,
    First.Close.heard "FOLD round" 2 es[j.val] rs[j.val] = .ok ([c0, c2], draws j) ∧
    toE i.c0[j] = tw c0 ∧ toE i.c2[j] = tw c2 ∧ toE i.g[j] = tw (draws j)

theorem rounds_of_spec {k : Nat} (i : Inputs k (F P)) (h : Spec i)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView) (draws : Nat → E)
    (hb : RoundBindings i es rs draws) (claim : E) (hc : toE i.claims[0] = tw claim) :
    ∃ out, First.Close.rounds es rs claim =
      .ok (List.ofFn (fun j : Fin k => draws j), out) ∧ toE i.claims[k] = tw out := by
  have hentries := hb.entries
  have hrounds := hb.rounds
  let cells (j : Nat) := i.claims.toList.getD j ⟨0, 0, 0⟩
  have hs (j : Nat) (hj : j ≤ k) : cells j = i.claims[j] := by simp [cells, hj]
  have hsteps : ∀ j (hj : j < es.length), ∃ c0 c2,
      First.Close.heard "FOLD round" 2 es[j] rs[j] = .ok ([c0, c2], draws j) ∧
      toE (cells (j + 1)) = tw (OnBytes.foldClaimRound
        (K12FoldRound.word (cells j)) c0 c2 (draws j)) := by
    intro j hj
    have hk : j < k := by omega
    obtain ⟨c0, c2, he, h0, h2, hg⟩ := hb.values ⟨j, hk⟩
    refine ⟨c0, c2, he, ?_⟩
    rw [hs j (by omega), hs (j + 1) (by omega)]
    exact K12FoldRound.spec_tie _ _ _ _ _ _ (h.2 ⟨j, hk⟩)
      (K12FoldRound.tw_word _).symm h0 h2 hg
  obtain ⟨out, hout, ht⟩ := rounds_of_steps es rs cells draws
    (hb.rounds.trans hb.entries.symm) hsteps claim (by simpa [hs] using hc)
  refine ⟨out, ?_, ?_⟩
  · simpa only [hb.entries] using hout
  · simpa only [hb.entries, hs k (by omega)] using ht

/-- The two actual mask-arrival branches. The `none` branch retains the named receive
clauses, the exact received ids and the updated tree book/root count. -/
def MaskReady (firstTree : Nat) (d : _root_.Desc.Plain.DState Unit)
    (shape : OnBytes.FoldShape) (mask : Option Nat) (id : Nat)
    (d1 : _root_.Desc.Plain.DState Unit) : Prop :=
  match mask with
  | some n => id = n ∧ d1 = d
  | none => First.Close.named (Ground.recvL d.st d.book #[OnBytes.foldMaskNotice shape]) = .ok () ∧
    ∃ ids, Ground.recvP firstTree d #[OnBytes.foldMaskNotice shape] = some (ids, d1) ∧
      ids[0]? = some id

theorem maskReady_run (firstTree : Nat) (d : _root_.Desc.Plain.DState Unit)
    (shape : OnBytes.FoldShape) (mask : Option Nat) (id : Nat)
    (d1 : _root_.Desc.Plain.DState Unit) (h : MaskReady firstTree d shape mask id d1) :
    (match mask with
      | some id => pure (id, d)
      | none => do
        First.Close.named (Ground.recvL d.st d.book #[OnBytes.foldMaskNotice shape])
        let (ids, d') ← First.Close.got "K10.entered"
          (Ground.recvP firstTree d #[OnBytes.foldMaskNotice shape])
        pure (← First.Close.got "K10.entered" ids[0]?, d')) =
      (Except.ok (id, d1) : Except String (Nat × _root_.Desc.Plain.DState Unit)) := by
  cases mask with
  | some n => rcases h with ⟨rfl, rfl⟩; rfl
  | none =>
    obtain ⟨hn, ids, hr, hi⟩ := h
    simp only [hn, hr, hi, First.Close.got, bind, Except.bind, pure, Except.pure]

/-- State-only obligations of `foldD`. These are open invariants/ground gadgets,
not assumptions about the epsilon or fold arithmetic. -/
structure Guards (firstTree : Nat) (d : _root_.Desc.Plain.DState Unit)
    (shape : OnBytes.FoldShape) (row : OnBytes.GroupRow) (mask : Option Nat) (id : Nat)
    (d1 d2 : _root_.Desc.Plain.DState Unit) : Prop where
  shapeFits : Own.foldShapeFits d.st shape = true
  arrival : MaskReady firstTree d shape mask id d1
  maskFits : Own.foldMaskFits d1.st shape id = true
  spendClauses : First.Close.named (Ground.spendAsMaskL d1.st id) = .ok ()
  spend : Ground.spendAsMaskP d1 id = some d2
  rowFits : Own.foldRowFits d2.st shape row = true

theorem tw_maddE (a s x : E) : tw (OnBytes.maddE a s x) = tw a + tw s * tw x := by
  unfold tw
  rw [OnBytes.maddE_triple, OnBytes.Slice.toE_addE, OnBytes.Slice.toE_mulE]

/-- Epsilon's declared shape, including the actual number of roots received. -/
def EpsilonEntryFits (roots : Nat) (e : Fmt.Entry) : Prop :=
  e.name = "FOLD epsilon" ∧ e.count = 1 ∧ e.msg = 24 + 32 * roots ∧ e.roots = roots ∧
    e.answers = 0 ∧ e.drawE = 1 ∧ e.drawNZ = 0 ∧ e.poss = 0 ∧ e.trits = 0

theorem epsilon_heard_of_shape (roots : Nat) (e : Fmt.Entry) (r : Fmt.RoundView)
    (sum eps : Fmt.Ext) (he : EpsilonEntryFits roots e)
    (hv : r.vals = [.e sum]) (hg : r.drawn.elems = [eps])
    (hp : r.drawn.poss = []) (ht : r.drawn.trits = []) :
    First.Close.heard "FOLD epsilon" 1 e r roots =
      .ok ([E.ofTriple sum], E.ofTriple eps) := by
  rcases he with ⟨hn, hc, hm, hr, ha, hd, hz, hposs, htrits⟩
  simp [First.Close.heard, First.Close.need, First.Close.got, hn, hc, hm, hr, ha, hd, hz,
    hposs, htrits, hv, hg, hp, ht, bind, Except.bind, pure, Except.pure]

/-- Circuit spec implies the actual `foldD`, with all challenges and the complete
`foldOutput` recipe retained, for either mask-arrival branch and also `k = 0`. -/
theorem foldD_of_spec (firstTree : Nat) (d : _root_.Desc.Plain.DState Unit)
    (shape : OnBytes.FoldShape) (row : OnBytes.GroupRow) (mask : Option Nat) (id : Nat)
    (d1 d2 : _root_.Desc.Plain.DState Unit) (hg : Guards firstTree d shape row mask id d1 d2)
    (eE : Fmt.Entry) (eR : List Fmt.Entry) (rE : Fmt.RoundView) (rR : List Fmt.RoundView)
    (hnorows : (eE :: eR).all (·.rows == 0) = true)
    (sum eps : E) (draws : Nat → E)
    (heard : First.Close.heard "FOLD epsilon" 1 eE rE (d1.roots - d.roots) = .ok ([sum], eps))
    (i : Inputs shape.layout.k (F P)) (h : Spec i)
    (hb : RoundBindings i eR rR draws)
    (hs : toE i.sum = tw sum) (he : toE i.eps = tw eps) (ht : toE i.target = tw row.target) :
    ∃ claim, First.Close.foldD firstTree d shape row mask (eE :: eR) (rE :: rR) =
      .ok (OnBytes.foldOutput d2.st shape row id eps
        (List.ofFn (fun j : Fin shape.layout.k => draws j)) claim, d2) ∧
      toE i.claims[shape.layout.k] = tw claim := by
  have hinit : toE i.claims[0] = tw (OnBytes.maddE sum eps row.target) := by
    simpa only [tw_maddE, hs, he, ht] using h.1
  obtain ⟨claim, hr, hc⟩ := rounds_of_spec i h eR rR draws hb _ hinit
  refine ⟨claim, ?_, hc⟩
  rcases hg with ⟨hshape, harrival, hmask, hspendClauses, hspend, hrow⟩
  cases mask with
  | some n =>
    rcases harrival with ⟨rfl, rfl⟩
    simp only [First.Close.foldD, hb.entries, hb.rounds, beq_self_eq_true, Bool.and_true,
      hnorows, hshape, First.Close.need, ite_true, bind, Except.bind,
      hmask, hspendClauses, hspend, First.Close.got, heard, hrow, hr, pure, Except.pure]
  | none =>
    obtain ⟨hrecvClauses, ids, hrecv, hid⟩ := harrival
    simp only [First.Close.foldD, hb.entries, hb.rounds, beq_self_eq_true, Bool.and_true,
      hnorows, hshape, First.Close.need, ite_true, bind, Except.bind,
      hrecvClauses, hrecv, hid, hmask, hspendClauses, hspend, First.Close.got,
      heard, hrow, hr, pure, Except.pure]

/-- The exact state effect of consuming this prefix; later entries/rounds survive. -/
def afterFold (s : H2K.PS) (d2 : _root_.Desc.Plain.DState Unit) (n : Nat) : H2K.PS :=
  { s with
    d := d2
    entries := s.entries.drop n
    rounds := s.rounds.drop n
    last := (s.entries.take n).getLast?
    asked := false }

theorem foldE_of_foldD (shape : OnBytes.FoldShape) (row : OnBytes.GroupRow)
    (mask : Option Nat) (s : H2K.PS) (rows : OnBytes.SingleRows)
    (d2 : _root_.Desc.Plain.DState Unit)
    (howed : s.owed.isNone = true)
    (he : 1 + shape.layout.k ≤ s.entries.length) (hr : 1 + shape.layout.k ≤ s.rounds.length)
    (hd : First.Close.foldD s.p.firstTree s.d shape row mask
      (s.entries.take (1 + shape.layout.k)) (s.rounds.take (1 + shape.layout.k)) = .ok (rows, d2)) :
    H2K.foldE shape row mask s = .ok (rows, afterFold s d2 (1 + shape.layout.k)) := by
  simp [H2K.foldE, H2K.need, howed, he, hr, hd, afterFold, bind, Except.bind,
    pure, Except.pure, Except.mapError]

/-- The requested refinement to `foldE`, not to `plainParts` or a replacement interpreter. -/
theorem foldE_of_spec (shape : OnBytes.FoldShape) (row : OnBytes.GroupRow)
    (mask : Option Nat) (s : H2K.PS) (id : Nat) (d1 d2 : _root_.Desc.Plain.DState Unit)
    (hg : Guards s.p.firstTree s.d shape row mask id d1 d2)
    (eE : Fmt.Entry) (eR : List Fmt.Entry) (rE : Fmt.RoundView) (rR : List Fmt.RoundView)
    (he : s.entries.take (1 + shape.layout.k) = eE :: eR)
    (hr : s.rounds.take (1 + shape.layout.k) = rE :: rR)
    (howed : s.owed.isNone = true) (hnorows : (eE :: eR).all (·.rows == 0) = true)
    (sum eps : E) (draws : Nat → E)
    (heard : First.Close.heard "FOLD epsilon" 1 eE rE (d1.roots - s.d.roots) = .ok ([sum], eps))
    (i : Inputs shape.layout.k (F P)) (h : Spec i) (hb : RoundBindings i eR rR draws)
    (hs : toE i.sum = tw sum) (heps : toE i.eps = tw eps) (ht : toE i.target = tw row.target) :
    ∃ claim, H2K.foldE shape row mask s =
      .ok (OnBytes.foldOutput d2.st shape row id eps
        (List.ofFn (fun j : Fin shape.layout.k => draws j)) claim,
        afterFold s d2 (1 + shape.layout.k)) ∧ toE i.claims[shape.layout.k] = tw claim := by
  obtain ⟨claim, hd, hc⟩ := foldD_of_spec s.p.firstTree s.d shape row mask id d1 d2 hg
    eE eR rE rR hnorows sum eps draws heard i h hb hs heps ht
  have hle : 1 + shape.layout.k ≤ s.entries.length := by
    have hlen := congrArg List.length he
    simp only [List.length_take, List.length_cons, hb.entries] at hlen
    omega
  have hlr : 1 + shape.layout.k ≤ s.rounds.length := by
    have hlen := congrArg List.length hr
    simp only [List.length_take, List.length_cons, hb.rounds] at hlen
    omega
  exact ⟨claim, foldE_of_foldD shape row mask s _ d2 howed hle hlr (by simpa [he, hr] using hd), hc⟩

/-- Non-arithmetic context of one prefix. None of these fields asserts `foldD` or
`foldE` success. Ground effects are supplied by their named executable interfaces. -/
structure Context (shape : OnBytes.FoldShape) (row : OnBytes.GroupRow)
    (mask : Option Nat) (s : H2K.PS) where
  id : Nat
  d1 : _root_.Desc.Plain.DState Unit
  d2 : _root_.Desc.Plain.DState Unit
  guards : Guards s.p.firstTree s.d shape row mask id d1 d2
  eE : Fmt.Entry
  eR : List Fmt.Entry
  rE : Fmt.RoundView
  rR : List Fmt.RoundView
  entries : s.entries.take (1 + shape.layout.k) = eE :: eR
  rounds : s.rounds.take (1 + shape.layout.k) = rE :: rR
  owed : s.owed.isNone = true
  noRows : (eE :: eR).all (·.rows == 0) = true
  sum : E
  eps : E
  draws : Nat → E
  heard : First.Close.heard "FOLD epsilon" 1 eE rE (d1.roots - s.d.roots) = .ok ([sum], eps)

def Bindings {shape : OnBytes.FoldShape} {row : OnBytes.GroupRow}
    {mask : Option Nat} {s : H2K.PS} (c : Context shape row mask s)
    (i : Inputs shape.layout.k (F P)) : Prop :=
  RoundBindings i c.eR c.rR c.draws ∧ toE i.sum = tw c.sum ∧
    toE i.eps = tw c.eps ∧ toE i.target = tw row.target

def resultRows {shape : OnBytes.FoldShape} {row : OnBytes.GroupRow}
    {mask : Option Nat} {s : H2K.PS} (c : Context shape row mask s) (claim : E) : OnBytes.SingleRows :=
  OnBytes.foldOutput c.d2.st shape row c.id c.eps
    (List.ofFn (fun j : Fin shape.layout.k => c.draws j)) claim

theorem foldE_of_circuit (shape : OnBytes.FoldShape) (row : OnBytes.GroupRow)
    (mask : Option Nat) (s : H2K.PS) (c : Context shape row mask s) :
    FormalAssertion.Soundness (F P) (main shape.layout.k) (Bindings c)
      (fun i => ∃ claim, H2K.foldE shape row mask s =
        .ok (resultRows c claim, afterFold s c.d2 (1 + shape.layout.k)) ∧
        toE i.claims[shape.layout.k] = tw claim) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hrest⟩ := soundness shape.layout.k offset env input_var input hi trivial hh
  exact ⟨foldE_of_spec shape row mask s c.id c.d1 c.d2 c.guards c.eE c.eR c.rE c.rR
    c.entries c.rounds c.owed c.noRows c.sum c.eps c.draws c.heard input hs
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2, hrest⟩

/-- Final record written by `back`; group `t.g` and the incoming mask are preserved. -/
def afterJoin (t : K12.T12) (d3 : _root_.Desc.Plain.DState Unit)
    (rows : OnBytes.SingleRows) (group : Nat) : K12.T12 :=
  { t with
    st := d3.st
    book := d3.book
    roots := d3.roots
    pass := .single rows group }

theorem foldJ_of_foldE (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : K12.T12) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout)
    (stage : OnBytes.Params.IoppStage) (next : Nat × Nat)
    (hpass : t.pass = .claim row L) (hstage : K12.stageAt p j cur = some stage)
    (hnext : p.idx[j + 1]? = some next)
    (rows : OnBytes.SingleRows) (s1 : H2K.PS)
    (hfold : H2K.foldE (OnBytes.ioppFoldShape stage L) row t.mask
      (K12.lay p cut none t rs gs) = .ok (rows, s1))
    (group : Nat) (d3 : _root_.Desc.Plain.DState Unit)
    (hnew : Ground.newGroupP s1.d next.1 next.2 = some (group, d3))
    (he : s1.entries = []) (hr : s1.rounds = []) (ho : d3.opened = []) :
    (K12.foldJ p j cur cut).decide t rs gs = .ok (afterJoin t d3 rows group) := by
  simp [K12.foldJ, hpass, hstage, hnext, hfold, H2K.newGroupE, H2K.opt, hnew,
    K12.back, he, hr, ho, need, afterJoin, bind, Except.bind, pure, Except.pure,
    Except.map]

/-- The real guarded record, with both its plan test and its range wrapper retained. -/
theorem guarded_fold_of_foldE (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : K12.T12) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout)
    (stage : OnBytes.Params.IoppStage) (next : Nat × Nat)
    (hpass : t.pass = .claim row L) (hstage : K12.stageAt p j cur = some stage)
    (hnext : p.idx[j + 1]? = some next)
    (rows : OnBytes.SingleRows) (s1 : H2K.PS)
    (hfold : H2K.foldE (OnBytes.ioppFoldShape stage L) row t.mask
      (K12.lay p cut none t rs gs) = .ok (rows, s1))
    (group : Nat) (d3 : _root_.Desc.Plain.DState Unit)
    (hnew : Ground.newGroupP s1.d next.1 next.2 = some (group, d3))
    (he : s1.entries = []) (hr : s1.rounds = []) (ho : d3.opened = [])
    (hn : K12.noStored cut = true) (hl : cut.all (fun d => decide (d.entry.logN ≤ 32)) = true)
    (hz : K12.inRange cut rs = true) :
    (K12.guardedProximityTestParts.fold p j cur cut).planOk = true ∧
    (K12.guardedProximityTestParts.fold p j cur cut).decide t rs gs =
      .ok (afterJoin t d3 rows group) := by
  have h := foldJ_of_foldE p j cur cut t rs gs row L stage next hpass hstage hnext
    rows s1 hfold group d3 hnew he hr ho
  constructor
  · change (K12.noStored cut && cut.all (fun d => decide (d.entry.logN ≤ 32))) = true
    simp only [hn, hl, Bool.and_true]
  · change (do
      need "(z): a drawn position is out of its round's range" (K12.inRange cut rs)
      (K12.foldJ p j cur cut).decide t rs gs) = _
    simp only [need, hz, ite_true, bind, Except.bind, h]

theorem guarded_fold_of_circuit (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : K12.T12) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout)
    (stage : OnBytes.Params.IoppStage) (next : Nat × Nat)
    (hpass : t.pass = .claim row L) (hstage : K12.stageAt p j cur = some stage)
    (hnext : p.idx[j + 1]? = some next)
    (c : Context (OnBytes.ioppFoldShape stage L) row t.mask (K12.lay p cut none t rs gs))
    (group : Nat) (d3 : _root_.Desc.Plain.DState Unit)
    (hnew : Ground.newGroupP c.d2 next.1 next.2 = some (group, d3))
    (he : (cut.map (·.entry)).drop (1 + stage.k) = [])
    (hr : rs.drop (1 + stage.k) = []) (ho : d3.opened = [])
    (hn : K12.noStored cut = true) (hl : cut.all (fun d => decide (d.entry.logN ≤ 32)) = true)
    (hz : K12.inRange cut rs = true) :
    FormalAssertion.Soundness (F P) (main stage.k) (Bindings c)
      (fun i => (K12.guardedProximityTestParts.fold p j cur cut).planOk = true ∧
        ∃ claim, (K12.guardedProximityTestParts.fold p j cur cut).decide t rs gs =
          .ok (afterJoin t d3 (resultRows c claim) group) ∧ toE i.claims[stage.k] = tw claim) := by
  intro offset env input_var input hi hb hh
  obtain ⟨⟨claim, hf, hc⟩, hrest⟩ := foldE_of_circuit (OnBytes.ioppFoldShape stage L)
    row t.mask (K12.lay p cut none t rs gs) c offset env input_var input hi hb hh
  obtain ⟨hp, hd⟩ := guarded_fold_of_foldE p j cur cut t rs gs row L stage next
    hpass hstage hnext (resultRows c claim) _ hf group d3 hnew he hr ho hn hl hz
  exact ⟨⟨hp, claim, hd, hc⟩, hrest⟩

#print axioms step_soundness
#print axioms step_completeness
#print axioms soundness
#print axioms completeness
#print axioms rounds_of_steps
#print axioms rounds_of_spec
#print axioms maskReady_run
#print axioms tw_maddE
#print axioms epsilon_heard_of_shape
#print axioms foldD_of_spec
#print axioms foldE_of_foldD
#print axioms foldE_of_spec
#print axioms foldE_of_circuit
#print axioms foldJ_of_foldE
#print axioms guarded_fold_of_foldE
#print axioms guarded_fold_of_circuit

end FlashVerify.Lane.Prox.K12Fold
