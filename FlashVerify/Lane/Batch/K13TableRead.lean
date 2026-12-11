import FlashVerify.Lane.Batch.K13Core
import FlashVerify.Lane.Batch.K13Tables
import FlashVerify.Lane.Batch.K13Alloc

/-!
# K13 G2 consumers and ordered arithmetic chains

Every consumer below makes an actual multiplicity-one channel pull. Its
specification is the producer's guarantee. The ordering/equality premises
of the chains are wiring duties, not independent arithmetic assumptions.
`pile_read` binds the decoded pile to the same carried cut. Transcript
reader wiring and the enclosing closed ensemble remain integration duties.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13TableRead

open FlashVerify.Contract (HashCollision)
open FlashVerify.Pilot FlashVerify.E3
open K13Tables K13Batt
open Air.Flat
open VerifiableInference.Desc

section Pull
variable {I O : TypeMap} [ProvableType I] [ProvableType O]

def pullMain (name : String) (f : FormalCircuit (F P) I O)
    (x : Var (ProvablePair I O) (F P)) : Circuit (F P) (Var O (F P)) := do
  (channel name f).pull x
  return x.2

instance pullElaborated (name : String) (f : FormalCircuit (F P) I O) :
    ElaboratedCircuit (F P) (ProvablePair I O) O (pullMain name f) := by elaborate_circuit

def pull (name : String) (f : FormalCircuit (F P) I O) :
    GeneralFormalCircuit (F P) (ProvablePair I O) O where
  main := pullMain name f
  elaborated := pullElaborated name f
  Spec x o _ := f.Spec x.1 o
  ProverAssumptions x _ _ := f.Spec x.1 x.2
  ProverSpec x o _ := f.Spec x.1 o
  soundness := by
    circuit_proof_start [pullMain, channel]
    have ho := congrArg Prod.snd h_input
    dsimp only [Prod.snd] at ho
    rw [ho]
    exact h_holds
  completeness := by
    circuit_proof_start [pullMain, channel]
    refine ⟨h_assumptions, ?_⟩
    have ho := congrArg Prod.snd h_input
    dsimp only [Prod.snd] at ho
    rw [ho]
    exact h_assumptions

theorem pull_length (name : String) (f : FormalCircuit (F P) I O)
    (x : Var (ProvablePair I O) (F P)) (i : Nat) : (pullMain name f x).localLength i = 0 := rfl

end Pull

/-! ## The same typed pile, read from the represented source state -/

theorem pile_read {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {x : (K13Core.proof lay shape).Cells (F P)} {s : First.S}
    (hr : (K13Core.proof lay shape).Rel x s) {w : List (F P)} {n : Nat}
    (hw : x.2.Holds w n) {qs : List K13Pile.Recipe}
    (hd : K13Pile.recipeC.decL n w = some (qs, [])) :
    s.out.pending = qs.map (K13Pile.interpRow lay shape) ∨ HashCollision := by
  rcases K13Core.recipes_read _ _ _ _ hr hw with ⟨qs', hd', hp⟩ | hc
  · rw [hd] at hd'
    cases Option.some.inj hd'
    exact Or.inl hp
  · exact Or.inr hc

section Pile
variable (k : Nat) [NeZero k]

/-- Chained multiplicity-one G2 messages fix every power and target sum. -/
theorem pile_chain (ins : Nat → RowIn k (F P)) (outs : Nat → RowOut (F P))
    (chi acc : Nat → Ext (F P)) (sigma : Cb.Gl.E) (t : Nat → Cb.Gl.E) (n : Nat)
    (d : ProverData (F P))
    (hread : ∀ j < n, (pull "k13.pile-row" (RowStep k)).Spec (ins j, outs j) (outs j) d)
    (hchi : ∀ j < n, toE (ins j).chi = toE (chi j) ∧ toE (outs j).chi = toE (chi (j + 1)))
    (hacc : ∀ j < n, toE (ins j).acc = toE (acc j) ∧ toE (outs j).acc = toE (acc (j + 1)))
    (hx : ∀ j < n, toE (ins j).x = sigma) (ht : ∀ j < n, toE (ins j).t = t j)
    (h0 : toE (chi 0) = 1) (a0 : toE (acc 0) = 0) :
    ∀ j ≤ n, toE (chi j) = sigma ^ j ∧
      toE (acc j) = ∑ i ∈ Finset.range j, sigma ^ i * t i := by
  apply rows_chain sigma t (fun j => toE (chi j)) (fun j => toE (acc j)) n h0 a0
  intro j hj
  have hs : rowSpec k (ins j) (outs j) := hread j hj
  obtain ⟨hc, ha, _⟩ := hs
  obtain ⟨hc0, hc1⟩ := hchi j hj
  obtain ⟨ha0, ha1⟩ := hacc j hj
  exact ⟨by rw [← hc1, hc, hc0, hx j hj], by rw [← ha1, ha, ha0, hc0, ht j hj]⟩

theorem pile_maps (ins : Nat → RowIn k (F P)) (outs : Nat → RowOut (F P))
    (d : ProverData (F P)) (n : Nat)
    (hread : ∀ j < n, (pull "k13.pile-row" (RowStep k)).Spec (ins j, outs j) (outs j) d) :
    ∀ j < n, toE (outs j).m = toE (ins j).eps *
      (toE (ins j).chi * eqOf k (ins j).psi (ins j).point) := by
  intro j hj
  exact (hread j hj).2.2

/-- The arithmetic target is the claim target of the pile behind the same
cut, rather than that of a separately chosen list. -/
theorem authenticated_target {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {cut : (K13Core.proof lay shape).Cells (F P)} {s : First.S}
    (hr : (K13Core.proof lay shape).Rel cut s) {w : List (F P)} {n : Nat}
    (hw : cut.2.Holds w n) {qs : List K13Pile.Recipe}
    (hd : K13Pile.recipeC.decL n w = some (qs, [])) (sigma : OnBytes.E)
    (ins : Nat → RowIn k (F P)) (outs : Nat → RowOut (F P))
    (chi acc : Nat → Ext (F P)) (data : ProverData (F P))
    (hread : ∀ j < qs.length,
      (pull "k13.pile-row" (RowStep k)).Spec (ins j, outs j) (outs j) data)
    (hchi : ∀ j < qs.length,
      toE (ins j).chi = toE (chi j) ∧ toE (outs j).chi = toE (chi (j + 1)))
    (hacc : ∀ j < qs.length,
      toE (ins j).acc = toE (acc j) ∧ toE (outs j).acc = toE (acc (j + 1)))
    (hx : ∀ j < qs.length, toE (ins j).x = FlashVerify.Round.tw sigma)
    (ht : ∀ j < qs.length, toE (ins j).t = FlashVerify.Round.tw
      ((qs.map (K13Pile.interpRow lay shape)).getD j default).target)
    (h0 : toE (chi 0) = 1) (a0 : toE (acc 0) = 0) :
    toE (acc qs.length) = FlashVerify.Round.tw (OnBytes.Batt.claimOf s.out.pending sigma).target ∨
      HashCollision := by
  rcases pile_read hr hw hd with hp | hc
  · have hf := pile_chain k ins outs chi acc (FlashVerify.Round.tw sigma)
      (fun j => FlashVerify.Round.tw ((qs.map (K13Pile.interpRow lay shape)).getD j default).target)
      qs.length data hread hchi hacc hx ht h0 a0 qs.length le_rfl
    left
    rw [hp, tw_target_sum]
    simpa only [List.length_map] using hf.2
  · exact Or.inr hc

end Pile

/-! ## Fixed-moment PSC messages, with transcript fields as wiring -/

theorem psc_chain (rs : List (List Cb.Gl.E × Cb.Gl.E))
    (ins : Nat → PscIn (F P)) (claims : Nat → Ext (F P)) (d : ProverData (F P))
    (hread : ∀ j < rs.length,
      (pull "k13.psc-round" PscStep).Spec (ins j, claims (j + 1)) (claims (j + 1)) d)
    (hclaim : ∀ j < rs.length, toE (ins j).claim = toE (claims j))
    (hsent : ∀ j < rs.length, (ins j).sent.toList.map toE = (rs.getD j ([], 0)).1)
    (hr : ∀ j < rs.length, toE (ins j).r = (rs.getD j ([], 0)).2) :
    toE (claims rs.length) = claimAfterM rs (toE (claims 0)) := by
  apply rounds_chain rs (fun j => toE (claims j))
  intro j hj
  have h : PscSpec (ins j) (claims (j + 1)) := hread j hj
  rw [PscSpec, hclaim j hj, hsent j hj, hr j hj] at h
  exact h

/-! ## Reverse hiding messages; the terminal row has three coefficients -/

inductive HideRun (d : ProverData (F P)) : List (Ext (F P)) → List Cb.Gl.E → Cb.Gl.E → Prop
  | nil : HideRun d [] [] 1
  | last (x : HideIn (F P)) (o : HideOut (F P))
      (checked : (pull "k13.hiding-walk" HideStep).Spec (x, o) o d)
      (one : toE x.later = 1) :
      HideRun d [x.g] [1, toE o.first, toE o.second] (toE o.first)
  | cons (x : HideIn (F P)) (o : HideOut (F P)) (g : Ext (F P))
      (gs : List (Ext (F P))) (cs : List Cb.Gl.E) (prod : Cb.Gl.E)
      (tail : HideRun d (g :: gs) cs prod)
      (checked : (pull "k13.hiding-walk" HideStep).Spec (x, o) o d)
      (later : toE x.later = prod) :
      HideRun d (x.g :: g :: gs) ([toE o.first, toE o.second] ++ cs) (toE o.first)

theorem HideRun.exact {d : ProverData (F P)} {gs : List (Ext (F P))}
    {cs : List Cb.Gl.E} {prod : Cb.Gl.E} (h : HideRun d gs cs prod) :
    hideM (gs.map toE) = (cs, prod) := by
  induction h with
  | nil => rfl
  | last x o checked one => exact hide_terminal checked one
  | cons x o g gs cs prod tail checked later ih =>
    simp only [List.map_cons] at ih
    have hl : toE x.later = (hideM (toE g :: gs.map toE)).2 := by
      exact later.trans (congrArg Prod.snd ih).symm
    simpa only [List.map_cons, ih] using hide_interior checked (toE g) (gs.map toE) hl

/-! ## Search producers and consumers -/

def searchChannel (k : Nat) (hit : Bool) : Channel (F P) K13Alloc.SearchIn where
  name := if hit then "k13.alloc-hit" else "k13.alloc-skip"
  Guarantees x _ := K13Alloc.Spec k hit x

def searchMain (k : Nat) (hk : k ≤ 32) (hit : Bool)
    (x : Var (CalcRow K13Alloc.SearchIn) (F P)) : Circuit (F P) Unit := do
  K13Alloc.circuit k hk hit x.1
  (searchChannel k hit).emit x.2 x.1

instance hitElaborated (k : Nat) (hk : k ≤ 32) :
    ElaboratedCircuit (F P) (CalcRow K13Alloc.SearchIn) unit (searchMain k hk true) := by
  elaborate_circuit

instance skipElaborated (k : Nat) (hk : k ≤ 32) :
    ElaboratedCircuit (F P) (CalcRow K13Alloc.SearchIn) unit (searchMain k hk false) := by
  elaborate_circuit

def hitTable (k : Nat) (hk : k ≤ 32) :
    GeneralFormalCircuit (F P) (CalcRow K13Alloc.SearchIn) unit where
  name := "k13.alloc-hit"
  main := searchMain k hk true
  elaborated := hitElaborated k hk
  Spec _ _ _ := True
  ProverAssumptions x data hint := (K13Alloc.hitCircuit k hk).ProverAssumptions x.1 data hint
  channelsWithRequirements := [(searchChannel k true).toRaw]
  requirementsChannelsLawful := by
    simp [searchMain, circuit_norm, K13Alloc.circuit, K13Alloc.hitCircuit]
  soundness := by
    circuit_proof_start [searchMain, K13Alloc.circuit, searchChannel]
    exact ⟨Or.inr trivial, fun _ => h_holds trivial⟩
  completeness := by
    circuit_proof_start [searchMain, K13Alloc.circuit, searchChannel]
    have hi := congrArg Prod.fst h_input
    dsimp only [Prod.fst] at hi
    rw [hi]
    exact h_assumptions

def skipTable (k : Nat) (hk : k ≤ 32) :
    GeneralFormalCircuit (F P) (CalcRow K13Alloc.SearchIn) unit where
  name := "k13.alloc-skip"
  main := searchMain k hk false
  elaborated := skipElaborated k hk
  Spec _ _ _ := True
  ProverAssumptions x data hint := (K13Alloc.skipCircuit k hk).ProverAssumptions x.1 data hint
  channelsWithRequirements := [(searchChannel k false).toRaw]
  requirementsChannelsLawful := by
    simp [searchMain, circuit_norm, K13Alloc.circuit, K13Alloc.skipCircuit]
  soundness := by
    circuit_proof_start [searchMain, K13Alloc.circuit, searchChannel]
    exact ⟨Or.inr trivial, fun _ => h_holds trivial⟩
  completeness := by
    circuit_proof_start [searchMain, K13Alloc.circuit, searchChannel]
    have hi := congrArg Prod.fst h_input
    dsimp only [Prod.fst] at hi
    rw [hi]
    exact h_assumptions

def searchTable (k : Nat) (hk : k ≤ 32) (hit : Bool) :
    GeneralFormalCircuit (F P) (CalcRow K13Alloc.SearchIn) unit :=
  if hit then hitTable k hk else skipTable k hk

def searchComponent (k : Nat) (hk : k ≤ 32) (hit : Bool) : Component (F P) where
  circuit := searchTable k hk hit
  circuit_assumptions_of_assumptions := by cases hit <;> intros <;> trivial
  generation := .demand {
    trigger := .pull
    channel := searchChannel k hit
    input msg := pure (msg, .multiplicity) }

def searchPullMain (k : Nat) (hit : Bool) (x : Var K13Alloc.SearchIn (F P)) :
    Circuit (F P) Unit := (searchChannel k hit).pull x

instance searchPullElaborated (k : Nat) (hit : Bool) :
    ElaboratedCircuit (F P) K13Alloc.SearchIn unit (searchPullMain k hit) := by elaborate_circuit

def searchPull (k : Nat) (hit : Bool) :
    GeneralFormalCircuit (F P) K13Alloc.SearchIn unit where
  main := searchPullMain k hit
  elaborated := searchPullElaborated k hit
  Spec x _ _ := K13Alloc.Spec k hit x
  ProverAssumptions x _ _ := K13Alloc.Spec k hit x
  ProverSpec x _ _ := K13Alloc.Spec k hit x
  soundness := by circuit_proof_start [searchPullMain, searchChannel]; exact h_holds
  completeness := by circuit_proof_start [searchPullMain, searchChannel]; exact h_assumptions

inductive SearchRead (d : ProverData (F P)) (rows k : Nat) : Nat → Nat → Nat → Prop
  | exhausted (n) : SearchRead d rows k 0 n n
  | hit {fuel} (x : K13Alloc.SearchIn (F P))
      (checked : (searchPull k true).Spec x () d) (bound : x.rows.val = rows) :
      SearchRead d rows k (fuel + 1) x.next.val x.next.val
  | skip {fuel out} (x : K13Alloc.SearchIn (F P))
      (checked : (searchPull k false).Spec x () d) (bound : x.rows.val = rows)
      (tail : SearchRead d rows k fuel (x.next.val + 1) out) :
      SearchRead d rows k (fuel + 1) x.next.val out

theorem SearchRead.search {d : ProverData (F P)} {rows k fuel n out : Nat}
    (h : SearchRead d rows k fuel n out) : K13Alloc.Search rows k fuel n out := by
  induction h with
  | exhausted n => exact .exhausted n
  | hit x checked bound => exact .hit (by simpa only [← bound] using checked.2)
  | skip x checked bound tail ih => exact .skip (by simpa only [← bound] using checked.2) ih

inductive AllocRead {L : Type} (data : ProverData (F P)) (o : Nat) :
    Nat → Desc.Plain.DState L → List Nat → Desc.Plain.DState L → Prop
  | nil (d) : AllocRead data o 0 d [] d
  | cons {count d ids d' out} (x : K13Statement.MaskCore (F P))
      (binding : K13Statement.absMask x = K13Statement.maskView d.st o)
      (checked : K13Statement.MaskSpec x)
      (search : SearchRead data x.rows.val x.logRows.val (2 ^ x.logRows.val) x.next.val out)
      (tail : AllocRead data o count (K13Effects.maskAfter d o (K13Statement.ledgerOf x)) ids d') :
      AllocRead data o (count + 1) d (out :: ids) d'

theorem AllocRead.run {L : Type} {data : ProverData (F P)} {o count : Nat}
    {d d' : Desc.Plain.DState L} {ids : List Nat} (h : AllocRead data o count d ids d') :
    K13Alloc.AllocRun o count d ids d' := by
  induction h with
  | nil d => exact .nil d
  | cons x binding checked search tail ih => exact .cons x binding checked search.search ih

theorem AllocRead.exec {L : Type} {data : ProverData (F P)} {o count : Nat}
    {d d' : Desc.Plain.DState L} {ids : List Nat} (h : AllocRead data o count d ids d') :
    Ground.takeMasksP d o count = some (ids, d') := K13Alloc.takeMasks_read h.run

end FlashVerify.Lane.Batch.K13TableRead
