import FlashVerify.Lane.Head.K6Chunk

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K6-D: K6's chunk with an entry precondition (the K3 → K6 handover)

K6's decision needs the record's seat and `Room` (`K6Hear.FromK3Lay6`): a fact of K3-lay's exit,
handed to K6's entry block `k₆` through the boundary record (`Contract/LaneBnd.lean`,
`Handover.posInv_of_bnd`: `Bnd k₆` gives `PosInv k₆`, i.e. `FromK3Lay6 (recOf s)`). A chunk's
forward spec `ChunkSpecR` has one relation for both cuts and no precondition, so it cannot take that
fact. This file proves the forward spec with a precondition on the entry state (`FwdPre`: the
`ChunkFwd (cellsB ∧ Pre) cellsB` shape of `Contract/LaneDuty.lean`) for a one-step chunk, from the
unchanged ChunkVm machinery, by running the VM kind on a lifted sequence:

* `preSeq Q Pre`: states `Option Q.σ`; from a state with `Pre` the step is `Q`'s, from any other
  state (or `none`) the step goes anywhere (the witness names the target);
* `optRel R`: `some s` as `R`, `none` for cells that stand for no state (unique as `R`);
* `fwdPre_of_spec`: the lifted chunk's `ChunkSpecR`, at a state with `Pre`, is `Q`'s forward step.

K6's row with the conditional decision (`K6RowP`), its step duty (`step_okP`), kind (`kindP`) and
soundness (`chunkSoundP`) follow `K6Chunk`'s `K6Row`, `step_ok`, `kind`, `chunkSoundR`.
-/

namespace FlashVerify.Lane.Head.K6Pre

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK)

/-! ## 1. The lifted sequence and relation (generic) -/

section Generic

variable (Q : SeqSpec) (Pre : Q.σ → Prop)

open Classical in
/-- **`Q` with an escape**: from a state with `Pre` the step is `Q`'s; from any other state, or from
`none`, the step goes to the state the witness names. -/
noncomputable def preSeq : SeqSpec where
  σ := Option Q.σ
  ω j := Q.ω j × Option Q.σ
  step k x w := match x with
    | some s => if Pre s then (Q.step k s w.1).map some else some w.2
    | none => some w.2
  len := Q.len
  inh j := ⟨(Classical.choice (Q.inh j), none)⟩

open Classical in
theorem preSeq_step_some (k : ℕ) (s : Q.σ) (w : Q.ω k × Option Q.σ) :
    (preSeq Q Pre).step k (some s) w = if Pre s then (Q.step k s w.1).map some else some w.2 :=
  rfl

theorem preSeq_step_none (k : ℕ) (w : Q.ω k × Option Q.σ) :
    (preSeq Q Pre).step k none w = some w.2 :=
  rfl

/-- The cuts of `Q` are cuts of `preSeq Q Pre` (same length). -/
def preCuts {N : ℕ} (cuts : Cuts Q N) : Cuts (preSeq Q Pre) N where
  pos := cuts.pos
  zero := cuts.zero
  last := cuts.last
  mono := cuts.mono

variable {Q}

/-- `E` on `Option`: `some` to `some` by `E`, `none` to `none`. -/
def optE {σ : Type} (E : σ → σ → Prop) : Option σ → Option σ → Prop
  | some a, some b => E a b
  | none, none => True
  | _, _ => False

/-- **`R` on `Option`**: `some s` as `R`; `none` for cells standing for no state (up to `optE E`). -/
def optRel {σ : Type} {E : σ → σ → Prop} (R : StateRelR σ E) : StateRelR (Option σ) (optE E) where
  Cells := R.Cells
  Rel x o := match o with
    | some s => R.Rel x s
    | none => ¬ ∃ s, R.Rel x s
  unique := by
    intro x a b ha hb
    cases a with
    | none =>
      cases b with
      | none => exact Or.inl trivial
      | some t => exact (ha ⟨t, hb⟩).elim
    | some s =>
      cases b with
      | none => exact (hb ⟨s, ha⟩).elim
      | some t =>
        rcases R.unique x s t ha hb with e | c
        · exact Or.inl e
        · exact Or.inr c

/-- One `Q` step from a state with `Pre` is one `preSeq` step. -/
theorem pre_one {k : ℕ} {s s' : Q.σ} (hp : Pre s) (h : Q.Segment k (k + 1) s s') :
    (preSeq Q Pre).Segment k (k + 1) (some s) (some s') := by
  obtain ⟨ws, h⟩ := h
  rw [Nat.add_sub_cancel_left] at h
  change (Q.step k s (ws k)).bind (Q.runFrom ws (k + 1) 0) = some s' at h
  refine ⟨fun j => (ws j, none), ?_⟩
  rw [Nat.add_sub_cancel_left]
  change ((preSeq Q Pre).step k (some s) (ws k, none)).bind
    ((preSeq Q Pre).runFrom (fun j => (ws j, none)) (k + 1) 0) = some (some s')
  have hstep : Q.step k s (ws k) = some s' := by
    cases hq : Q.step k s (ws k) with
    | none => rw [hq] at h; cases h
    | some t => rw [hq] at h; exact h
  rw [preSeq_step_some, if_pos hp]
  change (Option.map some (Q.step k s (ws k))).bind
    ((preSeq Q Pre).runFrom (fun j => (ws j, none)) (k + 1) 0) = some (some s')
  rw [hstep]
  rfl

/-- From a state without `Pre` (or `none`) one `preSeq` step goes anywhere. -/
theorem pre_escape {k : ℕ} (x : Option Q.σ) (hx : ∀ s, x = some s → ¬ Pre s) (y : Option Q.σ) :
    (preSeq Q Pre).Segment k (k + 1) x y := by
  refine ⟨fun j => (Classical.choice (Q.inh j), y), ?_⟩
  rw [Nat.add_sub_cancel_left]
  change ((preSeq Q Pre).step k x (Classical.choice (Q.inh k), y)).bind
    ((preSeq Q Pre).runFrom (fun j => (Classical.choice (Q.inh j), y)) (k + 1) 0) = some y
  cases x with
  | none => rw [preSeq_step_none]; rfl
  | some s => rw [preSeq_step_some, if_neg (hx s rfl)]; rfl

/-- **The step duty of a one-step chunk on `preSeq`**, from `Q`'s forward step at states with
`Pre` only. -/
theorem stepOK_pre {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N : ℕ} (cuts : Cuts Q N) (i : Fin N) (k : ℕ)
    (x x' : R.Cells (F P))
    (h : k = 1 → ∀ s, R.Rel x s → Pre s →
      (∃ s', R.Rel x' s' ∧ Q.Segment (cuts.pos i.val) (cuts.pos i.val + 1) s s') ∨ HashCollision) :
    StepOK (preCuts Q Pre cuts) i (optRel R).Rel 1 1 k x x' := by
  intro hk1 hk2 σ hσ
  have hk : k = 1 := by omega
  subst hk
  have e1 : (preCuts Q Pre cuts).pos i.val + (1 - 1) * 1 = cuts.pos i.val := by
    show cuts.pos i.val + (1 - 1) * 1 = cuts.pos i.val
    omega
  have e2 : (preCuts Q Pre cuts).pos i.val + 1 * 1 = cuts.pos i.val + 1 := by
    show cuts.pos i.val + 1 * 1 = cuts.pos i.val + 1
    omega
  rw [e1, e2]
  have hany : ∃ y, (optRel R).Rel x' y := by
    by_cases hy : ∃ t, R.Rel x' t
    · obtain ⟨t, ht⟩ := hy
      exact ⟨some t, ht⟩
    · exact ⟨none, hy⟩
  cases σ with
  | none =>
    obtain ⟨y, hy⟩ := hany
    exact Or.inl ⟨y, hy, pre_escape Pre none (fun _ e => by cases e) y⟩
  | some s =>
    by_cases hp : Pre s
    · rcases h rfl s hσ hp with ⟨s', hr, hseg⟩ | c
      · exact Or.inl ⟨some s', hr, pre_one Pre hp hseg⟩
      · exact Or.inr c
    · obtain ⟨y, hy⟩ := hany
      refine Or.inl ⟨y, hy, pre_escape Pre (some s) ?_ y⟩
      intro t e
      obtain rfl := Option.some.inj e
      exact hp

/-- **The forward spec with an entry precondition** (`ChunkFwd (cellsB R sb ∧ Pre) (cellsB R sb)
p p'` of `Contract/LaneDuty.lean`, curried): every state with `Pre` that cells behind `digIn` stand
for is carried from `p` to `p'` to one that cells behind `digOut` stand for, or a collision. `Q` is
explicit: it occurs only as `Q.σ` in the other arguments, so it can't be inferred. -/
def FwdPre (Q : SeqSpec) (Pre : Q.σ → Prop) {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {L : ℕ} (sb : StateBytes R.Cells L)
    (p p' : ℕ) {nP nO : ℕ} (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ x s, digestOf c.digIn = stateHash (sb.enc x) → R.Rel x s → Pre s →
    (∃ x' s', digestOf c.digOut = stateHash (sb.enc x') ∧ R.Rel x' s' ∧ Q.Segment p p' s s') ∨
      HashCollision

/-- **The lifted chunk's spec is the forward spec with the precondition** (one position). -/
theorem fwdPre_of_spec {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ} (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
    {nP nO : ℕ} (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1) (c : ChunkPub nP nO (F P))
    (h : ChunkSpecR (optRel R) (preCuts Q Pre cuts) sb Start Finish i c) :
    FwdPre Q Pre R sb (cuts.pos i.val) (cuts.pos (i.val + 1)) c := by
  intro x s hd hr hp
  rcases h.2 x (some s) hd hr with ⟨x', σ', hd', hr', hseg, -⟩ | c
  · change (preSeq Q Pre).Segment (cuts.pos i.val) (cuts.pos (i.val + 1)) (some s) σ' at hseg
    rw [hlen] at hseg ⊢
    obtain ⟨ws, h⟩ := hseg
    rw [Nat.add_sub_cancel_left] at h
    change ((preSeq Q Pre).step (cuts.pos i.val) (some s) (ws (cuts.pos i.val))).bind
      ((preSeq Q Pre).runFrom ws (cuts.pos i.val + 1) 0) = some σ' at h
    rw [preSeq_step_some, if_pos hp] at h
    cases hq : Q.step (cuts.pos i.val) s (ws (cuts.pos i.val)).1 with
    | none => rw [hq] at h; cases h
    | some s' =>
      rw [hq] at h
      have h' : some (some s') = some σ' := h
      obtain rfl := Option.some.inj h'
      refine Or.inl ⟨x', s', hd', hr', fun j => (ws j).1, ?_⟩
      rw [Nat.add_sub_cancel_left]
      change (Q.step (cuts.pos i.val) s (ws (cuts.pos i.val)).1).bind
        (Q.runFrom (fun j => (ws j).1) (cuts.pos i.val + 1) 0) = some s'
      rw [hq]
      rfl
  · exact Or.inr c

end Generic

/-! ## 2. K6's chunk with the precondition -/

section Row

open VerifiableInference.Desc
open VerifiableInference.Desc.Kinds
open VerifiableInference.Desc.Kinds.Head
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.K6Chunk

variable {S Cl : Type} (H : CutHashI) (RF : RecH6 S) (lab : ℕ) (look : K3.Seat S Cl)
  (L : Seat S) (link piece : ℕ) (p : Par) (name : String) (Pre : S → Prop)

/-- K6's precondition on the sequence's state: the record's. -/
def pre6 : ChainCarry × S → Prop := fun x => Pre x.2

/-- **K6's step row with the decision conditioned on `Pre`** (`K6Chunk.K6Row` with `decides` at
records with `Pre` only: `Pre` is what the incoming cut provides, K3 → K6's `FromK3Lay6`). -/
structure K6RowP where
  HS : TypeMap
  [iHS : ProvableType HS]
  circuit : GeneralFormalCircuit (F P) (KX K6Cells HS) K6Cells
  assume : ∀ a d, circuit.Assumptions a d
  wsOf : HS (F P) → List (List Fmt.ItemValue × ℕ)
  viewsOf : HS (F P) → List Fmt.RoundView
  reads : ∀ a o d, circuit.Spec a o d → ∀ c, a.x.carry.Holds c →
    ∃ c', readRounds lab c (kindWithJoin look L link piece p).rounds (wsOf a.h) =
      some (viewsOf a.h, c') ∧ o.carry.Holds c'
  decides : ∀ a o d, circuit.Spec a o d → ∀ s, digestOf a.x.core.coreH = RF.hdl s → Pre s →
    (∃ s', K6Decided L p s ((viewsOf a.h).map noDigest) s' ∧ digestOf o.core.coreH = RF.hdl s') ∨
      H.Collision
  rest : ∀ a o d, circuit.Spec a o d → o.rest = a.x.rest
  noChain : ∀ ch ∈ circuit.channelsWithGuarantees ++ circuit.channelsWithRequirements,
    ch.name ≠ name

attribute [instance] K6RowP.iHS

variable {H RF lab look L link piece p name Pre}

/-- **A row at a stronger entry test**: the row's decision at records with `Pre'` (its circuit and
everything else unchanged). -/
def K6RowP.mono {Pre' : S → Prop} (h : ∀ s, Pre' s → Pre s)
    (row : K6RowP H RF lab look L link piece p name Pre) :
    K6RowP H RF lab look L link piece p name Pre' where
  HS := row.HS
  circuit := row.circuit
  assume := row.assume
  wsOf := row.wsOf
  viewsOf := row.viewsOf
  reads := row.reads
  decides := fun a o d hs s hr hp => row.decides a o d hs s hr (h s hp)
  rest := row.rest
  noChain := row.noChain

/-- **The step's duty on the lifted sequence** (`K6Chunk.step_ok` at records with `Pre`). -/
theorem step_okP (ft : ℕ) (hH : H.InStatement) (hK : KeptBy6 RF L p) (bs : List (Block S Cl))
    {N : ℕ} (cuts : Cuts (readSeq lab ft bs) N) (i : Fin N)
    {B : Block S Cl} (hb : bs[cuts.pos i.val]? = some B)
    (hB : K6Step.K6Block Pre B look L link piece p)
    (row : K6RowP H RF lab look L link piece p name Pre) :
    ∀ a o d, row.circuit.Spec a o d →
      StepOK (preCuts (readSeq lab ft bs) (pre6 Pre) cuts) i (optRel (rel6 RF)).Rel 1 1
        a.k.val a.x o := by
  intro a o d hs
  refine stepOK_pre (pre6 Pre) (rel6 RF) cuts i a.k.val a.x o ?_
  rintro - ⟨c, s⟩ ⟨hc, hr⟩ hp
  obtain ⟨c', hrd, hc'⟩ := row.reads a o d hs c hc
  rcases row.decides a o d hs s (RF.core hr) hp with ⟨s', hdec, hr'⟩ | hcol
  · have hrel : RF.Rel o.core o.rest s' := by
      rw [row.rest a o d hs]; exact RF.frame hr (hK s _ s' hdec) o.core hr'
    exact Or.inl ⟨(c', s'), ⟨hc', hrel⟩, segment_one lab ft bs _ _ _ (row.wsOf a.h, [])
      (k6_seq_step lab ft bs _ look L link piece p hb hB c c' _ _ s s' hp hrd hdec)⟩
  · exact Or.inr (hH hcol)

end Row

section Kind

open VerifiableInference.Desc
open VerifiableInference.Desc.Kinds
open VerifiableInference.Desc.Kinds.Head
open FlashVerify.Lane.Head.K6Chunk
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {S Cl : Type} {H : CutHashI} {RF : RecH6 S} {lab ft : ℕ} {look : K3.Seat S Cl}
  {L : Seat S} {link piece : ℕ} {p : Par} {name : String} {Pre : S → Prop}

variable (hH : H.InStatement) (hK : KeptBy6 RF L p) (hHs : H.hash = stateHash)
  (bs : List (Block S Cl)) {N : ℕ} (cuts : Cuts (readSeq lab ft bs) N) (i : Fin N)
  (hi0 : i.val ≠ 0)
  (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
  {B : Block S Cl} (hb : bs[cuts.pos i.val]? = some B)
  (hB : K6Step.K6Block Pre B look L link piece p)
  (row : K6RowP H RF lab look L link piece p name Pre) (G : CutDigest.Gadget H K6Cells)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements,
    ch.name ≠ name)
  (stepHint : Var (Msg K6Cells) (F P) → row.HS (Cell (F P)))
  (entryHint : Var (Msg K6Cells) (F P) → K6Cells (Cell (F P)))
  (stepPad : StepIn K6Cells row.HS (F P)) (entryPad : EnIn K6Cells (F P))
  (exitPad : ExIn K6Cells unit (F P)) (nP nO : ℕ)

/-- **K6's chunk kind on the lifted sequence** (`K6Chunk.kind` with `K6RowP`, the relation
`optRel rel6`, the cuts `preCuts`). The circuits are `K6Chunk.kind`'s: the cut-digest gadget `G`
at entry and exit, the row's circuit at the step. -/
noncomputable def kindP : ChunkVm.Kind nP nO (optRel (rel6 RF))
    (preCuts (readSeq lab ft bs) (pre6 Pre) cuts) sb6
    (fun _ _ => True) (fun _ _ => True) i K6Cells (optRel (rel6 RF)).Rel 1 1 name :=
  ChunkVm.Std.kind (optRel (rel6 RF)) G (preCuts (readSeq lab ft bs) (pre6 Pre) cuts)
    sb6
    (fun _ _ => True) (fun _ _ => True) i (fun _ => rfl) hHs (fun h => absurd h hi0)
    (fun _ _ _ => trivial) 1 1 name
    (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num) hlen row.circuit
    row.assume (step_okP ft hH hK bs cuts i hb hB row) row.noChain hG stepHint entryHint
    stepPad entryPad exitPad

/-- **K6's chunk is sound with the entry precondition** (`FwdPre`): every sound VM ensemble whose
verifier is `kindP`'s and whose components carry no assumptions gives, at every balance check: every
carry and record with `Pre` behind `digIn` is carried by K6's block step to ones behind `digOut`, or
a collision. -/
theorem chunkSoundP {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kindP hH hK hHs bs cuts i hi0 hlen hb hB row G hG stepHint
      entryHint stepPad entryPad exitPad nP nO).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (FwdPre (readSeq lab ft bs) (pre6 Pre) (rel6 RF) sb6 (cuts.pos i.val)
        (cuts.pos (i.val + 1))) := by
  intro pub hts hAs hst
  exact fwdPre_of_spec (pre6 Pre) (rel6 RF) cuts sb6 (fun _ _ => True)
    (fun _ _ => True) i (by omega) pub
    ((kindP hH hK hHs bs cuts i hi0 hlen hb hB row G hG stepHint entryHint stepPad entryPad
      exitPad nP nO).soundness ens hv hA pub hts hAs hst)

end Kind

end FlashVerify.Lane.Head.K6Pre
