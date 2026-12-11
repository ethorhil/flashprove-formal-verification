import FlashVerify.Lane.Prox.K12ChunkViewSeq
import FlashVerify.Lane.Prox.K12ChunkRefine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-! K12-CI's six per-part view congruences, composed with the real RC-1
reader. These are explicitly pending external-card specs. They do not
assert that any cell check or complete circuit is sound. -/
namespace FlashVerify.Lane.Prox.K12ChunkViewParts

open FlashVerify.Contract FlashVerify.Compose
open VerifiableInference.Desc VerifiableInference.Desc.K12
open K12ChunkSeq (State readPart)

variable (E : T12 → T12 → Prop) (StoreOrder : T12 → Prop) (ft : Nat)

/-- View congruence and order preservation of ONE upstream whole part. -/
structure BlockView (b : Block T12 Unit) : Prop where
  order_step : ∀ s w t, StoreOrder s → blockStep ft b s w = some t → StoreOrder t
  step_view : ∀ s t w s', StoreOrder s → StoreOrder t → E s t →
    blockStep ft b s w = some s' → ∃ t', blockStep ft b t w = some t' ∧ E s' t'

def stateEquiv (s t : State) : Prop := E s.test t.test ∧ s.chain = t.chain
def stateOrder (s : State) : Prop := StoreOrder s.test

theorem state_equivalence (he : Equivalence E) : Equivalence (stateEquiv E) :=
  ⟨fun s => ⟨he.refl s.test, rfl⟩,
    fun h => ⟨he.symm h.1, h.2.symm⟩,
    fun h h' => ⟨he.trans h.1 h'.1, h.2.trans h'.2⟩⟩

/-- Part-local read congruence: RC-1 is run on the same rho, counter, roots
and work. Only the test record is changed up to the form view. -/
structure ReadView (lab : Nat) (b : Block T12 Unit) : Prop where
  order_step : ∀ s w t wit, stateOrder StoreOrder s →
    readPart lab ft b s w = some (t, wit) → stateOrder StoreOrder t
  step_view : ∀ s t w s' wit, stateOrder StoreOrder s → stateOrder StoreOrder t →
    stateEquiv E s t → readPart lab ft b s w = some (s', wit) →
    ∃ t', readPart lab ft b t w = some (t', wit) ∧ stateEquiv E s' t'

/-- This proof supplies all transcript-side transport. K12-CI need only
prove the block's view congruence, never a new transcript assumption. -/
theorem readView (lab : Nat) (b : Block T12 Unit) (ci : BlockView E StoreOrder ft b) :
    ReadView E StoreOrder ft lab b := by
  constructor
  · intro s w t wit ho hs
    exact ci.order_step s.test wit t.test ho (K12ChunkSeq.readPart_step lab ft b s t w wit hs)
  · intro s t w s' wit hs ht he hr
    unfold readPart at hr ⊢
    rw [← he.2]
    cases hc : Head.RoundChannel.readRounds lab s.chain b.rounds w.rounds with
    | none => simp [hc] at hr
    | some rc =>
      cases hb : blockStep ft b s.test (rc.1, w.cols) with
      | none => simp [hc, hb] at hr
      | some v =>
        simp only [hc, hb, bind, pure, Option.bind, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨u, hu, he'⟩ := ci.step_view s.test t.test (rc.1, w.cols) v hs ht he.1 hb
        exact ⟨⟨u, rc.2⟩, by simp [hc, hu, bind, pure, Option.bind], he', rfl⟩

/-- Named K12-CI obligations until K12CoeffIndep lands. The two roundless
guards are included beside the part that produces their operands, so none
of the executable frame's checks are silently dropped. -/
structure CI : Prop where
  front_view : ∀ (p : P12),
    BlockView E StoreOrder ft ((guardedProximityTestParts.front p).at "the front" p.place [])
  bat_view : ∀ (p : P12) (first : Fmt.M1.Stage) (l : Laid),
    BlockView E StoreOrder ft (batAt guardedProximityTestParts p l) ∧
    BlockView E StoreOrder ft (asks "the group is not the first stage's" p.place
      (fun t => (guardedProximityTestParts.group t).any (firstFits first)))
  fold_view : ∀ (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (l : Laid),
    BlockView E StoreOrder ft (foldAt guardedProximityTestParts p j cur l)
  switch_view : ∀ (p : P12) (j : Nat) (cur next : Fmt.M1.Stage) (last : Bool) (l : Laid),
    BlockView E StoreOrder ft (switchAt guardedProximityTestParts p j cur next last l)
  behind_view : ∀ (p : P12) (j : Nat) (cur next : Fmt.M1.Stage) (l : Laid),
    BlockView E StoreOrder ft ((guardedProximityTestParts.batBehind p (j+1) next
      (((l.drop (1+cur.k)).take 2).map (·.1))).at "the batching behind the switch" p.place []) ∧
    BlockView E StoreOrder ft (asks "the next mask has not come" p.place
      (fun t => !p.early || guardedProximityTestParts.maskCame t))
  base_view : ∀ (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (l : Laid),
    BlockView E StoreOrder ft ((guardedProximityTestParts.base p j cur (l.map (·.1))).at
      "the base case" p.place l)

theorem partsFrom_view (ci : CI E StoreOrder ft) (p : P12) (rest : List Fmt.M1.Stage) :
    ∀ j cur l b, b ∈ (K12Stages.partsFrom guardedProximityTestParts p j cur rest l :
      List (Block T12 Unit)) → BlockView E StoreOrder ft b := by
  induction rest with
  | nil =>
    intro j cur l b hb
    have he : b = (guardedProximityTestParts.base p j cur (l.map (·.1))).at
      "the base case" p.place l := List.mem_singleton.1 hb
    subst b
    exact ci.base_view p j cur l
  | cons next rest ih =>
    intro j cur l b hb
    change b ∈ K12Stages.stageParts guardedProximityTestParts p j cur next rest.isEmpty l ++
      K12Stages.partsFrom guardedProximityTestParts p (j+1) next rest (l.drop (cur.k+3)) at hb
    rcases List.mem_append.1 hb with hb | hb
    · simp only [K12Stages.stageParts, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact ci.fold_view p j cur l
      · exact ci.switch_view p j cur next rest.isEmpty l
      · exact (ci.behind_view p j cur next l).1
      · exact (ci.behind_view p j cur next l).2
    · exact ih (j+1) next (l.drop (cur.k+3)) b hb

theorem part_view (ci : CI E StoreOrder ft) (i : K12Kind.Instance)
    (b : Block T12 Unit) (hb : b ∈ K12ChunkSeq.parts i) : BlockView E StoreOrder ft b := by
  change b ∈ K12Stages.headParts guardedProximityTestParts (K12Kind.params i)
    (K12Kind.first i) (K12Kind.laid i) ++ _ at hb
  rcases List.mem_append.1 hb with hb | hb
  · simp only [K12Stages.headParts, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ci.front_view (K12Kind.params i)
    · exact (ci.bat_view (K12Kind.params i) (K12Kind.first i) (K12Kind.laid i)).1
    · exact (ci.bat_view (K12Kind.params i) (K12Kind.first i) (K12Kind.laid i)).2
  · exact partsFrom_view E StoreOrder ft ci (K12Kind.params i) (K12Kind.rest i)
      0 (K12Kind.first i) ((K12Kind.laid i).drop 1) b hb

/-- All executable positions, including both guards, respect the view.
An out-of-range position is none and cannot generate a spurious step. -/
theorem stepView (ci : CI E StoreOrder ft) (i : K12Kind.Instance) (lab : Nat) :
    K12ChunkViewSeq.StepView (K12ChunkSeq.seq i lab ft) (stateEquiv E) (stateOrder StoreOrder) := by
  constructor
  · intro k s w t ho h
    cases hp : (K12ChunkSeq.parts i)[k]? with
    | none => simp [K12ChunkSeq.seq, hp] at h
    | some b =>
      have hb := List.mem_of_getElem? hp
      have hv := readView E StoreOrder ft lab b (part_view E StoreOrder ft ci i b hb)
      change ((K12ChunkSeq.parts i)[k]?.bind fun b => (readPart lab ft b s w).map Prod.fst) = some t at h
      rw [hp, Option.bind_some] at h
      obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 h
      subst t
      exact hv.order_step s w r.1 r.2 ho hr
  · intro k s t w s' hs ht he h
    cases hp : (K12ChunkSeq.parts i)[k]? with
    | none => simp [K12ChunkSeq.seq, hp] at h
    | some b =>
      have hb := List.mem_of_getElem? hp
      have hv := readView E StoreOrder ft lab b (part_view E StoreOrder ft ci i b hb)
      change ((K12ChunkSeq.parts i)[k]?.bind fun b => (readPart lab ft b s w).map Prod.fst) = some s' at h
      rw [hp, Option.bind_some] at h
      obtain ⟨r, hr, her⟩ := Option.map_eq_some_iff.1 h
      subst s'
      obtain ⟨t', hr', he'⟩ := hv.step_view s t w r.1 r.2 hs ht he hr
      refine ⟨t', ?_, he'⟩
      change ((K12ChunkSeq.parts i)[k]?.bind fun b => (readPart lab ft b t w).map Prod.fst) = some t'
      rw [hp, Option.bind_some, hr']
      rfl

end FlashVerify.Lane.Prox.K12ChunkViewParts
