import FlashVerify.Lane.Prox.K12ChunkSeq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! The converse bridge needed by MS-1: a Segment of the refined sequence,
not merely a successful call of runParts, gives the actual upstream part
steps. No circuit soundness or PartSteps hypothesis occurs in this bridge. -/
namespace FlashVerify.Lane.Prox.K12ChunkSeq

open FlashVerify.Contract FlashVerify.Compose
open VerifiableInference.Desc VerifiableInference.Desc.K12

/-- Even a partial segment projects to executable whole-part steps. The
transcript inputs stay existential witnesses; the block witnesses are the
views actually computed by readPart. -/
theorem steps_of_runFrom (i : K12Kind.Instance) (lab ft : Nat)
    (ws : ∀ k, (seq i lab ft).ω k) :
    ∀ (n k : Nat) (s s' : State), k + n ≤ (parts i).length →
      (seq i lab ft).runFrom ws k n s = some s' →
      ∃ wits, wits.length = n ∧
        FlashVerify.Compose.steps ft (((parts i).drop k).take n) wits s.test = some s'.test
  | 0, k, s, s', _, h => by
    have he : s = s' := Option.some.inj h
    subst s'
    exact ⟨[], rfl, rfl⟩
  | n + 1, k, s, s', hlen, h => by
    have hk : k < (parts i).length := by omega
    have hd := List.drop_eq_getElem_cons hk
    change (((parts i)[k]?).bind fun b =>
      (readPart lab ft b s (ws k)).map Prod.fst).bind
        ((seq i lab ft).runFrom ws (k + 1) n) = some s' at h
    rw [List.getElem?_eq_getElem hk, Option.bind_some] at h
    cases hr : readPart lab ft (parts i)[k] s (ws k) with
    | none => simp [hr] at h
    | some r =>
      simp only [hr, Option.map_some, Option.bind_some] at h
      obtain ⟨wits, hw, hs⟩ := steps_of_runFrom i lab ft ws n (k + 1) r.1 s'
        (by omega) h
      refine ⟨r.2 :: wits, by simp [hw], ?_⟩
      rw [hd, List.take_succ_cons, FlashVerify.Compose.steps,
        readPart_step lab ft _ s r.1 (ws k) r.2 hr, Option.bind_some]
      exact hs

theorem steps_of_segment (i : K12Kind.Instance) (lab ft a b : Nat)
    (s s' : State) (hab : a ≤ b) (hb : b ≤ (parts i).length)
    (h : (seq i lab ft).Segment a b s s') :
    ∃ wits, wits.length = b - a ∧
      FlashVerify.Compose.steps ft (((parts i).drop a).take (b - a)) wits s.test = some s'.test := by
  obtain ⟨ws, hws⟩ := h
  exact steps_of_runFrom i lab ft ws (b - a) a s s' (by omega) hws

private theorem steps_cons_inv {S Cl : Type} {ft : Nat} {b : Block S Cl}
    {bs : List (Block S Cl)} {ws : List BWit} {s e : S}
    (h : FlashVerify.Compose.steps ft (b :: bs) ws s = some e) :
    ∃ w tail mid, ws = w :: tail ∧ blockStep ft b s w = some mid ∧
      FlashVerify.Compose.steps ft bs tail mid = some e := by
  cases ws with
  | nil => simp [FlashVerify.Compose.steps] at h
  | cons w tail =>
    obtain ⟨mid, hm, ht⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨w, tail, mid, rfl, hm, ht⟩

/-- Reconstruct the frame's structured stage proof from its flat executable
steps. This includes both asks, rather than dropping their predicates. -/
theorem stageSteps_of_steps {T Cl : Type} (ft : Nat) (X : Parts T) (p : P12)
    (rest : List Fmt.M1.Stage) :
    ∀ j cur l ws t t',
      FlashVerify.Compose.steps ft (K12Stages.partsFrom X p j cur rest l : List (Block T Cl))
        ws t = some t' → K12Stages.StageSteps ft X p (Cl := Cl) j cur rest l ws t t' := by
  induction rest with
  | nil =>
    intro j cur l ws t t' h
    obtain ⟨w, tail, mid, rfl, hm, ht⟩ := steps_cons_inv h
    cases tail with
    | nil =>
      have he : mid = t' := Option.some.inj ht
      subst t'
      exact .base hm
    | cons _ _ => simp [FlashVerify.Compose.steps] at ht
  | cons next rest ih =>
    intro j cur l ws t t' h
    change FlashVerify.Compose.steps ft (_ :: _ :: _ :: _ :: _) ws t = some t' at h
    obtain ⟨wf, ws, tf, rfl, hf, h⟩ := steps_cons_inv h
    obtain ⟨wcs, ws, ts, rfl, hcs, h⟩ := steps_cons_inv h
    obtain ⟨wb, ws, tb, rfl, hb, h⟩ := steps_cons_inv h
    obtain ⟨wm, ws, tm, rfl, hm, h⟩ := steps_cons_inv h
    exact .next hf hcs hb hm (ih (j + 1) next (l.drop (cur.k + 3)) ws tm t' h)

theorem partSteps_of_steps {T Cl : Type} (ft : Nat) (X : Parts T) (p : P12)
    (first : Fmt.M1.Stage) (rest : List Fmt.M1.Stage) (l : Laid)
    (ws : List BWit) (t t' : T)
    (h : FlashVerify.Compose.steps ft (K12Stages.k12Parts X p first rest l : List (Block T Cl))
      ws t = some t') :
    ∃ P : K12Stages.PartSteps ft X p (Cl := Cl) first rest l ws t, P.last = t' := by
  change FlashVerify.Compose.steps ft (_ :: _ :: _ :: _) ws t = some t' at h
  obtain ⟨wf, ws, tf, rfl, hf, h⟩ := steps_cons_inv h
  obtain ⟨wb, ws, tb, rfl, hb, h⟩ := steps_cons_inv h
  obtain ⟨wm, ws, tm, rfl, hm, h⟩ := steps_cons_inv h
  exact ⟨⟨wf, wb, wm, ws, tf, tb, tm, t', rfl, hf, hb, hm,
    stageSteps_of_steps ft X p rest 0 first (l.drop 1) ws tm t' h⟩, rfl⟩

/-- The sequence that the VM must refine has precisely K12Kind's PartSteps
as a consequence. No successful runner or supplied PartSteps premise. -/
theorem partSteps_of_segment (i : K12Kind.Instance) (lab ft : Nat)
    (s s' : State) (h : (seq i lab ft).Segment 0 (seq i lab ft).len s s') :
    ∃ ws, ∃ P : K12Kind.Parts i ft ws s.test, P.last = s'.test := by
  obtain ⟨ws, _, hs⟩ := steps_of_segment i lab ft 0 (parts i).length s s' (by omega) le_rfl h
  simp only [List.drop_zero, Nat.sub_zero, List.take_length] at hs
  obtain ⟨P, hp⟩ := partSteps_of_steps ft guardedProximityTestParts (K12Kind.params i)
    (K12Kind.first i) (K12Kind.rest i) (K12Kind.laid i) ws s.test s'.test hs
  exact ⟨ws, P, hp⟩

theorem whole_kind_of_segment (i : K12Kind.Instance) (lab ft : Nat)
    (s s' : State) (h : (seq i lab ft).Segment 0 (seq i lab ft).len s s') :
    ∃ wit, blockStep ft (K12Kind.kind i) s.test wit = some s'.test := by
  obtain ⟨ws, P, hp⟩ := partSteps_of_segment i lab ft s s' h
  exact ⟨P.wit, hp ▸ K12Kind.step_of_parts i P⟩

end FlashVerify.Lane.Prox.K12ChunkSeq
