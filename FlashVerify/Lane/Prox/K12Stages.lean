import FlashVerify.Compose.Laws
import Johnson.Desc.K12.FrameLaws
import Johnson.Top.H0.StepLaws.StepLaws
import Johnson.Desc.K12.JoinGuarded
import FlashVerify.Lane.Head.RoundChannel.Facts

/-! K12's frame as whole-part steps. No `Lane/Prox` part module is imported. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K12Stages

open VerifiableInference.Desc VerifiableInference.Desc.K12
open FlashVerify.Contract FlashVerify.Compose
open Fmt.M1 (Stage)

variable {T Cl : Type} {ft : Nat}

/-- Concatenation preserves both components of a whole-part witness. -/
def bwit_append (a b : BWit) : BWit := (a.1 ++ b.1, a.2 ++ b.2)

@[simp] theorem bwit_append_assoc (a b c : BWit) :
    bwit_append (bwit_append a b) c = bwit_append a (bwit_append b c) := by
  simp [bwit_append, List.append_assoc]

@[simp] theorem bwit_append_nil (a : BWit) : bwit_append a ([], []) = a := by
  cases a; simp [bwit_append]

@[simp] theorem bwit_nil_append (a : BWit) : bwit_append ([], []) a = a := by
  cases a; rfl

theorem bwit_append_drop (a b : BWit) :
    (bwit_append a b).2.drop a.2.length = b.2 := by simp [bwit_append]

/-- The witness of a flat part run, written as the plan's left fold. -/
def flatten (ws : List BWit) : BWit := ws.foldl bwit_append ([], [])

theorem flatten_acc (ws : List BWit) (a : BWit) :
    ws.foldl bwit_append a = bwit_append a (flatten ws) := by
  induction ws generalizing a with
  | nil => simp [flatten]
  | cons w ws ih =>
    change ws.foldl bwit_append (bwit_append a w) =
      bwit_append a (ws.foldl bwit_append w)
    rw [ih (bwit_append a w), ih w, bwit_append_assoc]

@[simp] theorem flatten_nil : flatten [] = ([], []) := rfl

@[simp] theorem flatten_cons (w : BWit) (ws : List BWit) :
    flatten (w :: ws) = bwit_append w (flatten ws) := by
  exact flatten_acc ws w

@[simp] theorem flatten_singleton (w : BWit) : flatten [w] = w := by simp

theorem flatten_append (a b : List BWit) :
    flatten (a ++ b) = bwit_append (flatten a) (flatten b) := by
  change (a ++ b).foldl bwit_append ([], []) = _
  rw [List.foldl_append]
  exact flatten_acc b (flatten a)

/-- Whole witnesses compose through upstream's `andThen_step`. -/
theorem andThen_blockStep {a b : Block T Cl} {s s' s'' : T} {w₁ w₂ : BWit}
    (name : String) (h₁ : blockStep ft a s w₁ = some s')
    (h₂ : blockStep ft b s' w₂ = some s'') :
    blockStep ft (a.andThen name b) s (bwit_append w₁ w₂) = some s'' := by
  apply blockStep_eq_some.2
  apply (andThen_step name a b ft s s'' _ _ _).2
  have hl := rounds_length_of_step h₁
  refine ⟨s', w₁.2.length, w₂.2.length, ?_, ?_, by simp [bwit_append]⟩
  · simpa [bwit_append, ← hl] using step_append w₂.2 h₁
  · simpa [bwit_append, ← hl] using blockStep_eq_some.1 h₂

/-- A successful upstream step can be restricted to exactly its consumed columns. -/
theorem blockStep_take {a : Block T Cl} {s s' : T} {rs : List Fmt.RoundView}
    {cs : List OpenedColumn} {k : Nat} (h : a.step ft s rs cs = .ok (s', k)) :
    k ≤ cs.length ∧ blockStep ft a s (rs, cs.take k) = some s' := by
  obtain ⟨hf, hc, hd, hk⟩ := Block.step_ok.1 h
  have hn := congrArg List.length hc
  simp only [List.length_map, List.length_take] at hn
  have hle : k ≤ cs.length := by omega
  refine ⟨hle, blockStep_eq_some.2 (Block.step_ok.2 ?_)⟩
  simpa only [List.length_take, Nat.min_eq_left hle, List.take_take, Nat.min_self] using
    (show roundsFit a.rounds rs = true ∧ _ ∧ _ ∧ k = _ from ⟨hf, hc, hd, hk⟩)

/-- A whole composite step splits into two whole-part witnesses, without losing columns. -/
theorem andThen_blockStep_inv {a b : Block T Cl} {s s'' : T} {w : BWit}
    (name : String) (h : blockStep ft (a.andThen name b) s w = some s'') :
    ∃ (s' : T) (w₁ w₂ : BWit), w = bwit_append w₁ w₂ ∧
      blockStep ft a s w₁ = some s' ∧ blockStep ft b s' w₂ = some s'' := by
  obtain ⟨s', k₁, k₂, h₁, h₂, hk⟩ :=
    (andThen_step name a b ft s s'' _ _ _).1 (blockStep_eq_some.1 h)
  obtain ⟨hle, ha⟩ := blockStep_take h₁
  have he : k₂ = (w.2.drop k₁).length := by simp only [List.length_drop]; omega
  have hb := (blockStep_take h₂).2
  rw [he, List.take_length] at hb
  exact ⟨s', (w.1.take a.rounds.length, w.2.take k₁),
    (w.1.drop a.rounds.length, w.2.drop k₁),
    by simp [bwit_append], ha, hb⟩

theorem blockStep_partAt_nil (x : K12.Part T) (name : String) (place : Place) (t : T) :
    blockStep ft (x.at name place [] : Block T Cl) t ([], []) =
      (x.decide t [] []).toOption := by
  cases h : x.decide t [] [] <;>
    simp [blockStep, Block.step, K12.Part.at, roundsFit, groupsOf, regroup, need, h,
      bind, Except.bind, pure, Except.pure, Except.toOption]

theorem blockStep_asks (name : String) (place : Place) (ok : T → Bool) (t : T) :
    blockStep ft (asks name place ok : Block T Cl) t ([], []) =
      if ok t then some t else none := by
  cases h : ok t <;>
    simp [blockStep, Block.step, asks, roundsFit, groupsOf, regroup, need, h,
      bind, Except.bind, pure, Except.pure, Except.map]

/-- A composition tree records just the frame's parentheses and flat list. -/
inductive Composed : Block T Cl → List (Block T Cl) → Prop
  | leaf (b : Block T Cl) : Composed b [b]
  | join {a b : Block T Cl} {as bs : List (Block T Cl)} (name : String)
      (left : Composed a as) (right : Composed b bs) :
      Composed (a.andThen name b) (as ++ bs)

theorem Composed.steps {b : Block T Cl} {bs : List (Block T Cl)} (c : Composed b bs) :
    ∀ {ws : List BWit} {s e : T}, Compose.steps ft bs ws s = some e →
      blockStep ft b s (flatten ws) = some e := by
  induction c with
  | leaf b =>
    intro ws s e h
    cases ws with
    | nil => simp [Compose.steps] at h
    | cons w ws =>
      cases ws with
      | nil => simpa [Compose.steps] using h
      | cons _ _ => simp [Compose.steps] at h
  | @join a b as bs name ca cb iha ihb =>
    intro ws s e h
    have hl := steps_length h
    have hn : (ws.take as.length).length = as.length := by
      simp only [List.length_take]; rw [Nat.min_eq_left]; simp only [List.length_append] at hl; omega
    have hs := steps_append (ft := ft) as bs (ws.take as.length) (ws.drop as.length) s hn
    rw [List.take_append_drop] at hs
    rw [hs, Option.bind_eq_some_iff] at h
    obtain ⟨m, ha, hb⟩ := h
    have hw : flatten ws = bwit_append (flatten (ws.take as.length))
        (flatten (ws.drop as.length)) := by
      rw [← flatten_append, List.take_append_drop]
    rw [hw]
    exact andThen_blockStep name (iha ha) (ihb hb)

theorem Composed.steps_inv {b : Block T Cl} {bs : List (Block T Cl)} (c : Composed b bs) :
    ∀ {w : BWit} {s e : T}, blockStep ft b s w = some e →
      ∃ ws, flatten ws = w ∧ Compose.steps ft bs ws s = some e := by
  induction c with
  | leaf b =>
    intro w s e h
    exact ⟨[w], by simp, by simp [Compose.steps, h]⟩
  | @join a b as bs name ca cb iha ihb =>
    intro w s e h
    obtain ⟨m, wa, wb, hw, ha, hb⟩ := andThen_blockStep_inv name h
    obtain ⟨wsa, hwa, hsa⟩ := iha ha
    obtain ⟨wsb, hwb, hsb⟩ := ihb hb
    exact ⟨wsa ++ wsb, by rw [flatten_append, hwa, hwb, hw], steps_append_of hsa hsb⟩

def stageParts (X : Parts T) (p : P12) (j : Nat) (cur next : Stage) (last : Bool)
    (l : Laid) : List (Block T Cl) :=
  [foldAt X p j cur l, switchAt X p j cur next last l,
   (X.batBehind p (j+1) next (((l.drop (1+cur.k)).take 2).map (·.1))).at
     "the batching behind the switch" p.place [],
   asks "the next mask has not come" p.place (fun t => !p.early || X.maskCame t)]

def partsFrom (X : Parts T) (p : P12) : Nat → Stage → List Stage → Laid → List (Block T Cl)
  | j, cur, [], l => [(X.base p j cur (l.map (·.1))).at "the base case" p.place l]
  | j, cur, next :: rest, l => stageParts X p j cur next rest.isEmpty l ++
      partsFrom X p (j+1) next rest (l.drop (cur.k+3))

def headParts (X : Parts T) (p : P12) (first : Stage) (l : Laid) : List (Block T Cl) :=
  [(X.front p).at "the front" p.place [], batAt X p l,
   asks "the group is not the first stage's" p.place (fun t => (X.group t).any (firstFits first))]

def k12Parts (X : Parts T) (p : P12) (first : Stage) (rest : List Stage)
    (l : Laid) : List (Block T Cl) :=
  headParts X p first l ++ partsFrom X p 0 first rest (l.drop 1)

theorem stagesFrom_composed (X : Parts T) (p : P12) (rest : List Stage) :
    ∀ j cur l, Composed (stagesFrom X p j cur rest l : Block T Cl)
      (partsFrom X p j cur rest l) := by
  induction rest with
  | nil => intro j cur l; exact .leaf _
  | cons next rest ih =>
    intro j cur l
    exact .join "the stages" (.join "a stage" (.join "a stage"
      (.join "a stage" (.leaf _) (.leaf _)) (.leaf _)) (.leaf _)) (ih _ _ _)

theorem stagesFrom_steps (X : Parts T) (p : P12) (j : Nat) (cur : Stage)
    (rest : List Stage) (l : Laid) (ws : List BWit) (t t' : T)
    (h : steps ft (partsFrom X p j cur rest l : List (Block T Cl)) ws t = some t') :
    blockStep ft (stagesFrom X p j cur rest l : Block T Cl) t (flatten ws) = some t' :=
  (stagesFrom_composed X p rest j cur l).steps h

theorem stagesFrom_steps_inv (X : Parts T) (p : P12) (j : Nat) (cur : Stage)
    (rest : List Stage) (l : Laid) (w : BWit) (t t' : T)
    (h : blockStep ft (stagesFrom X p j cur rest l : Block T Cl) t w = some t') :
    ∃ ws, flatten ws = w ∧ steps ft (partsFrom X p j cur rest l : List (Block T Cl)) ws t = some t' :=
  (stagesFrom_composed X p rest j cur l).steps_inv h

/-- The unmodified block in the successful match arm of `proximityTestKind`. -/
def kindBody (X : Parts T) (p : P12) (first : Stage) (rest : List Stage) (l : Laid) : Block T Cl :=
  ((((X.front p).at "the front" p.place []).andThen "the front" (batAt X p l)).andThen
    "the batching" (asks "the group is not the first stage's" p.place
      (fun t => (X.group t).any (firstFits first)))).andThen "the test"
    (stagesFrom X p 0 first rest (l.drop 1))

theorem kindBody_composed (X : Parts T) (p : P12) (first : Stage) (rest : List Stage) (l : Laid) :
    Composed (kindBody X p first rest l : Block T Cl) (k12Parts X p first rest l) :=
  .join "the test" (.join "the batching" (.join "the front" (.leaf _) (.leaf _)) (.leaf _))
    (stagesFrom_composed X p rest 0 first (l.drop 1))

theorem kind_step_eq (X : Parts T) (p : P12) (first : Stage) (rest : List Stage)
    (ds : List Fmt.DeclaredRound) (hs : p.nums.stages = first :: rest)
    (hr : H2U.roundsOfNums p.nums = some ds)
    (ho : (H2U.testOracles p.nums).isSome = true) :
    (proximityTestKind X p : Block T Cl).step =
      (kindBody X p first rest (ds.zip p.oracles) : Block T Cl).step := by
  unfold proximityTestKind
  rw [hs, hr]
  cases he : H2U.testOracles p.nums with
  | none => simp [he] at ho
  | some os => rfl

/-- T1: whole-part steps flatten to one step of the upstream K12 kind. -/
theorem k12_steps (X : Parts T) (p : P12) (first : Stage) (rest : List Stage)
    (ds : List Fmt.DeclaredRound) (hs : p.nums.stages = first :: rest)
    (hr : H2U.roundsOfNums p.nums = some ds)
    (ho : (H2U.testOracles p.nums).isSome = true) (ws : List BWit) (t t' : T)
    (h : steps ft (k12Parts X p first rest (ds.zip p.oracles) : List (Block T Cl)) ws t = some t') :
    blockStep ft (proximityTestKind X p : Block T Cl) t (flatten ws) = some t' := by
  have hb := (kindBody_composed X p first rest (ds.zip p.oracles)).steps h
  unfold blockStep at hb ⊢
  rw [congrFun (kind_step_eq X p first rest ds hs hr ho) ft]
  exact hb

/-- T1, converse: the whole witness splits into complete part witnesses. -/
theorem k12_steps_inv (X : Parts T) (p : P12) (first : Stage) (rest : List Stage)
    (ds : List Fmt.DeclaredRound) (hs : p.nums.stages = first :: rest)
    (hr : H2U.roundsOfNums p.nums = some ds)
    (ho : (H2U.testOracles p.nums).isSome = true) (w : BWit) (t t' : T)
    (h : blockStep ft (proximityTestKind X p : Block T Cl) t w = some t') :
    ∃ ws, flatten ws = w ∧
      steps ft (k12Parts X p first rest (ds.zip p.oracles) : List (Block T Cl)) ws t = some t' := by
  apply (kindBody_composed X p first rest (ds.zip p.oracles)).steps_inv
  unfold blockStep at h ⊢
  rw [congrFun (kind_step_eq X p first rest ds hs hr ho) ft] at h
  exact h

theorem inRange_of_roundsFit : ∀ (cut : List Fmt.DeclaredRound) (rs : List Fmt.RoundView),
    roundsFit cut rs = true → inRange cut rs = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [roundsFit] at h
  | _ :: _, [], h => by simp [roundsFit] at h
  | d :: ds, r :: rs, h => by
    simp only [roundsFit, Bool.and_eq_true] at h
    simp only [inRange, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨h.1.1.1.2, inRange_of_roundsFit ds rs h.2⟩

/-- The number of rounds remaining once the head's batching round has been dealt. -/
def tailRounds (cur : Stage) : List Stage → Nat
  | [] => 2
  | next :: rest => cur.k + 3 + tailRounds next rest

theorem tailRounds_ge_two (cur : Stage) (rest : List Stage) : 2 ≤ tailRounds cur rest := by
  cases rest <;> simp only [tailRounds] <;> omega

theorem tailRounds_eq (cur : Stage) (rest : List Stage) :
    tailRounds cur rest = (((cur :: rest).dropLast).map (·.k + 3)).sum + 2 := by
  induction rest generalizing cur with
  | nil => simp [tailRounds]
  | cons next rest ih => simp [tailRounds, List.dropLast_cons₂, ih, Nat.add_assoc]

theorem roundsIn_eq (first : Stage) (rest : List Stage) :
    roundsIn (first :: rest) = 1 + tailRounds first rest := by
  rw [tailRounds_eq]; unfold roundsIn; omega

/-- Each nonlast unrolling has a full fold cut, two switch rounds, and the next tail's length. -/
theorem laid_lengths (cur next : Stage) (rest : List Stage) (l : Laid)
    (hl : l.length = tailRounds cur (next :: rest)) :
    (l.take (1 + cur.k)).length = 1 + cur.k ∧
      ((l.drop (1 + cur.k)).take 2).length = 2 ∧
      (l.drop (cur.k + 3)).length = tailRounds next rest := by
  simp only [tailRounds] at hl
  simp only [List.length_take, List.length_drop]
  have h := tailRounds_ge_two next rest
  omega

theorem laid_head_length (first : Stage) (rest : List Stage) (l : Laid)
    (hl : l.length = roundsIn (first :: rest)) :
    (l.take 1).length = 1 ∧ (l.drop 1).length = tailRounds first rest := by
  rw [roundsIn_eq] at hl
  simp only [List.length_take, List.length_drop]
  omega

theorem laid_base_length (cur : Stage) (l : Laid) (hl : l.length = tailRounds cur []) :
    ∃ a b, l = [a, b] := by
  cases l with
  | nil => simp [tailRounds] at hl
  | cons a l =>
    cases l with
    | nil => simp [tailRounds] at hl
    | cons b l =>
      cases l with
      | nil => exact ⟨a, b, rfl⟩
      | cons c l => simp only [tailRounds, List.length_cons] at hl; omega

/-- The plan's oracle-length check makes `zip` preserve the declared round count. -/
theorem laid_length_of_plan (X : Parts T) (p : P12)
    (hp : (proximityTestKind X p : Block T Cl).planOk = true) :
    ∃ first rest ds, p.nums.stages = first :: rest ∧ H2U.roundsOfNums p.nums = some ds ∧
      (ds.zip p.oracles).length = roundsIn (first :: rest) := by
  unfold proximityTestKind at hp
  split at hp
  · rename_i first rest ds os hs hr ho
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨first, rest, ds, hs, hr, ?_⟩
    simp only [List.length_zip, hp.1.1.2, Nat.min_self]
    simpa only [hs] using hp.1.1.1.2
  · simp at hp

theorem stagesFrom_claims_nil (X : Parts T) (p : P12) (rest : List Stage) :
    ∀ j cur l, (stagesFrom X p j cur rest l : Block T Cl).claims = [] := by
  induction rest with
  | nil => intros; rfl
  | cons next rest ih =>
    intros
    simp only [stagesFrom, Block.andThen, Part.at, asks, ih, List.nil_append]

theorem stagesFrom_after_nil (X : Parts T) (p : P12) (rest : List Stage) :
    ∀ j cur l, (stagesFrom X p j cur rest l : Block T Cl).after = [] := by
  induction rest with
  | nil => intros; rfl
  | cons next rest ih =>
    intros
    simp only [stagesFrom, Block.andThen, Part.at, asks, ih, List.nil_append]

theorem k12_claims_nil (X : Parts T) (p : P12) :
    (proximityTestKind X p : Block T Cl).claims = [] := by
  unfold proximityTestKind
  split
  · simp only [Block.andThen, Part.at, asks, stagesFrom_claims_nil, List.nil_append]
  · rfl

theorem k12_after_nil (X : Parts T) (p : P12) :
    (proximityTestKind X p : Block T Cl).after = [] := by
  unfold proximityTestKind
  split
  · simp only [Block.andThen, Part.at, asks, stagesFrom_after_nil, List.nil_append]
  · rfl

/-- T3: the generic adapter from a part's decide result and its view/column shape. -/
theorem blockStep_of_decide {S : Type} (b : Block S Cl) (w : BWit) (s s' : S)
    (hfit : roundsFit b.rounds w.1 = true)
    (hcols : (w.2.map fun c => (c.1, c.2.1, c.2.2.length)) =
      (groupsOf ft b.rounds (w.1.map (·.drawn))).flatMap id)
    (hdec : b.decide s (w.1.map noDigest)
      (regroup ((groupsOf ft b.rounds (w.1.map (·.drawn))).map (·.length)) w.2) = .ok s') :
    blockStep ft b s w = some s' := by
  exact Head.RoundChannel.stepOfReady ft b s s' w ⟨hfit, hcols⟩ hdec

/-- T3 has exactly RC-1's interface, so clients can use the shared Head fact. -/
theorem stepOfReady_bridge : Head.RoundChannel.StepOfReadyFact :=
  fun _ b s s' w h hd => blockStep_of_decide b w s s' h.1 h.2 hd

/-- Each constructor field is a whole-part step at the frame's own cut. -/
inductive StageSteps (ft : Nat) (X : Parts T) (p : P12) :
    Nat → Stage → List Stage → Laid → List BWit → T → T → Prop
  | base {j cur l w t t'}
      (base_step : blockStep ft ((X.base p j cur (l.map (·.1))).at
        "the base case" p.place l : Block T Cl) t w = some t') :
      StageSteps ft X p j cur [] l [w] t t'
  | next {j cur next rest l wf ws wb wm tail t tf ts tb tm t'}
      (fold_step : blockStep ft (foldAt X p j cur l : Block T Cl) t wf = some tf)
      (switch_step : blockStep ft (switchAt X p j cur next rest.isEmpty l : Block T Cl)
        tf ws = some ts)
      (behind_step : blockStep ft ((X.batBehind p (j+1) next
        (((l.drop (1+cur.k)).take 2).map (·.1))).at "the batching behind the switch"
          p.place [] : Block T Cl) ts wb = some tb)
      (mask_step : blockStep ft (asks "the next mask has not come" p.place
        (fun t => !p.early || X.maskCame t) : Block T Cl) tb wm = some tm)
      (stages : StageSteps ft X p (j+1) next rest (l.drop (cur.k+3)) tail tm t') :
      StageSteps ft X p j cur (next :: rest) l (wf :: ws :: wb :: wm :: tail) t t'

theorem StageSteps.steps {X : Parts T} {p : P12} {j : Nat} {cur : Stage}
    {rest : List Stage} {l : Laid} {ws : List BWit} {t t' : T}
    (h : StageSteps ft X p (Cl := Cl) j cur rest l ws t t') :
    Compose.steps ft (partsFrom X p j cur rest l : List (Block T Cl)) ws t = some t' := by
  induction h with
  | base hb => simp [partsFrom, Compose.steps, hb]
  | next hf hs hb hm ht ih =>
    simpa only [partsFrom, stageParts, List.cons_append, List.nil_append,
      Compose.steps, hf, hs, hb, hm, Option.bind_some] using ih

/-- T2's input: the head's three whole steps and recursively one whole step per stage part.
The switch field is the interface for K12-6. No field assumes a record predicate. -/
structure PartSteps (ft : Nat) (X : Parts T) (p : P12) (first : Stage) (rest : List Stage)
    (l : Laid) (ws : List BWit) (t : T) where
  frontWit : BWit
  batWit : BWit
  firstWit : BWit
  tailWits : List BWit
  afterFront : T
  afterBat : T
  afterFirst : T
  last : T
  witnesses : ws = frontWit :: batWit :: firstWit :: tailWits
  front_step : blockStep ft ((X.front p).at "the front" p.place [] : Block T Cl)
    t frontWit = some afterFront
  bat_step : blockStep ft (batAt X p l : Block T Cl) afterFront batWit = some afterBat
  first_step : blockStep ft (asks "the group is not the first stage's" p.place
    (fun t => (X.group t).any (firstFits first)) : Block T Cl) afterBat firstWit = some afterFirst
  stages : StageSteps ft X p (Cl := Cl) 0 first rest (l.drop 1) tailWits afterFirst last

def PartSteps.wit {X : Parts T} {p : P12} {first : Stage} {rest : List Stage}
    {l : Laid} {ws : List BWit} {t : T} (_P : PartSteps ft X p (Cl := Cl) first rest l ws t) : BWit :=
  flatten ws

theorem PartSteps.steps {X : Parts T} {p : P12} {first : Stage} {rest : List Stage}
    {l : Laid} {ws : List BWit} {t : T} (P : PartSteps ft X p (Cl := Cl) first rest l ws t) :
    Compose.steps ft (k12Parts X p first rest l : List (Block T Cl)) ws t = some P.last := by
  simpa only [P.witnesses, k12Parts, headParts, List.cons_append, List.nil_append, Compose.steps,
    P.front_step, P.bat_step, P.first_step, Option.bind_some] using P.stages.steps

/-- T2, generic in the parts. -/
theorem k12_step_of_parts_generic (X : Parts T) (p : P12) (first : Stage) (rest : List Stage)
    (ds : List Fmt.DeclaredRound) (hs : p.nums.stages = first :: rest)
    (hr : H2U.roundsOfNums p.nums = some ds)
    (ho : (H2U.testOracles p.nums).isSome = true) (ws : List BWit) (t : T)
    (P : PartSteps ft X p (Cl := Cl) first rest (ds.zip p.oracles) ws t) :
    blockStep ft (proximityTestKind X p : Block T Cl) t P.wit = some P.last :=
  k12_steps X p first rest ds hs hr ho ws t P.last P.steps

/-- T2 at the deployed guarded parts, with only whole-part step fields as input. -/
theorem k12_step_of_parts (p : P12) (first : Stage) (rest : List Stage)
    (ds : List Fmt.DeclaredRound) (hs : p.nums.stages = first :: rest)
    (hr : H2U.roundsOfNums p.nums = some ds)
    (ho : (H2U.testOracles p.nums).isSome = true) (ws : List BWit) (t : T12)
    (P : PartSteps ft guardedProximityTestParts p (Cl := Cl) first rest (ds.zip p.oracles) ws t) :
    blockStep ft (proximityTestKind guardedProximityTestParts p : Block T12 Cl)
      t P.wit = some P.last :=
  k12_step_of_parts_generic guardedProximityTestParts p first rest ds hs hr ho ws t P

theorem maskCame_cell (t : T12) : guardedProximityTestParts.maskCame t = t.mask.isSome := rfl

/-- The front's code guard and batching's group guard leave only the two layout cells to test. -/
theorem firstFits_of_guards (p : P12) (first : Stage) (rest : List Stage)
    (i : Nat × Nat) (idxs : List (Nat × Nat)) (t : T12)
    (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout) (G : OnBytes.Group)
    (hs : p.nums.stages = first :: rest) (hi : p.idx = i :: idxs)
    (hp : t.pass = .claim row L) (hG : t.st.groups[t.g]? = some G)
    (hw : codesFit p t.st = true)
    (hx : (t.st.groups[t.g]?).any (fun G => G.code == i.1 && G.maskCode == i.2) = true) :
    (guardedProximityTestParts.group t).any (firstFits first) =
      (L.k == first.k && L.h == first.h) := by
  simp only [codesFit, hs, hi, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hw
  have hc := hw.1.1
  have hz := hw.1.2
  simp only [beq_iff_eq] at hc hz
  simp only [hG, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hx
  simp [guardedProximityTestParts, hp, hG, hx.1, hx.2, hc, hz, firstFits]

end FlashVerify.Lane.Prox.K12Stages
