import FlashVerify.Contract.State
import Johnson.Desc.RunLaws
import Johnson.Desc.BlockLaws
import Johnson.Desc.Link.OneChainFileDescription

/-!
# Step 4.3: composition laws for upstream's block fold (docs/step4-plan.md, 4.3)

The direction a circuit needs: **from per-block steps to upstream's fold.** Each block is handed
its own rounds and its own columns (a witness `(rs, cols)`), and its step must take all the columns
it is handed (`Contract.blockStep`). Then the views made by concatenating the witnesses go through
`foldBlocks`, `chainAt`, a link's flat list and a chain's flat list, with nothing left over.

* `roundsFit_length`, `step_append`: a step that takes all its columns takes the same ones when
  more follow.
* `steps`: a list of blocks run on a list of witnesses (`Option`); `steps_append`.
* `foldBlocks_of_steps`, **`chainAt_of_steps`**: the fold over the concatenated witnesses ends at
  the same state with nothing left over. This settles `chainAt`'s "nothing left over" by the views'
  construction (the former `Ledger.ViewsAreReads`).
* `blocksSeq`, `runFrom_blocksSeq`: the same as a carried sequence (`Contract.SeqSpec`), position
  `j` running block `j`; `Runs` of it gives `steps`.
* `claimsInBy_of_runs` / `runs_of_claimsInBy`: the claim phase (`Contract.claimSeq`) runs exactly
  when upstream's `claimsInBy` gives the claims; `afterIn` likewise (`Contract.afterSeq`).
* `step_roundless'`, `blockStep_withPlan`: frame blocks and the record updates `planOk := …` of
  `Link.blocksInOrder` and `Chain.blocksInOrder`.
* **`link_steps`**, **`chain_steps`**: a link's and a chain's flat list from their parts.
* Frame lemmas: `lift_frame` (a lifted block leaves every field its `set` does not touch), and
  `steps_keeps` (a relation every block keeps is kept by the run).
* `one_run_of_fold`: the link file's one-chain decision (`OneChainFileDescription.run`) from its
  fold and its three tests (the one-chain twin of `Contract.run_of_folds`).

All lemmas are generic (any `S`, `Cl`, blocks); nothing names a kind, a file or the stored files.
-/

namespace FlashVerify.Compose

open VerifiableInference.Desc
open FlashVerify.Contract

variable {S Cl : Type}

/-- A block's witness: its rounds as the view shows them, and its opened columns. -/
abbrev BWit : Type := List Fmt.RoundView × List OpenedColumn

/-! ## 1. One step -/

/-- `roundsFit` says yes only at lists of the same length. -/
theorem roundsFit_length : ∀ (ds : List Fmt.DeclaredRound) (rs : List Fmt.RoundView),
    roundsFit ds rs = true → rs.length = ds.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [roundsFit] at h
  | _ :: _, [], h => by simp [roundsFit] at h
  | _ :: ds, _ :: rs, h => by
    simp only [roundsFit, Bool.and_eq_true] at h
    simp [roundsFit_length ds rs h.2]

/-- `blockStep` as an equation on `Block.step`. -/
theorem blockStep_eq_some {ft : ℕ} {b : Block S Cl} {s s' : S} {w : BWit} :
    blockStep ft b s w = some s' ↔ b.step ft s w.1 w.2 = .ok (s', w.2.length) := by
  unfold blockStep
  constructor
  · intro h
    split at h
    · rename_i s'' k hs
      split at h
      · rename_i hk
        cases h
        rw [hs, hk]
      · cases h
    · cases h
  · intro h
    rw [h]
    simp

/-- A step that takes all its columns has rounds of its declared length. -/
theorem rounds_length_of_step {ft : ℕ} {b : Block S Cl} {s s' : S} {w : BWit}
    (h : blockStep ft b s w = some s') : w.1.length = b.rounds.length :=
  roundsFit_length _ _ (Block.step_ok.1 (blockStep_eq_some.1 h)).1

/-- **A step that takes all its columns takes the same ones when more follow.** -/
theorem step_append {ft : ℕ} {b : Block S Cl} {s s' : S} {w : BWit} (more : List OpenedColumn)
    (h : blockStep ft b s w = some s') :
    b.step ft s w.1 (w.2 ++ more) = .ok (s', w.2.length) := by
  obtain ⟨h1, h2, h3, h4⟩ := Block.step_ok.1 (blockStep_eq_some.1 h)
  have ht : (w.2 ++ more).take w.2.length = w.2.take w.2.length := by simp
  exact Block.step_ok.2 ⟨h1, by rw [ht]; exact h2, by rw [ht]; exact h3, h4⟩

/-! ## 2. A list of blocks on a list of witnesses -/

/-- The blocks run one after another, each on its own witness; `none` if a step refuses or the
lists differ in length. -/
def steps (ft : ℕ) : List (Block S Cl) → List BWit → S → Option S
  | [], [], s => some s
  | b :: bs, w :: ws, s => (blockStep ft b s w).bind (steps ft bs ws)
  | _, _, _ => none

theorem steps_length {ft : ℕ} : ∀ {bs : List (Block S Cl)} {ws : List BWit} {s e : S},
    steps ft bs ws s = some e → ws.length = bs.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [steps] at h
  | _ :: _, [], _, _, h => by simp [steps] at h
  | _ :: _, _ :: _, s, e, h => by
    simp only [steps, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    simp [steps_length h]

/-- **Two lists run one after the other.** -/
theorem steps_append {ft : ℕ} : ∀ (b₁ : List (Block S Cl)) (b₂ : List (Block S Cl))
    (w₁ w₂ : List BWit) (s : S), w₁.length = b₁.length →
    steps ft (b₁ ++ b₂) (w₁ ++ w₂) s = (steps ft b₁ w₁ s).bind (steps ft b₂ w₂)
  | [], _, [], _, _, _ => rfl
  | [], _, _ :: _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, h => by simp at h
  | b :: b₁, b₂, w :: w₁, w₂, s, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, steps]
    cases blockStep ft b s w with
    | none => rfl
    | some s' => exact steps_append b₁ b₂ w₁ w₂ s' h

/-- Of `steps_append`, the direction a proof uses. -/
theorem steps_append_of {ft : ℕ} {b₁ b₂ : List (Block S Cl)} {w₁ w₂ : List BWit} {s s' e : S}
    (h₁ : steps ft b₁ w₁ s = some s') (h₂ : steps ft b₂ w₂ s' = some e) :
    steps ft (b₁ ++ b₂) (w₁ ++ w₂) s = some e := by
  rw [steps_append b₁ b₂ w₁ w₂ s (steps_length h₁), h₁]
  exact h₂

/-- The rounds of a list of witnesses, in order. -/
def roundsOf (ws : List BWit) : List Fmt.RoundView := ws.flatMap (·.1)

/-- The columns of a list of witnesses, in order. -/
def colsOf (ws : List BWit) : List OpenedColumn := ws.flatMap (·.2)

/-- **The fold over the concatenated witnesses** ends where the steps end, and leaves exactly what
follows them. -/
theorem foldBlocks_of_steps (ft : ℕ) : ∀ (bs : List (Block S Cl)) (ws : List BWit) (s e : S)
    (rs : List Fmt.RoundView) (cs : List OpenedColumn), steps ft bs ws s = some e →
    foldBlocks ft bs s (roundsOf ws ++ rs) (colsOf ws ++ cs) = .ok (e, rs, cs)
  | [], [], s, e, rs, cs, h => by
    simp only [steps, Option.some.injEq] at h
    subst h
    rfl
  | [], _ :: _, _, _, _, _, h => by simp [steps] at h
  | _ :: _, [], _, _, _, _, h => by simp [steps] at h
  | b :: bs, w :: ws, s, e, rs, cs, h => by
    simp only [steps, Option.bind_eq_some_iff] at h
    obtain ⟨s', hs, h⟩ := h
    have hl := rounds_length_of_step hs
    rw [show roundsOf (w :: ws) = w.1 ++ roundsOf ws from rfl,
      show colsOf (w :: ws) = w.2 ++ colsOf ws from rfl, List.append_assoc, List.append_assoc]
    apply foldBlocks_cons_ok.2
    have ht : (w.1 ++ (roundsOf ws ++ rs)).take b.rounds.length = w.1 := by
      rw [← hl]; simp
    have hd : (w.1 ++ (roundsOf ws ++ rs)).drop b.rounds.length = roundsOf ws ++ rs := by
      rw [← hl]; simp
    refine ⟨by rw [ht, hl], s', w.2.length, ?_, ?_⟩
    · rw [ht]; exact step_append _ hs
    · rw [hd, List.drop_left]
      exact foldBlocks_of_steps ft bs ws s' e rs cs h

/-- The view made of a list of witnesses. -/
def viewOf (ws : List BWit) : Fmt.View := ⟨roundsOf ws, colsOf ws⟩

/-- **A chain's fold at the view of its witnesses**: nothing is left over, by construction. -/
theorem chainAt_of_steps (name : String) (ft : ℕ) {bs : List (Block S Cl)} {ws : List BWit}
    {s e : S} (hne : bs ≠ []) (h : steps ft bs ws s = some e) :
    chainAt name ft bs s (viewOf ws) = .ok e := by
  apply chainAt_ok.2
  refine ⟨by cases bs with | nil => exact absurd rfl hne | cons _ _ => rfl, ?_⟩
  have := foldBlocks_of_steps ft bs ws s e [] [] h
  simpa [viewOf] using this

/-- The empty round that `runCore` lays behind the first view. -/
def sealRound : Fmt.RoundView := ⟨[], ⟨[], [], [], none⟩⟩

/-- **The first chain's view**: if the witnesses' rounds end in the empty sealing round, the
view without it, with the round put back by `withEmptySealRound`, is the witnesses' view. -/
theorem withEmptySealRound_of (ws : List BWit) (R : List Fmt.RoundView)
    (hR : roundsOf ws = R ++ [sealRound]) :
    withEmptySealRound ⟨R, colsOf ws⟩ = viewOf ws := by
  simp only [withEmptySealRound, viewOf, hR]
  rfl

/-! ## 3. The block list as a carried sequence -/

/-- **The flat list of a chain as a carried sequence:** position `j` runs block `j` on its
witness. -/
def blocksSeq (ft : ℕ) (bs : List (Block S Cl)) : SeqSpec where
  σ := S
  ω := fun _ => BWit
  step := fun j s w =>
    match bs[j]? with
    | none => none
    | some b => blockStep ft b s w
  len := bs.length
  inh := fun _ => ⟨([], [])⟩

/-- A run of the sequence from position `k` is `steps` on the blocks from `k` on. -/
theorem runFrom_blocksSeq (ft : ℕ) (bs : List (Block S Cl)) (ws : ∀ j, (blocksSeq ft bs).ω j) :
    ∀ (n k : ℕ) (s : S), k + n = bs.length →
      (blocksSeq ft bs).runFrom ws k n s =
        steps ft (bs.drop k) ((List.range n).map fun i => ws (k + i)) s
  | 0, k, s, h => by
    rw [Nat.add_zero] at h
    subst h
    show some s = steps ft (bs.drop bs.length) [] s
    rw [List.drop_length]
    rfl
  | n + 1, k, s, h => by
    have hk : k < bs.length := by omega
    have hd : bs.drop k = bs[k] :: bs.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [hd, List.range_succ_eq_map, List.map_cons, List.map_map]
    show (match bs[k]? with | none => none | some b => blockStep ft b s (ws k)).bind
        ((blocksSeq ft bs).runFrom ws (k + 1) n) = _
    rw [List.getElem?_eq_getElem hk]
    simp only [steps, Nat.add_zero]
    cases blockStep ft bs[k] s (ws k) with
    | none => rfl
    | some s' =>
      show (blocksSeq ft bs).runFrom ws (k + 1) n s' = _
      rw [runFrom_blocksSeq ft bs ws n (k + 1) s' (by omega)]
      congr 2
      funext i
      rw [show k + 1 + i = k + (i + 1) by omega]
      rfl

/-- **A whole run of the sequence is `steps`** on the witnesses at positions `0 … len − 1`. -/
theorem steps_of_runs {ft : ℕ} {bs : List (Block S Cl)} {s e : S}
    (h : (blocksSeq ft bs).Runs s e) :
    ∃ ws : List BWit, ws.length = bs.length ∧ steps ft bs ws s = some e := by
  obtain ⟨ws, hws⟩ := h
  refine ⟨(List.range bs.length).map fun i => ws (0 + i), by simp, ?_⟩
  have := runFrom_blocksSeq ft bs ws bs.length 0 s (by simp)
  rw [List.drop_zero] at this
  have hws' : (blocksSeq ft bs).runFrom ws 0 bs.length s = some e := hws
  rw [this] at hws'
  exact hws'

/-- **The chain from a run of its sequence**: some witnesses, whose view the chain folds to the
run's end with nothing left over. -/
theorem chainAt_of_runs (name : String) (ft : ℕ) {bs : List (Block S Cl)} {s e : S}
    (hne : bs ≠ []) (h : (blocksSeq ft bs).Runs s e) :
    ∃ ws : List BWit, ws.length = bs.length ∧ chainAt name ft bs s (viewOf ws) = .ok e := by
  obtain ⟨ws, hl, hs⟩ := steps_of_runs h
  exact ⟨ws, hl, chainAt_of_steps name ft hne hs⟩

/-! ## 4. Claim runs and runs behind the batching -/

theorem toOption_eq_some {ε α : Type} {x : Except ε α} {a : α} :
    x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]

/-- The claim gatherer's fold at a refusal stays there. -/
theorem claimsFold_error (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (e : String) : ∀ order : List (ℕ × String),
    order.foldl (fun (acc : Except String (List Cl × S)) o =>
      acc.bind fun x => claimsInStep each bs x o) (.error e) = .error e
  | [] => rfl
  | _ :: l => claimsFold_error each bs e l

/-- A run of the claim phase from position `k` is upstream's fold over the order from `k` on. -/
theorem runFrom_claimSeq (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (ws : ∀ j, (claimSeq each bs order).ω j) :
    ∀ (n k : ℕ) (x : List Cl × S), k + n = order.length →
      (claimSeq each bs order).runFrom ws k n x =
        ((order.drop k).foldl (fun (acc : Except String (List Cl × S)) o =>
          acc.bind fun x => claimsInStep each bs x o) (.ok x)).toOption
  | 0, k, x, h => by
    rw [Nat.add_zero] at h
    subst h
    show some x = ((order.drop order.length).foldl (fun (acc : Except String (List Cl × S)) o =>
      acc.bind fun x => claimsInStep each bs x o) (Except.ok x)).toOption
    rw [List.drop_length]
    rfl
  | n + 1, k, x, h => by
    have hk : k < order.length := by omega
    rw [List.drop_eq_getElem_cons hk, List.foldl_cons]
    show (claimStep each bs order k x).bind ((claimSeq each bs order).runFrom ws (k + 1) n) = _
    unfold claimStep
    rw [List.getElem?_eq_getElem hk]
    show (claimsInStep each bs x order[k]).toOption.bind _ = _
    cases hc : claimsInStep each bs x order[k] with
    | error e =>
      show none = _
      rw [show ((Except.ok x : Except String (List Cl × S)).bind fun x =>
        claimsInStep each bs x order[k]) = .error e from hc, claimsFold_error]
      rfl
    | ok y =>
      show (claimSeq each bs order).runFrom ws (k + 1) n y = _
      rw [runFrom_claimSeq each bs order ws n (k + 1) y (by omega)]
      rw [show ((Except.ok x : Except String (List Cl × S)).bind fun x =>
        claimsInStep each bs x order[k]) = .ok y from hc]

/-- **The claim phase runs exactly when upstream's gatherer gives the claims.** -/
theorem claimSeq_runs_iff (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (s : S) (z : List Cl × S) :
    (claimSeq each bs order).Runs ([], s) z ↔ claimsInBy each bs order s = .ok z := by
  have hrun := runFrom_claimSeq each bs order (fun _ => ()) order.length 0 ([], s) (by simp)
  rw [List.drop_zero] at hrun
  have hany : ∀ ws : ∀ j, (claimSeq each bs order).ω j,
      (claimSeq each bs order).runFrom ws 0 order.length ([], s) =
        (claimSeq each bs order).runFrom (fun _ => ()) 0 order.length ([], s) :=
    fun ws => SeqSpec.runFrom_congr _ _ _ _ _ _ fun _ _ _ => rfl
  constructor
  · rintro ⟨ws, h⟩
    have h' : (claimSeq each bs order).runFrom ws 0 order.length ([], s) = some z := h
    rw [hany, hrun] at h'
    exact toOption_eq_some.1 h'
  · intro h
    refine ⟨fun _ => (), ?_⟩
    show (claimSeq each bs order).runFrom (fun _ => ()) 0 order.length ([], s) = some z
    rw [hrun]
    exact toOption_eq_some.2 h

/-- One run behind the batching, as `afterIn` writes it. -/
def afterF (bs : List (Block S Cl)) (acc : Except String S) (o : ℕ × String) : Except String S :=
  acc.bind fun x =>
    (named (o.2 ++ ": no such run") ((bs[o.1]?).bind fun b => b.after.lookup o.2)).bind fun run =>
      match run x with
      | .ok y => .ok y
      | .error e => .error (o.2 ++ ": " ++ e)

theorem afterIn_eq (bs : List (Block S Cl)) (order : List (ℕ × String)) (s : S) :
    afterIn bs order s = order.foldl (afterF bs) (.ok s) := rfl

theorem afterFold_error (bs : List (Block S Cl)) (e : String) : ∀ order : List (ℕ × String),
    order.foldl (afterF bs) (.error e) = .error e
  | [] => rfl
  | _ :: l => afterFold_error bs e l

theorem afterF_ok (bs : List (Block S Cl)) (x : S) (o : ℕ × String) :
    (afterF bs (.ok x) o).toOption =
      match (bs[o.1]?).bind fun b => b.after.lookup o.2 with
      | none => none
      | some run => (run x).toOption := by
  unfold afterF
  cases (bs[o.1]?).bind fun b => b.after.lookup o.2 with
  | none => rfl
  | some run =>
    cases hr : run x <;> simp [hr, Except.toOption, Except.bind, named]

theorem runFrom_afterSeq (bs : List (Block S Cl)) (order : List (ℕ × String))
    (ws : ∀ j, (afterSeq bs order).ω j) :
    ∀ (n k : ℕ) (s : S), k + n = order.length →
      (afterSeq bs order).runFrom ws k n s = ((order.drop k).foldl (afterF bs) (.ok s)).toOption
  | 0, k, s, h => by
    rw [Nat.add_zero] at h
    subst h
    show some s = ((order.drop order.length).foldl (afterF bs) (Except.ok s)).toOption
    rw [List.drop_length]
    rfl
  | n + 1, k, s, h => by
    have hk : k < order.length := by omega
    rw [List.drop_eq_getElem_cons hk, List.foldl_cons]
    show (afterStep bs order k s).bind ((afterSeq bs order).runFrom ws (k + 1) n) = _
    have hs : afterStep bs order k s = (afterF bs (.ok s) order[k]).toOption := by
      unfold afterStep
      rw [List.getElem?_eq_getElem hk, afterF_ok]
      rfl
    rw [hs]
    cases hc : afterF bs (.ok s) order[k] with
    | error e =>
      show none = _
      rw [afterFold_error]
      rfl
    | ok y =>
      show (afterSeq bs order).runFrom ws (k + 1) n y = _
      rw [runFrom_afterSeq bs order ws n (k + 1) y (by omega)]

/-- **The runs behind the batching run exactly when upstream's `afterIn` says yes.** -/
theorem afterSeq_runs_iff (bs : List (Block S Cl)) (order : List (ℕ × String)) (s s' : S) :
    (afterSeq bs order).Runs s s' ↔ afterIn bs order s = .ok s' := by
  have hrun := runFrom_afterSeq bs order (fun _ => ()) order.length 0 s (by simp)
  rw [List.drop_zero] at hrun
  rw [afterIn_eq]
  have hany : ∀ ws : ∀ j, (afterSeq bs order).ω j,
      (afterSeq bs order).runFrom ws 0 order.length s =
        (afterSeq bs order).runFrom (fun _ => ()) 0 order.length s :=
    fun ws => SeqSpec.runFrom_congr _ _ _ _ _ _ fun _ _ _ => rfl
  constructor
  · rintro ⟨ws, h⟩
    have h' : (afterSeq bs order).runFrom ws 0 order.length s = some s' := h
    rw [hany, hrun] at h'
    exact toOption_eq_some.1 h'
  · intro h
    refine ⟨fun _ => (), ?_⟩
    show (afterSeq bs order).runFrom (fun _ => ()) 0 order.length s = some s'
    rw [hrun]
    exact toOption_eq_some.2 h

/-! ## 5. Frame blocks, record updates, links and chains -/

/-- A record update that only sets `planOk` leaves the step as it is. -/
theorem step_withPlan (ft : ℕ) (b : Block S Cl) (p : Bool) :
    ({ b with planOk := p } : Block S Cl).step ft = b.step ft := rfl

theorem blockStep_withPlan (ft : ℕ) (b : Block S Cl) (p : Bool) :
    blockStep ft ({ b with planOk := p } : Block S Cl) = blockStep ft b := rfl

/-- **A frame block** on the empty witness is its record change. -/
theorem blockStep_roundless (ft : ℕ) (name : String) (chain : ℕ) (link : Option ℕ) (piece : ℕ)
    (f : S → Except String S) (s : S) :
    blockStep ft (roundlessBlock (Cl := Cl) name chain link piece f) s ([], []) = (f s).toOption := by
  unfold blockStep
  rw [step_roundless]
  cases f s <;> rfl

/-- A frame block's one witness. -/
def frameWit : BWit := ([], [])

/-- `Link.runBehind` from the tests and the runs behind the batching. -/
theorem runBehind_of {L : Link S Cl} {s s' : S} (ht : L.tests s = .ok ())
    (ha : (afterSeq L.hear L.orderAfter).Runs s s') : L.runBehind s = .ok s' := by
  unfold Link.runBehind
  rw [ht]
  exact (afterSeq_runs_iff _ _ _ _).1 ha

/-- **A link's flat list from its parts**: laid; the hear blocks; the batching on its claims; the
tests behind the adding and the runs behind the batching; the closing blocks; cleared. The batching
gadget's own step is handed `claimsInBy L.each L.hear L.order`, which `claimSeq_runs_iff` ties to
the claim phase as a carried sequence. -/
theorem link_steps (ft : ℕ) (L : Link S Cl) {s s₀ s₁ s₂ s₃ s₄ e : S}
    {wh wc : List BWit} {wb : BWit}
    (hlay : L.lay s = .ok s₀) (hhear : steps ft L.hear wh s₀ = some s₁)
    (hbatch : blockStep ft (L.batch (claimsInBy L.each L.hear L.order)) s₁ wb = some s₂)
    (hbehind : L.runBehind s₂ = .ok s₃) (hclose : steps ft L.close wc s₃ = some s₄)
    (hclear : L.clear s₄ = .ok e) :
    steps ft L.blocksInOrder (frameWit :: wh ++ [wb, frameWit] ++ wc ++ [frameWit]) s = some e := by
  unfold Link.blocksInOrder
  have hl : steps ft [({ roundlessBlock (Cl := Cl) (L.name ++ ": laid") L.chain (some L.number) 0
      L.lay with planOk := orderOk L.hear L.order && orderAfterOk L.hear L.orderAfter &&
        L.close.all Block.hasNoClaimsAndNothingAfter &&
        (L.batch (claimsInBy L.each L.hear L.order)).hasNoClaimsAndNothingAfter } : Block S Cl)]
      [frameWit] s = some s₀ := by
    simp only [steps, blockStep_withPlan, frameWit, blockStep_roundless, hlay, Except.toOption,
      Option.bind_some]
  have hm : steps ft [L.batch (claimsInBy L.each L.hear L.order),
      roundlessBlock (L.name ++ ": behind the batching") L.chain (some L.number) (L.hear.length + 2)
        L.runBehind] [wb, frameWit] s₁ = some s₃ := by
    simp only [steps, hbatch, Option.bind_some, frameWit, blockStep_roundless, hbehind,
      Except.toOption]
  have he : steps ft [(roundlessBlock (L.name ++ ": cleared") L.chain (some L.number)
      (L.hear.length + L.close.length + 3) L.clear : Block S Cl)] [frameWit] s₄ = some e := by
    simp only [steps, frameWit, blockStep_roundless, hclear, Except.toOption, Option.bind_some]
  rw [show (frameWit :: wh ++ [wb, frameWit] ++ wc ++ [frameWit] : List BWit) =
      [frameWit] ++ wh ++ [wb, frameWit] ++ wc ++ [frameWit] from rfl]
  rw [show (_ :: L.hear ++ _ ++ L.close ++ _ : List (Block S Cl)) =
      [_] ++ L.hear ++ _ ++ L.close ++ _ from rfl]
  exact steps_append_of (steps_append_of (steps_append_of (steps_append_of hl hhear) hm) hclose) he

/-- The block of a chain's flat list outside the links (`Chain.blocksInOrder`'s `bare`) steps as
the block. -/
theorem blockStep_bare (ft : ℕ) (b : Block S Cl) :
    blockStep ft ({ b with planOk := b.planOk && b.hasNoClaimsAndNothingAfter } : Block S Cl) =
      blockStep ft b := rfl

theorem steps_map_bare (ft : ℕ) : ∀ (bs : List (Block S Cl)) (ws : List BWit) (s : S),
    steps ft (bs.map fun b => ({ b with planOk := b.planOk && b.hasNoClaimsAndNothingAfter } :
      Block S Cl)) ws s = steps ft bs ws s
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: bs, w :: ws, s => by
    simp only [List.map_cons, steps, blockStep_bare]
    cases blockStep ft b s w with
    | none => rfl
    | some s' => exact steps_map_bare ft bs ws s'

/-- `steps` over a `flatMap` of lists, one witness list per piece. -/
theorem steps_flatMap {α : Type} (ft : ℕ) (f : α → List (Block S Cl)) :
    ∀ (xs : List α) (wss : List (List BWit)) (s : S) (ss : List S) (hl : xs.length = wss.length)
      (hs : ss.length = xs.length + 1), ss.head? = some s →
      (∀ i (hi : i < xs.length), steps ft (f xs[i]) (wss[i]'(by omega)) (ss[i]'(by omega)) =
        some (ss[i + 1]'(by omega))) →
      steps ft (xs.flatMap f) wss.flatten s = ss.getLast?
  | [], [], s, ss, _, hs, h0, _ => by
    match ss, hs with
    | [x], _ => simp at h0; subst h0; rfl
  | [], _ :: _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | x :: xs, ws :: wss, s, ss, hl, hs, h0, hstep => by
    match ss, hs with
    | t :: ts, hs' =>
      simp only [List.head?_cons, Option.some.injEq] at h0
      subst h0
      have h1 := hstep 0 (by simp)
      simp only [List.getElem_cons_zero] at h1
      have hts : ts ≠ [] := by
        intro h; subst h; simp at hs'
      obtain ⟨u, us, rfl⟩ := List.exists_cons_of_ne_nil hts
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
      rw [List.flatMap_cons, List.flatten_cons,
        steps_append _ _ _ _ _ (by rw [steps_length h1]), h1, Option.bind_some]
      rw [List.getLast?_cons_cons]
      exact steps_flatMap ft f xs wss u (u :: us) (by simpa using hl) (by simpa using hs') rfl
        fun i hi => by simpa using hstep (i + 1) (by simpa using hi)

/-- **A chain's flat list from its parts**: first, front, links, back, last. The links' part is
taken as one run (`hlinks`, e.g. by `steps_flatMap` and `link_steps`). -/
theorem chain_steps (ft : ℕ) (c : Chain S Cl) {s s₁ s₂ s₃ s₄ e : S}
    {wf : BWit} {wfr wl wb : List BWit} {wL : BWit}
    (hfirst : blockStep ft c.first s wf = some s₁) (hfront : steps ft c.front wfr s₁ = some s₂)
    (hlinks : steps ft (c.links.flatMap Link.blocksInOrder) wl s₂ = some s₃)
    (hback : steps ft c.back wb s₃ = some s₄) (hlast : blockStep ft c.last s₄ wL = some e) :
    steps ft c.blocksInOrder (wf :: wfr ++ wl ++ wb ++ [wL]) s = some e := by
  rw [Chain.flat_eq]
  have h1 : steps ft [c.first.asBare] [wf] s = some s₁ := by
    simp only [steps, Block.asBare, blockStep_bare, hfirst, Option.bind_some]
  have h2 : steps ft (c.front.map Block.asBare) wfr s₁ = some s₂ := by
    unfold Block.asBare; rw [steps_map_bare]; exact hfront
  have h4 : steps ft (c.back.map Block.asBare) wb s₃ = some s₄ := by
    unfold Block.asBare; rw [steps_map_bare]; exact hback
  have h5 : steps ft [c.last.asBare] [wL] s₄ = some e := by
    simp only [steps, Block.asBare, blockStep_bare, hlast, Option.bind_some]
  rw [show (wf :: wfr ++ wl ++ wb ++ [wL] : List BWit) = [wf] ++ wfr ++ wl ++ wb ++ [wL] from rfl,
    show (c.first.asBare :: c.front.map Block.asBare ++ c.links.flatMap Link.blocksInOrder ++
      c.back.map Block.asBare ++ [c.last.asBare]) = [c.first.asBare] ++ c.front.map Block.asBare ++
        c.links.flatMap Link.blocksInOrder ++ c.back.map Block.asBare ++ [c.last.asBare] from rfl]
  exact steps_append_of (steps_append_of (steps_append_of (steps_append_of h1 h2) hlinks) h4) h5

/-! ## 6. Frame lemmas -/

/-- **Frame rule for a lifted block.** If `set` leaves a field `other` alone, the lifted block's
step leaves it alone. -/
theorem lift_frame {T U : Type} (get : T → S) (set : T → S → T) (other : T → U)
    (hset : ∀ t s, other (set t s) = other t) (b : Block S Cl) (ft : ℕ) (t t' : T) (w : BWit)
    (h : blockStep ft (Block.lift get set b) t w = some t') : other t' = other t := by
  have h' := blockStep_eq_some.1 h
  rw [step_lift] at h'
  cases hb : b.step ft (get t) w.1 w.2 with
  | error e => rw [hb] at h'; cases h'
  | ok p =>
    rw [hb] at h'
    have := Except.ok.inj h'
    simp only [Prod.mk.injEq] at this
    rw [← this.1, hset]

/-- … and the lifted block's step at `t` is the inner block's at `get t`, laid back. -/
theorem lift_blockStep {T : Type} (get : T → S) (set : T → S → T) (b : Block S Cl) (ft : ℕ)
    (t : T) (w : BWit) :
    blockStep ft (Block.lift get set b) t w = (blockStep ft b (get t) w).map (set t) := by
  unfold blockStep
  rw [step_lift]
  cases b.step ft (get t) w.1 w.2 with
  | error e => rfl
  | ok p =>
    show (if p.2 = w.2.length then some (set t p.1) else none) =
      (if p.2 = w.2.length then some p.1 else none).map (set t)
    split <;> rfl

/-- **A relation that every block keeps is kept by the run** (reflexive and transitive). -/
theorem steps_keeps (ft : ℕ) (R : S → S → Prop) (hrefl : ∀ s, R s s)
    (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ (bs : List (Block S Cl)) (ws : List BWit) (s e : S),
      (∀ b ∈ bs, ∀ s w s', blockStep ft b s w = some s' → R s s') →
      steps ft bs ws s = some e → R s e
  | [], [], s, e, _, h => by simp only [steps, Option.some.injEq] at h; subst h; exact hrefl s
  | [], _ :: _, _, _, _, h => by simp [steps] at h
  | _ :: _, [], _, _, _, h => by simp [steps] at h
  | b :: bs, w :: ws, s, e, hb, h => by
    simp only [steps, Option.bind_eq_some_iff] at h
    obtain ⟨s', hs, h⟩ := h
    exact htrans _ _ _ (hb b (by simp) s w s' hs)
      (steps_keeps ft R hrefl htrans bs ws s' e (fun b' hb' => hb b' (by simp [hb'])) h)

/-! ## 7. The link file's one-chain decision -/

/-- **The one-chain decision from its fold** (`OneChainFileDescription.runEnd`; the link file):
the plan word, the instance test, the view's words, the chain's fold and the last test. -/
theorem one_run_of_fold {Xi : Type} (F : OneChainFileDescription Xi) (x : Xi) (v : Fmt.View)
    (e : F.S) (hp : F.planWord = none) (ho : F.okStart x = true)
    (hw : viewWordsBelowPrime v = true)
    (hc : chainAt "the chain" 0 F.chain.blocksInOrder (F.start x) v = .ok e)
    (hf : F.fin x e = true) : F.run x v = true := by
  unfold OneChainFileDescription.run OneChainFileDescription.runEnd
  rw [hp]
  simp only [need, ho, hw, ↓reduceIte, hc, hf, bind, Except.bind, pure, Except.pure,
    Except.isOk, Except.toBool]

/-! ## 8. The proof and key files' decision from three runs -/

/-- A chain's flat list is never empty (its first block heads it). -/
theorem Chain.blocksInOrder_ne_nil (c : Chain S Cl) : c.blocksInOrder ≠ [] := by
  simp [Chain.blocksInOrder]

/-- **The three-chain decision from the chains' steps** (`runCore`, proof and key files). The
views are the witnesses' views; the first chain's witnesses end in the empty sealing round, which
`runCore` puts back. With `ArmEnds` (the plan test, the instance test, the views' words, the third
chain's start, the last test) the description says yes. Nothing is left over by construction. -/
theorem run_of_steps {Xi : Type} (F : FileDescription Xi) (x : Xi)
    (ws₁ ws₂ ws₃ : List BWit) (R₁ : List Fmt.RoundView) (hseal : roundsOf ws₁ = R₁ ++ [sealRound])
    {e₁ : F.S₁} {e₂ : F.S₂} {s₃ e₃ : F.S₃}
    (h₁ : steps 0 F.first.blocksInOrder ws₁ (F.start₁ (F.pub x)) = some e₁)
    (h₂ : steps 0 F.shared.blocksInOrder ws₂ (F.start₂ (F.pub x)) = some e₂)
    (h₃ : steps F.lastChainFirstTreeNumber F.second.blocksInOrder ws₃ s₃ = some e₃)
    (he : ArmEnds F x e₁ e₂ s₃ e₃ ⟨R₁, colsOf ws₁⟩ (viewOf ws₂) (viewOf ws₃)) :
    F.run x ⟨R₁, colsOf ws₁⟩ (viewOf ws₂) (viewOf ws₃) = true := by
  apply run_of_folds
  refine ⟨e₁, e₂, s₃, e₃, ?_, ?_, ?_, he⟩
  · rw [withEmptySealRound_of ws₁ R₁ hseal]
    exact chainAt_of_steps _ 0 (Chain.blocksInOrder_ne_nil _) h₁
  · exact chainAt_of_steps _ 0 (Chain.blocksInOrder_ne_nil _) h₂
  · exact chainAt_of_steps _ _ (Chain.blocksInOrder_ne_nil _) h₃

end FlashVerify.Compose
