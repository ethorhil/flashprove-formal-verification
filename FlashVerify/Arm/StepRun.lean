import FlashVerify.Arm.Step
import FlashVerify.Arm.Trace

/-!
# Arm ties, piece A3b: a run of `armStepB` over a chain, taken apart

From `(ArmSeq bs (armStepB X lab ft bs)).runFrom wit k n (s, c) = some (s', c')`:

* the block fold: Compose's `steps ft ((bs.drop k).take n) bws s = some s'`, at the block witnesses
  `bwOf wit vss k` (the views read, the leaves' columns): what `Compose.run_of_steps` takes (A4b);
* the transcript: ONE `readRounds lab c` over all the blocks' declared rounds and all the witnesses'
  round items, giving the concatenated views and the carry `c'`: what A5a/A5b
  (`traceL_of_readRounds`, `stretch_of_readRounds`) take;
* the openings: every leaf of the run, in order, against the chain-wide `slotPlan` from `c.roots`.

Main names: `witsFrom`, `bwOf`, `readRounds_roots`, `slotPlan_append`, **`armRun_parts`**,
`armRun_whole` (from position 0 over all blocks).
-/

set_option autoImplicit false

namespace FlashVerify.Arm

open FlashVerify.Contract (ChainCarry BlockWit OpenedLeaf blockStep ArmSeq)
open FlashVerify.Lane.Head.RoundChannel (readRound readRounds rootsOf)
open VerifiableInference.Desc (Block OpenedColumn)

/-- The witnesses at positions `k, …, k + n - 1`. -/
def witsFrom (wit : ℕ → BlockWit) : ℕ → ℕ → List BlockWit
  | _, 0 => []
  | k, n + 1 => wit k :: witsFrom wit (k + 1) n

/-- The block witnesses `Compose.steps` is handed: the views read and the leaves' columns. -/
def bwOf (wit : ℕ → BlockWit) : List (List Fmt.RoundView) → ℕ → List Compose.BWit
  | [], _ => []
  | v :: vs, k => (v, (wit k).leaves.map colOfLeaf) :: bwOf wit vs (k + 1)

/-- **The reader's carry collects the roots sent**, in order. -/
theorem readRounds_roots (lab : ℕ) : ∀ (c c' : ChainCarry) (ds : List Fmt.DeclaredRound)
    (ws : List (List Fmt.ItemValue × ℕ)) (vs : List Fmt.RoundView),
    readRounds lab c ds ws = some (vs, c') → c'.roots = c.roots ++ ws.flatMap (fun w => rootsOf w.1)
  | c, c', [], [], vs, h => by
    simp only [readRounds, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; simp
  | c, c', d :: ds, w :: ws, vs, h => by
    obtain ⟨v, c1, vs', h1, h2, rfl⟩ := readRounds_cons_some lab c c' d ds w ws vs h
    obtain ⟨k, ch, blocks, -, -, -, -, rfl⟩ := readRound_some lab c d w v c1 h1
    rw [readRounds_roots lab _ c' ds ws vs' h2]
    simp [carryAfter, List.append_assoc]
  | _, _, [], _ :: _, _, h => by simp [readRounds] at h
  | _, _, _ :: _, [], _, h => by simp [readRounds] at h

/-- **The slots of two stretches of rounds** are the first's, then the second's from the roots
after the first. -/
theorem slotPlan_append (X : BCtx) : ∀ (roots : List ByteArray) (ds₁ ds₂ : List Fmt.DeclaredRound)
    (drs₁ drs₂ : List Fmt.Drawn) (ws₁ ws₂ : List (List Fmt.ItemValue × ℕ)),
    drs₁.length = ds₁.length → ws₁.length = ds₁.length →
    slotPlan X roots (ds₁ ++ ds₂) (drs₁ ++ drs₂) (ws₁ ++ ws₂) =
      slotPlan X roots ds₁ drs₁ ws₁ ++
        slotPlan X (roots ++ ws₁.flatMap (fun w => rootsOf w.1)) ds₂ drs₂ ws₂
  | roots, [], ds₂, [], drs₂, [], ws₂, _, _ => by simp [slotPlan]
  | roots, d :: ds₁, ds₂, R :: drs₁, ds₂', w :: ws₁, ws₂, h1, h2 => by
    simp only [List.cons_append, slotPlan, List.append_assoc]
    rw [slotPlan_append X _ ds₁ ds₂ drs₁ ds₂' ws₁ ws₂ (by simpa using h1) (by simpa using h2)]
    simp [List.append_assoc]
  | _, [], _, _ :: _, _, _, _, h1, _ => by simp at h1
  | _, [], _, [], _, _ :: _, _, _, h2 => by simp at h2
  | _, _ :: _, _, [], _, _, _, h1, _ => by simp at h1
  | _, _ :: _, _, _ :: _, _, [], _, _, h2 => by simp at h2

theorem forall₂_append {α β : Type} {R : α → β → Prop} : ∀ {l₁ l₃ : List α} {l₂ l₄ : List β},
    List.Forall₂ R l₁ l₂ → List.Forall₂ R l₃ l₄ → List.Forall₂ R (l₁ ++ l₃) (l₂ ++ l₄)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h₁ h₂, h => .cons h₁ (forall₂_append h₂ h)

/-- **A3b: a run of the arm over `n` blocks from position `k`, taken apart.** -/
theorem armRun_parts {S Cl : Type} (X : BCtx) (lab ft : ℕ) (bs : List (Block S Cl))
    (wit : ℕ → BlockWit) :
    ∀ (n k : ℕ) (s s' : S) (c c' : ChainCarry),
    (ArmSeq bs (armStepB X lab ft bs)).runFrom wit k n (s, c) = some (s', c') →
    ∃ vss : List (List Fmt.RoundView), vss.length = n ∧
      Compose.steps ft ((bs.drop k).take n) (bwOf wit vss k) s = some s' ∧
      readRounds lab c (((bs.drop k).take n).flatMap (·.rounds))
          ((witsFrom wit k n).flatMap (·.rounds)) = some (vss.flatten, c') ∧
      List.Forall₂ (fun p l => slotOK X p l = true)
        (slotPlan X c.roots (((bs.drop k).take n).flatMap (·.rounds))
          (vss.flatten.map (·.drawn)) ((witsFrom wit k n).flatMap (·.rounds)))
        ((witsFrom wit k n).flatMap (·.leaves))
  | 0, k, s, s', c, c', h => by
    have h' : some (s, c) = some (s', c') := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    refine ⟨[], rfl, ?_, ?_, ?_⟩
    · simp [bwOf, Compose.steps]
    · simp [witsFrom, readRounds]
    · simp [witsFrom, slotPlan]
  | n + 1, k, s, s', c, c', h => by
    have h' : Option.bind (α := S × ChainCarry) (β := S × ChainCarry)
        (armStepB X lab ft bs k (s, c) (wit k))
        (fun x => (ArmSeq bs (armStepB X lab ft bs)).runFrom wit (k + 1) n x) = some (s', c') := h
    rw [Option.bind_eq_some_iff] at h'
    obtain ⟨⟨s1, c1⟩, h1, h2⟩ := h'
    obtain ⟨b, vs, hb, hr, ho, -, hs⟩ := (armStepB_eq_some X lab ft bs k s s1 c c1 (wit k)).1 h1
    obtain ⟨vss, hl, hst, hrr, hop⟩ := armRun_parts X lab ft bs wit n (k + 1) s1 s' c1 c' h2
    have hk : k < bs.length := by
      rcases Nat.lt_or_ge k bs.length with hk | hk
      · exact hk
      · rw [List.getElem?_eq_none hk] at hb; cases hb
    have hdrop : (bs.drop k).take (n + 1) = b :: (bs.drop (k + 1)).take n := by
      rw [List.drop_eq_getElem_cons hk, List.take_succ_cons]
      rw [List.getElem?_eq_getElem hk] at hb
      cases hb
      rfl
    obtain ⟨lw, lv⟩ := readRounds_length lab c c1 b.rounds (wit k).rounds vs hr
    have hroots := readRounds_roots lab c c1 b.rounds (wit k).rounds vs hr
    refine ⟨vs :: vss, by simp [hl], ?_, ?_, ?_⟩
    · rw [hdrop]
      simp only [bwOf, Compose.steps, hs, Option.bind_some]
      exact hst
    · rw [hdrop]
      simp only [List.flatMap_cons, witsFrom, List.flatten_cons]
      exact (readRounds_append_some lab c c' b.rounds _ (wit k).rounds _ _ lw).2
        ⟨vs, c1, vss.flatten, hr, hrr, rfl⟩
    · rw [hdrop]
      simp only [List.flatMap_cons, witsFrom, List.flatten_cons, List.map_append]
      rw [slotPlan_append X c.roots b.rounds _ (vs.map (·.drawn)) _ (wit k).rounds _
        (by simp [lv]) lw, ← hroots]
      exact forall₂_append (opensOK_spec ho) hop

/-- **The whole chain**: a run from position 0 over all of `bs`. -/
theorem armRun_whole {S Cl : Type} (X : BCtx) (lab ft : ℕ) (bs : List (Block S Cl))
    (wit : ℕ → BlockWit) (s s' : S) (c c' : ChainCarry)
    (h : (ArmSeq bs (armStepB X lab ft bs)).runFrom wit 0 bs.length (s, c) = some (s', c')) :
    ∃ vss : List (List Fmt.RoundView), vss.length = bs.length ∧
      Compose.steps ft bs (bwOf wit vss 0) s = some s' ∧
      readRounds lab c (bs.flatMap (·.rounds)) ((witsFrom wit 0 bs.length).flatMap (·.rounds)) =
        some (vss.flatten, c') ∧
      List.Forall₂ (fun p l => slotOK X p l = true)
        (slotPlan X c.roots (bs.flatMap (·.rounds)) (vss.flatten.map (·.drawn))
          ((witsFrom wit 0 bs.length).flatMap (·.rounds)))
        ((witsFrom wit 0 bs.length).flatMap (·.leaves)) := by
  have := armRun_parts X lab ft bs wit bs.length 0 s s' c c' h
  simpa only [List.drop_zero, List.take_length] using this

end FlashVerify.Arm
