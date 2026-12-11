import FlashVerify.Compose.Laws
import Johnson.Desc.BlockToy
import Johnson.Desc.Kinds.ReplyBlock

/-!
# Step 4.3 exit: upstream's `BlockToy` and one real block through the composition laws

**1. The toy file** (`Johnson/Desc/BlockToy.lean`, three chains, two links with claims and runs
behind the batching, a stored table, a tree taken over between chains). Upstream checks its yes by
evaluating the whole decision (`#guard F.run 2137 v₁ v₂ v₃`). Here `toy_run` proves the same yes
**without evaluating the decision**: each block's own step is computed alone (`blockStep … = some …`,
a few `rfl`s on that block), the two claim phases go through the carried-sequence device
(`SeqSpec.completes_step` per claim run, then `claimSeq_runs_iff`), the runs behind the batching
likewise (`afterSeq_runs_iff`, `runBehind_of`), and the laws assemble them: `link_steps`,
`chain_steps`, `run_of_steps` (which gives `chainAt` with nothing left over, the sealing round put
back, and `runCore`).

**2. A real block**: the next token, K7 (`Johnson/Desc/Kinds/ReplyBlock.lean` `Reply.kind`), at
**any** record `S` with its seat, any link and place, any vocabulary size. `reply_step`: on its
one round holding a token, with nothing heard yet, the block steps to the record with the token in
its seat; `reply_frame`: every field the seat's writer leaves alone stays; `reply_chain`: as a
one-block fold it goes through `chainAt` with nothing left over.
-/

namespace FlashVerify.Compose.Exit

open VerifiableInference.Desc
open VerifiableInference.Desc.BlockToy
open FlashVerify.Contract

/-! ## 1. BlockToy -/

/-- The toy's file at its default arguments. -/
abbrev Ft : FileDescription Nat := F

/-! ### The first chain: front 1 · link A (laid · hear 2 · batch · behind · cleared) · seal -/

def sA0 : St := ⟨0, none, 0⟩
def sA1 : St := ⟨0, some [], 0⟩
def sA2 : St := ⟨0, some [1, 10], 0⟩
def sA2' : St := ⟨0, some [1, 10], 10⟩
def sA3 : St := ⟨22, some [1, 10], 10⟩
def sA4 : St := ⟨1022, some [1, 10], 10⟩
def sA5 : St := ⟨1022, none, 10⟩

def linkA : Link St Nat := link "A" 1 2 [] false false

theorem a_lay : linkA.lay sA0 = .ok sA1 := rfl

theorem a_hear : steps 0 linkA.hear [([rvD 1, rvD 10], [])] sA1 = some sA2 := rfl

/-- **Link A's claims through the sequence device**: two claim runs, one row each. -/
theorem a_claims : (claimSeq linkA.each linkA.hear linkA.order).Runs ([], sA2) ([1, 10], sA2') := by
  unfold SeqSpec.Runs
  refine SeqSpec.completes_step _ (k := 0) (x' := ([1], ⟨0, some [1, 10], 1⟩)) (w := ()) (by decide) rfl ?_
  refine SeqSpec.completes_step _ (k := 1) (x' := ([1, 10], sA2')) (w := ()) (by decide) rfl ?_
  exact SeqSpec.completes_end _ _

theorem a_batch :
    blockStep 0 (linkA.batch (claimsInBy linkA.each linkA.hear linkA.order)) sA2 ([rvD 2], []) =
      some sA3 := by
  have hc := (claimSeq_runs_iff _ _ _ _ _).1 a_claims
  rw [blockStep_eq_some, Block.step_ok]
  refine ⟨rfl, rfl, ?_, rfl⟩
  show (do
      let x ← claimsInBy linkA.each linkA.hear linkA.order sA2
      match drawn ((([rvD 2] : List Fmt.RoundView).map noDigest)) with
      | [σ] => pure { x.2 with total := x.2.total + σ * x.1.foldl (· + ·) 0 }
      | _ => .error "batch.one-draw") = _
  rw [hc]
  rfl

/-- **Link A's run behind the batching through the sequence device.** -/
theorem a_behind : linkA.runBehind sA3 = .ok sA4 := by
  apply runBehind_of rfl
  unfold SeqSpec.Runs
  refine SeqSpec.completes_step _ (k := 0) (x' := sA4) (w := ()) (by decide) rfl ?_
  exact SeqSpec.completes_end _ _

theorem a_clear : linkA.clear sA4 = .ok sA5 := rfl

theorem chain1 :
    steps 0 Ft.first.blocksInOrder
      (frameWit :: [] ++ (frameWit :: [([rvD 1, rvD 10], [])] ++ [([rvD 2], []), frameWit] ++ [] ++
        [frameWit]) ++ [] ++ [([Compose.sealRound], [])]) (Ft.start₁ (Ft.pub 2137)) =
      some sA5 := by
  apply chain_steps 0 Ft.first (s₁ := sA0) (s₂ := sA0) (s₃ := sA5) (s₄ := sA5)
  · exact (blockStep_roundless 0 _ _ _ _ _ _).trans rfl
  · rfl
  · show steps 0 ([linkA].flatMap Link.blocksInOrder) _ sA0 = some sA5
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact link_steps 0 linkA a_lay a_hear a_batch a_behind rfl a_clear
  · rfl
  · rfl

/-! ### The shared chain: front 2 · look · table -/

def sB1 : St := ⟨100, none, 0⟩

theorem chain2 :
    steps 0 Ft.shared.blocksInOrder
      (frameWit :: [([rvRootS, rvPA 12], [(0, 4, [100])])] ++ [] ++ [] ++
        [([rvP 3], [(65536, 3, [7, 7])])]) (Ft.start₂ (Ft.pub 2137)) = some sB1 := by
  apply chain_steps 0 Ft.shared (s₁ := sA0) (s₂ := sB1) (s₃ := sB1) (s₄ := sB1)
  · exact (blockStep_roundless 0 _ _ _ _ _ _).trans rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-! ### The second chain: front 3 · link B (laid · hear 1 · batch · behind · send · peek · ask ·
cleared) · end -/

def sC0 : St := ⟨1122, none, 10⟩
def sC1 : St := ⟨1122, some [], 10⟩
def sC2 : St := ⟨1122, some [5], 10⟩
def sC2' : St := ⟨1122, some [5], 110⟩
def sC3 : St := ⟨1137, some [5], 110⟩
def sC4 : St := ⟨2137, some [5], 110⟩
def sC5 : St := ⟨2137, none, 110⟩

def linkB : Link St Nat := link "B" 3 1 [send₃, peek, ask ()] false false

theorem b_claims :
    (claimSeq linkB.each linkB.hear linkB.order).Runs ([], sC2) ([5], sC2') := by
  unfold SeqSpec.Runs
  refine SeqSpec.completes_step _ (k := 0) (x' := ([5], ⟨1122, some [5], 11⟩)) (w := ()) (by decide) rfl ?_
  refine SeqSpec.completes_step _ (k := 1) (x' := ([5], sC2')) (w := ()) (by decide) rfl ?_
  exact SeqSpec.completes_end _ _

theorem b_batch :
    blockStep 1 (linkB.batch (claimsInBy linkB.each linkB.hear linkB.order)) sC2 ([rvD 3], []) =
      some sC3 := by
  have hc := (claimSeq_runs_iff _ _ _ _ _).1 b_claims
  rw [blockStep_eq_some, Block.step_ok]
  refine ⟨rfl, rfl, ?_, rfl⟩
  show (do
      let x ← claimsInBy linkB.each linkB.hear linkB.order sC2
      match drawn ((([rvD 3] : List Fmt.RoundView).map noDigest)) with
      | [σ] => pure { x.2 with total := x.2.total + σ * x.1.foldl (· + ·) 0 }
      | _ => .error "batch.one-draw") = _
  rw [hc]
  rfl

theorem b_behind : linkB.runBehind sC3 = .ok sC4 := by
  apply runBehind_of rfl
  unfold SeqSpec.Runs
  refine SeqSpec.completes_step _ (k := 0) (x' := sC4) (w := ()) (by decide) rfl ?_
  exact SeqSpec.completes_end _ _

theorem b_close :
    steps 1 linkB.close [([rvRoot], []), ([rvP 6], [(0, 6, [4]), (0, 2, [6])]), ([rvE], [])] sC4 =
      some sC4 := rfl

theorem chain3 :
    steps Ft.lastChainFirstTreeNumber Ft.second.blocksInOrder
      (frameWit :: [] ++ (frameWit :: [([rvD 5], [])] ++ [([rvD 3], []), frameWit] ++
        [([rvRoot], []), ([rvP 6], [(0, 6, [4]), (0, 2, [6])]), ([rvE], [])] ++ [frameWit]) ++
        [] ++ [frameWit]) sC0 = some sC5 := by
  apply chain_steps 1 Ft.second (s₁ := sC0) (s₂ := sC0) (s₃ := sC5) (s₄ := sC5)
  · exact (blockStep_roundless 1 _ _ _ _ _ _).trans rfl
  · rfl
  · show steps 1 ([linkB].flatMap Link.blocksInOrder) _ sC0 = some sC5
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact link_steps 1 linkB rfl rfl b_batch b_behind b_close rfl
  · rfl
  · exact (blockStep_roundless 1 _ _ _ _ _ _).trans rfl

/-- **The toy file's yes from its blocks' steps** (upstream's `#guard F.run 2137 v₁ v₂ v₃`, here
proved through the composition laws, never by evaluating the decision). -/
theorem toy_run : Ft.run 2137 v₁ (v₂) (v₃) = true := by
  have h := run_of_steps Ft 2137 _ _ _ v₁.rounds rfl chain1 chain2 chain3
    { plan := by decide
      okStart := rfl
      words₁ := rfl
      words₂ := rfl
      words₃ := rfl
      start₃ := rfl
      fin := rfl }
  exact h

/-! ## 2. A real block: the next token (K7) -/

section Reply

open VerifiableInference.Desc.Kinds.Reply
open OnBytes (E)
open OnBytes.Desc.Reply (readReply isToken)

variable {S Cl : Type}

/-- The REPLY round holding the element `h`, drawing nothing. -/
def replyRound (h : E) : Fmt.RoundView := ⟨[.e h.triple], ⟨[], [], [], none⟩⟩

/-- **K7's step at any record**: with nothing heard yet and a token of the vocabulary in its one
round, the block takes its round and no column and lays the token into its seat. -/
theorem reply_step (L : Seat S) (link piece V ft : ℕ) (s : S) (h : E)
    (hnone : L.reply s = none) (htok : isToken V h = true) :
    blockStep ft (kind (Cl := Cl) L link piece V) s ([replyRound h], []) = some (L.setReply s h) := by
  rw [blockStep_eq_some, Block.step_ok]
  refine ⟨rfl, rfl, ?_, rfl⟩
  show decideE V L s [noDigest (replyRound h)] = _
  unfold decideE
  rw [hnone]
  show (match readReply (noDigest (replyRound h)) with
    | none => Except.error "one element, nothing drawn"
    | some h' => if isToken V h' = true then .ok (L.setReply s h') else .error "a token") = _
  rw [show readReply (noDigest (replyRound h)) = some h from rfl]
  show (if isToken V h = true then Except.ok (L.setReply s h) else Except.error "a token") = _
  rw [if_pos htok]

/-- **Frame**: every field that the seat's writer leaves alone stays. -/
theorem reply_frame {U : Type} (L : Seat S) (other : S → U) (hset : ∀ s h, other (L.setReply s h) = other s)
    (link piece V ft : ℕ) (s s' : S) (w : BWit)
    (hs : blockStep ft (kind (Cl := Cl) L link piece V) s w = some s') : other s' = other s := by
  have h' := Block.step_ok.1 (blockStep_eq_some.1 hs)
  obtain ⟨_, _, hd, _⟩ := h'
  change decideE V L s (w.1.map noDigest) = .ok s' at hd
  unfold decideE at hd
  split at hd
  · split at hd
    · cases hd
    · split at hd
      · cases hd
      · split at hd
        · cases hd; exact hset _ _
        · cases hd
  · cases hd

/-- **K7 as a one-block fold**: `chainAt` with nothing left over, at the view of its witness. -/
theorem reply_chain (L : Seat S) (link piece V ft : ℕ) (s : S) (h : E)
    (hnone : L.reply s = none) (htok : isToken V h = true) (name : String) :
    chainAt name ft [kind (Cl := Cl) L link piece V] s (viewOf [([replyRound h], [])]) =
      .ok (L.setReply s h) := by
  apply chainAt_of_steps name ft (List.cons_ne_nil _ _)
  show (blockStep ft (kind (Cl := Cl) L link piece V) s ([replyRound h], [])).bind
    (fun s' => steps ft [] [] s') = _
  rw [reply_step L link piece V ft s h hnone htok]
  rfl

end Reply

end FlashVerify.Compose.Exit
