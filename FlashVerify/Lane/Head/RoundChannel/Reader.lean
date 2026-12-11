import FlashVerify.Lane.Head.RoundChannel.Facts
import Fmt.Rules1Laws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-1, stage 2b (1): the round-reader circuit, counter as a cell

Card RC-1 stage 2b (Head lane). `reader lab d k …` is a `RoundReader lab d k`
(`RoundChannel/Spec.lean` §3): one row that pulls one `roundChannelOf d k` fact at its carry cells and
gives the next carry. **The counter is a cell** (`RIn.r`, Prox's Q4, as `Pilot.RoundFactD`), so one
table of these rows serves every round of shape `d` of a chain, whatever its position: K12's fold
rounds (k = 3..8 per stage, 3–5 stages) are one row per round, chained by the carry.

The row's cells (`RIn`): the carry (counter `r`, chain value `rho`), the round's message words,
nonce, next chain value and drawn cells (all pulled, so bound by the round fact), and one cell `z`
with `(r + 1) · z = 1` (no wrap of the counter). The items are the message words read by the entry's
cut (`decodeItems`, layout free): `ItemsCut` holds by construction, `Spelled` when the cut's word
count is the message's (`itemWords d.items = msgWords d`, `decide` per instance).

* `reader` and `reader_sound`: the gadget; its `sound` gives `ReadSpec` (so `readOfSpec` and
  `fitsOfRead` apply).
* `ReadChain`, `readsOfChain`, `fitsOfChain`: rows chained by the carry (the VM's step rows; the
  rounds may have different shapes) are `readRounds` at the value level, and fit.
-/

namespace FlashVerify.Lane.Head.RoundChannel

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.Transcript.Call (wordsBA wordsBA_append)
open VerifiableInference.Desc (itemOf)

/-! ## Items from the message words -/

/-- An item's words. -/
def itemW : Fmt.Item → ℕ
  | .f => 1
  | .e => 3
  | .word => 1
  | .root => 4
  | .answer => 3

/-- The words a cut's items spell. -/
def itemWords (its : List Fmt.Item) : ℕ := (its.map itemW).sum

/-- One item from its words. -/
def decodeItem : Fmt.Item → List UInt64 → Fmt.ItemValue
  | .f, ws => .f (ws.getD 0 0)
  | .e, ws => .e (ws.getD 0 0, ws.getD 1 0, ws.getD 2 0)
  | .word, ws => .word (ws.getD 0 0)
  | .root, ws => .root (wordsBA ws)
  | .answer, ws => .answer (ws.getD 0 0, ws.getD 1 0, ws.getD 2 0)

/-- **The items a message's words spell**, by the entry's cut. -/
def decodeItems : List Fmt.Item → List UInt64 → List Fmt.ItemValue
  | [], _ => []
  | t :: ts, ws => decodeItem t (ws.take (itemW t)) :: decodeItems ts (ws.drop (itemW t))

theorem itemOf_decodeItem (t : Fmt.Item) (ws : List UInt64) : itemOf (decodeItem t ws) = t := by
  cases t <;> rfl

theorem decodeItems_cut : ∀ (ts : List Fmt.Item) (ws : List UInt64),
    (decodeItems ts ws).map itemOf = ts
  | [], _ => rfl
  | t :: ts, ws => by
    simp only [decodeItems, List.map_cons, itemOf_decodeItem, decodeItems_cut ts]

theorem wordsBA_one (a : UInt64) : wordsBA [a] = Fmt.u64 a := by
  simp [wordsBA, ByteArray.append_empty]

theorem wordsBA_three (a b c : UInt64) : wordsBA [a, b, c] = Fmt.ext (a, b, c) := by
  simp [wordsBA, Fmt.ext, ByteArray.append_empty, ByteArray.append_assoc]

theorem list_one {ws : List UInt64} (h : ws.length = 1) : ws = [ws.getD 0 0] := by
  match ws, h with
  | [_], _ => rfl

theorem list_three {ws : List UInt64} (h : ws.length = 3) :
    ws = [ws.getD 0 0, ws.getD 1 0, ws.getD 2 0] := by
  match ws, h with
  | [_, _, _], _ => rfl

theorem spell_decodeItem (t : Fmt.Item) (ws : List UInt64) (h : ws.length = itemW t) :
    Fmt.spellGot (decodeItem t ws) = wordsBA ws := by
  cases t
  · simp only [itemW] at h; simp only [decodeItem, Fmt.spellGot]
    conv_rhs => rw [list_one h]
    rw [wordsBA_one]
  · simp only [itemW] at h; simp only [decodeItem, Fmt.spellGot]
    conv_rhs => rw [list_three h]
    rw [wordsBA_three]
  · simp only [itemW] at h; simp only [decodeItem, Fmt.spellGot]
    conv_rhs => rw [list_one h]
    rw [wordsBA_one]
  · rfl
  · simp only [itemW] at h; simp only [decodeItem, Fmt.spellGot]
    conv_rhs => rw [list_three h]
    rw [wordsBA_three]

theorem spell_decodeItems : ∀ (ts : List Fmt.Item) (ws : List UInt64),
    ws.length = itemWords ts → messageBytesOf (decodeItems ts ws) = wordsBA ws
  | [], ws, h => by
    have : ws = [] := List.eq_nil_of_length_eq_zero (by simpa [itemWords] using h)
    subst this
    rfl
  | t :: ts, ws, h => by
    have hl : ws.length = itemW t + itemWords ts := by
      simpa [itemWords, List.map_cons, List.sum_cons] using h
    unfold messageBytesOf at *
    rw [decodeItems, List.map_cons, Fmt.cat_cons,
      spell_decodeItem t _ (by rw [List.length_take]; omega)]
    rw [show Fmt.cat ((decodeItems ts (ws.drop (itemW t))).map Fmt.spellGot) =
      messageBytesOf (decodeItems ts (ws.drop (itemW t))) from rfl,
      spell_decodeItems ts _ (by rw [List.length_drop]; omega), ← wordsBA_append, List.take_append_drop]

/-! ## The row -/

/-- **The round reader's cells**: carry in (counter, chain value), the pulled message's own cells
(words, nonce, next chain value, drawn cells), and the counter's inverse cell. -/
structure RIn (n : ℕ) (e : Fmt.Entry) (sealed : Bool) (F : Type) where
  r : F
  rho : Vector (Word F) 4
  msg : Vector (Word F) n
  nonce : Word F
  next : Vector (Word F) 4
  drawn : DrawnCells e sealed F
  z : F
deriving ProvableStruct

variable (lab : ℕ) (d : Fmt.DeclaredRound) (k : Fmt.Kind)

/-- The pulled message: the chain's label (a constant), the carry, the row's message cells. -/
def rmsg (i : RIn (msgWords d) d.entry (sealedOf d) (F P)) : RoundMsgOf d (F P) :=
  ⟨((lab : ℕ) : F P), i.r, i.rho, i.msg, i.nonce, i.next, i.drawn⟩

def readerMain (i : Var (RIn (msgWords d) d.entry (sealedOf d)) (F P)) :
    Circuit (F P) (Var CarryC (F P)) := do
  assertZero ((i.r + 1) * i.z - 1)
  (roundChannelOf d k).pull
    ⟨Expression.const (lab : F P), i.r, i.rho, i.msg, i.nonce, i.next, i.drawn⟩
  return ⟨i.r + 1, i.next⟩

instance readerElaborated :
    ElaboratedCircuit (F P) (RIn (msgWords d) d.entry (sealedOf d)) CarryC (readerMain lab d k) := by
  elaborate_circuit

/-- The row's spec on values: the round fact at the carry, the next carry, no wrap. -/
def ReaderSpec (i : RIn (msgWords d) d.entry (sealedOf d) (F P)) (o : CarryC (F P)) : Prop :=
  RoundOKOf d k (rmsg lab d i) ∧ o = ⟨i.r + 1, i.next⟩ ∧ i.r + 1 ≠ 0

theorem ne_of_inv {r z : F P} (h : (r + 1) * z - 1 = 0) : r + 1 ≠ 0 := by
  intro h0; rw [h0, zero_mul, zero_sub, neg_eq_zero] at h; exact one_ne_zero h

theorem readerSoundness :
    GeneralFormalCircuit.Soundness (Input := RIn (msgWords d) d.entry (sealedOf d)) (Output := CarryC)
      (F P) (readerMain lab d k) (fun _ _ => True) (fun i o _ => ReaderSpec lab d k i o) := by
  circuit_proof_start [readerMain, roundChannelOf, roundChannel, ReaderSpec, rmsg, RoundOKOf]
  obtain ⟨hz, hq⟩ := h_holds
  exact ⟨hq, ne_of_inv hz⟩

theorem readerCompleteness :
    GeneralFormalCircuit.Completeness (Input := RIn (msgWords d) d.entry (sealedOf d))
      (Output := CarryC) (F P) (readerMain lab d k)
      (fun i _ _ => (i.r + 1) * i.z = 1 ∧ RoundOKOf d k (rmsg lab d i)) (fun _ _ _ => True) := by
  circuit_proof_start [readerMain, roundChannelOf, roundChannel, rmsg, RoundOKOf]
  obtain ⟨hz, hq⟩ := h_assumptions
  exact ⟨by rw [hz, sub_self], hq⟩

/-- **The round-reader row** (counter as a cell): pulls `roundChannelOf d k` at the carry cells and
returns `⟨r + 1, next⟩`. Sound for any witness; complete when `z` is `(r + 1)⁻¹` and the round fact
holds. -/
def readerCircuit : GeneralFormalCircuit (F P) (RIn (msgWords d) d.entry (sealedOf d)) CarryC where
  main := readerMain lab d k
  elaborated := readerElaborated lab d k
  Spec i o _ := ReaderSpec lab d k i o
  ProverAssumptions i _ _ := (i.r + 1) * i.z = 1 ∧ RoundOKOf d k (rmsg lab d i)
  soundness := readerSoundness lab d k
  completeness := readerCompleteness lab d k

/-- The items of the row: its message words read by the entry's cut. -/
def rvals (i : RIn (msgWords d) d.entry (sealedOf d) (F P)) : List Fmt.ItemValue :=
  decodeItems d.items (i.msg.toList.map wordOf)

theorem reader_sound (hk : KindOf d k) (hlab : lab < P) (hw : itemWords d.items = msgWords d)
    (i : RIn (msgWords d) d.entry (sealedOf d) (F P)) (x' : CarryC (F P))
    (h : ReaderSpec lab d k i x') :
    ReadSpec lab d k ⟨i.r, i.rho⟩ (rmsg lab d i) (rvals d i) x' := by
  obtain ⟨hq, rfl, hne⟩ := h
  refine ⟨hq, hk, ⟨ZMod.val_natCast_of_lt hlab, rfl, rfl⟩, decodeItems_cut _ _, ?_, rfl, hne⟩
  show messageBytesOf (decodeItems d.items (i.msg.toList.map wordOf)) =
    wordsBA (i.msg.toList.map wordOf)
  exact spell_decodeItems _ _ (by rw [List.length_map, Vector.length_toList, hw])

/-- **The round reader** for round `d` of kind `k` on the chain labelled `lab` (`lab < P`; the cut's
words are the message's). -/
def reader (hk : KindOf d k) (hlab : lab < P) (hw : itemWords d.items = msgWords d) :
    RoundReader lab d k where
  In := RIn (msgWords d) d.entry (sealedOf d)
  carryIn i := ⟨i.r, i.rho⟩
  msgOf i := rmsg lab d i
  valsOf i := rvals d i
  circuit := readerCircuit lab d k
  assume _ _ := trivial
  sound i x' _ h := reader_sound lab d k hk hlab hw i x' h

/-! ## Rows chained by the carry (the VM's step rows) -/

/-- **Rounds read by chained rows**: from carry cells `x`, round `d` of the list is one reader
fact (some kind `k`, message `m`, items `vals`) whose next carry the next round starts from; the
witness `w` is the items and the nonce, the view is `viewOf`. -/
def ReadChain : CarryC (F P) → List Fmt.DeclaredRound → List (List Fmt.ItemValue × ℕ) →
    List Fmt.RoundView → CarryC (F P) → Prop
  | x, [], [], [], x' => x' = x
  | x, d :: ds, w :: ws, r :: rs, x'' => ∃ (k : Fmt.Kind) (m : RoundMsgOf d (F P)) (y : CarryC (F P)),
      ReadSpec lab d k x m w.1 y ∧ w.2 = (wordOf m.nonce).toNat ∧ r = viewOf w.1 m ∧
      ReadChain y ds ws rs x''
  | _, _, _, _, _ => False

theorem readsOfChain : ∀ (ds : List Fmt.DeclaredRound) (x x' : CarryC (F P))
    (ws : List (List Fmt.ItemValue × ℕ)) (rs : List Fmt.RoundView) (c : ChainCarry),
    ReadChain lab x ds ws rs x' → x.Holds c →
    ∃ c' : ChainCarry, readRounds lab c ds ws = some (rs, c') ∧ x'.Holds c' ∧
      c'.roots = c.roots ++ ws.flatMap (fun w => rootsOf w.1) ∧ c'.work = c.work
  | [], x, x', ws, rs, c, h, hc => by
    match ws, rs, h with
    | [], [], h =>
      cases h
      exact ⟨c, rfl, hc, by simp, rfl⟩
  | d :: ds, x, x', ws, rs, c, h, hc => by
    match ws, rs, h with
    | (w1, w2) :: ws, r :: rs, ⟨k, m, y, hs, hn, hr, hch⟩ =>
      dsimp only at hs hn hr
      subst hn hr
      obtain ⟨c1, h1, hy, hroots, hwork⟩ := readOfSpec lab d k x m w1 y c hs hc
      obtain ⟨c2, h2, hx', hroots2, hwork2⟩ := readsOfChain ds y x' ws rs c1 hch hy
      refine ⟨c2, ?_, hx', ?_, by rw [hwork2, hwork]⟩
      · simp only [readRounds, h1, Option.bind_some, h2, Option.map_some]
      · rw [hroots2, hroots, List.flatMap_cons, List.append_assoc]

/-- **`roundsFit` from chained rows** (the plan counts its draws). -/
theorem fitsOfChain (ds : List Fmt.DeclaredRound) (x x' : CarryC (F P))
    (ws : List (List Fmt.ItemValue × ℕ)) (rs : List Fmt.RoundView) (c : ChainCarry)
    (h : ReadChain lab x ds ws rs x') (hc : x.Holds c) (hd : ∀ d ∈ ds, DrawsCounted d) :
    Fits ds rs := by
  obtain ⟨c', h1, -⟩ := readsOfChain lab ds x x' ws rs c h hc
  exact fitsOfRead lab c c' ds ws rs h1 hd

/-- One reader row's spec as a chain link. -/
theorem chain_cons {x x'' : CarryC (F P)} {d : Fmt.DeclaredRound} {k : Fmt.Kind}
    {m : RoundMsgOf d (F P)} {vals : List Fmt.ItemValue} {y : CarryC (F P)}
    {ds : List Fmt.DeclaredRound} {ws : List (List Fmt.ItemValue × ℕ)} {rs : List Fmt.RoundView}
    (hs : ReadSpec lab d k x m vals y) (hch : ReadChain lab y ds ws rs x'') :
    ReadChain lab x (d :: ds) ((vals, (wordOf m.nonce).toNat) :: ws) (viewOf vals m :: rs) x'' :=
  ⟨k, m, y, hs, rfl, rfl, hch⟩

end FlashVerify.Lane.Head.RoundChannel
