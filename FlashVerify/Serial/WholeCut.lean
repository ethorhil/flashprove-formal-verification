import FlashVerify.Serial.Cells
import FlashVerify.Serial.States
import FlashVerify.Log.Split
import FlashVerify.Compose.Laws

/-!
# A whole-state cut at a link boundary (4.7)

At a cut between two proof-file links the chunk on the far side must take over the **whole** chain
state. The state is parted in two (`Parting`): the part the next segment touches (`get`, carried as
core cells) and the rest (`other`, serialized by `Serial.cellsOf` into one side log). Together they
determine the state (`Parting.inj`). The rest's log never has to be opened by a chunk whose blocks
leave the rest alone: its closed blocks and tail, hence its digest, pass through unchanged.

* `wholeSplit pt : LogSplit S (A ⊕ S) 1` (via `Log.splitOf`; one to one on every state);
* **`wholeSplit_frame`**: equal rests give equal logs;
* **`steps_frame`**: a run of blocks that are lifts along a lens leaving `other` alone keeps the
  rest, so the log passes through the chunk (`Compose.lift_frame`, `Compose.steps_keeps`);
* `RestCut` (the log's cells: digest 8, closed-block count 1, open tail 10, tail length 1 =
  **20 cells**) and **`wholeLogState`**: `Ledger.LogStateFor S (A ⊕ S) 1` for any core cells;
* `allInLog S`: any serializable state with everything in the log (core `Unit`), **20 cells**;
  at the five chain states (`firstWholeLogState`, `k14…`, `third…`, `keyFirst…`, `k15…`). `stateBytesFor` of its relation's cells is
  `Compose.stateBytesFor` (every `StateRel`; nothing new to prove for `StateBytesFor`).
-/

namespace FlashVerify.Serial

open FlashVerify.Pilot
open FlashVerify.Contract
open FlashVerify.Log (splitOf chunks10 blockBytes)
open FlashVerify.Narrow (Word)
open VerifiableInference.Desc (Block)

/-- **A parting of a state**: the part the next segment touches and the rest, one to one together,
**up to `E`** (`Eq` by default; contract.md section 18: the first chain's states are equal up to
the form view, `Serial.SEquiv`). -/
structure Parting (S A R : Type) (E : S → S → Prop := Eq) where
  get : S → A
  other : S → R
  inj : ∀ s s', get s = get s' → other s = other s' → E s s'

variable {S A R : Type} [Ser R]

/-- **The whole-state split**: core the touched part, one log (the rest's cells). -/
def wholeSplit (pt : Parting S A R) : LogSplit S (A ⊕ S) 1 :=
  splitOf (fun s => some (pt.get s)) (fun s => cellsOf (pt.other s))
    (fun s s' _ h h' hs => pt.inj s s' (Option.some.inj (h.trans h'.symm)) (cellsOf_inj hs))

/-- The whole-state split's core is the touched part. -/
theorem wholeSplit_core (pt : Parting S A R) (s : S) : (wholeSplit pt).core s = .inl (pt.get s) :=
  rfl

/-- **Equal rests give equal logs** (closed blocks and open tail; so equal digest and count). -/
theorem wholeSplit_frame (pt : Parting S A R) {s s' : S} (h : pt.other s' = pt.other s) :
    (wholeSplit pt).closed s' = (wholeSplit pt).closed s ∧
      (wholeSplit pt).tail s' = (wholeSplit pt).tail s := by
  refine ⟨?_, ?_⟩ <;> simp only [wholeSplit, splitOf, h]

omit [Ser R] in
/-- **A run of lifted blocks keeps the rest.** Every block is `Block.lift get set b` for a lens
whose `set` leaves `other` alone; then the run's end has the start's rest. -/
theorem steps_frame {T Cl : Type} (other : S → R) (get : S → T) (set : S → T → S)
    (hset : ∀ s t, other (set s t) = other s) (ft : ℕ) (bs : List (Block T Cl))
    (ws : List Compose.BWit) (s e : S)
    (h : Compose.steps ft (bs.map (Block.lift get set)) ws s = some e) : other e = other s := by
  refine Compose.steps_keeps ft (fun a b => other b = other a) (fun _ => rfl)
    (fun a b c h1 h2 => h2.trans h1) _ ws s e ?_ h
  intro b hb s w s' hs
  obtain ⟨b0, _, rfl⟩ := List.mem_map.1 hb
  exact Compose.lift_frame get set other hset b0 ft s s' w hs

/-- **The log passes through the chunk**: after such a run, closed blocks and tail are the start's. -/
theorem steps_log_frame {T Cl : Type} (pt : Parting S A R) (set : S → T → S) (get : S → T)
    (hset : ∀ s t, pt.other (set s t) = pt.other s) (ft : ℕ) (bs : List (Block T Cl))
    (ws : List Compose.BWit) (s e : S)
    (h : Compose.steps ft (bs.map (Block.lift get set)) ws s = some e) :
    (wholeSplit pt).closed e = (wholeSplit pt).closed s ∧
      (wholeSplit pt).tail e = (wholeSplit pt).tail s :=
  wholeSplit_frame pt (steps_frame pt.other get set hset ft bs ws s e h)

/-- The cells of one side log at a cut: its digest (four words), closed-block count, open tail
(up to ten cells) and the tail's length. -/
structure RestCut (F : Type) where
  dig : Vector (Word F) 4
  cnt : F
  tail : Vector F 10
  tlen : F
deriving ProvableStruct

/-- **20 cells for the rest, whatever its size.** -/
theorem restCut_size : ProvableType.size RestCut = 20 := rfl

/-- The log view of a `RestCut`. -/
def restView (x : RestCut (F P)) : LogView 1 :=
  ⟨fun _ => Transcript.Call.wordsBA (x.dig.toList.map Word.toU), fun _ => x.cnt.val,
    fun _ => x.tail.toList.take x.tlen.val⟩

/-- **The whole-state cut's `LogStateFor`**: the touched part's cells (`CoreCells`, read by
`absCore`) beside the rest's log cells. -/
def wholeLogState (CoreCells : TypeMap) [ProvableType CoreCells] (absCore : CoreCells (F P) → A)
    (pt : Parting S A R) : Ledger.LogStateFor S (A ⊕ S) 1 where
  Cells := ProvablePair CoreCells RestCut
  abs x := .inl (absCore x.1)
  view x := restView x.2
  split := wholeSplit pt

/-! ## Up to an equivalence: the cut on the view (contract.md section 18)

A parting up to `E` need not be one to one on `S`, so `wholeSplit` (a strict `LogSplit`) does not
apply. The cut is taken on the **view** `(get s, other s) : A × R`, where it is strict (`onView`),
and pulled back to `S`: `wholeRelE` is a `StateRelR S E`, with an invariant `Inv` of the
represented states as a conjunct of `Rel` (the first chain's `StoreOrder`). -/

/-- The view's own parting, strict: the touched part and the rest of a pair. -/
def Parting.onView (A R : Type) : Parting (A × R) A R where
  get := Prod.fst
  other := Prod.snd
  inj _ _ h h' := Prod.ext h h'

/-- A state's view. -/
def Parting.view {E : S → S → Prop} (pt : Parting S A R E) (s : S) : A × R := (pt.get s, pt.other s)

/-- **The whole-state cut up to `E`**: the cells represent the state's view (as `wholeLogState` on
`onView`), and the state satisfies `Inv`. `unique` by log injectivity on the view, then `inj`. -/
def wholeRelE (CoreCells : TypeMap) [ProvableType CoreCells] (absCore : CoreCells (F P) → A)
    {E : S → S → Prop} (pt : Parting S A R E) (Inv : S → Prop) : StateRelR S E where
  Cells := ProvablePair CoreCells RestCut
  Rel x s := (wholeLogState CoreCells absCore (Parting.onView A R)).rel.Rel x (pt.view s) ∧ Inv s
  unique x s s' h h' :=
    ((wholeLogState CoreCells absCore (Parting.onView A R)).rel.unique x _ _ h.1 h'.1).imp_left
      fun he => pt.inj s s' (congrArg Prod.fst he) (congrArg Prod.snd he)

/-! ## Whole records in the log -/

/-- Any serializable state parted with nothing touched: the whole state is the rest. -/
def allRest (S : Type) : Parting S Unit S where
  get _ := ()
  other s := s
  inj _ _ _ h := h

/-- **A whole-record cut**: the state behind one side log, **20 cells** (no core cells: the cells
are the log's alone). -/
def allInLog (S : Type) [Ser S] : Ledger.LogStateFor S (Unit ⊕ S) 1 where
  Cells := RestCut
  abs _ := .inl ()
  view := restView
  split := wholeSplit (allRest S)

theorem allInLog_size (S : Type) [Ser S] : ProvableType.size (allInLog S).Cells = 20 := rfl

/-- The arm's record (proof file, chain 1). -/
def firstWholeLogState := allInLog VerifiableInference.Desc.First.S
/-- Proof and key files, chain 2. -/
def k14WholeLogState := allInLog Desc.K14.St
/-- Proof and key files, chain 3. -/
def thirdWholeLogState := allInLog VerifiableInference.Desc.Third.S₃
/-- Key file, chain 1. -/
def keyFirstWholeLogState := allInLog VerifiableInference.Desc.Key.FirstState
/-- Link file. -/
def k15WholeLogState := allInLog Desc.K15.St

end FlashVerify.Serial
