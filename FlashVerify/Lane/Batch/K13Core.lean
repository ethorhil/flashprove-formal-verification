import FlashVerify.Lane.Batch.K13Statement
import FlashVerify.Contract.Blob

/-!
# Concrete noninitial K13 cut: touched blob, passive frame, recipe pile

The old `proofCutState CC absCC` interface asks for the entire touched part as
fixed cells. This alternative uses contract 16.2's blob rule: eight handle
cells for that part, twenty for the passive frame, twenty-one for the pile's
recipe log. The statement, book, roots and mark are all in the touched blob.
No dense pile is serialized into either proof-file blob or frame.

`absCore` reads handles, not their preimages. `read` authenticates a typed
decoded preimage; `decode` is the executable serializer decoder, with a
canonical-encoding check. A concrete circuit must still implement that check
and compute the blob handle through CutHashI. These are not free witnesses.
The frame is copied on updates; the touched handle is checked afresh.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13Core

open FlashVerify.Contract FlashVerify.Serial FlashVerify.Pilot
open FlashVerify.Narrow (Word)
open VerifiableInference.Desc
open K13Seq

abbrev Handle := fun F : Type => Vector (Word F) 4
abbrev BaseCore := ProvablePair Handle RestCut
abbrev Core := ProvablePair BaseCore ClaimCut

def handle (x : Handle (F P)) : ByteArray :=
  FlashVerify.Transcript.Call.wordsBA (x.toList.map Word.toU)

/-- The abstraction is a handle view; no inverse of a hash is postulated. -/
def absCore (x : Core (F P)) : ByteArray × LogView 1 × ClaimCut (F P) :=
  (handle x.1.1, restView x.1.2, x.2)

def blob (A : Type) [Ser A] : Ledger.BlobFor A := ⟨cellsOf, cellsOf_inj⟩

/-- Decode one complete serialized preimage, rejecting trailing numbers. -/
def decode (A : Type) [Ser A] (ns : List Nat) : Option A := do
  let (a, rest) ← Ser.dec ns
  if rest.isEmpty && decide (Ser.enc a = ns) then some a else none

theorem decode_enc (A : Type) [Ser A] (a : A) : decode A (Ser.enc a) = some a := by
  have h := Ser.dec_enc a []
  rw [List.append_nil] at h
  simp [decode, h]

theorem decode_canonical {A : Type} [Ser A] {ns : List Nat} {a : A}
    (h : decode A ns = some a) : Ser.enc a = ns := by
  unfold decode at h
  cases hd : Ser.dec (α := A) ns with
  | none => simp [hd] at h
  | some p =>
    obtain ⟨b, rest⟩ := p
    simp only [hd] at h
    dsimp only [bind, Option.bind] at h
    split at h
    · rename_i hc
      have he : rest.isEmpty = true ∧ decide (Ser.enc b = ns) = true := by
        simpa only [Bool.and_eq_true] using hc
      have hab := Option.some.inj h
      subst a
      exact of_decide_eq_true he.2
    · cases h

section Base
variable {S A R : Type} [Ser A] [Ser R] (pt : Parting S A R)

/-- The touched part and passive frame together determine every source state. -/
def base : StateRelR S where
  Cells := BaseCore
  Rel x s := handle x.1 = (blob A).handle stateHashI (pt.get s) ∧
    (allInLog R).rel.Rel x.2 (pt.other s)
  unique x s t hs ht := by
    rcases (blob A).eq_or_hashCollision (hs.1.symm.trans ht.1) with hp | hc
    · rcases (allInLog R).rel.unique x.2 _ _ hs.2 ht.2 with hr | hc
      · exact Or.inl (pt.inj s t hp hr)
      · exact Or.inr hc
    · exact Or.inr hc

theorem read {x : BaseCore (F P)} {s : S} (hr : (base pt).Rel x s)
    {a : A} (hh : handle x.1 = (blob A).handle stateHashI a) :
    a = pt.get s ∨ HashCollision :=
  (blob A).eq_or_hashCollision (hh.symm.trans hr.1)

/-- The canonical decoder's result is tied to the carried blob. -/
theorem decode_read {x : BaseCore (F P)} {s : S} (hr : (base pt).Rel x s)
    {ns : List Nat} {a : A} (hd : decode A ns = some a)
    (hh : handle x.1 = stateHashI.hash
      (Ledger.cellListBytes ((ns.flatMap natCells).map fun n => (n : F P)))) :
    a = pt.get s ∨ HashCollision := by
  apply read pt hr
  rw [← decode_canonical hd] at hh
  exact hh

/-- Only the passive frame is copied. A fresh handle authenticates the new part. -/
theorem transport {x : BaseCore (F P)} {s t : S} (hr : (base pt).Rel x s)
    (hf : pt.other t = pt.other s) (hnew : Handle (F P))
    (hh : handle hnew = (blob A).handle stateHashI (pt.get t)) :
    (base pt).Rel (hnew, x.2) t := by
  refine ⟨hh, ?_⟩
  change (allInLog R).rel.Rel x.2 (pt.other t)
  rw [hf]
  exact hr.2

end Base

section Recipe
variable {S R Q : Type} (L : K13Pile.ListLens S R OnBytes.TensorRow)
    (B : StateRelR R) (c : Codec Q) (f : Q → OnBytes.TensorRow)

/-- Add the witnessed recipe pile to a relation that already pins its rest. -/
def recipes : StateRelR S where
  Cells := ProvablePair B.Cells ClaimCut
  Rel x s := B.Rel x.1 (L.rest s) ∧
    ∃ qs, c.canonL qs ∧ L.get s = qs.map f ∧ x.2.Holds (c.encL qs) qs.length
  unique x s t hs ht := by
    obtain ⟨hb, qs, hq, hp, hh⟩ := hs
    obtain ⟨hb', qs', hq', hp', hh'⟩ := ht
    rcases B.unique x.1 _ _ hb hb' with hr | hc
    · rcases ClaimCut.holds_unique hh hh' with ⟨hw, _⟩ | hc
      · have he := c.encL_inj _ _ hq hq' hw
        exact Or.inl (L.inj s t (by rw [hp, hp', he]) hr)
      · exact Or.inr hc
    · exact Or.inr hc

theorem recipes_read {x : (recipes L B c f).Cells (F P)} {s : S}
    (hr : (recipes L B c f).Rel x s) {w : List (F P)} {n : Nat}
    (hh : x.2.Holds w n) :
    (∃ qs, c.decL n w = some (qs, []) ∧ L.get s = qs.map f) ∨ HashCollision := by
  obtain ⟨_, qs, hq, hp, hw⟩ := hr
  rcases K13Pile.pileRead hq hw hh with ⟨hd, _⟩ | hc
  · exact Or.inl ⟨qs, hd, hp⟩
  · exact Or.inr hc

end Recipe

def proof (lay : OnBytes.Model.WsLay) (shape : OnBytes.Params.LinShape) : StateRelR First.S :=
  recipes K13Pile.firstLens (base proofParting) K13Pile.recipeC (K13Pile.interpRow lay shape)

theorem proof_part {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {x : (proof lay shape).Cells (F P)} {s : First.S} (hr : (proof lay shape).Rel x s)
    {p : ProofPart} (hh : handle x.1.1 = (blob ProofPart).handle stateHashI p) :
    p = proofPart s ∨ HashCollision :=
  read proofParting hr.1 hh

/-- Both decoder results refer to the same represented state. -/
theorem proof_decode {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {x : (proof lay shape).Cells (F P)} {s : First.S} (hr : (proof lay shape).Rel x s)
    {p : ProofPart} (hp : handle x.1.1 = (blob ProofPart).handle stateHashI p)
    {w : List (F P)} {n : Nat} (hw : x.2.Holds w n) :
    (p = proofPart s ∧ ∃ qs, K13Pile.recipeC.decL n w = some (qs, []) ∧
      s.out.pending = qs.map (K13Pile.interpRow lay shape)) ∨ HashCollision := by
  rcases proof_part hr hp with he | hc
  · rcases recipes_read _ _ _ _ hr hw with hq | hc
    · exact Or.inl ⟨he, hq⟩
    · exact Or.inr hc
  · exact Or.inr hc

/-- Transport through checked updates, including W's changes to book and roots. -/
theorem proof_transport {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {x : (proof lay shape).Cells (F P)} {s t : First.S} (hr : (proof lay shape).Rel x s)
    (hf : proofRest t = proofRest s) (hnew : Handle (F P))
    (hh : handle hnew = (blob ProofPart).handle stateHashI (proofPart t)) :
    (proof lay shape).Rel ((hnew, x.1.2), x.2) t := by
  refine ⟨transport proofParting hr.1 ?_ hnew hh, ?_⟩
  · exact congrArg (fun q => K13Pile.withPile q []) hf
  · have hp : t.out.pending = s.out.pending := by
      have h := congrArg (fun q : First.S => q.out.pending) hf
      exact h
    obtain ⟨qs, hq, hp', hw⟩ := hr.2
    exact ⟨qs, hq, hp.trans hp', hw⟩

/-- Bind every scalar code reader to the decoded statement. -/
theorem proof_code_tests {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {x : (proof lay shape).Cells (F P)} {s : First.S} (hr : (proof lay shape).Rel x s)
    {p : ProofPart} (hp : handle x.1.1 = (blob ProofPart).handle stateHashI p)
    {v : K13Statement.Core (F P)} {code maskCode : Nat}
    (hv : K13Statement.absCore v = K13Statement.codeView p.1 code maskCode)
    (hc : K13Statement.CodeSpec v) :
    K13Effects.TestsRep (Vector.replicate 3 (1 : F P))
      (Ground.newGroupL s.st code maskCode) ∨ HashCollision := by
  rcases proof_part hr hp with he | hcol
  · subst p
    exact Or.inl (K13Statement.code_tests hv hc)
  · exact Or.inr hcol

/-- Key-file pile lens; the pile is not included in its touched blob. -/
def keyLens {β : Type} : K13Pile.ListLens (Key.ChainState β) (Key.ChainState β) OnBytes.TensorRow where
  get s := s.pile
  rest s := { s with pile := [] }
  inj s t hp hr := by
    calc s = { { s with pile := [] } with pile := s.pile } := rfl
      _ = { { t with pile := [] } with pile := t.pile } := by rw [hr, hp]
      _ = t := rfl

def key {β : Type} [Ser β] (lay : OnBytes.Model.WsLay) (shape : OnBytes.Params.LinShape) :
    StateRelR (Key.ChainState β) :=
  recipes keyLens (base keyParting) K13Pile.recipeC (K13Pile.interpRow lay shape)

theorem key_part {β : Type} [Ser β] {lay : OnBytes.Model.WsLay}
    {shape : OnBytes.Params.LinShape} {x : (key (β := β) lay shape).Cells (F P)}
    {s : Key.ChainState β} (hr : (key lay shape).Rel x s) {p : KeyPart}
    (hp : handle x.1.1 = (blob KeyPart).handle stateHashI p) :
    p = keyPart ({ s with pile := [] } : Key.ChainState β) ∨ HashCollision :=
  read keyParting hr.1 hp

/-- A single typed statement read binds any projection, including ledger,
group membership and the outer addRows reader. No reader gets a separate state. -/
theorem proof_view {V : Type} (view : OnBytes.Statement → V)
    {lay : OnBytes.Model.WsLay} {shape : OnBytes.Params.LinShape}
    {x : (proof lay shape).Cells (F P)} {s : First.S} (hr : (proof lay shape).Rel x s)
    {p : ProofPart} (hp : handle x.1.1 = (blob ProofPart).handle stateHashI p) :
    view p.1 = view s.st ∨ HashCollision := by
  rcases proof_part hr hp with he | hc
  · exact Or.inl (congrArg (fun q : ProofPart => view q.1) he)
  · exact Or.inr hc

/-- Key updates may lay a new pile: its freshly checked recipe handle is
required as well as a freshly checked touched handle. -/
theorem key_transport {β : Type} [Ser β] {lay : OnBytes.Model.WsLay}
    {shape : OnBytes.Params.LinShape} {x : (key (β := β) lay shape).Cells (F P)}
    {s t : Key.ChainState β} (hr : (key lay shape).Rel x s)
    (hf : keyRest t = keyRest s) (hnew : Handle (F P)) (pile : ClaimCut (F P))
    (hh : handle hnew = (blob KeyPart).handle stateHashI
      (keyPart ({ t with pile := [] } : Key.ChainState β)))
    (qs : List K13Pile.Recipe) (hq : K13Pile.recipeC.canonL qs)
    (hp : t.pile = qs.map (K13Pile.interpRow lay shape))
    (hw : pile.Holds (K13Pile.recipeC.encL qs) qs.length) :
    (key lay shape).Rel ((hnew, x.1.2), pile) t := by
  exact ⟨transport keyParting (s := keyLens.rest s) (t := keyLens.rest t)
    hr.1 hf hnew hh, qs, hq, hp, hw⟩

theorem core_size : ProvableType.size Core = 49 := rfl

theorem proof_size (lay : OnBytes.Model.WsLay) (shape : OnBytes.Params.LinShape) :
    ProvableType.size (proof lay shape).Cells = 49 := rfl

theorem key_size {β : Type} [Ser β] (lay : OnBytes.Model.WsLay)
    (shape : OnBytes.Params.LinShape) : ProvableType.size (key (β := β) lay shape).Cells = 49 := rfl

end FlashVerify.Lane.Batch.K13Core
