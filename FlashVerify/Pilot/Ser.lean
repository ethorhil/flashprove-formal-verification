import Mathlib.Data.List.Basic

/-!
# Step 4.5 pilot: the generic route to an injective state serializer (for 4.7)

An injective byte/cell form of the arm's record (`First.S` and its parts) is what a whole-state cut
needs (the side log hashes it; `Compose.LogSplit.inj` needs it one to one). The generic route: one
class `Ser α` with an encoder to a list of numbers and a decoder that **undoes it in front of any
rest** (`dec_enc`). Injectivity follows once (`Ser.enc_inj`), and the class is closed under the
combinators a record is made of — so a record type needs one line (an equivalence to a product of
its fields), not a serializer and a proof of its own.

* `Ser.enc_inj`: every `Ser` encoder is injective (and prefix-free, so concatenation is safe).
* Instances: `ℕ`, `Int`, `Bool`, `UInt8`, `UInt32`, `UInt64`, `Char`, `String`, `Unit`, `α × β`, `α ⊕ β`,
  `Option α`, `List α`, `Array α`; `Ser.ofEquiv` for any type with a left inverse into a `Ser` type.
* A record example at the end (`Demo`), the pattern every upstream record follows.

Numbers are unbounded here; the cell form (each number in base-2³² limbs with a length) is one more
fixed injective step after `enc`.
-/

namespace FlashVerify.Pilot

/-- **A self-delimiting serializer**: decoding the encoding followed by anything gives the value back
and the rest untouched. -/
class Ser (α : Type) where
  enc : α → List ℕ
  dec : List ℕ → Option (α × List ℕ)
  dec_enc : ∀ a rest, dec (enc a ++ rest) = some (a, rest)

namespace Ser

/-- **Every serializer is injective.** -/
theorem enc_inj {α : Type} [Ser α] : Function.Injective (enc (α := α)) := by
  intro a b h
  have ha := dec_enc (α := α) a []
  have hb := dec_enc (α := α) b []
  rw [h, hb] at ha
  exact (congrArg Prod.fst (Option.some.inj ha)).symm

instance : Ser ℕ where
  enc n := [n]
  dec | n :: rest => some (n, rest) | [] => none
  dec_enc _ _ := rfl

instance : Ser Unit where
  enc _ := []
  dec rest := some ((), rest)
  dec_enc _ _ := rfl

/-- **Along a left inverse** (records: to and from the product of their fields). -/
def ofEquiv {α β : Type} [Ser β] (f : α → β) (g : β → α) (h : ∀ a, g (f a) = a) : Ser α where
  enc a := enc (f a)
  dec l := (dec (α := β) l).map fun p => (g p.1, p.2)
  dec_enc a rest := by simp [dec_enc, h]

instance {α β : Type} [Ser α] [Ser β] : Ser (α × β) where
  enc p := enc p.1 ++ enc p.2
  dec l := (dec (α := α) l).bind fun p => (dec (α := β) p.2).map fun q => ((p.1, q.1), q.2)
  dec_enc p rest := by simp [List.append_assoc, dec_enc]

instance {α β : Type} [Ser α] [Ser β] : Ser (α ⊕ β) where
  enc
    | .inl a => 0 :: enc a
    | .inr b => 1 :: enc b
  dec
    | 0 :: l => (dec (α := α) l).map fun p => (.inl p.1, p.2)
    | 1 :: l => (dec (α := β) l).map fun p => (.inr p.1, p.2)
    | _ => none
  dec_enc s rest := by cases s <;> simp [dec_enc]

instance : Ser Bool := ofEquiv (fun b => if b then Sum.inr () else (Sum.inl () : Unit ⊕ Unit))
  (fun s => s.isRight) (fun b => by cases b <;> rfl)

instance {α : Type} [Ser α] : Ser (Option α) := ofEquiv
  (fun o => match o with | none => Sum.inl () | some a => (Sum.inr a : Unit ⊕ α))
  (fun s => match s with | .inl _ => none | .inr a => some a) (fun o => by cases o <;> rfl)

/-- The elements of a list, `n` of them. -/
def decN {α : Type} [Ser α] : ℕ → List ℕ → Option (List α × List ℕ)
  | 0, l => some ([], l)
  | n + 1, l => (dec (α := α) l).bind fun p => (decN n p.2).map fun q => (p.1 :: q.1, q.2)

theorem decN_enc {α : Type} [Ser α] : ∀ (as : List α) (rest : List ℕ),
    decN as.length ((as.flatMap enc) ++ rest) = some (as, rest)
  | [], rest => rfl
  | a :: as, rest => by
    simp only [List.length_cons, decN, List.flatMap_cons, List.append_assoc, dec_enc,
      Option.bind_some, decN_enc as rest, Option.map_some]

instance {α : Type} [Ser α] : Ser (List α) where
  enc as := as.length :: as.flatMap enc
  dec | n :: l => decN n l | [] => none
  dec_enc as rest := by
    show decN as.length ((as.flatMap enc) ++ rest) = _
    exact decN_enc as rest

instance {α : Type} [Ser α] : Ser (Array α) :=
  ofEquiv Array.toList List.toArray (fun a => by cases a; rfl)

instance : Ser UInt8 := ofEquiv UInt8.toNat UInt8.ofNat (fun a => by simp)
instance : Ser UInt32 := ofEquiv UInt32.toNat UInt32.ofNat (fun a => by simp)
instance : Ser UInt64 := ofEquiv UInt64.toNat UInt64.ofNat (fun a => by simp)
instance : Ser Char := ofEquiv Char.toNat Char.ofNat (fun a => by simp [Char.ofNat_toNat])
instance : Ser Int := ofEquiv
  (fun i => match i with | .ofNat n => (Sum.inl n : ℕ ⊕ ℕ) | .negSucc n => Sum.inr n)
  (fun s => match s with | .inl n => Int.ofNat n | .inr n => Int.negSucc n)
  (fun i => by cases i <;> rfl)
instance : Ser String := ofEquiv String.toList String.ofList (fun a => by simp)

/-! ## The pattern for a record -/

/-- A record of the shape upstream's are (a counter, an optional word triple, a list of names). -/
structure Demo where
  next : ℕ
  reply : Option (UInt64 × UInt64 × UInt64)
  names : Array String

/-- **One line per record**: to and from the product of its fields. -/
instance : Ser Demo := ofEquiv (fun d => (d.next, d.reply, d.names))
  (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun _ => rfl)

example : Function.Injective (enc (α := Demo)) := enc_inj

end Ser

end FlashVerify.Pilot
