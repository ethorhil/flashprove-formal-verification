import FlashVerify.Serial.WholeCut
import Johnson.Desc.First.Batch.Place
import Johnson.Desc.First.Parts

/-!
# The whole-state relation for K9's shut component

Only the three flags written by `K9.closed L L.check.frame` are touched. The rest is the
actual `First.S`, with those flags normalized to false. `shutParting` is one to one, so
`wholeSplit shutParting` gives uniqueness without assuming a future `FirstChainRel`.
This is a component relation for chunk D, not a new cut or a standalone K9 chunk.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9ShutState

open FlashVerify.Contract
open FlashVerify.Serial
open VerifiableInference.Desc.First (S linkP linkP_lawful)

abbrev Flags := Bool × Bool × Bool

def flags (L : OnBytes.Model.LinkCtx) : Flags :=
  (L.check.inLink, L.list.walked, L.done)

def withFlags (L : OnBytes.Model.LinkCtx) (f : Flags) : OnBytes.Model.LinkCtx :=
  { L with check := { L.check with inLink := f.1 }, list := { L.list with walked := f.2.1 }, done := f.2.2 }

def get (s : S) : Option Flags := s.link?.map flags

def put (s : S) (f : Flags) : S :=
  match s.link? with
  | none => s
  | some L => s.putLink (withFlags L f)

def rest (s : S) : S := put s (false, false, false)

def rebuild (f : Option Flags) (s : S) : S :=
  match f with
  | none => s
  | some v => put s v

theorem link_put {s : S} {L : OnBytes.Model.LinkCtx} (h : s.link? = some L) (f : Flags) :
    (put s f).link? = some (withFlags L f) := by
  unfold put
  rw [h]
  exact linkP_lawful.get_set s (withFlags L f) L h

theorem put_put (s : S) (f g : Flags) : put (put s f) g = put s g := by
  cases h : s.link? with
  | none => simp [put, h]
  | some L =>
    have hp := link_put h f
    have he : put s f = s.putLink (withFlags L f) := by simp only [put, h]
    have heg : put s g = s.putLink (withFlags L g) := by simp only [put, h]
    change (match (put s f).link? with
      | none => put s f
      | some M => (put s f).putLink (withFlags M g)) = put s g
    rw [hp, he, heg]
    change linkP.set (linkP.set s (withFlags L f)) (withFlags (withFlags L f) g) =
      linkP.set s (withFlags L g)
    rw [linkP_lawful.set_set]
    rfl

theorem rebuild_get_rest (s : S) : rebuild (get s) (rest s) = s := by
  cases h : s.link? with
  | none => simp [rebuild, get, rest, put, h]
  | some L =>
    simp only [get, h, Option.map_some, rebuild, rest]
    rw [put_put]
    unfold put
    rw [h]
    dsimp only
    have hf : withFlags L (flags L) = L := by cases L; rfl
    rw [hf]
    exact linkP_lawful.set_get s L h

/-- The touched fields are exactly the shut flags; no other field is discarded. -/
def shutParting : Parting S (Option Flags) S where
  get := get
  other := rest
  inj s t hg hr := by
    rw [← rebuild_get_rest s, ← rebuild_get_rest t, hg, hr]

def split : LogSplit S (Option Flags ⊕ S) 1 := wholeSplit shutParting

theorem rest_put (s : S) (f : Flags) : rest (put s f) = rest s := put_put s f _

theorem closed_eq (L : OnBytes.Model.LinkCtx) :
    VerifiableInference.Desc.K9.closed L L.check.frame = withFlags L (false, true, true) := rfl

theorem shut_rest {s : S} {L : OnBytes.Model.LinkCtx} (h : s.link? = some L) :
    rest (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) = rest s := by
  have hp : s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame) =
      put s (false, true, true) := by simp only [put, h, closed_eq]
  rw [hp]
  exact rest_put s _

/-- The full serialized rest passes through shut unchanged, including its open tail. -/
theorem shut_log_frame {s : S} {L : OnBytes.Model.LinkCtx} (h : s.link? = some L) :
    split.closed (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) = split.closed s ∧
      split.tail (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) = split.tail s :=
  wholeSplit_frame shutParting (shut_rest h)

structure Core (F : Type) where
  live : F
  inLink : F
  walked : F
  done : F
deriving ProvableStruct

/-- An absence flag plus three booleans; the relation accepts only upstream states with this view.
The row must constrain `live = 1` before shutting. -/
def absCore (c : Core (F P)) : Option Flags :=
  if c.live = 1 then some (decide (c.inLink = 1), decide (c.walked = 1), decide (c.done = 1))
  else none

def logged : Ledger.LogStateFor S (Option Flags ⊕ S) 1 :=
  wholeLogState Core absCore shutParting

def rel : StateRelR S := logged.rel

theorem cells_size : ProvableType.size rel.Cells = 24 := rfl

theorem unique (x : rel.Cells (F P)) (s t : S) (hs : rel.Rel x s) (ht : rel.Rel x t) :
    s = t ∨ HashCollision := rel.unique x s t hs ht

end FlashVerify.Lane.Batch.K9ShutState

