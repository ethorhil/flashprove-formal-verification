import Johnson.Desc.Key.Desc
import Johnson.G.DryKeyLit
import OnBytes.Params.KeyRec.OnceDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FlashVerify.Census
open VerifiableInference.Desc OnBytes OnBytes.Params

/- Conditional ties to the actual wanted tables. The scope facts supplying these
premises are upstream KeyPlacesInScope, outside the supplied build closure.
These statements do not assert that arbitrary OneTime/LinShape values fit. -/
def keyFirst : List (Place × Nat) :=
  [(⟨1, none, 1, .K1⟩, 2), (⟨1, none, 2, .K1⟩, 2)] ++
  Key.wantedLink 0 9581 ++ Key.wantedLink 1 9220 ++
  [(⟨1, none, 4, .frame⟩, 0), (⟨1, none, 5, .K12⟩, 23),
   (⟨1, none, 13, .K13⟩, 20), (⟨1, none, 14, .K1⟩, 2),
   (⟨1, none, 15, .frame⟩, 1)]

def keyShared : List (Place × Nat) :=
  [(⟨2, none, 0, .frame⟩, 0), (⟨2, none, 1, .K14⟩, 1), (⟨2, none, 2, .K1⟩, 2),
   (⟨2, none, 3, .K14⟩, 0), (⟨2, none, 4, .K14⟩, 1), (⟨2, none, 5, .K1⟩, 2),
   (⟨2, none, 6, .K14⟩, 0), (⟨2, none, 7, .K14⟩, 1), (⟨2, none, 8, .K14⟩, 1),
   (⟨2, none, 9, .K12⟩, 35), (⟨2, none, 10, .K12⟩, 24), (⟨2, none, 11, .frame⟩, 1)]

def keyThird : List (Place × Nat) :=
  [(⟨3, none, 0, .K14⟩, 0), (⟨3, none, 1, .frame⟩, 0),
   (⟨3, none, 2, .K12⟩, 30), (⟨3, none, 3, .frame⟩, 0)]

theorem key_first_wanted (one : OneTime) (a b : Lkp.Public)
    (hlook : Wf.lookupsOf one.ranges (Wf.matrixOf one.lin) = [a, b])
    (ha : (Lkp.roundsOf 0 a).length = 9581) (hb : (Lkp.roundsOf 0 b).length = 9220)
    (hr : Key.testRounds one.ranges.stages = 23)
    (hc : (Wf.matrixOf one.lin).kCol = 18) (hw : (linMessageW one.lin).isSome = true) :
    Key.wantedFirst one = keyFirst := by
  simp [Key.wantedFirst, hlook, ha, hb, hr, hc, hw, keyFirst, Key.wantedLink]

theorem key_shared_wanted (s : LinShape) (hs : s.sharedSplitNeeded = true)
    (hu : Key.proximityRounds s.testU = 35) (ho : Key.proximityRounds s.testOmega = 24) :
    Key.wantedShared s = keyShared := by
  simp [Key.wantedShared, hs, hu, ho, keyShared]

theorem key_third_wanted (s : LinShape) (hw : Key.proximityRounds s.testOwn = 30) :
    Key.wantedSecond s = keyThird := by
  simp [Key.wantedSecond, hw, keyThird]

/- These use upstream's closed typed full-size shape. The equality of that shape
to the live parsed public files remains the caller's obligation. -/
theorem key_shared_typed : Key.wantedShared keyOnceShape = keyShared := by decide +kernel

theorem key_third_typed : Key.wantedSecond keyOnceShape = keyThird := by decide +kernel

def keyK14 : _root_.Desc.K14.P14 :=
  { set := recordSet, scope := .once, codes := keyCodes1, S := keyOnceShape,
    item := 0, beforePoint := [(1, 0), (1, 5)] }

theorem key_k14_blocks :
    ((_root_.Desc.K14.blocksOr keyK14).map fun b => (b.place, b.rounds.length)) =
      (keyShared.drop 1).take 8 := by decide +kernel

theorem key_k14_before :
    ((_root_.Desc.K14.blocksOr keyK14).map (·.before)) =
      [[(1, 0), (1, 5)], [], [], [(2, 0)], [], [],
       [(2, 0), (2, 1), (2, 2)], [(2, 2)]] := by decide +kernel

theorem key_k14_claims_after :
    ((_root_.Desc.K14.blocksOr keyK14).map fun b =>
      (b.claims.map (·.1), b.after.map (·.1))) = List.replicate 8 ([], []) := by decide +kernel

theorem key_size :
    (keyFirst.length, keyShared.length, keyThird.length) = (19, 12, 4) ∧
    ((keyFirst.map (·.2)).sum, (keyShared.map (·.2)).sum,
      (keyThird.map (·.2)).sum) = (18851, 68, 30) := by decide

theorem key_written_rounds :
    (Johnson.G.dryKeyFull.1.length, Johnson.G.dryKeyFull.2.1.length,
      Johnson.G.dryKeyFull.2.2.length) = (18851, 68, 30) :=
  Johnson.G.dryKeyFull_length

theorem key_lookup_sites (one : OneTime) (s : Setting) (i : Nat) (x : Key.Lookup) :
    (Key.lookupLink one s i x).order = [(1, "objects"), (1, "planes"), (1, "guests")] ∧
    (Key.lookupLink one s i x).orderAfter = [] := ⟨rfl, rfl⟩

theorem key_lookup_claim_names (s : Setting) (i : Nat) (x : Key.Lookup) :
    ((K3.lookupKind Key.lookupSeat [(1, 0), (1, 1)] 0 []
      (Key.lookupPlace s i x)).claims.map (·.1)) = ["objects", "planes", "guests"] ∧
    (K3.lookupKind Key.lookupSeat [(1, 0), (1, 1)] 0 []
      (Key.lookupPlace s i x)).after = [] := ⟨rfl, rfl⟩

theorem key_lookup_steps (one : OneTime) (s : Setting) (i : Nat) (x : Key.Lookup) :
    (Key.lookupLink one s i x).blocksInOrder.length = 6 := rfl

/- wantedOk is checked by Key/Slot before exposing the bare run. -/
theorem key_of_wanted {Xi : Type} (f : FileDescription Xi)
    (hw : f.wantedOk = true)
    (ht : f.wanted = keyFirst ++ keyShared ++ keyThird) :
    f.places.map (·.2) = keyFirst ++ keyShared ++ keyThird :=
  (eq_of_beq hw).trans ht

end FlashVerify.Census
