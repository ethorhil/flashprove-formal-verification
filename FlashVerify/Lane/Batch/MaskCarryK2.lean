import FlashVerify.Lane.Batch.MaskCarry
import FlashVerify.Lane.Batch.K10Kind

/-!
# BX-3 M3: the cut-bit premise at K2's switch targets

Upstream `OnBytes/Iop/Req.lean:97–101` constructs every request group's target with
`rest.bits = 0`. This holds for every request shape and every list of live messages;
neither the written plan nor any coefficient values need evaluation.

`places_cut` carries that structural fact through `reqGroups`; `swFrame_cut` gives
exactly the premise of `MaskCarry.places_strict` and `MaskCarry.carried_tie`.
`written_closing_targets` supplies the next target after each of the 25 written
closings: indices 1 through 25, including the finish after closing 24.

K2 reads these targets from the request groups: `Tw/K2/First.lean:firstFront`,
`Tw/K2/Cuts.lean:headSwitchEW`, and `Tw/K2C/Kind.lean:decideWith`'s finish case.
The live frame still needs the shape invariant `f.groups = reqGroups f.shape`;
`frame_cut` exposes this explicitly. Every hypothesis below concerns only shape,
indices, or successful frame construction. No hypothesis inspects `old.d` values.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.MaskCarryK2

open OnBytes
open VerifiableInference.Desc

/-- The constructor always reserves a single row for the rest. -/
theorem reqGroupAt_rest_bits (s : Params.ReqShape) (l : Nat) (alive : List ReqAlive) :
    (reqGroupAt s l alive).1.target.rest.bits = 0 := rfl

/-- The structural fact survives construction of the whole list of groups. -/
theorem reqGroupsFrom_rest_bits (s : Params.ReqShape) :
    ∀ (count l : Nat) (alive : List ReqAlive),
      ∀ G ∈ reqGroupsFrom s count l alive, G.target.rest.bits = 0
  | 0, _, _, _, h => nomatch h
  | count + 1, l, alive, G, h => by
    rw [reqGroupsFrom] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact reqGroupAt_rest_bits s l alive
    · exact reqGroupsFrom_rest_bits s count (l + 1) _ G h

/-- Every actual request-group lookup has a zero-bit rest cut. -/
theorem reqGroups_rest_bits {s : Params.ReqShape} {m : Nat} {G : ReqGroup}
    (hG : (reqGroups s)[m]? = some G) : G.target.rest.bits = 0 := by
  rw [reqGroups_eq] at hG
  exact reqGroupsFrom_rest_bits s (s.link.length + 1) 0 [] G
    (by simpa using Array.mem_of_getElem? hG)

/-- **K2's cut-bit bound**, for any request shape and any code list. -/
theorem places_cut (codes : Codes) {s : Params.ReqShape} {m : Nat} {G : ReqGroup}
    (hG : (reqGroups s)[m]? = some G) :
    (SwitchPlaces.make codes G.target).cut.bits ≤
      (SwitchPlaces.make codes G.target).rowBits := by
  change G.target.rest.bits ≤ switchRowBits G.target G.target.rest.part
  rw [reqGroups_rest_bits hG]
  exact Nat.zero_le _

/-- **The exact premise consumed by M3**, at a successfully built K2 frame.
`swFrame` tests code indices and the number of kept IDs, never coefficient values. -/
theorem swFrame_cut {S : Statement} {old : SingleRows} {s : Params.ReqShape}
    {m g : Nat} {G : ReqGroup} {anew : Array Nat} {W : SwitchFrame}
    (hG : (reqGroups s)[m]? = some G)
    (hW : Own.swFrame S old G.target g anew = some W) :
    W.places.cut.bits ≤ W.places.rowBits := by
  rw [(MaskCarry.swFrame_fields hW).1]
  exact places_cut S.codes hG

/-- The live-frame form: only the public group-list invariant is required. -/
theorem frame_cut {S : Statement} {old : SingleRows} {f : ReqFrame}
    {m g : Nat} {G : ReqGroup} {anew : Array Nat} {W : SwitchFrame}
    (hf : f.groups = reqGroups f.shape) (hG : f.groups[m]? = some G)
    (hW : Own.swFrame S old G.target g anew = some W) :
    W.places.cut.bits ≤ W.places.rowBits := by
  rw [hf] at hG
  exact swFrame_cut hG hW

/-- The carried row's placement is therefore strictly increasing at K2. -/
theorem swFrame_places_strict {S : Statement} {old : SingleRows} {s : Params.ReqShape}
    {m g : Nat} {G : ReqGroup} {anew : Array Nat} {W : SwitchFrame}
    (hG : (reqGroups s)[m]? = some G)
    (hW : Own.swFrame S old G.target g anew = some W) : StrictMono W.places.get := by
  intro i j hij
  exact MaskCarry.places_strict W.places (swFrame_cut hG hW) hij

/-- Construction emits exactly the requested number of groups. -/
theorem reqGroupsFrom_length (s : Params.ReqShape) :
    ∀ (count l : Nat) (alive : List ReqAlive), (reqGroupsFrom s count l alive).length = count
  | 0, _, _ => rfl
  | count + 1, l, alive => by
    simp only [reqGroupsFrom, List.length_cons, reqGroupsFrom_length s count]

/-- One group per link, followed by the finish's group. -/
theorem reqGroups_size (s : Params.ReqShape) : (reqGroups s).size = s.link.length + 1 := by
  rw [reqGroups_eq, List.size_toArray, reqGroupsFrom_length]

/-- Every link and the finish has an actual target satisfying the bound. -/
theorem target_exists (codes : Codes) (s : Params.ReqShape) (m : Nat)
    (hm : m ≤ s.link.length) :
    ∃ G, (reqGroups s)[m]? = some G ∧
      G.target.rest.bits = 0 ∧
      (SwitchPlaces.make codes G.target).cut.bits ≤
        (SwitchPlaces.make codes G.target).rowBits := by
  have hi : m < (reqGroups s).size := by rw [reqGroups_size]; omega
  have hG : (reqGroups s)[m]? = some ((reqGroups s)[m]'hi) := Array.getElem?_eq_getElem hi
  exact ⟨_, hG, reqGroups_rest_bits hG, places_cut codes hG⟩

/-- **All 25 written closings' next switch targets**, including the finish at 25.
Only membership in the public written closing list is assumed. -/
theorem written_closing_targets (codes : Codes) :
    ∀ P ∈ K10Kind.pars,
      ∃ G, (reqGroups ReqLit.shapeFull)[P.link + 1]? = some G ∧
        G.target.rest.bits = 0 ∧
        (SwitchPlaces.make codes G.target).cut.bits ≤
          (SwitchPlaces.make codes G.target).rowBits := by
  intro P hP
  rw [K10Kind.pars_closed] at hP
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hP
  have hlen : ReqLit.shapeFull.link.length = 25 :=
    FlashVerify.Lane.Prep.MaskRows.written_link_mask_shape.1
  apply target_exists
  rw [hlen]
  change l + 1 ≤ 25
  have := List.mem_range.1 hl
  omega

end FlashVerify.Lane.Batch.MaskCarryK2
