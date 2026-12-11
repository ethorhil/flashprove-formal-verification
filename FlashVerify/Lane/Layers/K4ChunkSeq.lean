import FlashVerify.Pilot.K3Cells
import FlashVerify.Contract.Channels
import FlashVerify.Compose.StateBytes
import FlashVerify.Lane.Layers.K4Rounds

/-!
# K4-C: one K4 sumcheck's rounds as a chunk kind — the part state and its sequence

K4's layer step (one `blockAtC p`, the stored instance `proof:c1:l0:p3`, 170 rounds) runs seven
sumchecks (`K4Hear.hearFl_runs`). Each is a begin round ("PSC epsilon"), a run of **"PSC round"**
rounds (137 of the 170: runs of 26, 10, 10, 23, 26, 24, 18), then "PSC Y" and "PSC values". This
file is the part-level sequence of one such run, the step of the many-row chunk kind
(`K4ChunkStep`), generic in the run's length `n` (the chunk cap is a parameter, never a literal).

* `K4P`: the chain value `rho`, the running claim, the equality point still to be used `zs` (its
  head is the next round's `z`), and the last challenges `rs` (shifted in, oldest first).
* `k4Q lab r0 e Kb atPt n`: position `k` is chain round `r0 + k`: upstream's `Fmt.Chain.queryW` at
  `formatHash` (kind `elems`, no work, `Kb` verifier blocks) with the message's six words, the one
  element drawn by `Fmt.drawRound`, then upstream's flat round `Fl.pscRound`'s arithmetic
  (`K4Rounds.pscRound_out`): the new claim is `polyAt (w.complete sent claim) r` for the weight
  `wOf atPt z` (`Weight.equality z 3`, or `Weight.plain 3`), `sent` the message's two elements.
* `K4Cut m`: the cut cells (`8 + 3 + 6 m`), `absP`, `R4`, `cuts4` (one chunk over all `n`
  positions), `sb4`.
* `segment_claim`: a segment of `k4Q` is K4Rounds' fold `pscAfter` of its weights, so (with
  `K4Rounds.tscLoop_out` / `levelRounds_out` / `foldRounds_out`) the chunk's claim is upstream's
  loop claim for the same sent coefficients and challenges.
-/

namespace FlashVerify.Lane.Layers.K4C

open OnBytes (E zeroE oneE addE subE mulE)
open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Lane.Layers.K4 (pscAfter Fit)

/-- **The part state of one run of "PSC round" rounds.** -/
structure K4P where
  rho : ByteArray
  claim : E
  zs : List E
  rs : List E

/-- **The weight of one of K4's PSC rounds** (degree 3: two coefficients sent): the equality
weight at `z` (`atPointT` forms) or the plain sum. `weightT_wOf` ties it to upstream's `weightT`. -/
def wOf (atPt : Bool) (z : E) : OnBytes.Psc.Weight :=
  if atPt then OnBytes.Psc.Weight.equality z 3 else OnBytes.Psc.Weight.plain 3

/-- A message's scalars: its words in threes (as `K3S.elems3`). -/
abbrev elems3 : List UInt64 → List E := Pilot.K3S.elems3

/-- The arithmetic of one round after its query: claim, point, challenges. -/
def roundStep (atPt : Bool) (s : K4P) (c : Fmt.Chain) (msg : List UInt64) (d : Fmt.Drawn) :
    Option K4P :=
  match d.elems with
  | [x] =>
    some ⟨c.rho, OnBytes.Psc.polyAt ((wOf atPt (s.zs.headD zeroE)).complete (elems3 msg) s.claim)
      (OnBytes.E.ofTriple x), s.zs.tail ++ [zeroE], s.rs.tail ++ [OnBytes.E.ofTriple x]⟩
  | _ => none

variable (lab r0 : ℕ) (e : Fmt.Entry) (Kb : ℕ) (atPt : Bool) (n : ℕ)

/-- **One run of K4's "PSC round" rounds as a sequence.** Step `k` is chain round `r0 + k`:
upstream's query (`Fmt.Chain.queryW` at `formatHash`, kind `elems`, no work, `Kb` blocks) with the
six message words and the nonce, the draw (`Fmt.drawRound` on the verifier's blocks), then the
round's arithmetic (`roundStep`). -/
def k4Q : SeqSpec where
  σ := K4P
  ω := fun _ => List UInt64 × ℕ
  step := fun k s w =>
    if w.1.length = 6 then
      match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, r0 + k⟩ (wordsBA w.1) .elems 0 w.2
          Kb with
      | none => none
      | some (c, blocks) => roundStep atPt s c w.1 (Fmt.drawRound .two e .elems (Fmt.rowOf blocks))
    else none
  len := n
  inh := fun _ => ⟨([], 0)⟩

/-! ## The cut cells -/

/-- **The carried cells** of a run with point length `m`: chain value, claim, point, challenges. -/
structure K4Cut (m : ℕ) (F : Type) where
  rho : Vector (Word F) 4
  claim : Ext F
  zs : Vector (Ext F) m
  rs : Vector (Ext F) m
deriving ProvableStruct

/-- **`11 + 6 m` cells per cut** (a word is two cells). -/
theorem k4Cut_size (m : ℕ) : ProvableType.size (K4Cut m) = 11 + 6 * m := by
  show ProvableStruct.combinedSize (K4Cut m) = _
  rw [ProvableStruct.combinedSize_eq]
  show 4 * ProvableType.size Word + (ProvableType.size Ext + (m * ProvableType.size Ext +
    (m * ProvableType.size Ext + 0))) = _
  rw [show ProvableType.size Word = 2 from rfl, show ProvableType.size Ext = 3 from rfl]
  omega

variable (m : ℕ)

/-- The part state the cells mean. -/
def absP (x : K4Cut m (F P)) : K4P :=
  ⟨wordsBA (x.rho.toList.map Word.toU), eOfExt x.claim, x.zs.toList.map eOfExt,
    x.rs.toList.map eOfExt⟩

def R4 : StateRel K4P where
  Cells := K4Cut m
  abs := absP m

/-- One chunk over all `n` positions. -/
def cuts4 : Cuts (k4Q lab r0 e Kb atPt n) 1 where
  pos i := n * i
  zero := by simp
  last := by simp [k4Q]
  mono _ _ := by
    show n * _ ≤ n * (_ + 1)
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)

def sb4 : StateBytes (R4 m).Cells (8 * ProvableType.size (K4Cut m)) :=
  (Compose.stateBytesFor (R4 m)).toStateBytes

/-! ## Values -/

theorem canonE_polyAt (x : E) : ∀ g : List E, canonE (OnBytes.Psc.polyAt g x)
  | [] => Pilot.K3Cells.canonE_zeroE
  | _ :: _ => Pilot.K3Cells.canonE_addE _ _

theorem eOfExt_zero : eOfExt (⟨0, 0, 0⟩ : Ext (F P)) = zeroE := by
  symm
  apply Pilot.K3Cells.eq_eOfExt Pilot.K3Cells.canonE_zeroE
  rw [Round.tw_zero]
  apply Code.Cubic.ext <;> rfl

/-- The shifted point: drop the head, a zero at the end. -/
def shiftZ {α : Type} (z : α) (v : Vector α m) : Vector α m :=
  Vector.ofFn fun j => if h : j.val + 1 < m then v[j.val + 1] else z

theorem shiftZ_toList {α β : Type} (f : α → β) (z : α) (v : Vector α m) (hm : 0 < m) :
    (shiftZ m z v).toList.map f = (v.toList.map f).tail ++ [f z] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_map, Vector.length_toList] at h1
    simp only [shiftZ, List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn]
    by_cases hj : j + 1 < m
    · rw [dif_pos hj, List.getElem_append_left (by simp; omega)]
      simp
    · rw [dif_neg hj, List.getElem_append_right (by simp; omega)]
      simp

theorem headD_map {α β : Type} (f : α → β) (d : β) (v : Vector α m) (hm : 0 < m) :
    (v.toList.map f).headD d = f (v[0]'hm) := by
  obtain ⟨⟨l⟩, hl⟩ := v
  cases l with
  | nil => simp at hl; omega
  | cons a l => rfl

/-! ## The weights -/

theorem wOf_d (z : E) : (wOf atPt z).d = 3 := by
  unfold wOf; split <;> rfl

theorem wOf_fixedInv (z : E) : (wOf atPt z).fixedInv = oneE := by
  unfold wOf; split <;> rfl

/-- **The tie to upstream's `weightT`**: K4's PSC-round weight is what `weightT` makes for a form
that admits degree `deg` with two values, at point or not. -/
theorem weightT_wOf (form : OnBytes.Model.RoundForm) (z : E) (deg : ℕ)
    (ha : OnBytes.K.Kc.admitsT form deg = true) (hv : OnBytes.K.Kc.valuesT form deg = 2)
    (hp : OnBytes.K.Kc.atPointT form = atPt) :
    OnBytes.K.Kc.weightT form z deg = some (wOf atPt z) := by
  unfold OnBytes.K.Kc.weightT wOf
  rw [if_pos ha, hv, hp]

/-! ## A run of `k4Q` is K4Rounds' fold -/

/-- The weights of `t` rounds from the point `zs` (round `j` uses `zs[j]`, or 0 past its end). -/
def wsOf (zs : List E) : ℕ → List OnBytes.Psc.Weight
  | 0 => []
  | t + 1 => wOf atPt (zs.headD zeroE) :: wsOf (zs.tail ++ [zeroE]) t

theorem fit_wOf (s : List E) (r : E) (z : E) (rs : List (List E × E)) (ws : List OnBytes.Psc.Weight)
    (hs : s.length = 2) (h : Fit ws rs) : Fit (wOf atPt z :: ws) ((s, r) :: rs) :=
  K4.fit_cons (by rw [hs, wOf_d]) h

theorem elems3_length (l : List UInt64) (h : l.length = 6) : (elems3 l).length = 2 := by
  match l, h with
  | [_, _, _, _, _, _], _ => rfl

/-- **A run of `k4Q` is the fold `pscAfter`** (K4Rounds) of its weights: `t` steps from `s` to `s'`
send coefficient lists of the right lengths, and the claim after them is `pscAfter` of
`wsOf atPt s.zs t`. With `K4Rounds.tscLoop_out` (upstream's `eq2` loop: claim `pscAfter` of the
weights `weightT .eq2 zs[k] 0 = wOf true zs[k]`, `weightT_wOf`) the chunk's claim is upstream's loop
claim for the same coefficients and challenges. -/
theorem runFrom_claim (W : ∀ j, (k4Q lab r0 e Kb atPt n).ω j) : ∀ (t j : ℕ) (s s' : K4P),
    (k4Q lab r0 e Kb atPt n).runFrom W j t s = some s' →
    ∃ rs : List (List E × E), Fit (wsOf atPt s.zs t) rs ∧
      s'.claim = pscAfter (wsOf atPt s.zs t) rs s.claim
  | 0, _, s, s', h => by
    obtain rfl : s = s' := Option.some.inj h
    exact ⟨[], ⟨rfl, fun k hk _ => by simp [wsOf] at hk⟩, rfl⟩
  | t + 1, j, s, s', h => by
    obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    have h1' := h1
    simp only [k4Q] at h1'
    split_ifs at h1' with hl
    split at h1'
    · exact absurd h1' (by simp)
    · rename_i c blocks _
      unfold roundStep at h1'
      split at h1'
      · rename_i x _
        obtain rfl := Option.some.inj h1'
        obtain ⟨rs, hf, hc⟩ := runFrom_claim W t (j + 1) _ s' h
        refine ⟨(elems3 (W j).1, OnBytes.E.ofTriple x) :: rs, fit_wOf atPt _ _ _ _ _
          (elems3_length _ hl) hf, ?_⟩
        rw [hc]
        rfl
      · exact absurd h1' (by simp)

end FlashVerify.Lane.Layers.K4C
