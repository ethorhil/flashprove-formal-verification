import FlashVerify.Pilot.K3Cells
import FlashVerify.Pilot.K3Rounds
import FlashVerify.Contract.Channels
import FlashVerify.Compose.StateBytes

/-!
# K5-C: one run of K5's "PSC round" rounds as a chunk kind — the part state and its sequence

K5's group step (162 rounds, `K5Chain.planStrS`) runs seven masked sumchecks (`hear`'s `sum`
verb, upstream's `MaskedSum.hear`). Five are products of two maps (`products n m`: `n` variables
`.plain 4`), whose variable rounds are **"PSC round"** rounds of three sent elements (9 message
words; shape `b` of `K5Chain.shapesS`): 110 of the 162 rounds, in runs of 17, 14, 13, 16, 13, 20
and 17 at the stored instance. This file is the part-level sequence of one such run, the step of
the many-row chunk kind (`K5RunStep`), generic in the run's length `n` (the chunk cap is a
parameter). It follows K4-C's PSC-round kind (`K4ChunkSeq`, degree 3 there), at K5's weight: the
plain sum of a degree-4 variable, the linear coefficient not sent (`MaskedSum.complete (.plain 4)`).

* `K5R`: the chain value `rho`, the running claim, the last challenges `rs` (shifted in).
* `k5Q lab r0 e Kb n`: position `k` is chain round `r0 + k`: upstream's `Fmt.Chain.queryW` at
  `formatHash` (kind `elems`, no work, `Kb` verifier blocks) with the nine message words, the one
  element drawn by `Fmt.drawRound`, then the round of upstream's fold `MaskedSum.after`: the new
  claim is `valueAt (complete (.plain 4) sent claim) r`.
* `K5Cut m`: the cut cells (`11 + 3 m`), `absP`, `R5`, `cuts5` (one chunk over all `n`
  positions), `sb5`.
-/

namespace FlashVerify.Lane.Layers.K5C

open OnBytes (E zeroE oneE addE subE mulE)
open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Transcript.Call (wordsBA)
open VerifiableInference.Desc.Part.MaskedSum (Var complete valueAt)

/-- **The part state of one run of "PSC round" rounds.** -/
structure K5R where
  rho : ByteArray
  claim : E
  rs : List E

/-- A message's scalars: its words in threes (as `K3S.elems3`). -/
abbrev elems3 : List UInt64 → List E := Pilot.K3S.elems3

/-- K5's PSC-round variable: summed plainly, degree 4 (`products`' variables). -/
abbrev v4 : Var := .plain 4

/-- The arithmetic of one round after its query: claim and challenges. -/
def roundStep (s : K5R) (c : Fmt.Chain) (msg : List UInt64) (d : Fmt.Drawn) : Option K5R :=
  match d.elems with
  | [x] =>
    some ⟨c.rho, valueAt (complete v4 (elems3 msg) s.claim) (OnBytes.E.ofTriple x),
      s.rs.tail ++ [OnBytes.E.ofTriple x]⟩
  | _ => none

variable (lab r0 : ℕ) (e : Fmt.Entry) (Kb : ℕ) (n : ℕ)

/-- **One run of K5's "PSC round" rounds as a sequence.** Step `k` is chain round `r0 + k`:
upstream's query (`Fmt.Chain.queryW` at `formatHash`, kind `elems`, no work, `Kb` blocks) with the
nine message words and the nonce, the draw (`Fmt.drawRound` on the verifier's blocks), then the
round's arithmetic (`roundStep`). -/
def k5Q : SeqSpec where
  σ := K5R
  ω := fun _ => List UInt64 × ℕ
  step := fun k s w =>
    if w.1.length = 9 then
      match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, r0 + k⟩ (wordsBA w.1) .elems 0 w.2
          Kb with
      | none => none
      | some (c, blocks) => roundStep s c w.1 (Fmt.drawRound .two e .elems (Fmt.rowOf blocks))
    else none
  len := n
  inh := fun _ => ⟨([], 0)⟩

/-! ## The cut cells -/

/-- **The carried cells** of a run keeping `m` challenges: chain value, claim, challenges. -/
structure K5Cut (m : ℕ) (F : Type) where
  rho : Vector (Word F) 4
  claim : Ext F
  rs : Vector (Ext F) m
deriving ProvableStruct

/-- **`11 + 3 m` cells per cut** (a word is two cells). -/
theorem k5Cut_size (m : ℕ) : ProvableType.size (K5Cut m) = 11 + 3 * m := by
  first
    | (have h : ProvableType.size (K5Cut m) = 8 + (3 + (m * 3 + 0)) := rfl; omega)
    | (have h : ProvableType.size (K5Cut m) = 8 + (3 + (3 * m + 0)) := rfl; omega)
    | (have h : ProvableType.size (K5Cut m) = 8 + (3 + m * 3) := rfl; omega)
    | (have h : ProvableType.size (K5Cut m) = 8 + 3 + m * 3 := rfl; omega)
    | (simp only [ProvableType.size, explicit_provable_type, ProvableStruct.combinedSize_eq,
        ProvableStruct.combinedSize']; omega)

variable (m : ℕ)

/-- The part state the cells mean. -/
def absP (x : K5Cut m (F P)) : K5R :=
  ⟨wordsBA (x.rho.toList.map Word.toU), eOfExt x.claim, x.rs.toList.map eOfExt⟩

def R5 : StateRel K5R where
  Cells := K5Cut m
  abs := absP m

/-- One chunk over all `n` positions. -/
def cuts5 : Cuts (k5Q lab r0 e Kb n) 1 where
  pos i := n * i
  zero := by simp
  last := by simp [k5Q]
  mono _ _ := by
    show n * _ ≤ n * (_ + 1)
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)

def sb5 : StateBytes (R5 m).Cells (8 * ProvableType.size (K5Cut m)) :=
  (Compose.stateBytesFor (R5 m)).toStateBytes

/-! ## Values -/

theorem canonE_valueAt (x : E) : ∀ g : List E, canonE (valueAt g x)
  | [] => Pilot.K3Cells.canonE_zeroE
  | _ :: _ => Pilot.K3Cells.canonE_addE _ _

/-- The shifted list: drop the head, `z` at the end. -/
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

/-! ## A whole run is upstream's fold -/

/-- **A run of `k5Q` from position `k` is upstream's fold `MaskedSum.after`** over the rounds'
sent elements and challenges (whatever the chain gives), with the challenges shifted in. -/
theorem runFrom_claim (ws : ∀ j, (k5Q lab r0 e Kb n).ω j) :
    ∀ (j k : ℕ) (s s' : K5R), (k5Q lab r0 e Kb n).runFrom ws k j s = some s' →
      ∃ rounds : List (List E × E), rounds.length = j ∧
        s'.claim = VerifiableInference.Desc.Part.MaskedSum.after (List.replicate j v4) rounds s.claim
  | 0, _, s, s', h => by
    cases h
    exact ⟨[], rfl, rfl⟩
  | j + 1, k, s, s', h => by
    obtain ⟨t, ht, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rounds, hl, hc⟩ := runFrom_claim ws j (k + 1) t s' hr
    simp only [k5Q] at ht
    split_ifs at ht
    split at ht
    · cases ht
    · rename_i c blocks _
      unfold roundStep at ht
      split at ht
      · rename_i x _
        cases ht
        refine ⟨(elems3 (ws k).1, OnBytes.E.ofTriple x) :: rounds, by simp [hl], ?_⟩
        rw [hc, List.replicate_succ]
        rfl
      · cases ht

end FlashVerify.Lane.Layers.K5C
