import FlashVerify.Pilot.K3Tie
import Johnson.Desc.First.Look.K3Whole

/-!
# Lane Lookup, card K3-7: the bits' sumcheck and the three roundless steps behind a K3 place

* `bitsCall_shapeOk`, `bitsCall_ownSlots`, `bitsCall_hiding`: the bits' call (`K3.bitsCall`,
  Rounds.lean:203): m variables at a point, degree 3, ends `⟨2,1⟩`; `2m + 3` own slots.
* `bits_eq`: the bits' `sumV` (end term `x₀² − x₀`) is its writes (`K3Tie.whole_eq`, via the same
  argument as `K3Parts.sumV_eq`, restated here so the file does not depend on unbuilt modules).
* `quietLook_iff` (proof file only): a public check, no cells, no rounds: something was heard and
  its shape's seven numbers are the layout's; the state is unchanged.
* `quietDigits_iff`: the ledger's `next` is the plan's number; `planClaimsF` is laid.
* `quietHead_ok`: only at an opened head link; lays one weights claim and changes nothing else.
  What that claim is belongs to K6 (`First.Look.weightsClaim`).
-/

namespace FlashVerify.Lane.Lookup.K3Bits

open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff Fork)
open VerifiableInference.Desc.Part.MaskedSum
open VerifiableInference.Desc.K3 (sumV bitsCall roundsOf quietLook quietDigits quietHead)
open VerifiableInference.Desc (named need)
open FlashVerify.Pilot.K3Tie

/-! ## The bits' call -/

theorem bitsCall_all (z : List E) :
    (bitsCall z).all = z.map (fun x => Var.point x 3) ++ [Var.point zeroE 3] := rfl

theorem bitsCall_d (z : List E) : ∀ v ∈ (bitsCall z).all, v.d = 3 := by
  intro v hv
  rw [bitsCall_all] at hv
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hv
  rcases hv with ⟨b, -, rfl⟩ | rfl <;> rfl

theorem bitsCall_shapeOk (z : List E) : shapeOk (bitsCall z) = true := by
  simp [shapeOk, bitsCall, Var.d]

theorem foldl_d3 : ∀ (vs : List Var) (n : ℕ), (∀ v ∈ vs, v.d = 3) →
    vs.foldl (fun n v => n + (v.d - 1)) n = n + 2 * vs.length
  | [], n, _ => by simp
  | v :: vs, n, h => by
    rw [List.foldl_cons, h v (by simp), foldl_d3 vs _ (fun w hw => h w (by simp [hw]))]
    simp; omega

theorem bitsCall_ownSlots (z : List E) : ownSlots (bitsCall z).all = 2 * z.length + 3 := by
  unfold ownSlots
  rw [foldl_d3 _ _ (bitsCall_d z), bitsCall_all]
  simp; omega

theorem powersFrom_length (x : E) : ∀ (n : ℕ) (a : E), (powersFrom x n a).length = n
  | 0, _ => rfl
  | n + 1, a => by simp [powersFrom, powersFrom_length x n]

theorem hidingAt_d3 : ∀ (l : List (Var × E)), l ≠ [] → (∀ x ∈ l, x.1.d = 3) →
    (hidingAt l).1.length = 2 * l.length + 1
  | [], h, _ => absurd rfl h
  | [x], _, h => by simp [hidingAt, powersFrom_length, h x (by simp)]
  | x :: y :: rest, _, h => by
    show (powersFrom _ (x.1.d - 1) _ ++ (hidingAt (y :: rest)).1).length = _
    rw [List.length_append, powersFrom_length, h x (by simp),
      hidingAt_d3 (y :: rest) (by simp) (fun w hw => h w (by simp [hw]))]
    simp; omega

/-- The hiding polynomial of the bits has as many coefficients as own slots, once the rounds give
one challenge per variable. -/
theorem bitsCall_hiding (z : List E) (r : List E) (hr : r.length = z.length + 1) :
    (hidingAt ((bitsCall z).all.zip r)).1.length = ownSlots (bitsCall z).all := by
  rw [bitsCall_ownSlots, hidingAt_d3]
  · rw [List.length_zip, bitsCall_all]; simp [hr]; omega
  · intro h
    have := congrArg List.length h
    rw [List.length_zip, bitsCall_all] at this; simp [hr] at this
  · intro x hx
    exact bitsCall_d z x.1 (List.of_mem_zip hx).1

/-- The bits' end term: `x₀² − x₀`. -/
def bitsEnd : List E → List E → E := fun _ x =>
  subE (mulE (x.getD 0 zeroE) (x.getD 0 zeroE)) (x.getD 0 zeroE)

/-- **The bits' sumcheck is its writes.** -/
theorem bits_eq (z : List E) (F : Fork) (rs : List Fmt.RoundView) (R : Read)
    (hal : VerifiableInference.Desc.First.ProdV.elementsAlone
      (rs.take (roundsOf (bitsCall z))) = true)
    (hR : readAll (bitsCall z) (rs.take (roundsOf (bitsCall z))) = some R)
    (hn : R.values.length = 1) (hr : R.rounds.length = z.length + 1)
    (hβ : OnBytes.isZeroE (betaR R) = false)
    (hv : F.vp.size = F.ns) (hm : F.mf.size = F.ns)
    (hfree : FreeIn F F.next (F.next + (2 * z.length + 3) + 1)) :
    sumV (Aff.ofConst zeroE) (bitsCall z) bitsEnd F rs =
      some ((heardOf (Aff.ofConst zeroE) (bitsCall z) F zeroE R,
          rowForm (heardOf (Aff.ofConst zeroE) (bitsCall z) F zeroE R)
            (bitsEnd (R.rounds.map (·.2)) R.values) {}),
        applyW (fork1 (bitsCall z) F R) (wholeW (bitsCall z) F R),
        rs.drop (roundsOf (bitsCall z))) := by
  have hT : F.publicPart (Aff.ofConst zeroE) = some zeroE := by
    simp [Fork.publicPart, Aff.ofConst]
  have hw := whole_eq (Aff.ofConst zeroE) (bitsCall z) ⟨2, 1⟩ bitsEnd F
    (rs.take (roundsOf (bitsCall z))) zeroE R rfl (bitsCall_shapeOk z) hT hR hn
    (bitsCall_hiding z _ (by simp [hr])) hv hm
    (by rw [bitsCall_ownSlots, hn]; exact hfree)
  unfold sumV
  rw [hal]
  simp only [Bool.not_true, Bool.false_eq_true, if_false, hw]
  rw [show (heardOf (Aff.ofConst zeroE) (bitsCall z) F zeroE R).r.getLastD zeroE = betaR R
    from rfl, hβ]
  rfl

/-! ## The three steps without a round -/

open VerifiableInference.Desc.First (S)

theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem named_ok {α : Type} {n : String} {o : Option α} {a : α} (h : named n o = .ok a) :
    o = some a := by
  cases o with
  | none => cases h
  | some x => cases h; rfl

theorem need_ok {n : String} {b : Bool} {u : Unit} (h : need n b = .ok u) : b = true := by
  cases b with
  | false => cases h
  | true => rfl

/-- **`quietLook` is a public check.** No cell, no round; the state is unchanged. -/
theorem quietLook_iff (fs : OnBytes.Model.Forest.Shape) (s s' : S) :
    quietLook fs s = .ok s' ↔
      ∃ g, s.lookHeard? = some g ∧
        VerifiableInference.Desc.First.Look.sameShape g.shape fs = true ∧ s' = s := by
  constructor
  · intro h
    unfold quietLook at h
    obtain ⟨g, h1, h⟩ := bind_ok h
    obtain ⟨u, h2, h⟩ := bind_ok h
    cases h
    exact ⟨g, named_ok h1, need_ok h2, rfl⟩
  · rintro ⟨g, hg, hb, he⟩
    rw [he]
    unfold quietLook
    rw [hg]
    show (need _ (VerifiableInference.Desc.First.Look.sameShape g.shape fs) >>= fun _ => pure s) = _
    rw [hb]
    rfl

/-- **`quietDigits`**: the ledger's next free slot is the plan's number; the plan's number of
claims is laid; nothing else changes. -/
theorem quietDigits_iff (used claims : ℕ) (s s' : S) :
    quietDigits used claims s = .ok s' ↔
      ∃ F, s.fork? = some F ∧ F.next = used ∧ s' = s.putFork { F with planClaimsF := claims } := by
  constructor
  · intro h
    unfold quietDigits at h
    obtain ⟨F, h1, h⟩ := bind_ok h
    obtain ⟨G, h2, h⟩ := bind_ok h
    cases h
    have h2 := named_ok h2
    unfold VerifiableInference.Desc.First.Look.slotsTaken at h2
    by_cases hn : F.next = used
    · rw [if_pos (by simp [hn])] at h2
      cases h2
      exact ⟨F, named_ok h1, hn, rfl⟩
    · rw [if_neg (by simp [hn])] at h2
      cases h2
  · rintro ⟨F, hF, hn, rfl⟩
    unfold quietDigits
    rw [hF]
    show (named _ (VerifiableInference.Desc.First.Look.slotsTaken used claims F) >>= fun G =>
      pure (s.putFork G)) = _
    unfold VerifiableInference.Desc.First.Look.slotsTaken
    rw [if_pos (by simp [hn])]
    rfl

/-- **`quietHead`** acts only at an opened head link and lays its one weights claim there. -/
theorem quietHead_ok (X : OnBytes.Model.Verify.Public) (s s' : S)
    (h : quietHead X s = .ok s') :
    ∃ a c, s.here = .head a ∧ a.opened = true ∧
      s' = { s with here := .head { a with claim := some c } } := by
  unfold quietHead at h
  split at h
  · rename_i a ha
    obtain ⟨u0, h0, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨c, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    exact ⟨a, c, ha, need_ok h0, rfl⟩
  · cases h

end FlashVerify.Lane.Lookup.K3Bits
