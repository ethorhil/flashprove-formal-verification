import FlashVerify.Lane.Layers.K5GroupIff
import FlashVerify.Contract.ReprWords
import FlashVerify.Arm.Step
import OnBytes.Tie.Pv.Keeps.KeepsPend

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5 group: the sent words are below the prime, and the run's views pass `wordsOK`

Ruling 297 (15 Nov): `stepAt`'s guard asks every sent word `< P` (K5's chunk circuit already checks
it for every sent word, `K5C.ElemW.Spec` via `DrawL`; `K5GroupGad.elemsW_lt`). LAYER: the facts
here are about runs of the sequence spec `Q5G`, i.e. at the chunk layer, whose rows establish `Q5G`
(`K5GroupDuty*`); they are not statements at the stored files.

* `stepAt_none`: a word `≥ P` makes `stepAt` refuse; `stepAt_refuses_max` is the negative control
  (a word `2^64 - 1` is refused at every position).
* `stepAt_lt`, `runFrom_lt`: every word of every witness of a run of `Q5G` is `< P`.
* `wordsOK_of_crun`: the views of the chain run (`crun`) pass upstream's `wordsOK` with no
  columns, given the words; the drawn half is upstream's `drawRound_ok` (no premise).
* `wordsAt`: the K5 P3 note's `WordsAt` conjunct, as a theorem (its definition's body, verbatim).

**First caller (ruling 216): none yet, owed by Layers' P3** (`K5G.stepG_of_run` in `K5GroupStep.lean`, branch
`layers/k5-p3`, HELD by rulings 273/293/297): once this lands, P3's `DoneG` drops its `WordsAt` conjunct and
`stepG_of_run` cites `wordsAt`; P3 itself lands with P5. Until then this file is PROVED, NOT WIRED.
-/

namespace FlashVerify.Lane.Layers.K5G

open FlashVerify.Draw (P)

attribute [local irreducible] planG

/-- **A word at or above the prime makes the step refuse.** -/
theorem stepAt_none {lab r0 wk n0 p : ℕ} {σ : GS} {w : List UInt64 × ℕ}
    (hx : ¬ ∀ x ∈ w.1, x.toNat < P) : stepAt lab r0 wk n0 p σ w = none := by
  unfold stepAt
  cases hga : (planG n0)[p]? with
  | none => rfl
  | some e =>
    obtain ⟨s, a⟩ := e
    simp only
    rw [if_neg (fun hw => hx hw.2)]

/-- **Negative control**: a message holding the word `2^64 - 1` is refused at every position, from
every state. -/
theorem stepAt_refuses_max (lab r0 wk n0 p : ℕ) (σ : GS) (l : List UInt64) (nonce : ℕ)
    (h : (18446744073709551615 : UInt64) ∈ l) : stepAt lab r0 wk n0 p σ (l, nonce) = none :=
  stepAt_none (fun hall => absurd (hall _ h) (by decide))

/-- **A step that returns sent only words below the prime.** -/
theorem stepAt_lt {lab r0 wk n0 p : ℕ} {σ σ' : GS} {w : List UInt64 × ℕ}
    (h : stepAt lab r0 wk n0 p σ w = some σ') : ∀ x ∈ w.1, x.toNat < P := by
  by_contra hx
  rw [stepAt_none hx] at h
  cases h

/-- **Every word of every witness of a run of `Q5G` is below the prime.** -/
theorem runFrom_lt (lab r0 wk n0 : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j) :
    ∀ (m k : ℕ) (σ σ' : GS), (Q5G lab r0 wk n0).runFrom ws k m σ = some σ' →
      ∀ j, k ≤ j → j < k + m → ∀ x ∈ (ws j).1, x.toNat < P
  | 0, k, σ, σ', _, j, h1, h2 => absurd h2 (by omega)
  | m + 1, k, σ, σ', H, j, hj1, hj2 => by
    have H2 : ((Q5G lab r0 wk n0).step k σ (ws k)).bind ((Q5G lab r0 wk n0).runFrom ws (k + 1) m) =
        some σ' := H
    obtain ⟨σ1, h1, H'⟩ := Option.bind_eq_some_iff.mp H2
    rcases Nat.eq_or_lt_of_le hj1 with e | hlt
    · subst e
      simp only [Q5G] at h1
      exact stepAt_lt (lab := lab) (r0 := r0) (wk := wk) (n0 := n0) h1
    · exact runFrom_lt lab r0 wk n0 ws m (k + 1) σ1 σ' H' j (by omega) (by omega)

/-- A view item of `itemsOf` is an element triple of three of the message's words. -/
theorem mem_itemsOf : ∀ (l : List UInt64) (g : Fmt.ItemValue), g ∈ itemsOf l →
    ∃ a b c, g = .e (a, b, c) ∧ a ∈ l ∧ b ∈ l ∧ c ∈ l
  | a :: b :: c :: l, g, h => by
    simp only [itemsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, b, c, rfl, by simp, by simp, by simp⟩
    · obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := mem_itemsOf l g h
      exact ⟨x, y, z, rfl, by simp [hx], by simp [hy], by simp [hz]⟩
  | [], g, h => by rw [show itemsOf [] = [] from rfl] at h; simp at h
  | [x], g, h => by rw [show itemsOf [x] = [] from rfl] at h; simp at h
  | [x, y], g, h => by rw [show itemsOf [x, y] = [] from rfl] at h; simp at h

/-- Every element the chain round draws passes the rules' field-two test (upstream
`drawRound_ok`, no premise). -/
theorem chainD_drawn {lab r0 wk : ℕ} {s : Fin NC} {p : ℕ} {rho rho' : ByteArray}
    {w : List UInt64 × ℕ} {d : Fmt.Drawn} (h : chainD lab r0 wk s p rho w = some (rho', d)) :
    ∀ x ∈ d.elems, Fmt.Fld.two.okE x = true := by
  unfold chainD at h
  split at h
  · cases h
  · cases h
    exact OnBytes.Tie.Pv.Keeps.Pend.drawRound_ok _ _ _

theorem fpw_two : VerifiableInference.Desc.fieldPrimeWord.toNat = Fmt.Fld.two.p := by decide

/-- **One round's view passes `wordsOK`**: its words below the prime, its draws from the rules. -/
theorem wordsOK_viewOf (l : List UInt64) (d : Fmt.Drawn) (hl : ∀ x ∈ l, x.toNat < P)
    (hd : ∀ x ∈ d.elems, Fmt.Fld.two.okE x = true) : Arm.wordsOK [viewOf l d] [] = true := by
  have hP := FlashVerify.Contract.P_eq_fieldPrimeWord_toNat
  simp only [Arm.wordsOK, VerifiableInference.Desc.viewWordsBelowPrime, viewOf, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun x hx => ?_, List.all_eq_true.2 fun g hg => ?_⟩
  · have h := hd x hx
    simp only [Fmt.Fld.okE, Fmt.Fld.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, fpw_two]
    exact h
  · obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := mem_itemsOf l g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := hl a ha; rw [← hP]; exact this
    · have := hl b hb; rw [← hP]; exact this
    · have := hl c hc; rw [← hP]; exact this

/-- **The chain run's views pass upstream's `wordsOK`** (no columns), when the witnesses' words of
the run's rounds are below the prime. -/
theorem wordsOK_of_crun (lab r0 wk n0 : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j) :
    ∀ (m k : ℕ) (rho rho' : ByteArray) (rs : List Fmt.RoundView),
      (∀ j, k ≤ j → j < k + m → ∀ x ∈ (ws j).1, x.toNat < P) →
      crun lab r0 wk n0 ws k m rho = some (rho', rs) → Arm.wordsOK rs [] = true
  | 0, k, rho, rho', rs, _, hc => by
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    rfl
  | m + 1, k, rho, rho', rs, hlt, hc => by
    cases hga : (planG n0)[k]? with
    | none => simp [crun, hga] at hc
    | some e =>
      obtain ⟨s, a⟩ := e
      simp only [crun, hga] at hc
      split_ifs at hc with hw
      cases hd : chainD lab r0 wk s k rho (ws k) with
      | none => rw [hd] at hc; cases hc
      | some x =>
        obtain ⟨rho1, d⟩ := x
        rw [hd] at hc
        simp only [Option.map_eq_some_iff] at hc
        obtain ⟨⟨rho2, rs1⟩, hc1, he⟩ := hc
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have IH := wordsOK_of_crun lab r0 wk n0 ws m (k + 1) rho1 rho2 rs1
          (fun j h1 h2 => hlt j (by omega) (by omega)) hc1
        have h1 := wordsOK_viewOf (ws k).1 d (hlt k (le_refl k) (by omega)) (chainD_drawn hd)
        have e := Arm.viewWordsBelowPrime_append [viewOf (ws k).1 d] rs1 [] []
        show VerifiableInference.Desc.viewWordsBelowPrime ⟨[viewOf (ws k).1 d] ++ rs1, [] ++ []⟩ = true
        (rw [e, IH, h1]) <;> rfl

/-- **`WordsAt` as a theorem** (the K5 P3 note's conjunct, its definition's body verbatim): every run
of `Q5G` from `σ` to `t` reads, on its chain run, views that pass upstream's `wordsOK` with no
columns. At the chunk layer (runs of `Q5G`), not at the stored files. -/
theorem wordsAt (lab r0 wk n0 : ℕ) (σ t : GS) :
    ∀ (ws : ∀ j, (Q5G lab r0 wk n0).ω j) (rho' : ByteArray) (rs : List Fmt.RoundView),
      (Q5G lab r0 wk n0).runFrom ws 0 162 σ = some t →
      crun lab r0 wk n0 ws 0 162 σ.rho = some (rho', rs) → Arm.wordsOK rs [] = true :=
  fun ws rho' rs hr hc =>
    wordsOK_of_crun lab r0 wk n0 ws 162 0 σ.rho rho' rs (runFrom_lt lab r0 wk n0 ws 162 0 σ t hr) hc

end FlashVerify.Lane.Layers.K5G
