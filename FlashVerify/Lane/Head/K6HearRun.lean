import FlashVerify.Lane.Head.K6HaLocal
import FlashVerify.Pilot.K3Tie
import Johnson.Desc.Kinds.HeadCaller
import Johnson.Desc.Kinds.Law.Returns
import Johnson.Desc.Kinds.Law.PublicPart
import Johnson.Desc.Kinds.Law.Takes
import Johnson.Desc.Kinds.Law.KeepsHear

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K6-D, value level: K6's hearing runs on rounds read as values

K6's decision (`K6Step.k6_decide`) runs upstream's `Head.hear` (`Johnson/Desc/Kinds/Head.lean`):
the norm's point, a batching of nine, a level (lPd + lt variables), the LINE draw, a batching of
seven, three masked sumchecks (on `pV` with 4 ends, on `zt` with 2, on `zt ++ halves lPd` with 2):
16 + 2 lPd + 4 lt rounds. Upstream proves each part's return (`Law/Returns.lean`:
`heardBy_returns`; re-proved here as `heardBy_run`, so no soundness closure names it) on rounds that its reader takes; upstream says the whole hearing's return
"is not here" (`Law/K6Returns.lean`). This file gives it, on rounds **read as values**:

* `RO r x`: round view `r` reads as `x` = (sent scalars, drawn elements) (`MaskedSum.roundOf`);
  `ro_of_tapeT`: a strict reading of the rounds (`First.Tape.tapeT`, what K6's decision tests) gives
  `RO` for every round, with the tape's values.
* `SumTr`, `SumTr.tape`, `SumTr.read`: one masked sumcheck's values and its rounds;
  `readAll_run`, `leadScalars_run`: the part's reader takes them.
* `Tr6`, `tape6`: K6's 82 rounds' values (at lt = 10, lPd = 13), `Tr6.Ok` their sizes.
* `pval`, `publicPart_tw`: the public part of a form read in the field; `squares_pval`: the level's
  start form `squaresStart` reads `2^-lPd · Σ_s gam^s W_s` (`tTS`).
* `sumcheck_run`, `level_run`, `sendThenBatch_of`, `drawPoint_of`: the parts, forward.
* **`hear_run`**: from a well laid ledger with room `41 + 8 lt + 4 lPd` (upstream's count, K06Honest),
  `zt` of `lt` coordinates and rounds read as `tape6 tr`: `Head.hear` returns, uses the rounds up,
  and each sumcheck's record has the claim `MaskedSum.after …` from `mu + eps · T` and the target
  `T` read as `tTS tr` (the level) or the claimed sum (the three sumchecks): `SumFacts`.
-/

namespace FlashVerify.Lane.Head.K6Hear

open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff Fork)
open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_zero tw_one)
open VerifiableInference.Desc.Kinds
open VerifiableInference.Desc.Kinds.Head.Law (Fresh hidOf heardRec own_callOf WellLaid hide_returns)
open VerifiableInference.Desc.Kinds.Head.Law.Came (bind_eq)
open VerifiableInference.Desc.Part.MaskedSum (Var Read readAll varRounds firstRound roundOf
  leadScalars FreeIn)

/-! ## 1. Rounds read as values -/

/-- **A round view reads as `x`**: its sent scalars and its drawn elements. -/
def RO (r : Fmt.RoundView) (x : List E × List E) : Prop := roundOf x.1.length x.2.length r = some x

theorem roundOf_RO {r : Fmt.RoundView} {x : List E × List E} (h : RO r x) {n k : ℕ}
    (hn : x.1.length = n) (hk : x.2.length = k) : roundOf n k r = some x := by
  subst hn hk; exact h

theorem forall2_split {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} (a b : List β), List.Forall₂ R l (a ++ b) →
      ∃ l1 l2, l = l1 ++ l2 ∧ List.Forall₂ R l1 a ∧ List.Forall₂ R l2 b
  | l, [], b, h => ⟨[], l, rfl, List.Forall₂.nil, h⟩
  | l, y :: a, b, h => by
    obtain ⟨x, l', hxy, h', rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨l1, l2, rfl, h1, h2⟩ := forall2_split a b h'
    exact ⟨x :: l1, l2, rfl, List.Forall₂.cons hxy h1, h2⟩

theorem forall2_length {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) : l.length = m.length := h.length_eq

/-- The variables' rounds read. -/
theorem varRounds_run : ∀ (vs : List Var) (l : List (List E × E)) (own : List Fmt.RoundView)
    (tl : List (List E × List E)),
    List.Forall₂ RO own (l.map (fun x => (x.1, [x.2])) ++ tl) →
    List.Forall₂ (fun (v : Var) (x : List E × E) => x.1.length + 1 = v.d) vs l →
    ∃ rest, varRounds vs own = some (l, rest) ∧ List.Forall₂ RO rest tl
  | [], [], own, tl, h, _ => ⟨own, by cases own <;> rfl, by simpa using h⟩
  | v :: vs, x :: l, own, tl, h, hv => by
    rw [List.map_cons, List.cons_append] at h
    obtain ⟨r, own', h1, h2, rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨hv1, hv2⟩ := List.forall₂_cons.mp hv
    obtain ⟨rest, e1, e2⟩ := varRounds_run vs l own' tl h2 hv2
    refine ⟨rest, ?_, e2⟩
    have hr : roundOf (v.d - 1) 1 r = some (x.1, [x.2]) :=
      roundOf_RO h1 (by simp only; omega) rfl
    show (match roundOf (v.d - 1) 1 r, varRounds vs own' with
      | some (s, [g]), some (l, rest) => some ((s, g) :: l, rest)
      | _, _ => none) = _
    rw [hr, e1]
  | [], _ :: _, _, _, _, hv => by simp at hv
  | _ :: _, [], _, _, _, hv => by simp at hv

/-- **One masked sumcheck's values**: the caller's lead and `mu` (eps drawn), the rounds (two sent
coefficients and the challenge), Y's two coefficients and beta, the end values. -/
structure SumTr where
  lead : List E
  mu : E
  eps : E
  rs : List (List E × E)
  y : List E
  beta : E
  vals : List E

/-- Its rounds, as (sent, drawn). -/
def SumTr.tape (st : SumTr) : List (List E × List E) :=
  (st.lead ++ [st.mu], [st.eps]) ::
    (st.rs.map (fun x => (x.1, [x.2])) ++ [(st.y, [st.beta]), (st.vals, [])])

/-- What the part's reader reads of them. -/
def SumTr.read (st : SumTr) : Read := ⟨st.mu, st.eps, st.rs ++ [(st.y, st.beta)], st.vals⟩

theorem tape_length (st : SumTr) : st.tape.length = st.rs.length + 3 := by
  simp [SumTr.tape]

theorem lens_points : ∀ (zs : List E) (l : List (List E × E)), l.length = zs.length →
    (∀ x ∈ l, x.1.length = 2) →
    List.Forall₂ (fun (v : Var) (x : List E × E) => x.1.length + 1 = v.d)
      (zs.map (Var.point · 3)) l
  | [], [], _, _ => List.Forall₂.nil
  | z :: zs, x :: l, hl, hs => by
    refine List.Forall₂.cons ?_ (lens_points zs l (by simpa using hl) fun y hy => hs y (by simp [hy]))
    show x.1.length + 1 = 3
    rw [hs x (by simp)]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem forall2_append {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} {c : List α}
    {d : List β} (h1 : List.Forall₂ R a b) (h2 : List.Forall₂ R c d) :
    List.Forall₂ R (a ++ c) (b ++ d) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem firstRound_run (lead n : ℕ) (z : Point) (st : SumTr) {r0 : Fmt.RoundView}
    (h0 : RO r0 (st.lead ++ [st.mu], [st.eps])) (hl : st.lead.length = lead) :
    firstRound (Head.Law.callOf lead z n) r0 = some (st.lead, [st.mu], [st.eps]) := by
  have hf : roundOf (lead + 1) 1 r0 = some (st.lead ++ [st.mu], [st.eps]) :=
    roundOf_RO h0 (by simp [hl]) rfl
  unfold firstRound
  rw [show (Head.Law.callOf lead z n).lead = lead from rfl, hf]
  simp [List.take_left' hl, List.drop_left' hl]

/-- **The part's reader takes the rounds** of `callOf lead z n`. -/
theorem readAll_run (lead n : ℕ) (z : Point) (st : SumTr) {own : List Fmt.RoundView}
    (h : List.Forall₂ RO own st.tape) (hl : st.lead.length = lead)
    (hz : st.rs.length = z.size) (hs : ∀ x ∈ st.rs, x.1.length = 2) (hy : st.y.length = 2)
    (hv : st.vals.length = n) :
    readAll (Head.Law.callOf lead z n) own = some st.read := by
  unfold SumTr.tape at h
  obtain ⟨r0, own', h0, h', rfl⟩ := List.forall₂_cons_right_iff.mp h
  · have hall : List.Forall₂ RO own'
        ((st.rs ++ [(st.y, st.beta)]).map (fun x => (x.1, [x.2])) ++ [(st.vals, [])]) := by
      simpa using h'
    have hlens := forall2_append (lens_points z.toList st.rs (by simpa using hz) hs)
      (List.Forall₂.cons (R := fun (v : Var) (x : List E × E) => x.1.length + 1 = v.d)
        (a := Var.point zeroE 3) (b := (st.y, st.beta)) (by show st.y.length + 1 = 3; rw [hy])
        List.Forall₂.nil)
    obtain ⟨rest, e1, e2⟩ := varRounds_run _ _ own' _ hall hlens
    obtain ⟨rv, rest', e3, e4, rfl⟩ := List.forall₂_cons_right_iff.mp e2
    obtain rfl := List.forall₂_nil_right_iff.mp e4
    · have hv' : roundOf n 0 rv = some (st.vals, []) := roundOf_RO e3 hv rfl
      have hF := firstRound_run lead n z st h0 hl
      have hV : varRounds (Head.Law.callOf lead z n).all own' =
          some (st.rs ++ [(st.y, st.beta)], [rv]) := e1
      unfold readAll
      dsimp only
      rw [hF, hV]
      show (roundOf n 0 rv).map _ = _
      rw [hv']
      rfl

theorem leadScalars_run (lead n : ℕ) (z : Point) (st : SumTr) {own : List Fmt.RoundView}
    (h : List.Forall₂ RO own st.tape) (hl : st.lead.length = lead) :
    leadScalars (Head.Law.callOf lead z n) own = some st.lead := by
  unfold SumTr.tape at h
  obtain ⟨r0, own', h0, -, rfl⟩ := List.forall₂_cons_right_iff.mp h
  · unfold leadScalars
    simp only [List.head?_cons, Option.bind_some]
    rw [firstRound_run lead n z st h0 hl]
    rfl

/-! ## 2. The parts that read one round -/

theorem round_of {n k : ℕ} {r : Fmt.RoundView} {x : List E × List E} (h : roundOf n k r = some x)
    (F : Fork) (rest : List Fmt.RoundView) : Hear.round n k F (r :: rest) = some (x, F, rest) := by
  unfold Hear.round
  simp only [h, Option.map_some]

theorem drawPoint_of {n : ℕ} {r : Fmt.RoundView} {pts : List E} (h : roundOf 0 n r = some ([], pts))
    (F : Fork) (rest : List Fmt.RoundView) : drawPoint n F (r :: rest) = some (pts.toArray, F, rest) := by
  unfold drawPoint
  rw [bind_eq (round_of h F rest)]
  rfl

theorem sendThenBatch_of {n rows : ℕ} {r : Fmt.RoundView} {v : List E} {g : E}
    (h : roundOf n 1 r = some (v, [g])) {F : Fork} {m : ℕ} (hF : Fresh F (v.length + m))
    (rest : List Fmt.RoundView) :
    ∃ G, sendThenBatch n rows F (r :: rest) = some ((hidOf F.next v, g), G, rest) ∧
      hide v F [] = some (hidOf F.next v, G, []) ∧ G.next = F.next + v.length ∧ Fresh G m := by
  obtain ⟨G, hG, g1, _, g3, _⟩ := hide_returns v hF rest
  obtain ⟨G', hG', _⟩ := hide_returns v hF []
  have e : G' = G := by
    have h1 := Head.Law.hide_some hG
    rw [hG'] at h1
    simp only [Option.some.injEq, Prod.mk.injEq, and_true, true_and] at h1
    exact h1
  subst e
  refine ⟨G', ?_, hG', g1, g3⟩
  unfold sendThenBatch
  rw [bind_eq (round_of h F rest)]
  dsimp only
  rw [bind_eq hG]
  rfl

/-! ## 3. What a laying shows, and public parts in the field -/

/-- **After `hide v`, slot `F.next + j` shows `v[j]`** (a well laid ledger with the room). -/
theorem hide_shown {v : List E} {F G : Fork} {c : Array Hid} (hW : WellLaid F)
    (hF : FreeIn F F.next (F.next + v.length)) (h : hide v F [] = some (c, G, [])) :
    ∀ j, j < v.length → G.shown (F.next + j) = some (v.getD j zeroE) := by
  have hR := FlashVerify.Pilot.K3Tie.hideRun_eq ({ F with next := F.next + v.length } : Fork)
    F.next v oneE hF
  unfold hide at h
  rw [hR] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  intro j hj
  obtain ⟨w1, w2, w3⟩ := hW
  have fr := FlashVerify.Pilot.K3Tie.runW_frame oneE v F.next ({ F with next := F.next + v.length } : Fork)
    (by show _ ≤ F.gotF.size; have := hF.1; omega) (by show _ ≤ F.vp.size; have := hF.1; omega)
    (by show _ ≤ F.mf.size; have := hF.1; omega) (F.next + j)
  obtain ⟨a1, a2, -⟩ := fr
  unfold Fork.shown
  rw [FlashVerify.Pilot.K3Tie.applyW_ns, a1, a2]
  have c1 : F.next ≤ F.next + j ∧ F.next + j < F.next + v.length := ⟨by omega, by omega⟩
  have c2 : F.next + j < F.ns := by have := hF.1; omega
  simp [c1, c2]

/-- A later ledger shows what a filled slot showed. -/
theorem later_shown {F G : Fork} (h : OnBytes.PscRun.Later F G) {j : ℕ} {y : E}
    (hs : F.shown j = some y) : G.shown j = some y := by
  unfold Fork.shown at hs ⊢
  by_cases c : (decide (j < F.ns) && F.gotF.getD j false) = true
  · rw [if_pos c] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨k1, k2, k3⟩ := h.keep j c.2
    rw [h.ns, if_pos (by simp [c.1, show G.gotF.getD j false = true from k1]), k2]
    exact hs
  · rw [if_neg c] at hs; cases hs

/-- A form read in the field: its constant plus its slots' coefficients times `sh`. -/
def pval (sh : ℕ → Cb.Gl.E) (a : Aff) : Cb.Gl.E :=
  tw a.const + (a.slots.toList.map fun x => tw x.2 * sh x.1).sum

theorem foldlM_tw (F : Fork) (sh : ℕ → Cb.Gl.E)
    (hsh : ∀ j y, F.shown j = some y → sh j = tw y) :
    ∀ (l : List (ℕ × E)) (c T : E),
      l.foldlM (fun (v : E) (x : ℕ × E) => (F.shown x.1).map fun y => addE v (mulE x.2 y)) c =
        some T → tw T = tw c + (l.map fun x => tw x.2 * sh x.1).sum
  | [], c, T, h => by simp only [List.foldlM_nil] at h; cases h; simp
  | x :: l, c, T, h => by
    rw [List.foldlM_cons] at h
    cases hx : F.shown x.1 with
    | none => rw [hx] at h; cases h
    | some y =>
      rw [hx] at h
      simp only [Option.map_some] at h
      change List.foldlM (fun (v : E) (x : ℕ × E) => (F.shown x.1).map fun y => addE v (mulE x.2 y))
        (addE c (mulE x.2 y)) l = some T at h
      rw [foldlM_tw F sh hsh l _ T h, tw_add, tw_mul, List.map_cons, List.sum_cons, hsh _ _ hx]
      ring

/-- **The public part read in the field.** -/
theorem publicPart_tw {F : Fork} {a : Aff} {T : E} (h : F.publicPart a = some T)
    (sh : ℕ → Cb.Gl.E) (hsh : ∀ j y, F.shown j = some y → sh j = tw y) : tw T = pval sh a := by
  unfold Fork.publicPart at h
  rw [← Array.foldlM_toList] at h
  exact foldlM_tw F sh hsh _ _ _ h

theorem pval_addMul (sh : ℕ → Cb.Gl.E) (a b : Aff) (k : E) :
    pval sh (Aff.addMul a b k) = pval sh a + pval sh b * tw k := by
  unfold pval
  rw [FlashVerify.Pilot.K3Tie.addMul_slots, FlashVerify.Pilot.K3Tie.addMul_const, List.map_append,
    List.sum_append, List.map_map]
  have e : ∀ l : List (ℕ × E),
      ((l.map ((fun x => tw x.2 * sh x.1) ∘ fun x => (x.1, mulE x.2 k))).sum) =
        (l.map fun x => tw x.2 * sh x.1).sum * tw k := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Function.comp, tw_mul]; ring
  rw [e]
  ring

theorem pval_slot (sh : ℕ → Cb.Gl.E) (j : ℕ) : pval sh (Aff.slot j) = sh j := by
  simp [pval, Aff.slot, tw_zero, tw_one]

theorem pval_empty (sh : ℕ → Cb.Gl.E) : pval sh ({} : Aff) = 0 := by
  simp [pval, tw_zero]

theorem natE_zero : natE 0 = zeroE := by decide
theorem natE_one : natE 1 = oneE := by decide

theorem pval_sumTo (sh : ℕ → Cb.Gl.E) (n : ℕ) (f : ℕ → Aff) :
    pval sh (sumTo n f) = ((List.range n).map fun i => pval sh (f i)).sum := by
  unfold sumTo
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, List.map_nil, List.sum_nil]
    show pval sh (Aff.ofConst (natE 0)) = 0
    simp [pval, Aff.ofConst, natE_zero, tw_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.map_append, List.sum_append, ← ih]
    show pval sh (Aff.addMul _ (f n) oneE) = _
    rw [pval_addMul, tw_one, mul_one]
    simp

theorem tw_powLoopE : ∀ (k : ℕ) (x : E) (e : ℕ) (r : E), e ≤ k →
    tw (OnBytes.powLoopE k x e r) = tw r * tw x ^ e
  | 0, x, e, r, h => by
    obtain rfl : e = 0 := by omega
    simp [OnBytes.powLoopE]
  | k + 1, x, e, r, h => by
    unfold OnBytes.powLoopE
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg he, tw_powLoopE k _ _ _ (by omega), tw_mul]
      have hd := Nat.div_add_mod e 2
      by_cases hm : e % 2 = 1
      · rw [if_pos hm, tw_mul]
        conv_rhs => rw [← hd, hm]
        rw [pow_succ, pow_mul]
        ring
      · rw [if_neg hm]
        have hm0 : e % 2 = 0 := by omega
        conv_rhs => rw [← hd, hm0]
        rw [Nat.add_zero, pow_mul]
        ring

theorem tw_powE (x : E) (n : ℕ) : tw (OnBytes.powE x n) = tw x ^ n := by
  unfold OnBytes.powE
  rw [tw_powLoopE n x n oneE (le_refl _), tw_one, one_mul]

/-! ## 4. The sumchecks of `HeadParts`, forward -/

/-- **What a sumcheck's record says**: the claim is the fold from `mu + eps · T`, `T` the target,
read in the field as `tT`. -/
def SumFacts (S : VerifiableInference.Desc.Kinds.Sum) (z : Point) (lead n : ℕ) (st : SumTr) (tT : Cb.Gl.E) : Prop :=
  ∃ h : VerifiableInference.Desc.Part.MaskedSum.Heard, S.psc = some h ∧
    h.claim = VerifiableInference.Desc.Part.MaskedSum.after (Head.Law.callOf lead z n).all st.read.rounds
      (addE st.mu (mulE st.eps h.target)) ∧ tw h.target = tT

theorem sumFacts_heardRec (C : Form) (T : E) (st : SumTr) (lead : ℕ) (z : Point) (n first : ℕ)
    (S : VerifiableInference.Desc.Kinds.Sum) (hS : S.psc = some (heardRec C T st.read (Head.Law.callOf lead z n) first)) :
    SumFacts S z lead n st (tw T) :=
  ⟨_, hS, rfl, rfl⟩

/-- **A hearing part returns, soundness direction** (upstream's `Law/Returns.lean` `heardBy_returns`,
proved here again with the same steps so that no chunk soundness closure names it; K6-D merge
condition 3). Its premises are facts about the given rounds, whatever made them (the part's reader
takes them: `leadScalars`, `readAll`) and about the ledger's room; nothing in it is about an honest
prover. K6-D gets these premises from the cells (`TapeLink6`) and the record (`RecOpen6`). -/
theorem heardBy_run (lead : Nat) (C : Array Hid → Form) (z : Point) {ends : Nat}
    (he : 1 ≤ ends) {F : Fork} {m : Nat} {t : List Fmt.RoundView} {ld : List E}
    {R : VerifiableInference.Desc.Part.MaskedSum.Read} (hlen : t.length = z.size + 3)
    (hld : leadScalars (Head.Law.callOf lead z ends) t = some ld)
    (hR : readAll (Head.Law.callOf lead z ends) t = some R) (hv : R.values.length = ends)
    (hF : Fresh F (ld.length + (VerifiableInference.Desc.Part.MaskedSum.ownSlots (Head.Law.callOf lead z ends).all + ends + m)))
    (hT : ∀ Fa, hide ld F [] = some (hidOf F.next ld, Fa, []) →
      ∃ T, Fa.publicPart (C (hidOf F.next ld)) = some T)
    (rest : List Fmt.RoundView) :
    ∃ (T : E) (es : Array Hid) (Fa F1 : Fork),
      hide ld F [] = some (hidOf F.next ld, Fa, []) ∧
      Fa.publicPart (C (hidOf F.next ld)) = some T ∧
      heardBy lead C z ends F (t ++ rest) = some ((hidOf F.next ld,
        { r := (VerifiableInference.Desc.Part.MaskedSum.challenges (Head.Law.callOf lead z ends)
            (heardRec (C (hidOf F.next ld)) T R (Head.Law.callOf lead z ends) (F.next + ld.length))).toArray,
          ends := es,
          psc := some
            (heardRec (C (hidOf F.next ld)) T R (Head.Law.callOf lead z ends) (F.next + ld.length)) }),
        F1, rest) ∧
      F1.next = F.next + ld.length + VerifiableInference.Desc.Part.MaskedSum.ownSlots (Head.Law.callOf lead z ends).all + ends ∧ F1.ns = F.ns ∧
      Fresh F1 m := by
  obtain ⟨Fa, a0, a1, a2, a3, a4⟩ := hide_returns ld hF []
  obtain ⟨T, hTa⟩ := hT Fa a0
  have a0' := (hide_returns ld hF rest)
  obtain ⟨Fa', b0, _⟩ := a0'
  have hFa : Fa' = Fa := by
    obtain ⟨_, e⟩ := Head.Law.hide_some b0
    rw [a0] at e
    simp only [Option.some.injEq, Prod.mk.injEq, and_true, true_and] at e
    exact e.symm
  subst hFa
  -- the part's hearing
  obtain ⟨G, hG, g1, g2, g3, g4⟩ := VerifiableInference.Desc.Part.MaskedSum.hear_returns (C (hidOf F.next ld)) (Head.Law.callOf lead z ends)
    (Head.Law.shape_callOf lead z he) Fa' T hTa t R hR
    (FreeIn.sub a3.2 (by omega) (by have := a3.1; rw [hv]; omega))
  rw [hv] at g2 g4
  -- the row's writing
  have hown := Head.Law.own_length lead z ends hR
  obtain ⟨F1, hF1, f1, f2, f3, f4⟩ := VerifiableInference.Desc.Part.MaskedSum.rowLaid_returns
    (heardRec (C (hidOf F.next ld)) T R (Head.Law.callOf lead z ends) Fa'.next) G
    ⟨by
      show Fa'.next + (VerifiableInference.Desc.Part.MaskedSum.hidingAt ((Head.Law.callOf lead z ends).all.zip (R.rounds.map (·.2)))).1.length ≤ G.ns
      rw [hown, g1]
      have := a3.1
      omega, g3, fun j j1 j2 => by
      have j1' : Fa'.next ≤ j := j1
      have j2' : j < Fa'.next +
          (VerifiableInference.Desc.Part.MaskedSum.hidingAt ((Head.Law.callOf lead z ends).all.zip (R.rounds.map (·.2)))).1.length := j2
      rw [hown] at j2'
      rw [g4, if_neg (by omega)]
      exact a3.2.2.2 j j1' (by have := a3.1; omega)⟩
  have f4' : ∀ i z', F1.gotF.getD i z' =
      if Fa'.next ≤ i ∧ i < Fa'.next + VerifiableInference.Desc.Part.MaskedSum.ownSlots (Head.Law.callOf lead z ends).all then true
      else G.gotF.getD i z' := by
    intro i z'
    have h0 : F1.gotF.getD i z' = if Fa'.next ≤ i ∧ i < Fa'.next +
        (VerifiableInference.Desc.Part.MaskedSum.hidingAt ((Head.Law.callOf lead z ends).all.zip (R.rounds.map (·.2)))).1.length then true
        else G.gotF.getD i z' := f4 i z'
    rw [hown] at h0
    exact h0
  -- the end values
  obtain ⟨es, hes⟩ := Head.Law.hiddenFrom_returns (Fa'.next + VerifiableInference.Desc.Part.MaskedSum.ownSlots (Head.Law.callOf lead z ends).all) ends F1 rest
    (by rw [f1, g1]; have := a3.1; omega) fun j hj => by
      rw [f4', if_neg (by omega), g4, if_pos (by omega)]
  refine ⟨T, es, Fa', F1, a0, hTa, ?_, ?_, by rw [f1, g1, a2], ?_, ?_, f3, fun j j1 j2 => ?_⟩
  · unfold heardBy
    have hst : Hear.stretch (z.size + 3) F (t ++ rest) = some (t, F, rest) := by
      unfold Hear.stretch
      rw [if_neg (by rw [List.length_append]; omega), ← hlen, List.take_left, List.drop_left]
    rw [bind_eq hst]
    have hn1 : Hear.need (leadScalars (Head.Law.callOf lead z ends) t) F rest = some (ld, F, rest) := by
      unfold Hear.need
      rw [hld]
      rfl
    rw [bind_eq (show Hear.need (leadScalars
      { lead := lead, vs := z.toList.map (.point · 3), ends := some ⟨2, ends⟩ } t) F rest =
        some (ld, F, rest) from hn1), bind_eq b0,
      bind_eq (show Hear.ledger Fa' rest = some (Fa', Fa', rest) from rfl)]
    have hn2 : Hear.need (VerifiableInference.Desc.Part.MaskedSum.hear (C (hidOf F.next ld))
        { lead := lead, vs := z.toList.map (.point · 3), ends := some ⟨2, ends⟩ } Fa' t) Fa' rest =
        some ((heardRec (C (hidOf F.next ld)) T R (Head.Law.callOf lead z ends) Fa'.next, G), Fa',
          rest) := by
      unfold Hear.need
      rw [show VerifiableInference.Desc.Part.MaskedSum.hear (C (hidOf F.next ld))
        { lead := lead, vs := z.toList.map (.point · 3), ends := some ⟨2, ends⟩ } Fa' t = _ from hG]
      rfl
    rw [bind_eq hn2]
    dsimp only
    have hn3 : Hear.need (VerifiableInference.Desc.Part.MaskedSum.rowLaid (heardRec (C (hidOf F.next ld)) T R (Head.Law.callOf lead z ends) Fa'.next)
        G) Fa' rest = some (F1, Fa', rest) := by
      unfold Hear.need
      rw [hF1]
      rfl
    rw [bind_eq hn3, bind_eq (show Hear.lay F1 Fa' rest = some ((), F1, rest) from rfl),
      bind_eq (show hiddenFrom
        (heardRec (C (hidOf F.next ld)) T R (Head.Law.callOf lead z ends) Fa'.next).sEnd ends F1 rest =
          some (es, F1, rest) from hes), a1]
    rfl
  · rw [f2, g2, a1]
  · rw [f2, g2, f1, g1, a1, a2]
    have := hF.1
    omega
  · exact le_refl _
  · rw [f2, g2] at j1
    rw [f4', if_neg (by omega), g4, if_neg (by omega)]
    exact a3.2.2.2 j (by omega) (by rw [f1, g1] at j2; exact j2)


theorem sumcheck_of_heardBy {z : Point} {n : ℕ} {F F1 : Fork} {t rest : List Fmt.RoundView}
    {c : Array Hid} {s : VerifiableInference.Desc.Kinds.Sum}
    (hb : heardBy 1 (fun c => (c.getD 0 {}).var) z n F t = some ((c, s), F1, rest)) :
    sumcheck z n F t = some ({ s with claimed := c.getD 0 {} }, F1, rest) := by
  unfold sumcheck
  rw [bind_eq hb]
  rfl

theorem level_of_heardBy {z : Point} {start : Form} {F F1 : Fork} {t rest : List Fmt.RoundView}
    {rL : Fmt.RoundView} {down : E} {c : Array Hid} {s : VerifiableInference.Desc.Kinds.Sum}
    (hb : heardBy 0 (fun _ => start) z 2 F t = some ((c, s), F1, rL :: rest))
    (hL : roundOf 0 1 rL = some ([], [down])) :
    level z start F t = some ({ s with down := down }, F1, rest) := by
  unfold level
  rw [bind_eq hb]
  dsimp only
  rw [bind_eq (round_of hL F1 rest)]
  rfl

/-- A slot shown is a slot filled. -/
theorem filled_of_shown {F : Fork} {j : ℕ} {y : E} (h : F.shown j = some y) :
    Head.Law.SlotsFilled F (Aff.slot j) := by
  unfold Fork.shown at h
  by_cases c : (decide (j < F.ns) && F.gotF.getD j false) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    exact Head.Law.slotsFilled_slot c.1 c.2
  · rw [if_neg c] at h; cases h

/-- **A sumcheck of `HeadParts` runs** (lead 1: the claimed sum `cl`) on rounds read as `st.tape`,
from a well laid ledger with room: its record's target is `cl`, read in the field. -/
theorem sumcheck_run (z : Point) {n : ℕ} (hn : 1 ≤ n) {F : Fork} {m : ℕ} (hW : WellLaid F)
    (st : SumTr) (cl : E) {t : List Fmt.RoundView} (ht : List.Forall₂ RO t st.tape)
    (hl : st.lead = [cl]) (hz : st.rs.length = z.size) (hs : ∀ x ∈ st.rs, x.1.length = 2)
    (hy : st.y.length = 2) (hv : st.vals.length = n) (hF : Fresh F (1 + (2 * z.size + 3 + n + m)))
    (rest : List Fmt.RoundView) :
    ∃ (S : VerifiableInference.Desc.Kinds.Sum) (F1 : Fork), sumcheck z n F (t ++ rest) = some (S, F1, rest) ∧ Fresh F1 m ∧
      WellLaid F1 ∧ SumFacts S z 1 n st (tw cl) := by
  have hl1 : st.lead.length = 1 := by rw [hl]; rfl
  have hlen : t.length = z.size + 3 := by rw [forall2_length ht, tape_length, hz]
  have hld := leadScalars_run 1 n z st ht hl1
  have hR := readAll_run 1 n z st ht hl1 hz hs hy hv
  have hF' : Fresh F (st.lead.length +
      (VerifiableInference.Desc.Part.MaskedSum.ownSlots (Head.Law.callOf 1 z n).all + n + m)) := by
    rw [own_callOf, hl1]; exact hF.less (by omega)
  have hfill : ∀ Fa, hide st.lead F [] = some (hidOf F.next st.lead, Fa, []) →
      Fa.shown (F.next + 0) = some cl := by
    intro Fa hA
    have h0 := hide_shown hW (FreeIn.sub hF.2 (le_refl _) (by have := hF.1; omega)) hA 0
      (by rw [hl1]; omega)
    rw [h0, hl]
    rfl
  have hslot : ((hidOf F.next st.lead).getD 0 {}).var = Aff.slot (F.next + 0) := by
    rw [hl]
    rfl
  have hex : ∀ Fa, hide st.lead F [] = some (hidOf F.next st.lead, Fa, []) →
      ∃ T, Fa.publicPart ((hidOf F.next st.lead).getD 0 {}).var = some T := by
    intro Fa hA
    rw [hslot]
    exact Head.Law.publicPart_returns _ _ (filled_of_shown (hfill Fa hA))
  obtain ⟨T, es, Fa, F1, a0, aT, hb, -, -, f3⟩ := heardBy_run 1 (fun c => (c.getD 0 {}).var) z hn
    hlen hld hR (by simp [SumTr.read, hv]) hF' hex rest
  have hTv : tw T = tw cl := by
    rw [hslot] at aT
    rw [publicPart_tw aT (fun j => tw ((Fa.shown j).getD zeroE)) (fun j y hj => by simp only [hj, Option.getD_some]),
      pval_slot, hfill Fa a0]
    rfl
  have hsc := sumcheck_of_heardBy hb
  refine ⟨_, F1, hsc, f3, Head.Law.Came.wl_sumcheck z n F (t ++ rest) _ F1 rest hW hsc, ?_⟩
  rw [← hTv]
  exact sumFacts_heardRec _ T st 1 z n _ _ rfl

/-- **A level of `HeadParts` runs** (lead 0, two ends, then the LINE draw) on rounds read as
`st.tape`, then the LINE round: its record's target is the start form's public part. -/
theorem level_run (z : Point) {F : Fork} {m : ℕ} (hW : WellLaid F) (start : Form) (T : E)
    (hT : F.publicPart start = some T) (st : SumTr) {t : List Fmt.RoundView}
    (ht : List.Forall₂ RO t st.tape) (hl : st.lead = []) (hz : st.rs.length = z.size)
    (hs : ∀ x ∈ st.rs, x.1.length = 2) (hy : st.y.length = 2) (hv : st.vals.length = 2)
    {rL : Fmt.RoundView} {down : E} (hL : roundOf 0 1 rL = some ([], [down]))
    (hF : Fresh F (2 * z.size + 3 + 2 + m)) (rest : List Fmt.RoundView) :
    ∃ (S : VerifiableInference.Desc.Kinds.Sum) (F1 : Fork), level z start F (t ++ rL :: rest) = some (S, F1, rest) ∧
      Fresh F1 m ∧ WellLaid F1 ∧ SumFacts S z 0 2 st (tw T) := by
  have hl1 : st.lead.length = 0 := by rw [hl]; rfl
  have hlen : t.length = z.size + 3 := by rw [forall2_length ht, tape_length, hz]
  have hld := leadScalars_run 0 2 z st ht hl1
  have hR := readAll_run 0 2 z st ht hl1 hz hs hy hv
  have hF' : Fresh F (st.lead.length +
      (VerifiableInference.Desc.Part.MaskedSum.ownSlots (Head.Law.callOf 0 z 2).all + 2 + m)) := by
    rw [own_callOf, hl1]; exact hF.less (by omega)
  have hshow : ∀ Fa, hide st.lead F [] = some (hidOf F.next st.lead, Fa, []) →
      Fa.publicPart start = some T := by
    intro Fa hA
    rw [hl] at hA
    unfold hide at hA
    have e : ({ F with next := F.next + ([] : List E).length } : Fork).hideRun F.next
        ([] : List E).toArray oneE = some ({ F with next := F.next + ([] : List E).length } : Fork) := rfl
    rw [e] at hA
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl, -⟩ := hA
    exact hT
  obtain ⟨T', es, Fa, F1, a0, aT, hb, -, -, f3⟩ := heardBy_run 0 (fun _ => start) z
    (by omega) hlen hld hR (by simp [SumTr.read, hv]) hF' (fun Fa hA => ⟨_, hshow Fa hA⟩)
    (rL :: rest)
  have hT' : T' = T := by
    have := hshow Fa a0
    rw [aT] at this
    exact Option.some.inj this
  subst hT'
  have hlv := level_of_heardBy hb hL
  exact ⟨_, F1, hlv, f3, Head.Law.Came.wl_level z start F (t ++ rL :: rest) _ F1 rest hW hlv,
    sumFacts_heardRec _ T' st 0 z 2 _ _ rfl⟩

/-! ## 5. K6's rounds as values, and the whole hearing -/

/-- **K6's 82 rounds' values** (at lt = 10, lPd = 13): the norm's point `pV`; the nine `W` and
`gam`; the level `sq` (no lead), the LINE draw `down`; the seven `Pv` and `om`; the sumchecks on the
products `pr`, on "normed" `nm`, the head's own `lg` (lead: the claimed sum). -/
structure Tr6 where
  pV : List E
  W : List E
  gam : E
  sq : SumTr
  down : E
  Pv : List E
  om : E
  pr : SumTr
  nm : SumTr
  lg : SumTr

/-- Its rounds, as (sent, drawn), in the hearing's order. -/
def tape6 (tr : Tr6) : List (List E × List E) :=
  ([], tr.pV) :: (tr.W, [tr.gam]) :: (tr.sq.tape ++ ([], [tr.down]) :: (tr.Pv, [tr.om]) ::
    (tr.pr.tape ++ (tr.nm.tape ++ tr.lg.tape)))

/-- The sizes K6's plan gives the values. -/
structure Tr6.Ok (tr : Tr6) (lt lPd : ℕ) : Prop where
  pV : tr.pV.length = lt
  W : tr.W.length = 9
  Pv : tr.Pv.length = 7
  sqL : tr.sq.lead = []
  sqR : tr.sq.rs.length = lPd + lt
  sqS : ∀ x ∈ tr.sq.rs, x.1.length = 2
  sqY : tr.sq.y.length = 2
  sqV : tr.sq.vals.length = 2
  prL : tr.pr.lead.length = 1
  prR : tr.pr.rs.length = lt
  prS : ∀ x ∈ tr.pr.rs, x.1.length = 2
  prY : tr.pr.y.length = 2
  prV : tr.pr.vals.length = 4
  nmL : tr.nm.lead.length = 1
  nmR : tr.nm.rs.length = lt
  nmS : ∀ x ∈ tr.nm.rs, x.1.length = 2
  nmY : tr.nm.y.length = 2
  nmV : tr.nm.vals.length = 2
  lgL : tr.lg.lead.length = 1
  lgR : tr.lg.rs.length = lt + lPd
  lgS : ∀ x ∈ tr.lg.rs, x.1.length = 2
  lgY : tr.lg.y.length = 2
  lgV : tr.lg.vals.length = 2

theorem single_of_length {l : List E} (h : l.length = 1) : l = [l.getD 0 zeroE] := by
  match l, h with
  | [x], _ => rfl

/-- **The level's target, read in the field**: `2^-lPd · Σ_{s<9} gam^s · W_s`. -/
def tTS (lPd : ℕ) (tr : Tr6) : Cb.Gl.E :=
  tw (OnBytes.powE half lPd) * ((List.range 9).map fun s => tw tr.gam ^ s * tw (tr.W.getD s zeroE)).sum

section Hear
variable [Head.Sizes] [FinalNorm.In]

theorem eq_nil_zero : eq (#[] : Point) 0 = oneE := by
  show (if 0 < 2 ^ 0 then _ else _) = _
  rw [if_pos (by norm_num)]
  exact natE_one

/-- **The level's start form, read in the field**, where slot `first + s` shows `W_s`. -/
theorem squares_pval (sh : ℕ → Cb.Gl.E) (first : ℕ) (W : List E) (gam : E) (hW : W.length = 9)
    (hsh : ∀ s, s < 9 → sh (first + s) = tw (W.getD s zeroE)) :
    pval sh (Norm.squaresStart (hidOf first W) gam #[]) =
      tw (OnBytes.powE half Norm.lPd) *
        ((List.range 9).map fun s => tw gam ^ s * tw (W.getD s zeroE)).sum := by
  unfold Norm.squaresStart
  show pval sh (Aff.addMul {} _ _) = _
  rw [pval_addMul, pval_empty, zero_add, pval_sumTo]
  show ((List.range 1).map _).sum * _ = _
  simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [pval_sumTo, mul_comm]
  refine congrArg (HMul.hMul (tw (OnBytes.powE half Norm.lPd))) ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have hs' : s < 9 := List.mem_range.mp hs
  show pval sh (Aff.addMul {} _ _) = _
  rw [pval_addMul, pval_empty, zero_add]
  have e : (hidOf first W).getD (9 * 0 + s) {} = { var := Aff.slot (first + s), shown := W.getD s zeroE } := by
    simp only [hidOf, Nat.mul_zero, Nat.zero_add]
    rw [Array.getD_eq_getD_getElem?]
    simp [hW, hs', List.getD_eq_getElem?_getD]
  rw [e]
  show pval sh (Aff.slot (first + s)) * tw (mulE (eq #[] 0) (OnBytes.powE gam s)) = _
  rw [pval_slot, hsh s hs', tw_mul, eq_nil_zero, tw_one, one_mul, tw_powE, mul_comm]

/-- **K6's hearing runs** on rounds read as `tape6 tr`, from a well laid ledger with room
`41 + 8 lt + 4 lPd` and `zt` of `lt` coordinates; it uses the rounds up, and each sumcheck's record
has the fold from `mu + eps · T` as its claim, `T` read as `tTS` (the level) or as the claimed sum. -/
theorem hear_run {F0 : Fork} (hW : WellLaid F0) (hF : Fresh F0 (41 + 8 * Norm.lt + 4 * Norm.lPd))
    (hzt : FinalNorm.zt.size = Norm.lt) (tr : Tr6) (hok : tr.Ok Norm.lt Norm.lPd)
    {rs : List Fmt.RoundView} (h : List.Forall₂ RO rs (tape6 tr)) :
    ∃ (H : Head.HeardAll) (G : Fork), Head.hear F0 rs = some (H, G, []) ∧
      SumFacts H.1.squares (#[] ++ halves Norm.lPd ++ tr.pV.toArray) 0 2 tr.sq (tTS Norm.lPd tr) ∧
      SumFacts H.1.products tr.pV.toArray 1 4 tr.pr (tw (tr.pr.lead.getD 0 zeroE)) ∧
      SumFacts H.2.1.normed FinalNorm.zt 1 2 tr.nm (tw (tr.nm.lead.getD 0 zeroE)) ∧
      SumFacts H.2.2.logits (FinalNorm.zt ++ halves Norm.lPd) 1 2 tr.lg
        (tw (tr.lg.lead.getD 0 zeroE)) := by
  -- the rounds, piece by piece
  unfold tape6 at h
  obtain ⟨r0, rs1, h0, hA, rfl⟩ := List.forall₂_cons_right_iff.mp h
  obtain ⟨r1, rs2, h1, hB, rfl⟩ := List.forall₂_cons_right_iff.mp hA
  obtain ⟨tS, rs3, rfl, hS, hC⟩ := forall2_split _ _ hB
  obtain ⟨rL, rs4, hL, hD, rfl⟩ := List.forall₂_cons_right_iff.mp hC
  obtain ⟨r2, rs5, h2, hE5, rfl⟩ := List.forall₂_cons_right_iff.mp hD
  obtain ⟨tP, rs6, rfl, hP, hF6⟩ := forall2_split _ _ hE5
  obtain ⟨tN, tL, rfl, hN, hLg⟩ := forall2_split _ _ hF6
  have szS : (#[] ++ halves Norm.lPd ++ tr.pV.toArray : Point).size = Norm.lPd + Norm.lt := by
    simp [halves, hok.pV]
  have szP : (FinalNorm.zt ++ halves Norm.lPd : Point).size = Norm.lt + Norm.lPd := by
    simp [halves, hzt]
  -- the point
  have e0 := drawPoint_of (n := Norm.lt) (roundOf_RO h0 rfl hok.pV) F0
    (r1 :: (tS ++ rL :: r2 :: (tP ++ (tN ++ tL))))
  -- the nine
  obtain ⟨Fa, e1, eh1, -, fa⟩ := sendThenBatch_of (n := 9 * Norm.NI) (rows := 9)
    (roundOf_RO h1 (by rw [hok.W]; rfl) rfl) (F := F0)
    (m := 2 * (Norm.lPd + Norm.lt) + 3 + 2 + (27 + 6 * Norm.lt + 2 * Norm.lPd))
    (hF.less (by rw [hok.W]; omega)) (tS ++ rL :: r2 :: (tP ++ (tN ++ tL)))
  have wa : WellLaid Fa := Head.Law.Came.wl_sendThenBatch _ _ F0 _ _ Fa _ hW e1
  -- the level's target
  have hshW := hide_shown hW (FreeIn.sub hF.2 (le_refl _) (by have := hF.1; rw [hok.W]; omega)) eh1
  have hfill : Head.Law.SlotsFilled Fa (Norm.squaresStart (hidOf F0.next tr.W) tr.gam #[]) := by
    unfold Norm.squaresStart
    refine Head.Law.slotsFilled_smul _ (Head.Law.slotsFilled_sumTo _ _ fun i hi => ?_)
    refine Head.Law.slotsFilled_sumTo _ _ fun s hs => Head.Law.slotsFilled_smul _ ?_
    have hi0 : i = 0 := by have : i < 1 := hi; omega
    subst hi0
    have e : (hidOf F0.next tr.W).getD (9 * 0 + s) {} =
        { var := Aff.slot (F0.next + s), shown := tr.W.getD s zeroE } := by
      simp only [hidOf, Nat.mul_zero, Nat.zero_add]
      rw [Array.getD_eq_getD_getElem?]
      simp [hok.W, hs, List.getD_eq_getElem?_getD]
    rw [e]
    have hsw := hshW s (by rw [hok.W]; exact hs)
    unfold Fork.shown at hsw
    by_cases c : (decide (F0.next + s < Fa.ns) && Fa.gotF.getD (F0.next + s) false) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      exact Head.Law.slotsFilled_slot c.1 c.2
    · rw [if_neg c] at hsw; cases hsw
  obtain ⟨TS, hTS⟩ := Head.Law.publicPart_returns Fa _ hfill
  have hTSv : tw TS = tTS Norm.lPd tr := by
    rw [publicPart_tw hTS (fun j => tw ((Fa.shown j).getD zeroE)) (fun j y hj => by simp only [hj, Option.getD_some])]
    exact squares_pval _ F0.next tr.W tr.gam hok.W fun s hs => by
      rw [hshW s (by rw [hok.W]; exact hs)]; rfl
  -- the level
  have fa' : Fresh Fa (2 * (#[] ++ halves Norm.lPd ++ tr.pV.toArray : Point).size + 3 + 2 +
      (27 + 6 * Norm.lt + 2 * Norm.lPd)) := by rw [szS]; exact fa
  obtain ⟨S, Fb, e2, fb, wb, sS⟩ := level_run (#[] ++ halves Norm.lPd ++ tr.pV.toArray) wa _ TS
    hTS tr.sq hS hok.sqL (by rw [szS, hok.sqR]) hok.sqS hok.sqY hok.sqV
    (roundOf_RO hL rfl rfl) fa' (r2 :: (tP ++ (tN ++ tL)))
  -- the seven
  obtain ⟨Fc, e3, -, -, fc⟩ := sendThenBatch_of (n := 7 * Norm.NI) (rows := 7 * Norm.NI)
    (roundOf_RO h2 (by rw [hok.Pv]; rfl) rfl) (F := Fb)
    (m := 1 + (2 * tr.pV.toArray.size + 3 + 4 + (12 + 4 * Norm.lt + 2 * Norm.lPd)))
    (fb.less (by rw [hok.Pv]; simp [hok.pV]; omega)) (tP ++ (tN ++ tL))
  have wc : WellLaid Fc := Head.Law.Came.wl_sendThenBatch _ _ Fb _ _ Fc _ wb e3
  -- the products
  obtain ⟨Sp, Fd, e4, fd, wd, sP⟩ := sumcheck_run tr.pV.toArray (n := 4 * Norm.NI)
    (by show 1 ≤ 4 * 1; norm_num) wc
    tr.pr _ hP (single_of_length hok.prL) (by simp [hok.prR, hok.pV]) hok.prS hok.prY
    (by rw [hok.prV]; rfl) fc (tN ++ tL)
  -- the norm
  have eN : Norm.hear F0 (r0 :: r1 :: (tS ++ rL :: r2 :: (tP ++ (tN ++ tL)))) =
      some ({ pV := tr.pV.toArray, W := hidOf F0.next tr.W, gam := tr.gam, rhoI := #[],
              squares := S, P := hidOf Fb.next tr.Pv, om := tr.om, products := Sp }, Fd,
            tN ++ tL) := by
    unfold Norm.hear Norm.hearPoint
    refine (bind_eq e0).trans ?_
    unfold Norm.hearRest
    refine (bind_eq e1).trans ?_
    dsimp only
    refine (bind_eq (show (if Norm.lNI == 0 then (pure #[] : Hear Point)
      else drawJoin Norm.lNI) Fa _ = some (#[], Fa, _) from rfl)).trans ?_
    refine (bind_eq e2).trans ?_
    refine (bind_eq e3).trans ?_
    dsimp only
    refine (bind_eq e4).trans ?_
    rfl
  -- normed and logits
  obtain ⟨SN, Fe, e5, fe, we, sN⟩ := sumcheck_run FinalNorm.zt (n := 2) (by decide) wd
    tr.nm _ hN (single_of_length hok.nmL) (by rw [hok.nmR, hzt]) hok.nmS hok.nmY hok.nmV
    (m := 1 + (2 * (FinalNorm.zt ++ halves Norm.lPd : Point).size + 3 + 2 + 0))
    (fd.less (by rw [szP, hzt]; omega)) tL
  obtain ⟨SL, Ff, e6, -, -, sL⟩ := sumcheck_run (FinalNorm.zt ++ halves Norm.lPd) (n := 2)
    (by decide) we tr.lg _ (t := tL) hLg (single_of_length hok.lgL) (by rw [hok.lgR, szP])
    hok.lgS hok.lgY hok.lgV (m := 0) fe []
  rw [List.append_nil] at e6
  have eF : FinalNorm.hear Fd (tN ++ tL) = some ({ normed := SN }, Fe, tL) := by
    unfold FinalNorm.hear
    refine (bind_eq e5).trans ?_
    rfl
  refine ⟨(⟨tr.pV.toArray, hidOf F0.next tr.W, tr.gam, #[], S, hidOf Fb.next tr.Pv, tr.om, Sp⟩,
      ⟨SN⟩, ⟨SL⟩), Ff, ?_, ?_, sP, sN, sL⟩
  · unfold Head.hear
    refine (bind_eq eN).trans ?_
    refine (bind_eq eF).trans ?_
    refine (bind_eq e6).trans ?_
    rfl
  · obtain ⟨hh, a, b, c⟩ := sS
    exact ⟨hh, a, b, by rw [c, hTSv]⟩

end Hear

end FlashVerify.Lane.Head.K6Hear
