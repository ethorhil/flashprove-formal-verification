import FlashVerify.Field.E3
import Johnson.Desc.K13.AtS
import Johnson.Desc.K13.OwnLaws

/-!
# K13-1: the block `frontB` of kind K13 (the front of the members' batching)

Upstream `Johnson/Desc/K13/Kind.lean:117` `frontB X p` has no round; its decision is
`X.enter t` (the chain comes to its end, "K13.comes-to-the-end-once"), then `front` of
`K13/Text.lean:93` on the part of the entered state: a reply is heard where one is due, the pile
has `p.rows` rows, and `Own.pileOnTable` (five tests, `K13/Own.lean:49`). It writes only the
enter. Claims and after-checks: none.

* `frontB_ok_iff`: the block's yes, written out (value level, any lens).
* `circuit p`: the gadget. Cells (`FrontIn`): the enter flag, the heard flag, the pile's row
  count, the index-mask message's presence flag and shape (main rows, mask rows, answers, mask
  code) with two inverse cells for "≠ 0", and one flag for "every row of the pile lies on the
  table". The public plan `p` gives the reply flag, `rows`, `kCol` and the shape's own mask code.
  Plan-only tests (`staticOk`) are one constant constraint (`0` if they hold, else `1`), as in
  `Lane/Enc/Loc.lean`. Cost: 10 cells, 9 constraints, no channel.
* `Rep`: the cells are the values of the upstream state (enter flag of `t`; of the entered part:
  heard, pile length, the index-mask message, `rowOnTable` of every row).
* **`frontB_sound`**: the spec and `Rep` give `(frontB X p).decide t rs cl = .ok t₁`.
* **`frontB_complete`** (`prover_of`): `Rep` and upstream's yes give the honest prover's facts,
  under which the circuit's constraints hold (`completeness`).

What the flag cells leave to others: `rowsOn` (every pile row's masks name the index-mask
message, its point has `kCol` coordinates, its weights `kRow` variables) is a test on the pile's
rows; the pile is K13-5's side log (step4-status: pile log on CL-1's gadget), whose reader binds
the flag to the logged rows. `imThere` and the shape cells are fields of the statement's oracle
record, bound by the statement's carried cells (contract 14, common base).
-/

namespace FlashVerify.Lane.Batch.K13Front
open FlashVerify.E3 (P)
open OnBytes OnBytes.Params
open VerifiableInference.Desc
open VerifiableInference.Desc.K13

theorem P_gt : (2 : ℕ) ^ 63 < P := by
  rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num

/-! ## 1. Upstream's block, written out -/

section Upstream
variable {T Cl : Type}

theorem need_ok_iff (n : String) (b : Bool) : K13.need n b = .ok () ↔ b = true := by
  cases b <;> simp [K13.need]

theorem need_bind_iff {α : Type} (n : String) (b : Bool) (k : Unit → Ans α) (x : α) :
    (K13.need n b >>= k) = .ok x ↔ b = true ∧ k () = .ok x := by
  cases b <;> simp [K13.need, bind, Except.bind]

theorem there_bind_iff {α β : Type} (n : String) (o : Option α) (k : α → Ans β) (y : β) :
    (K13.there n o >>= k) = .ok y ↔ ∃ x, o = some x ∧ k x = .ok y := by
  cases o <;> simp [K13.there, bind, Except.bind]

theorem front_ok_iff (st : Statement) (S : LinShape) (im : Nat) (pile : List TensorRow)
    (due : Bool) (heard : Option E) (n : Nat) :
    front st S im pile due heard n = .ok () ↔
      (due = true → heard.isSome = true) ∧ pile.length = n ∧
        Own.pileOnTable st S im pile = .ok () := by
  unfold front
  rw [need_bind_iff, need_bind_iff]
  have e : ∀ x : Ans Unit, (K13.need "K13.pile-on-the-table" x.isOk) = .ok () ↔ x = .ok () := by
    intro x; cases x <;> simp [K13.need, Except.isOk, Except.toBool]
  rw [e]
  cases due <;> cases heard <;> simp

/-- **The front's yes, written out.** -/
theorem frontB_ok_iff (X : Lens T) (p : Where) (t t' : T) (rs : List Fmt.RoundView)
    (cl : List (List (Nat × List UInt64))) :
    (frontB (Cl := Cl) X p).decide t rs cl = .ok t' ↔
      X.enter t = some t' ∧ ∃ s, X.get? t' = some s ∧
        (p.reply = true → s.heard.isSome = true) ∧ s.pile.length = p.rows ∧
          Own.pileOnTable s.d.st p.lin s.indexMasks s.pile = .ok () := by
  show (do
      let t₁ ← K13.there "K13.comes-to-the-end-once" (X.enter t)
      let s ← X.part t₁
      front s.d.st p.lin s.indexMasks s.pile p.reply s.heard p.rows
      pure t₁) = .ok t' ↔ _
  rw [there_bind_iff]
  constructor
  · rintro ⟨t₁, h1, h2⟩
    unfold Lens.part at h2
    rw [there_bind_iff] at h2
    obtain ⟨s, hs, h3⟩ := h2
    have h4 : front s.d.st p.lin s.indexMasks s.pile p.reply s.heard p.rows = .ok () ∧ t₁ = t' := by
      cases hf : front s.d.st p.lin s.indexMasks s.pile p.reply s.heard p.rows with
      | error e => rw [hf] at h3; cases h3
      | ok u => rw [hf] at h3; cases h3; exact ⟨rfl, rfl⟩
    obtain ⟨hf, rfl⟩ := h4
    exact ⟨h1, s, hs, (front_ok_iff _ _ _ _ _ _ _).1 hf⟩
  · rintro ⟨h1, s, hs, hf⟩
    refine ⟨t', h1, ?_⟩
    unfold Lens.part
    rw [there_bind_iff]
    refine ⟨s, hs, ?_⟩
    rw [(front_ok_iff _ _ _ _ _ _ _).2 hf]
    rfl

end Upstream

/-! ## 2. The gadget -/

/-- The cells of the front. -/
structure FrontIn (F : Type) where
  /-- 1: the chain stands at its finish, so it can come to its end -/
  atFin : F
  /-- 1: a reply has been heard -/
  heard : F
  /-- the number of rows on the pile -/
  pileLen : F
  /-- 1: the statement has the index-mask message -/
  imThere : F
  /-- that message's shape: main rows, mask rows, answers, mask code -/
  imMain : F
  imMask : F
  imAns : F
  imCode : F
  /-- inverses of `imMask` and `imAns` (they are not 0) -/
  imMaskInv : F
  imAnsInv : F
  /-- 1: every row of the pile lies on the table (`Own.rowOnTable`) -/
  rowsOn : F
deriving ProvableStruct

/-- The tests on the plan alone: rows and kCol not 0, and the numbers fit the field. -/
def staticOk (p : Where) : Bool :=
  decide (0 < p.rows) && decide (0 < p.lin.kCol) && decide (p.rows < 2 ^ 63) &&
    decide (p.lin.ownMaskCode < 2 ^ 63)

def main (p : Where) (x : Var FrontIn (F P)) : Circuit (F P) Unit := do
  assertZero (Expression.const (if staticOk p then (0 : F P) else 1))
  assertZero (x.atFin - 1)
  assertZero (Expression.const (if p.reply then (1 : F P) else 0) * (x.heard - 1))
  assertZero (x.pileLen - Expression.const ((p.rows : ℕ) : F P))
  assertZero (x.imThere - 1)
  assertZero x.imMain
  assertZero (x.imMask * x.imMaskInv - 1)
  assertZero (x.imAns * x.imAnsInv - 1)
  assertZero (x.imCode - Expression.const ((p.lin.ownMaskCode : ℕ) : F P))
  assertZero (x.rowsOn - 1)

instance elaborated (p : Where) : ElaboratedCircuit (F P) FrontIn unit (main p) := by
  elaborate_circuit

/-- What the constraints say. -/
def Spec (p : Where) (x : FrontIn (F P)) : Prop :=
  staticOk p = true ∧ x.atFin = 1 ∧ (p.reply = true → x.heard = 1) ∧
    x.pileLen = ((p.rows : ℕ) : F P) ∧ x.imThere = 1 ∧ x.imMain = 0 ∧ x.imMask * x.imMaskInv = 1 ∧
    x.imAns * x.imAnsInv = 1 ∧ x.imCode = ((p.lin.ownMaskCode : ℕ) : F P) ∧ x.rowsOn = 1

/-- What the honest prover must have: the same equations. -/
def Honest (p : Where) (x : FrontIn (F P)) : Prop := Spec p x

theorem soundness (p : Where) :
    GeneralFormalCircuit.Soundness (Input := FrontIn) (Output := unit) (F P) (main p)
      (fun _ _ => True) (fun x _ _ => Spec p x) := by
  circuit_proof_start [main]
  obtain ⟨hs, h1, hr, hn, ht, hm, hmi, hai, hc, ho⟩ := h_holds
  refine ⟨?_, sub_eq_zero.mp h1, ?_, sub_eq_zero.mp hn, sub_eq_zero.mp ht, hm, sub_eq_zero.mp hmi,
    sub_eq_zero.mp hai, sub_eq_zero.mp hc, sub_eq_zero.mp ho⟩
  · by_contra hc'
    rw [if_neg hc'] at hs
    exact one_ne_zero hs
  · intro hp
    rw [if_pos hp, one_mul] at hr
    exact sub_eq_zero.mp hr

theorem completeness (p : Where) :
    GeneralFormalCircuit.Completeness (Input := FrontIn) (Output := unit) (F P) (main p)
      (fun x _ _ => Honest p x) (fun x _ _ => Spec p x) := by
  circuit_proof_start [main]
  simp only [Honest, Spec] at h_assumptions
  have hS := h_assumptions
  obtain ⟨hs, h1, hr, hn, ht, hm, hmi, hai, hc, ho⟩ := h_assumptions
  refine ⟨⟨by rw [if_pos hs], by rw [h1, sub_self], ?_, by rw [hn, sub_self], by rw [ht, sub_self],
    hm, by rw [hmi, sub_self], by rw [hai, sub_self], by rw [hc, sub_self], by rw [ho, sub_self]⟩, hS⟩
  cases hp : p.reply
  · simp
  · rw [hr hp, sub_self, mul_zero]

/-- **The front of kind K13** as a gadget. -/
def circuit (p : Where) : GeneralFormalCircuit (F P) FrontIn unit where
  main := main p
  elaborated := elaborated p
  Assumptions _ _ := True
  Spec x _ _ := Spec p x
  ProverAssumptions x _ _ := Honest p x
  ProverSpec x _ _ := Spec p x
  soundness := soundness p
  completeness := completeness p

/-! ## 3. Against upstream -/

section Against
variable {T Cl : Type}

/-- A flag cell for a Bool. -/
def flag (b : Bool) : F P := if b then 1 else 0

theorem flag_one {b : Bool} (h : flag b = 1) : b = true := by
  cases b
  · exact absurd h.symm (by simp [flag])
  · rfl

/-- The cells of the index-mask message at `o`. -/
structure ImRep (x : FrontIn (F P)) (o : OnBytes.Oracle) : Prop where
  main : x.imMain.val = o.shape.mainRows
  mask : x.imMask.val = o.shape.maskRows
  ans : x.imAns.val = o.shape.answers
  code : x.imCode.val = o.shape.maskCode

/-- The cells are the data of the state `t` (and of the part of the state it enters). -/
structure Rep (X : Lens T) (p : Where) (x : FrontIn (F P)) (t : T) : Prop where
  atFin : x.atFin = flag (X.enter t).isSome
  /-- the lens: an entered state has the part -/
  part : ∀ t₁, X.enter t = some t₁ → ∃ s, X.get? t₁ = some s
  ofPart : ∀ t₁ s, X.enter t = some t₁ → X.get? t₁ = some s →
    x.heard = flag s.heard.isSome ∧ x.pileLen.val = s.pile.length ∧
      x.imThere = flag (s.d.st.oracles[s.indexMasks]?).isSome ∧
      (∀ o, s.d.st.oracles[s.indexMasks]? = some o → ImRep x o) ∧
      x.rowsOn = flag (s.pile.all (Own.rowOnTable p.lin s.indexMasks))

theorem natCast_val_eq {n : ℕ} (hn : n < 2 ^ 63) {a : F P} (h : a = ((n : ℕ) : F P)) :
    a.val = n := by
  rw [h, ZMod.val_natCast_of_lt (lt_trans hn P_gt)]

theorem ne_zero_of_inv {a b : F P} (h : a * b = 1) : a ≠ 0 := by
  rintro rfl; rw [zero_mul] at h; exact zero_ne_one h

theorem val_pos_of_inv {a b : F P} (h : a * b = 1) : 0 < a.val := by
  rcases Nat.eq_zero_or_pos a.val with h0 | h0
  · exact absurd ((ZMod.val_eq_zero a).1 h0) (ne_zero_of_inv h)
  · exact h0

/-- **Soundness against upstream**: the spec and `Rep` give the front's yes. -/
theorem frontB_sound (X : Lens T) (p : Where) {x : FrontIn (F P)} {t : T}
    (h : Spec p x) (hr : Rep X p x t) (rs : List Fmt.RoundView)
    (cl : List (List (Nat × List UInt64))) :
    ∃ t₁, (frontB (Cl := Cl) X p).decide t rs cl = .ok t₁ := by
  obtain ⟨hs, h1, hh, hn, ht, hm, hmi, hai, hc, ho⟩ := h
  simp only [staticOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hrows, hk⟩, hr63⟩, hc63⟩ := hs
  have he : (X.enter t).isSome = true := flag_one (hr.atFin.symm.trans h1)
  obtain ⟨t₁, ht₁⟩ := Option.isSome_iff_exists.1 he
  obtain ⟨s, hsp⟩ := hr.part t₁ ht₁
  obtain ⟨rh, rn, rt, ro, rrows⟩ := hr.ofPart t₁ s ht₁ hsp
  refine ⟨t₁, (frontB_ok_iff X p t t₁ rs cl).2 ⟨ht₁, s, hsp, ?_, ?_, ?_⟩⟩
  · intro hp; exact flag_one (rh.symm.trans (hh hp))
  · rw [← rn]; exact natCast_val_eq hr63 hn
  · have hthere := flag_one (rt.symm.trans ht)
    obtain ⟨o, hoo⟩ := Option.isSome_iff_exists.1 hthere
    have hi := ro o hoo
    rw [Own.pileOnTable_iff]
    refine ⟨o, hoo, ⟨?_, ?_, ?_, ?_⟩, ?_, hk, ?_⟩
    · rw [← hi.main, hm, ZMod.val_zero]
    · rw [← hi.mask]; exact val_pos_of_inv hmi
    · rw [← hi.ans]; exact val_pos_of_inv hai
    · rw [← hi.code]; exact natCast_val_eq hc63 hc
    · intro e
      have : s.pile.length = p.rows := by rw [← rn]; exact natCast_val_eq hr63 hn
      rw [e, List.length_nil] at this; omega
    · have hall := flag_one (rrows.symm.trans ho)
      intro r hrm
      have := List.all_eq_true.1 hall r hrm
      simp only [Own.rowOnTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
      obtain ⟨⟨hmk, hpsi⟩, hg⟩ := this
      exact ⟨fun m hm => hmk m hm, hpsi, fun t ht => hg t ht⟩

/-- The inverse cells an honest prover writes. -/
structure Inverses (x : FrontIn (F P)) : Prop where
  mask : x.imMaskInv = x.imMask⁻¹
  ans : x.imAnsInv = x.imAns⁻¹

theorem mul_inv_of_val_pos {a : F P} (h : 0 < a.val) : a * a⁻¹ = 1 := by
  have hne : a ≠ 0 := fun e => by rw [e, ZMod.val_zero] at h; omega
  exact mul_inv_cancel₀ hne

/-- **Completeness against upstream**: `Rep`, the plan's own tests and upstream's yes give the
honest prover's facts. -/
theorem prover_of (X : Lens T) (p : Where) {x : FrontIn (F P)} {t t₁ : T}
    {rs : List Fmt.RoundView} {cl : List (List (Nat × List UInt64))}
    (hr : Rep X p x t) (hs : staticOk p = true) (hinv : Inverses x)
    (hok : (frontB (Cl := Cl) X p).decide t rs cl = .ok t₁) : Honest p x := by
  obtain ⟨ht₁, s, hsp, hh, hn, hpt⟩ := (frontB_ok_iff X p t t₁ rs cl).1 hok
  have hs' := hs
  simp only [staticOk, Bool.and_eq_true, decide_eq_true_eq] at hs'
  obtain ⟨⟨⟨_, _⟩, hr63⟩, hc63⟩ := hs'
  obtain ⟨rh, rn, rt, ro, rrows⟩ := hr.ofPart t₁ s ht₁ hsp
  obtain ⟨o, hoo, ⟨hm0, hmk, han, hcd⟩, _, _, hrows⟩ := (Own.pileOnTable_iff _ _ _ _).1 hpt
  have hi := ro o hoo
  have hval : ∀ (a : F P) (n : ℕ), n < 2 ^ 63 → a.val = n → a = ((n : ℕ) : F P) := by
    intro a n _ h; rw [← h, ZMod.natCast_zmod_val]
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr.atFin, ht₁]; rfl
  · intro hp; rw [rh, hh hp]; rfl
  · exact hval _ _ hr63 (rn.trans hn)
  · rw [rt, hoo]; rfl
  · rw [← ZMod.val_eq_zero, hi.main, hm0]
  · rw [hinv.mask]; exact mul_inv_of_val_pos (by rw [hi.mask]; exact hmk)
  · rw [hinv.ans]; exact mul_inv_of_val_pos (by rw [hi.ans]; exact han)
  · exact hval _ _ hc63 (hi.code.trans hcd)
  · rw [rrows]
    have : s.pile.all (Own.rowOnTable p.lin s.indexMasks) = true := by
      rw [List.all_eq_true]
      intro r hrm
      obtain ⟨hmk, hpsi, hg⟩ := hrows r hrm
      simp only [Own.rowOnTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨⟨fun m hm => hmk m hm, hpsi⟩, fun t ht => hg t ht⟩
    rw [this]; rfl

/-- **`frontB_complete`**: under `Rep` and upstream's yes, the circuit's constraints hold. -/
theorem frontB_complete (X : Lens T) (p : Where) {x : FrontIn (F P)} {t t₁ : T}
    {rs : List Fmt.RoundView} {cl : List (List (Nat × List UInt64))}
    (hr : Rep X p x t) (hs : staticOk p = true) (hinv : Inverses x)
    (hok : (frontB (Cl := Cl) X p).decide t rs cl = .ok t₁) : Spec p x :=
  prover_of X p hr hs hinv hok

/-! ## 4. At the first chain's state `S` (the lens `atS`) -/

/-- At `atS`, an entered state always has the part. -/
theorem atS_part (s s₁ : First.S) (h : atS.enter s = some s₁) : ∃ q, atS.get? s₁ = some q := by
  simp only [atS] at h ⊢
  rcases hs : s.here with _ | _ | _ | _ | a | a <;> rw [hs] at h <;> simp at h
  subst h
  simp [First.S.enterMem, hs]

end Against

end FlashVerify.Lane.Batch.K13Front
