import FlashVerify.Lane.Lookup.K8Word
import OnBytes.Slice.ProgField

/-! K8-3. Finish a column by witnessing its inverse. Soundness does not assume
the nonzero property that this gadget is supposed to check. -/
namespace FlashVerify.Lane.Lookup.K8Col
open FlashVerify.E3

def Spec (gam inv : Ext (F P)) : Prop :=
  toE gam ≠ 0 ∧ toE inv = (toE gam)⁻¹

theorem soundness : GeneralFormalCircuit.Soundness (Input := Ext) (Output := Ext)
    (F P) invMain (fun _ _ => True) (fun g o _ => Spec g o) := by
  circuit_proof_start [invMain, mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  have hm : toE ⟨input_c0, input_c1, input_c2⟩ *
      toE ⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ = 1 := by
    apply Code.Cubic.ext
    · exact h0
    · exact h1
    · exact h2
  exact ⟨left_ne_zero_of_mul_eq_one hm, eq_inv_of_mul_eq_one_right hm⟩

theorem completeness : GeneralFormalCircuit.Completeness (Input := Ext) (Output := Ext)
    (F P) invMain (fun g _ _ => toE g ≠ 0) (fun _ _ _ => True) := by
  intro i env g gv hi ha hw
  exact ⟨inv_completeness i env g gv hi ha hw, trivial⟩

def circuit : GeneralFormalCircuit (F P) Ext Ext where
  main := invMain
  Spec g o _ := Spec g o
  ProverAssumptions g _ _ := toE g ≠ 0
  soundness := soundness
  completeness := completeness

/-- Nonzero field values always pass the program's word-zero check, even without
a canonical-word premise. The converse needs `okE`, explicitly below. -/
theorem isZeroE_false (g : OnBytes.E) (h : K8Word.readE g ≠ 0) :
    OnBytes.isZeroE g = false := by
  cases hz : OnBytes.isZeroE g with
  | false => rfl
  | true => exact (h (OnBytes.Slice.readE_of_isZeroE g hz)).elim

theorem spec_isZeroE {g o : Ext (F P)} (h : Spec g o) (v : OnBytes.E)
    (hv : K8Word.readE v = toE g) : OnBytes.isZeroE v = false :=
  isZeroE_false v (by rw [hv]; exact h.1)

/-- The exact accumulator Bool of `readEnts`, conditional only on its successful
table-index reads. This does not silently assume those reads succeed. -/
theorem readEnts_flag (tl : OnBytes.Model.HTailF2) (fn : OnBytes.Model.HFun)
    (sg tU cols : Nat) (minus : OnBytes.E) (gc : Array OnBytes.E)
    (count c : Nat) (ents : Array OnBytes.Model.Ent) (b : Bool)
    (out : Array OnBytes.Model.Ent) (b' : Bool)
    (h : tl.readEnts fn sg tU cols minus gc count c ents b = some (out, b')) :
    b' = true ↔ b = true ∧
      ∀ j, j < count → OnBytes.isZeroE (gc.getD (c + j) OnBytes.zeroE) = false := by
  induction count generalizing c ents b with
  | zero =>
    simp only [OnBytes.Model.HTailF2.readEnts, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | succ count ih =>
    simp only [OnBytes.Model.HTailF2.readEnts] at h
    split at h
    · contradiction
    · rw [ih _ _ _ h]
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨⟨hb, hz⟩, hs⟩
        refine ⟨hb, fun j hj => ?_⟩
        cases j with
        | zero => simpa using hz
        | succ j => simpa only [show c + 1 + j = c + (j + 1) by omega] using hs j (by omega)
      · rintro ⟨hb, hs⟩
        exact ⟨⟨hb, by simpa using hs 0 (by omega)⟩,
          fun j hj => by simpa only [show c + 1 + j = c + (j + 1) by omega] using hs (j + 1) (by omega)⟩

theorem readEnts_noneIsZero (tl : OnBytes.Model.HTailF2) (fn : OnBytes.Model.HFun)
    (sg tU cols : Nat) (minus : OnBytes.E) (gc : Array OnBytes.E)
    (count c : Nat) (ents out : Array OnBytes.Model.Ent) (b' : Bool)
    (h : tl.readEnts fn sg tU cols minus gc count c ents true = some (out, b'))
    (hnz : ∀ j, j < count → K8Word.readE (gc.getD (c + j) OnBytes.zeroE) ≠ 0) :
    b' = true :=
  (readEnts_flag tl fn sg tU cols minus gc count c ents true out b' h).2
    ⟨rfl, fun j hj => isZeroE_false _ (hnz j hj)⟩

theorem readEnts_nonzero (tl : OnBytes.Model.HTailF2) (fn : OnBytes.Model.HFun)
    (sg tU cols : Nat) (minus : OnBytes.E) (gc : Array OnBytes.E)
    (count c : Nat) (ents out : Array OnBytes.Model.Ent)
    (h : tl.readEnts fn sg tU cols minus gc count c ents true = some (out, true))
    (hok : ∀ j, j < count → OnBytes.okE (gc.getD (c + j) OnBytes.zeroE) = true) :
    ∀ j, j < count → K8Word.readE (gc.getD (c + j) OnBytes.zeroE) ≠ 0 := by
  intro j hj hz
  have hf := ((readEnts_flag tl fn sg tU cols minus gc count c ents true out true h).1 rfl).2 j hj
  have ht := (OnBytes.Slice.isZeroE_iff _ (hok j hj)).2 hz
  rw [hf] at ht
  contradiction

#guard (invMain (varFromOffset Ext 0)).localLength = 3
#guard ((invMain (varFromOffset Ext 0)).operations 3).constraints.length = 3
#guard ((invMain (varFromOffset Ext 0)).operations 3).constraints.all (fun e => e.degreeBound ≤ 2)
#guard ((invMain (varFromOffset Ext 0)).operations 3).lookups.isEmpty
#guard ((invMain (varFromOffset Ext 0)).operations 3).interactions.isEmpty

end FlashVerify.Lane.Lookup.K8Col
