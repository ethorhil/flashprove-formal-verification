import FlashVerify.Lane.Prox.RecordFrontPadGuard
import FlashVerify.Lane.Prox.RecordFrontContains
import FlashVerify.Lane.Prox.RecordFrontScan

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure MemberKey (F : Type) where
  guard : F
  group : F
deriving ProvableStruct

abbrev MemberOracleInput (w : FrontSize) := ProvablePair MemberKey (FrontOracleCells w)

def memberOracleSpec {w : FrontSize} (codes : OnBytes.Codes)
    (i : MemberOracleInput w (F P)) : Prop :=
  guardPadSpec codes (padInputOf i.1.guard i.2) ∧
  (i.1.guard ≠ 0 → i.2.sampled = 1 ∧
    i.1.group ∈ i.2.memberships.toList.take i.2.membershipCount.val ∧
    i.2.sampleCount = i.2.shape.answers)

def memberOracleMain (w : FrontSize) (codes : OnBytes.Codes)
    (hm : w.memberships ≤ P) (hp : w.pads < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P)
    (i : Var (MemberOracleInput w) (F P)) : Circuit (F P) Unit := do
  let knows ← contains w.memberships hm ⟨i.2.membershipCount, i.1.group, i.2.memberships⟩
  i.1.guard * (i.2.sampled - 1) === 0
  i.1.guard * (knows - 1) === 0
  i.1.guard * (i.2.sampleCount - i.2.shape.answers) === 0
  guardPad codes w.pads hp hb hz (padInputOf i.1.guard i.2)

instance memberOracleElaborated (w : FrontSize) (codes : OnBytes.Codes)
    (hm : w.memberships ≤ P) (hp : w.pads < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    ElaboratedCircuit (F P) (MemberOracleInput w) unit
      (memberOracleMain w codes hm hp hb hz) := by
  elaborate_circuit

theorem oracle_eval_memberships {w : FrontSize} (env : Environment (F P))
    (x : FrontOracleCells w (Expression (F P))) :
    (ProvableStruct.eval env x).memberships = x.memberships.map (Expression.eval env) := by
  change eval env x.memberships = _
  simp only [circuit_norm]

theorem memberOracle_soundness (w : FrontSize) (codes : OnBytes.Codes)
    (hm : w.memberships ≤ P) (hp : w.pads < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    FormalAssertion.Soundness (F P) (memberOracleMain w codes hm hp hb hz)
      (fun _ => True) (memberOracleSpec codes) := by
  circuit_proof_start [memberOracleMain, contains, guardPad, padInputOf]
  have hkey : ProvableStruct.eval env input_var.1 = input.1 := by
    simpa only [circuit_norm] using congrArg Prod.fst h_input
  have hdata : ProvableStruct.eval env input_var.2 = input.2 := by
    simpa only [circuit_norm] using congrArg Prod.snd h_input
  simp only [← oracle_eval_memberships, hkey, hdata] at h_holds
  obtain ⟨hknows, hs, hk, ha, hpad⟩ := h_holds
  refine ⟨hpad, ?_⟩
  intro hg
  have hs' := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hg)
  have hk' := sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hg)
  have ha' := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hg)
  refine ⟨hs', ?_, ha'⟩
  by_contra hn
  simp only [containsSpec, hn, if_false] at hknows
  exact zero_ne_one (hknows.symm.trans hk')

theorem memberOracle_completeness (w : FrontSize) (codes : OnBytes.Codes)
    (hm : w.memberships ≤ P) (hp : w.pads < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    FormalAssertion.Completeness (F P) (memberOracleMain w codes hm hp hb hz)
      (fun _ => True) (memberOracleSpec codes) := by
  circuit_proof_start [memberOracleMain, contains, guardPad, padInputOf]
  have hkey : ProvableStruct.eval env.toEnvironment input_var.1 = input.1 := by
    simpa only [circuit_norm] using congrArg Prod.fst h_input
  have hdata : ProvableStruct.eval env.toEnvironment input_var.2 = input.2 := by
    simpa only [circuit_norm] using congrArg Prod.snd h_input
  simp only [← oracle_eval_memberships, hkey, hdata] at h_env ⊢
  by_cases hg : input.1.guard = 0
  · simpa only [hg, zero_mul, true_and] using h_spec.1
  · obtain ⟨hs, hk, ha⟩ := h_spec.2 hg
    simp only [containsSpec] at h_env
    simp only [hs, ha, sub_self, mul_zero, true_and, and_self, h_env,
      if_pos hk] at *
    exact h_spec.1

def memberOracle (w : FrontSize) (codes : OnBytes.Codes)
    (hm : w.memberships ≤ P) (hp : w.pads < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    FormalAssertion (F P) (MemberOracleInput w) where
  main := memberOracleMain w codes hm hp hb hz
  Spec := memberOracleSpec codes
  soundness := memberOracle_soundness w codes hm hp hb hz
  completeness := memberOracle_completeness w codes hm hp hb hz

theorem memberOracle_of_spec {w : FrontSize} (codes : OnBytes.Codes)
    (frame : OnBytes.Oracle) (x : FrontOracleCells w (F P)) (guard group : F P)
    (hg : guard ≠ 0) (h : memberOracleSpec codes (⟨guard, group⟩, x)) :
    let y := frontOracleAbs frame x
    y.sampled = true ∧ y.groups.contains group.val = true ∧
      y.sampleRows.size = y.shape.answers ∧
      (match VerifiableInference.Desc.Own.padMade codes y.shape with
      | none => false
      | some ps => y.pad == ps.map fun p => (p.part, p.index)) = true := by
  obtain ⟨hs, hk, ha⟩ := h.2 hg
  refine ⟨?_, ?_, ?_, padOk_front codes frame x guard (h.1.2.2 hg).2⟩
  · simpa only [frontOracleAbs] using decide_eq_true hs
  · apply List.contains_iff_mem.mpr
    exact List.mem_map.mpr ⟨group, hk, rfl⟩
  · rw [frontOracleAbs_sample_count]
    exact congrArg ZMod.val ha

def maskOracleSpec {w : FrontSize} (i : MemberOracleInput w (F P)) : Prop :=
  maskSpec ⟨i.1.guard, i.2.sampled, i.2.shape.answers, i.2.spentAsMask⟩

def maskOracleMain (w : FrontSize) (i : Var (MemberOracleInput w) (F P)) :
    Circuit (F P) Unit :=
  mask ⟨i.1.guard, i.2.sampled, i.2.shape.answers, i.2.spentAsMask⟩

instance maskOracleElaborated (w : FrontSize) :
    ElaboratedCircuit (F P) (MemberOracleInput w) unit (maskOracleMain w) := by
  elaborate_circuit

theorem maskOracle_soundness (w : FrontSize) :
    FormalAssertion.Soundness (F P) (maskOracleMain w) (fun _ => True) maskOracleSpec := by
  circuit_proof_start [maskOracleMain, mask]
  have hkey : ProvableStruct.eval env input_var.1 = input.1 := by
    simpa only [circuit_norm] using congrArg Prod.fst h_input
  have hdata : ProvableStruct.eval env input_var.2 = input.2 := by
    simpa only [circuit_norm] using congrArg Prod.snd h_input
  simpa only [maskOracleSpec, hkey, hdata] using h_holds

theorem maskOracle_completeness (w : FrontSize) :
    FormalAssertion.Completeness (F P) (maskOracleMain w) (fun _ => True) maskOracleSpec := by
  circuit_proof_start [maskOracleMain, mask]
  have hkey : ProvableStruct.eval env.toEnvironment input_var.1 = input.1 := by
    simpa only [circuit_norm] using congrArg Prod.fst h_input
  have hdata : ProvableStruct.eval env.toEnvironment input_var.2 = input.2 := by
    simpa only [circuit_norm] using congrArg Prod.snd h_input
  simpa only [maskOracleSpec, hkey, hdata] using h_spec

def maskOracle (w : FrontSize) : FormalAssertion (F P) (MemberOracleInput w) where
  main := maskOracleMain w
  Spec := maskOracleSpec
  soundness := maskOracle_soundness w
  completeness := maskOracle_completeness w

def checkOracle (w : FrontSize) (member : Bool) (codes : OnBytes.Codes)
    (hm : w.memberships ≤ P) (hp : w.pads < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    FormalAssertion (F P) (MemberOracleInput w) :=
  if member then memberOracle w codes hm hp hb hz else maskOracle w

end FlashVerify.Lane.Prox.RecordFront
