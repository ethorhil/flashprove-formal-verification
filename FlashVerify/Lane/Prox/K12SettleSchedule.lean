import FlashVerify.Lane.Prox.K12SettleEnd
import FlashVerify.Lane.Prox.K12SettleSingle

/-! Specialize the carry path when the switch adds only row-choice bits.
The whole old form, including single entries, is scaled by later closings.
The public member placement remains explicit, including the actual two-row
main/rest target. -/
namespace FlashVerify.Lane.Prox.K12SettleSchedule

open OnBytes hiding F
open FlashVerify.Lane.Batch.K10Delta
open K12Settle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200
set_option maxHeartbeats 2000000
set_option Elab.async false

def carryClose (f : Form) (gamma : List OnBytes.E) (first : Nat)
    (weight eps : OnBytes.E) : Form :=
  ((f.insertChoice 0 gamma.length first).scale weight).fixLow gamma eps

theorem tensor_insert_zero (v : Tensor) (pos value : Nat) :
    v.insertChoice pos 0 value = v := by
  cases v
  simp [Tensor.insertChoice, choicePairs, List.take_append_drop]

theorem form_insert_zero (f : Form) (pos value : Nat) :
    f.insertChoice pos 0 value = f := by
  have hi (e : Nat × OnBytes.E) :
      (e.1 % 2 ^ pos + (value % 2 ^ 0) * 2 ^ pos +
        e.1 / 2 ^ pos * 2 ^ (pos + 0), e.2) = e := by
    simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_mul, Nat.add_zero]
    rw [Nat.mul_comm (e.1 / 2 ^ pos), Nat.mod_add_div]
  cases f
  simp only [Form.insertChoice, tensor_insert_zero, hi, List.map_id_fun']
  rfl

/-- Exact specialization of the earlier general closing model. Its one-row
main target has no padding between old place bits and the newly inserted rows. -/
theorem closing_lift (c : Closing) (f : Form) (hrow : c.rowBits = 0)
    (htable : c.tableBits = c.vars) :
    c.liftForm f = (f.insertChoice 0 c.fold.gamma.length c.first).scale c.weight := by
  simp only [Closing.liftForm, switchLift, hrow, Nat.add_zero,
    htable, Nat.sub_self, form_insert_zero, Nat.sub_zero, Nat.pow_zero, Nat.div_one]
  rw [c.gamma_len]

theorem tensor_insert_row (v : Tensor) (n member : Nat) :
    (v.insertChoice 0 1 0).insertChoice 1 n member =
      v.insertChoice 0 (n + 1) (2 * member) := by
  cases v
  simp [Tensor.insertChoice, choicePairs, Nat.add_comm, Nat.add_left_comm]

theorem form_insert_row (f : Form) (n member : Nat) :
    (f.insertChoice 0 1 0).insertChoice 1 n member =
      f.insertChoice 0 (n + 1) (2 * member) := by
  have hi (e : Nat × OnBytes.E) :
      let i := e.1 % 2 ^ 0 + (0 % 2 ^ 1) * 2 ^ 0 + e.1 / 2 ^ 0 * 2 ^ (0 + 1)
      (i % 2 ^ 1 + (member % 2 ^ n) * 2 ^ 1 + i / 2 ^ 1 * 2 ^ (1 + n), e.2) =
      (e.1 % 2 ^ 0 + (2 * member % 2 ^ (n + 1)) * 2 ^ 0 +
        e.1 / 2 ^ 0 * 2 ^ (0 + (n + 1)), e.2) := by
    simp only [Nat.pow_zero, Nat.pow_one, Nat.mod_one, Nat.zero_mod,
      Nat.zero_add, Nat.div_one, Nat.add_zero, Nat.mul_one]
    simp only [Nat.pow_succ', Nat.mul_mod_mul_left]
    simp [Nat.mul_comm, Nat.add_comm]
    rw [Nat.pow_succ']
    omega
  cases f
  simp only [Form.insertChoice, List.map_map, Function.comp_def,
    tensor_insert_row, hi]

/-- The actual later-link target has main and rest rows. The main contribution
selects row zero, so the inserted group index is the aligned even member index. -/
theorem closing_lift_row (c : Closing) (f : Form) (hrow : c.rowBits = 1)
    (htable : c.tableBits = c.vars + 1) :
    c.liftForm f =
      (f.insertChoice 0 c.fold.gamma.length (2 * (c.first / 2))).scale c.weight := by
  have hk : 1 ≤ c.groupBits := by rw [← hrow]; exact c.row_le
  obtain ⟨n, hn⟩ : ∃ n, c.groupBits = n + 1 := ⟨c.groupBits - 1, by omega⟩
  simp only [Closing.liftForm, switchLift, hrow, Nat.sub_zero,
    Nat.zero_div, htable, Nat.sub_self, form_insert_zero, hn,
    Nat.add_sub_cancel, Nat.pow_one, form_insert_row]
  rw [c.gamma_len, hn]

/-- The member's row-choice bits, fixed by the next closing, produce one
scalar for the entire old contribution. Dense slices and runtime single-entry
indices have the same value transformation. -/
theorem carryClose_value (f : Form) (gamma : List OnBytes.E) (first : Nat)
    (weight eps : OnBytes.E)
    (hok : FixOk gamma ((f.insertChoice 0 gamma.length first).scale weight)) (p : Nat) :
    readE ((carryClose f gamma first weight eps).entry p) =
      readE (f.entry p) *
        (eqVal Model.Reading.gl gamma first * readE weight * readE eps) := by
  change Model.Reading.gl.val _ = _
  rw [carryClose, Form.fixLow_val Model.Reading.gl _ _ _ hok]
  unfold lowSum
  have hterm (b : Nat) (hb : b ∈ List.range (2 ^ gamma.length)) :
      eqVal Model.Reading.gl gamma b *
        readE (((f.insertChoice 0 gamma.length first).scale weight).entry
          (b + 2 ^ gamma.length * p)) =
      if b = first % 2 ^ gamma.length then
        eqVal Model.Reading.gl gamma b * readE (f.entry p) * readE weight else 0 := by
    have hb' := List.mem_range.1 hb
    change eqVal Model.Reading.gl gamma b * Model.Reading.gl.val _ = _
    rw [Form.entry_scale Model.Reading.gl,
      Form.entry_insertChoice Model.Reading.gl f 0 gamma.length first _
        (fun v hv => Nat.zero_le _)]
    simp only [Nat.pow_zero, Nat.div_one, Nat.mod_one, zero_add, one_mul, unshift]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb',
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos gamma.length),
      Nat.div_eq_of_lt hb', zero_add]
    split <;> simp_all [mul_assoc]
  rw [List.map_congr_left hterm, sum_range_single,
    if_pos (Nat.mod_lt first (Nat.two_pow_pos gamma.length)), eqVal_mod]
  ring

theorem closing_step_value (c : Closing) (f : Form) (hrow : c.rowBits = 0)
    (htable : c.tableBits = c.vars) (hok : FixOk c.fold.gamma (c.liftForm f)) (j : Nat) :
    readE ((c.stepForm f).entry j) = readE (f.entry j) *
      (eqVal Model.Reading.gl c.fold.gamma c.first * readE c.weight * readE c.fold.times) := by
  rw [c.stepForm_value f hok, closing_lift c f hrow htable]
  exact carryClose_value f c.fold.gamma c.first c.weight c.fold.times
    (by rwa [← closing_lift c f hrow htable]) j

theorem closing_step_row_value (c : Closing) (f : Form) (hrow : c.rowBits = 1)
    (htable : c.tableBits = c.vars + 1) (hok : FixOk c.fold.gamma (c.liftForm f)) (j : Nat) :
    readE ((c.stepForm f).entry j) = readE (f.entry j) *
      (eqVal Model.Reading.gl c.fold.gamma (2 * (c.first / 2)) *
        readE c.weight * readE c.fold.times) := by
  rw [c.stepForm_value f hok, closing_lift_row c f hrow htable]
  exact carryClose_value f c.fold.gamma (2 * (c.first / 2)) c.weight c.fold.times
    (by rwa [← closing_lift_row c f hrow htable]) j

structure Close where
  gamma : List OnBytes.E
  first : Nat
  weight : OnBytes.E
  eps : OnBytes.E

def Close.scalar (c : Close) : Cb.Gl.E :=
  eqVal Model.Reading.gl c.gamma c.first * readE c.weight * readE c.eps

def run : List Close → Form → Form
  | [], f => f
  | c :: cs, f => run cs (carryClose f c.gamma c.first c.weight c.eps)

def Guards : List Close → Form → Prop
  | [], _ => True
  | c :: cs, f => FixOk c.gamma ((f.insertChoice 0 c.gamma.length c.first).scale c.weight) ∧
      Guards cs (carryClose f c.gamma c.first c.weight c.eps)

theorem run_value (cs : List Close) (f : Form) (hg : Guards cs f) (j : Nat) :
    readE ((run cs f).entry j) =
      readE (f.entry j) * (cs.map Close.scalar).prod := by
  induction cs generalizing f with
  | nil => simp [run]
  | cons c cs ih =>
    rw [run, ih _ hg.2, carryClose_value _ _ _ _ _ hg.1]
    simp only [List.map_cons, List.prod_cons, Close.scalar]
    ring

/-- A subsequent K12-stage fold can consume the original Delta directly,
with the accumulated later-closing scalar applied once. -/
theorem run_fold_value (cs : List Close) (f : Form) (hg : Guards cs f)
    (gamma : List OnBytes.E) (eps : OnBytes.E)
    (hr : FixOk gamma (run cs f)) (hf : FixOk gamma f) (j : Nat) :
    readE (((run cs f).fixLow gamma eps).entry j) =
      readE ((f.fixLow gamma eps).entry j) * (cs.map Close.scalar).prod := by
  change Model.Reading.gl.val _ = Model.Reading.gl.val _ * _
  rw [Form.fixLow_val Model.Reading.gl _ _ _ hr,
    Form.fixLow_val Model.Reading.gl _ _ _ hf]
  have he : (fun q => readE ((run cs f).entry q)) =
      fun q => readE (f.entry q) * (cs.map Close.scalar).prod :=
    funext (run_value cs f hg)
  change (fun q => Model.Reading.gl.val ((run cs f).entry q)) = _ at he
  rw [he, lowSum_mul]
  ring

open FlashVerify.E3
open FlashVerify.Lane.Prox.PartState

structure Coins (g : Nat) (F : Type) where
  weight : Ext F
  eps : Ext F
  gamma : Vector (Ext F) g
deriving ProvableStruct

def Coins.close {g : Nat} (first : Nat) (x : Coins g (F P)) : Close :=
  ⟨x.gamma.toList.map element, first, element x.weight, element x.eps⟩

/-- Compute the whole-form later-closing factor from native coins. The member
index is a public layout constant; only gamma, weight and epsilon are cells. -/
def coinsMain (g first : Nat) (hg : g ≤ 63) (x : Var (Coins g) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let a ← K12SettleSingle.circuit g g hg (Nat.le_refl g)
    ⟨⟨Expression.const (first : F P), x.weight⟩, x.gamma, x.eps⟩
  return a.coeff

instance coinsElaborated (g first : Nat) (hg : g ≤ 63) :
    ElaboratedCircuit (F P) (Coins g) Ext (coinsMain g first hg) := by
  cases g with
  | zero => elaborate_circuit
  | succ g => elaborate_circuit

theorem scalar_native {g : Nat} (first : Nat) (x : Coins g (F P)) (hf : first < P) :
    (Coins.close first x).scalar =
      toE x.weight * K12SettleSingle.weight x.gamma (first : F P) * toE x.eps := by
  change eqVal Model.Reading.gl (x.gamma.toList.map element) first *
    Model.Reading.gl.val (element x.weight) * Model.Reading.gl.val (element x.eps) = _
  rw [K12SliceFold.element_value, K12SliceFold.element_value,
    K12SettleSingle.weight_upstream, ZMod.val_natCast_of_lt hf]
  ring

set_option maxHeartbeats 100000 in
theorem coins_soundness (g first : Nat) (hg : g ≤ 63)
    (hfirst : first < 2 ^ g) :
    GeneralFormalCircuit.Soundness (F P) (coinsMain g first hg)
      (fun _ _ => True) (fun x o _ => toE o = (Coins.close first x).scalar) := by
  cases g
  all_goals
    circuit_proof_start [coinsMain, K12SettleSingle.circuit]
    have hf : first < P := hfirst.trans (Record.record_pow_lt _ hg)
    have hh := h_holds.2.2
    let native : Coins _ (F P) :=
      ⟨⟨input_weight_c0, input_weight_c1, input_weight_c2⟩,
        ⟨input_eps_c0, input_eps_c1, input_eps_c2⟩, input_gamma⟩
    exact hh.trans (scalar_native first native hf).symm

theorem coins_completeness (g first : Nat) (hg : g ≤ 63) (hfirst : first < 2 ^ g) :
    GeneralFormalCircuit.Completeness (F P) (coinsMain g first hg)
      (fun _ _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [coinsMain, K12SettleSingle.circuit]
  rw [ZMod.val_natCast_of_lt (hfirst.trans (Record.record_pow_lt g hg))]
  exact hfirst

def coins (g first : Nat) (hg : g ≤ 63) (hfirst : first < 2 ^ g) :
    GeneralFormalCircuit (F P) (Coins g) Ext where
  main := coinsMain g first hg
  Spec x o _ := toE o = (Coins.close first x).scalar
  soundness := coins_soundness g first hg hfirst
  completeness := coins_completeness g first hg hfirst

theorem coins_length (g first : Nat) (hg : g ≤ 63) (x : Var (Coins g) (F P)) :
    (coinsMain g first hg x).localLength 0 = 4 * g + 4 := by
  simp only [coinsMain, circuit_norm]
  ring

end FlashVerify.Lane.Prox.K12SettleSchedule
