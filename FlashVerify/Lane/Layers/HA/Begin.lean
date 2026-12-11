import FlashVerify.Round.Psc
import FlashVerify.Lane.Layers.K4Rounds
import Johnson.Desc.Part.MaskedSumTie

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G4 `Begin`, the plain rounds `Plain n`, G5 `EndRound n` (lifted from lane/head c727439)

**Lifted as-is from Head's K11-D** (lane/head c727439, `FlashVerify/Lane/Head/K11HaLocal.lean`,
generic in the sizes, no K11 import), with Head's names kept; only the namespace is HA-1's
(`FlashVerify.Lane.Layers.HA`), so the two copies do not clash at integration:

* **G4 `Begin`**: the first running claim `mu + eps · T`, one `E3.MAdd` (3 cells).
  `begin_tie`: cells that mean `mu`, `eps`, `T` give `addE mu (mulE eps T)` (the claim both
  engines begin with: `MaskedSum.hear` step 2, `Fl.pscBeginAt`).
* **Plain rounds `Plain n`**: `n` rounds of `Round.PscRound 2 1` (weight `plain 3`), chained in one
  circuit (12 cells per round). `plain_soundness`; `plain_tie`: the fold `pscAfter` of `n` plain
  weights, read in the field.
* **G5 `EndRound n`**: the Y round, weight `atZero (n + 1)` (moment cells `1, 0, …, 0`),
  `Round.PscRound n 0`. `endRound_tie`: it is `polyAt ((atZero (n+1)).complete …)` (`Fl.pscEnds`).

HA-1 adds `begin_localLength` and `endRound_tie_ms` (the same Y round in `MaskedSum`'s terms,
through upstream's `complete_read`). None of these touch the ledger, so the MS-1 r2 write-only
rule does not bear on them; the end values' writes are G1 (`LogWrite`, factor β).
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3
open FlashVerify.Round
open OnBytes (E)

/-! ## G4 Begin -/

/-- **G4 Begin**: `c0 = mu + eps · T` (inputs `a = mu`, `s = eps`, `x = T`). -/
def Begin : FormalCircuit (F P) Triple Ext := MAdd

theorem begin_tie {i : Triple (F P)} {o : Ext (F P)} (h : Begin.Spec i o) {mu eps T : E}
    (hm : toE i.a = tw mu) (he : toE i.s = tw eps) (hT : toE i.x = tw T) :
    toE o = tw (OnBytes.addE mu (OnBytes.mulE eps T)) := by
  have h' : toE o = toE i.a + toE i.s * toE i.x := h
  rw [h', hm, he, hT, tw_add, tw_mul]

/-! ## Plain rounds -/

/-- One round's cells: the two sent coefficients and the challenge. -/
structure RndC (F : Type) where
  sent : Vector (Ext F) 2
  r : Ext F
deriving ProvableStruct

/-- The chain's input: the running claim before the first round, the rounds. -/
structure ChainIn (n : ℕ) (F : Type) where
  claim : Ext F
  rs : Vector (RndC F) n
deriving ProvableStruct

/-- The moments of `plain 3` as constant cells. -/
def mom3 : Var (ProvableVector Ext 3) (F P) := #v[⟨2, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩]

/-- A plain round in the field: `roundM 1 [2, 1, 1]`. -/
def roundP (s : List Cb.Gl.E) (c r : Cb.Gl.E) : Cb.Gl.E := roundM 1 [1 + 1, 1, 1] s c r

/-- The rounds in the field, in order. -/
def plainM (rs : List (List Cb.Gl.E × Cb.Gl.E)) (c : Cb.Gl.E) : Cb.Gl.E :=
  rs.foldl (fun c x => roundP x.1 c x.2) c

/-- What round `k`'s cells mean. -/
def rndM (x : RndC (F P)) : List Cb.Gl.E × Cb.Gl.E := (x.sent.toList.map toE, toE x.r)

/-- What the rounds' cells mean. -/
def rndsM {n : ℕ} (v : Vector (RndC (F P)) n) : List (List Cb.Gl.E × Cb.Gl.E) := v.toList.map rndM

/-- The chain's spec. -/
def chainSpec (n : ℕ) (i : ChainIn n (F P)) (o : Ext (F P)) : Prop :=
  toE o = plainM (rndsM i.rs) (toE i.claim)

instance : Inhabited (RndC (Expression (F P))) := ⟨⟨#v[zeroV, zeroV], zeroV⟩⟩

/-- **The plain rounds**: a fold of `PscRound 2 1` over the rounds, from the claim. -/
def plainMain (n : ℕ) [NeZero n] (i : Var (ChainIn n) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  .foldl i.rs i.claim fun c rd => PscRound 2 1 (by norm_num) ⟨c, rd.sent, mom3, rd.r⟩

instance plainElaborated (n : ℕ) [NeZero n] :
    ElaboratedCircuit (F P) (ChainIn n) Ext (plainMain n) := by
  elaborate_circuit

theorem eval_mom3 (env : Environment (F P)) :
    (eval env mom3).toList.map toE = [1 + 1, 1, 1] := by
  rw [mom3, eval_vector]
  simp [circuit_norm, explicit_provable_type]
  refine ⟨?_, ?_⟩ <;> apply Code.Cubic.ext <;> first | rfl | (simp; norm_num) | skip

theorem plainM_take (l : List (List Cb.Gl.E × Cb.Gl.E)) (c : Cb.Gl.E) (i : ℕ) (hi : i < l.length) :
    plainM (l.take (i + 1)) c = roundP (l[i]).1 (plainM (l.take i) c) (l[i]).2 := by
  unfold plainM
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

/-- Three cells from `X` on. -/
def cellAt (X : ℕ) : Var Ext (F P) := ⟨var ⟨X⟩, var ⟨X + 1⟩, var ⟨X + 1 + 1⟩⟩

theorem plain_soundness (n : ℕ) [NeZero n] :
    Soundness (F P) (plainMain n) (fun _ => True) (chainSpec n) := by
  circuit_proof_start [plainMain, PscRound, roundSpec]
  obtain ⟨hc, hrs⟩ := h_input
  subst hrs
  obtain ⟨h0, hs⟩ := h_holds
  have hn := NeZero.pos n
  rw [if_pos hn]
  simp only [show (0 : ℕ) < 3 by norm_num, if_true] at h0 hs
  have hlen : (rndsM (eval env input_var_rs)).length = n := by simp [rndsM]
  have hR : ∀ k (hk : k < n), rndM (ProvableStruct.eval env input_var_rs[k]) =
      (rndsM (eval env input_var_rs))[k]'(by rw [hlen]; exact hk) := by
    intro k hk
    simp only [rndsM, List.getElem_map, Vector.getElem_toList]
    rw [← getElem_eval_vector env input_var_rs k hk, ProvableStruct.eval_eq_eval]
  have hcong : ∀ X Y : ℕ, X = Y → toE (ProvableStruct.eval env (cellAt X)) =
      toE (ProvableStruct.eval env (cellAt Y)) := by
    rintro X Y rfl; rfl
  have key : ∀ k (hk : k < n), toE (ProvableStruct.eval env
      (cellAt (i₀ + k * (3 + 3 * 3) + 3 + (3 - 1) * 3))) =
      plainM ((rndsM (eval env input_var_rs)).take (k + 1))
        (toE ⟨input_claim_c0, input_claim_c1, input_claim_c2⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [hcong _ (i₀ + 3 + (3 - 1) * 3) (by omega)]
      refine Eq.trans h0 ?_
      rw [eval_mom3, plainM_take _ _ 0 (by rw [hlen]; exact hk), List.take_zero, ← hR 0 hk]
      rfl
    | succ k ih =>
      intro hk
      refine Eq.trans (hs k hk) ?_
      rw [eval_mom3, plainM_take _ _ (k + 1) (by rw [hlen]; exact hk), ← hR (k + 1) hk]
      show roundP _ _ _ = _
      rw [← ih (by omega)]
      rfl
  unfold chainSpec
  show toE (ProvableStruct.eval env (cellAt (i₀ + (n - 1) * (3 + 3 * 3) + 3 + 2 * 3))) = _
  rw [hcong _ (i₀ + (n - 1) * (3 + 3 * 3) + 3 + (3 - 1) * 3) (by omega), key (n - 1) (by omega),
    show n - 1 + 1 = n by omega, List.take_of_length_le (by rw [hlen])]

theorem plain_completeness (n : ℕ) [NeZero n] :
    Completeness (F P) (plainMain n) (fun _ => True) := by
  circuit_proof_start [plainMain, PscRound]

/-- **The plain rounds** (`n ≥ 1`): `n` rounds of `PscRound 2 1`, 12 cells each. -/
def Plain (n : ℕ) [NeZero n] : FormalCircuit (F P) (ChainIn n) Ext where
  main := plainMain n
  Spec := chainSpec n
  soundness := plain_soundness n
  completeness := plain_completeness n

/-- **The plain rounds against upstream**: the fold `pscAfter` of `plain 3` weights, read in the
field, is `plainM` of the values read in the field. -/
theorem plain_tie : ∀ (rs : List (List E × E)) (c : E),
    tw (FlashVerify.Lane.Layers.K4.pscAfter (List.replicate rs.length (OnBytes.Psc.Weight.plain 3)) rs c) =
      plainM (rs.map fun x => (x.1.map tw, tw x.2)) (tw c)
  | [], c => rfl
  | (s, r) :: rs, c => by
    rw [List.length_cons, List.replicate_succ, FlashVerify.Lane.Layers.K4.pscAfter, plain_tie rs,
      List.map_cons]
    unfold plainM
    rw [List.foldl_cons]
    congr 1
    rw [round_tie _ (plain_fixedInv 3)]
    rfl

/-! ## G5 EndRound -/

/-- The closing round's input: the claim, the `n` sent coefficients, the challenge beta. -/
structure EndIn (n : ℕ) (F : Type) where
  claim : Ext F
  sent : Vector (Ext F) n
  r : Ext F
deriving ProvableStruct

/-- The moments of `atZero (n + 1)` as constant cells: `1, 0, …, 0`. -/
def momZ (n : ℕ) : Var (ProvableVector Ext (n + 1)) (F P) :=
  Vector.ofFn fun k => if k.val = 0 then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩

def endMain (n : ℕ) (i : Var (EndIn n) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  PscRound n 0 (Nat.zero_le n) ⟨i.claim, i.sent, momZ n, i.r⟩

instance endElaborated (n : ℕ) : ElaboratedCircuit (F P) (EndIn n) Ext (endMain n) := by
  elaborate_circuit

def endSpec (n : ℕ) (i : EndIn n (F P)) (o : Ext (F P)) : Prop :=
  toE o = roundM 0 (1 :: List.replicate n 0) (i.sent.toList.map toE) (toE i.claim) (toE i.r)

theorem eval_momZ (env : Environment (F P)) (n : ℕ) :
    (eval env (momZ n)).toList.map toE = 1 :: List.replicate n 0 := by
  rw [eval_vector]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map, momZ, Vector.getElem_ofFn]
  cases k with
  | zero =>
    simp only [if_true, List.getElem_cons_zero]
    apply Code.Cubic.ext <;> simp [toE, circuit_norm, explicit_provable_type]
  | succ k =>
    simp only [Nat.add_one_ne_zero, if_false, List.getElem_cons_succ, List.getElem_replicate]
    apply Code.Cubic.ext <;> simp [toE, circuit_norm, explicit_provable_type]

theorem end_soundness (n : ℕ) : Soundness (F P) (endMain n) (fun _ => True) (endSpec n) := by
  circuit_proof_start [endMain, PscRound, roundSpec]
  obtain ⟨hc, hs, hr⟩ := h_input
  rw [eval_momZ] at h_holds
  unfold endSpec
  rw [h_holds, ← hs]
  all_goals simp only [hc, hr]

theorem end_completeness (n : ℕ) : Completeness (F P) (endMain n) (fun _ => True) := by
  circuit_proof_start [endMain, PscRound]

/-- **G5 EndRound**: the round in the further variable, weight `atZero (n + 1)` (`3 + 3 (n + 1)`
cells). -/
def EndRound (n : ℕ) : FormalCircuit (F P) (EndIn n) Ext where
  main := endMain n
  Spec := endSpec n
  soundness := end_soundness n
  completeness := end_completeness n

theorem end_tie_spec {n : ℕ} {i : EndIn n (F P)} {o : Ext (F P)} (h : (EndRound n).Spec i o) :
    toE o = roundM 0 (1 :: List.replicate n 0) (i.sent.toList.map toE) (toE i.claim) (toE i.r) := h

/-- **G5 against upstream**: cells meaning the claim, the sent coefficients and beta give
`polyAt ((atZero (n + 1)).complete sent claim) beta`. -/
theorem endRound_tie {n : ℕ} {i : EndIn n (F P)} {o : Ext (F P)} (h : (EndRound n).Spec i o)
    (sent : List E) (claim r : E) (hs : i.sent.toList.map toE = sent.map tw) (hc : toE i.claim = tw claim)
    (hr : toE i.r = tw r) :
    toE o = tw (OnBytes.Psc.polyAt ((OnBytes.Psc.Weight.atZero (n + 1)).complete sent claim) r) := by
  rw [show OnBytes.Psc.Weight.atZero (n + 1) = OnBytes.Psc.Weight.equality OnBytes.zeroE (n + 1) from rfl,
    round_tie _ (equality_fixedInv _ _), end_tie_spec h, hs, hc, hr]
  simp [OnBytes.Psc.Weight.atZero, OnBytes.Psc.Weight.equality, tw_zero, tw_one]

/-! ## Additions (HA-1, lane/layers) -/

theorem begin_localLength (i : Var Triple (F P)) : Begin.localLength i = 3 := by
  simp only [Begin, MAdd, circuit_norm]

open VerifiableInference.Desc.Part.MaskedSum in
/-- **G5 in `MaskedSum`'s terms** (K3, K5): Y is `.point zeroE (n + 1)` (`Call.all`), and its round,
read in the field, is the Psc round (upstream `complete_read` at `Reading.gl`). -/
theorem endRound_tie_ms {n : ℕ} {i : EndIn n (F P)} {o : Ext (F P)} (h : (EndRound n).Spec i o)
    (sent : List E) (claim beta : E) (hl : sent.length = n)
    (hs : i.sent.toList.map toE = sent.map tw) (hc : toE i.claim = tw claim) (hb : toE i.r = tw beta) :
    toE o = tw (valueAt (complete (.point OnBytes.zeroE (n + 1)) sent claim) beta) := by
  rw [endRound_tie h sent claim beta hs hc hb]
  have e := complete_read OnBytes.Model.Reading.gl (.point OnBytes.zeroE (n + 1)) sent claim claim
    (by show sent.length + 1 = n + 1; omega) rfl
  exact (polyAt_congr OnBytes.Model.Reading.gl beta _ _ e).symm

end FlashVerify.Lane.Layers.HA
