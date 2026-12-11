/-
FlashVerify/Merkle/GridRowT.lean: the forest grid with the vertex hash taken through 256-bit digests
(`vhT`), so that the walk guarantee crosses to the typed oracles of the compiled verifier with no
hypothesis on the hash map (docs/merkle-design.md, section 8).

Why. `WalkOK` is existential in the valuation V, and V may hold values of any length off the slots'
paths; the verifier's node hash sees only 256-bit digests (`NodeIs`, 32-byte inputs). Under
`vhT c l r = vh c (digToBytes (bytesToDig l)) (digToBytes (bytesToDig r))` the map `bytesToDig`
carries the hash for ALL inputs (`vhT_hom`), and on 32-byte inputs `vhT` is `vh` (`vhT_eq`), so the
circuit's rows are unchanged: only their channels' guarantee is stated at `vhT`.

The rows, components and ensemble below are those of GridRow.lean and ForestEns.lean (generated
copies, every name with a suffix T), with the walk channel's guarantee at `vhT`; the level row's
value lemma is `levelRel_genT` (any hash). New theorems: `vhT_eq`, `vhT_hom`, `walkGT_zero`,
`soundnessFT`, `runForest_of_forestGTT` (and `runForest_of_nodeLaw`, the corollary without φ).
-/
import FlashVerify.Merkle.ForestEns
import Run.Toy1TieTree
import Run.CodingPage160

namespace FlashVerify.Merkle.GridRowT
open FlashVerify.Merkle FlashVerify.Merkle.GridRow FlashVerify.Bytes Octopus
open FlashVerify.Merkle.Proto hiding eval_lowE eval_placeE lowE lowV placeE
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {p : ℕ} [Fact p.Prime]

/-! ### The vertex hash through digests -/

/-- FlashProve's vertex hash under c, of the two inputs taken as 256-bit digests. -/
def vhT (c l r : ByteArray) : ByteArray :=
  vh c (_root_.Run.digToBytes (_root_.Run.bytesToDig l)) (_root_.Run.digToBytes (_root_.Run.bytesToDig r))

/-- On 32-byte inputs it is the vertex hash. -/
theorem vhT_eq {c l r : ByteArray} (hl : l.size = 32) (hr : r.size = 32) : vhT c l r = vh c l r := by
  unfold vhT; rw [_root_.Run.TieTree.dig_bytes l hl, _root_.Run.TieTree.dig_bytes r hr]

/-- **The hash map.** A node hash that agrees with FlashProve's vertex hash on 32-byte inputs (as the
compiled verifier's does, `NodeIs`) is carried to `vhT` by `bytesToDig` at every input. -/
theorem vhT_hom (node : _root_.Iop.Dig 256 → _root_.Iop.Dig 256 → _root_.Iop.Dig 256) (c : ByteArray)
    (hnode : ∀ l r : ByteArray, l.size = 32 → r.size = 32 →
      node (_root_.Run.bytesToDig l) (_root_.Run.bytesToDig r) = _root_.Run.bytesToDig (vh c l r))
    (x y : ByteArray) :
    _root_.Run.bytesToDig (vhT c x y) = node (_root_.Run.bytesToDig x) (_root_.Run.bytesToDig y) := by
  unfold vhT
  rw [← hnode _ _ (_root_.Run.size_digToBytes _) (_root_.Run.size_digToBytes _),
    _root_.Run.TieTree.bytes_dig, _root_.Run.TieTree.bytes_dig]

/-! ### The level row's values, any hash -/

/-- The parent of a first slot of a place, from its value, its sibling value and the low bit. -/
theorem lone_ofT {H : ByteArray → ByteArray → ByteArray} {pl : ℕ} {v s l r P : Vector (F p) 32} {low : F p}
    (hlow : low = ((pl % 2 : ℕ) : F p))
    (hl : ∀ i : Fin 32, l[i] = v[i] + low * (s[i] - v[i]))
    (hr : ∀ i : Fin 32, r[i] = s[i] + low * (v[i] - s[i]))
    (hv : toBA P = H (toBA l) (toBA r)) :
    toBA P = loneF H pl (toBA v) (toBA s) := by
  rw [hv]
  unfold loneF
  by_cases h2 : pl % 2 = 0
  · rw [if_pos h2]
    rw [h2, Nat.cast_zero] at hlow
    congr 1
    · exact congrArg toBA (vec_ext fun i => by rw [hl i, hlow]; ring)
    · exact congrArg toBA (vec_ext fun i => by rw [hr i, hlow]; ring)
  · rw [if_neg h2]
    rw [show pl % 2 = 1 by omega, Nat.cast_one] at hlow
    congr 1
    · exact congrArg toBA (vec_ext fun i => by rw [hl i, hlow]; ring)
    · exact congrArg toBA (vec_ext fun i => by rw [hr i, hlow]; ring)

/-- **The level row on values, any N.** With the places `pl k = ys k / 2^t` below 2^a < p, the
evaluated constraints of the row give `LevelRel`. -/
theorem levelRel_genT {N a t : ℕ} (hp : 2 ^ a < p) {H : ByteArray → ByteArray → ByteArray} {ys : Fin N → ℕ}
    (hpl : ∀ k, ys k / 2 ^ t < 2 ^ a)
    {v P s l r : Fin N → Vector (F p) 32} {e i : Fin N → F p} {sel n : Fin N → Fin N → F p}
    (hd1 : ∀ k : Fin N, 0 < k.val →
      (((ys k / 2 ^ t : ℕ) : F p) - ((ys (prev k) / 2 ^ t : ℕ) : F p)) * i k = 1 - e k)
    (hd2 : ∀ k : Fin N, 0 < k.val →
      (((ys k / 2 ^ t : ℕ) : F p) - ((ys (prev k) / 2 ^ t : ℕ) : F p)) * e k = 0)
    (hcp : ∀ k : Fin N, 0 < k.val → ∀ q : Fin 32, e k * ((P k)[q] - (P (prev k))[q]) = 0)
    (he0 : ∀ k : Fin N, k.val = 0 → e k = 0)
    (hsb : ∀ k j, sel k j * (sel k j - 1) = 0)
    (hsp : ∀ k j, sel k j * (((ys j / 2 ^ t : ℕ) : F p) - ((sibOf (ys k / 2 ^ t) : ℕ) : F p)) = 0)
    (hsv : ∀ k j (q : Fin 32), sel k j * ((s k)[q] - (v j)[q]) = 0)
    (hn : ∀ k j, (((ys j / 2 ^ t : ℕ) : F p) - ((sibOf (ys k / 2 ^ t) : ℕ) : F p)) * n k j =
      1 - ∑ j', sel k j')
    (hl : ∀ k (q : Fin 32), (l k)[q] = (v k)[q] + ((ys k / 2 ^ t % 2 : ℕ) : F p) * ((s k)[q] - (v k)[q]))
    (hr : ∀ k (q : Fin 32), (r k)[q] = (s k)[q] + ((ys k / 2 ^ t % 2 : ℕ) : F p) * ((v k)[q] - (s k)[q]))
    (hv : ∀ k, 1 - e k = 1 → toBA (P k) = H (toBA (l k)) (toBA (r k))) :
    LevelRel H t ys (fun k => toBA (v k)) (fun k => toBA (P k)) := by
  have hsib : ∀ k, sibOf (ys k / 2 ^ t) < p := fun k => by
    have h1 := hpl k
    generalize ys k / 2 ^ t = x at h1 ⊢
    have h2 : sibOf x ≤ x + 1 := by unfold sibOf; split <;> omega
    omega
  have hplp : ∀ k, ys k / 2 ^ t < p := fun k => lt_trans (hpl k) hp
  refine ⟨fun j k hjk heq => ?_, fun k hrep => ?_⟩
  · have hk : 0 < k.val := by omega
    have hj : prev k = j := Fin.ext (by simp [prev]; omega)
    have h1 := hd1 k hk
    rw [hj, heq, sub_self, zero_mul, eq_comm, sub_eq_zero] at h1
    refine congrArg toBA (vec_ext fun q => ?_)
    have := hcp k hk q
    rw [← h1, one_mul, sub_eq_zero, hj] at this
    exact this
  · -- a first slot: no copy, the vertex pull is active
    have he : e k = 0 := by
      by_cases hk : k.val = 0
      · exact he0 k hk
      · have hne : ys (prev k) / 2 ^ t ≠ ys k / 2 ^ t :=
          hrep (prev k) (by simp [prev]; omega)
        rcases mul_eq_zero.1 (hd2 k (by omega)) with h | h
        · exact absurd ((castN_inj (hplp k) (hplp _)).1 (sub_eq_zero.1 h)).symm hne
        · exact h
    have hP := lone_ofT rfl (hl k) (hr k) (hv k (by rw [he, sub_zero]))
    refine ⟨toBA (s k), ?_, hP⟩
    by_cases hs : ∃ j, sel k j = 1
    · obtain ⟨j, hj⟩ := hs
      left
      refine ⟨j, ?_, congrArg toBA (vec_ext fun q => ?_)⟩
      · have := hsp k j
        rw [hj, one_mul, sub_eq_zero] at this
        exact (castN_inj (hplp j) (hsib k)).1 this
      · have := hsv k j q
        rw [hj, one_mul, sub_eq_zero] at this
        exact this
    · right
      have h0 : ∀ j, sel k j = 0 := fun j =>
        (bool_of (hsb k j)).resolve_right fun h => hs ⟨j, h⟩
      intro j hj
      have := hn k j
      rw [Finset.sum_eq_zero (fun j' _ => h0 j'), sub_zero, hj, sub_self, zero_mul] at this
      exact zero_ne_one this


variable [p_large_enough : Fact (p > 2^16 + 2^8)] {N a T : ℕ}

/-! ### The walk channel at `vhT`, and the rows -/

/-- **The walk channel's guarantee at level t** (any N, a): the positions are bits and sorted, and
`WalkOK` holds for FlashProve's vertex hash under `cfg`. -/
def WalkGNT (t : ℕ) (m : WMsgN N a (F p)) : Prop :=
  (∀ k : Fin N, BitsN m.b[k]) ∧ Monotone (fun k : Fin N => posN m.b[k]) ∧
    WalkOK (vhT (toBA m.cfg)) a t (fun k => posN m.b[k]) (fun k => toBA m.lf[k])
      (fun k => toBA m.v[k])

def walkChannelNT (N a t : ℕ) : Channel (F p) (WMsgN N a) where
  name := "walkT" ++ toString t
  Guarantees m _ := WalkGNT t m

omit p_large_enough in
/-- At level 0 the walk guarantee does not see the hash. -/
theorem walkGT_zero {m : WMsgN N a (F p)} (h : WalkGN 0 m) : WalkGNT 0 m := by
  obtain ⟨hb, hm, V, -, hlf, hv⟩ := h
  exact ⟨hb, hm, V, fun s hs => absurd hs (Nat.not_lt_zero s), hlf, hv⟩




section
variable [NeZero N]

omit p_large_enough [NeZero N] in
/-- **The level row on values, any N.** The pulled guarantee at level t and every slot's step give
the pushed guarantee at level t + 1. -/
theorem rowSoundT {t : ℕ} (ht : t < a) (hp : 2 ^ a < p) (x : LRowN N a (F p))
    (hw : WalkGNT t x.w) (hs : ∀ k, StepOK t (stepIn x k)) :
    WalkGNT (t + 1) (⟨x.w.cfg, x.w.b, x.w.lf, x.P⟩ : WMsgN N a (F p)) := by
  obtain ⟨hb, hm, hwk⟩ := hw
  refine ⟨hb, hm, walkOK_succ _ _ ht hm hwk ?_⟩
  have hpl : ∀ k : Fin N, posN x.w.b[k] / 2 ^ t < 2 ^ a := fun k =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (posN_lt (hb k))
  have hplace : ∀ k : Fin N, plF x.w.b[k] (a - t) t = ((posN x.w.b[k] / 2 ^ t : ℕ) : F p) :=
    fun k => by rw [plF_eq (hb k), plN_sub (hb k) t ht.le]
  have hlow : ∀ k : Fin N, lowV t x.w.b[k] = ((posN x.w.b[k] / 2 ^ t % 2 : ℕ) : F p) := fun k => by
    unfold lowV; rw [dif_pos ht, low_eq (hb k) ht]; exact bit_cast (by simpa using hb k ⟨t, ht⟩)
  have hsibV : ∀ k : Fin N, sibV t x.w.b[k] = ((sibOf (posN x.w.b[k] / 2 ^ t) : ℕ) : F p) :=
    fun k => by unfold sibV; rw [hplace, hlow, sib_cast]
  have hS : ∀ k : Fin N, StepOK t (stepIn x k) := hs
  refine levelRel_genT (s := fun k => x.s[k]) (l := fun k => x.l[k]) (r := fun k => x.r[k])
    (e := fun k => x.e[k]) (i := fun k => x.i[k]) (sel := fun k j => x.sel[k][j])
    (n := fun k j => x.n[k][j]) hp hpl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨-, h1, -⟩ := hS k
    have hk0 : ¬ k.val = 0 := by omega
    simp only [stepIn, hk0, if_false, sub_zero, one_mul] at h1
    rw [hplace, hplace] at h1
    exact sub_eq_zero.1 h1
  · intro k hk
    obtain ⟨-, -, h2, -⟩ := hS k
    have hk0 : ¬ k.val = 0 := by omega
    simp only [stepIn, hk0, if_false, sub_zero, one_mul] at h2
    rw [hplace, hplace] at h2
    exact h2
  · intro k _ q
    exact (hS k).2.2.2.1 q
  · intro k hk
    have h0 := (hS k).1
    simp only [stepIn, hk, if_true, one_mul] at h0
    exact h0
  · intro k j
    exact (hS k).2.2.2.2.1 j
  · intro k j
    have h := (hS k).2.2.2.2.2.1 j
    simp only [stepIn] at h
    rw [hplace, hsibV] at h
    exact h
  · intro k j q
    have h := (hS k).2.2.2.2.2.2.2.1 (finProdFinEquiv (j, q))
    simp only [stepIn, jq, Equiv.symm_apply_apply] at h
    exact h
  · intro k j
    have h := (hS k).2.2.2.2.2.2.1 j
    simp only [stepIn] at h
    rw [hplace, hsibV] at h
    exact sub_eq_zero.1 h
  · intro k q
    have h := (hS k).2.2.2.2.2.2.2.2.1 q
    simp only [stepIn] at h
    rw [hlow] at h
    exact sub_eq_zero.1 h
  · intro k q
    have h := (hS k).2.2.2.2.2.2.2.2.2.1 q
    simp only [stepIn] at h
    rw [hlow] at h
    exact sub_eq_zero.1 h
  · intro k hk
    rw [vhT_eq (size_toBA _) (size_toBA _)]
    exact ((hS k).2.2.2.2.2.2.2.2.2.2 hk).2.2.2.2


def rowMainNT (t : ℕ) (r : Var (LRowN N a) (F p)) : Circuit (F p) Unit := do
  (walkChannelNT N a t).pull r.w
  Circuit.forEach (Vector.finRange N) fun k => step t (stepIn r k)
  (walkChannelNT N a (t + 1)).push ⟨r.w.cfg, r.w.b, r.w.lf, r.P⟩

instance rowElaboratedNT (t : ℕ) : ElaboratedCircuit (F p) (LRowN N a) unit (rowMainNT t) := by
  elaborate_circuit

/-- **The level row, any N and a.** It pulls `walk t`, runs each slot's step (with the vertex
hashes), and pushes `walk (t + 1)`. Sound for any witness. -/
def rowNT (t : ℕ) (ht : t < a) (hp : 2 ^ a < p) : GeneralFormalCircuit (F p) (LRowN N a) unit where
  name := "levelT" ++ toString t
  main := rowMainNT t
  elaborated := rowElaboratedNT t
  ProverAssumptions x _ _ := WalkGNT t x.w ∧ ∀ k, StepOK t (stepIn x k)
  Spec _ _ _ := True
  channelsWithRequirements := [(walkChannelNT N a (t + 1)).toRaw]
  soundness := by
    circuit_proof_start [rowMainNT, step, walkChannelNT]
    obtain ⟨⟨hc, hb, hlf, hv⟩, hP, hs, hl, hr, he, hi, hsel, hn⟩ := h_input
    subst hc hb hlf hv hP hs hl hr he hi hsel hn
    obtain ⟨hW, hS⟩ := h_holds
    have h2 := rowSoundT (x := ProvableStruct.eval env
      (⟨⟨input_var_w_cfg, input_var_w_b, input_var_w_lf, input_var_w_v⟩, input_var_P, input_var_s,
        input_var_l, input_var_r, input_var_e, input_var_i, input_var_sel, input_var_n⟩ :
        Var (LRowN N a) (F p))) ht hp (by simpa [circuit_norm] using hW)
      (fun k => by rw [← eval_stepIn]; simpa only [Fin.eta] using hS k)
    simpa [circuit_norm] using h2
  completeness := by
    circuit_proof_start [rowMainNT, step, walkChannelNT]
    obtain ⟨⟨hc, hb, hlf, hv⟩, hP, hs, hl, hr, he, hi, hsel, hn⟩ := h_input
    subst hc hb hlf hv hP hs hl hr he hi hsel hn
    obtain ⟨hW, hS⟩ := h_assumptions
    refine ⟨hW, fun k => ?_⟩
    rw [Fin.eta, eval_stepIn]
    simpa [circuit_norm] using hS k


def slotMainNT (r : Var (SRowN N a) (F p)) : Circuit (F p) Unit := do
  Circuit.forEach (Vector.ofFn fun y : Fin (N * a) =>
    r.b[(jqm a y).1][(jqm a y).2] * (r.b[(jqm a y).1][(jqm a y).2] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * a) =>
    r.c[(jqm a y).1][(jqm a y).2] * (r.c[(jqm a y).1][(jqm a y).2] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin N => if k.val = 0 then 0 else
    placeE 0 r.b[k] - placeE 0 r.b[prev k] - placeE 0 r.c[k]) assertZero
  Circuit.forEach (Vector.ofFn fun k : Fin N => if k.val = 0 then 0 else
    (placeE 0 r.b[k] - placeE 0 r.b[prev k]) * r.i[k] - (1 - r.e[k])) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * 32) => if (jqm 32 y).1.val = 0 then 0 else
    r.e[(jqm 32 y).1] * (r.lf[(jqm 32 y).1][(jqm 32 y).2] - r.lf[prev (jqm 32 y).1][(jqm 32 y).2]))
    assertZero
  (walkChannelNT N a 0).push ⟨r.cfg, r.b, r.lf, r.lf⟩

instance slotElaboratedNT : ElaboratedCircuit (F p) (SRowN N a) unit slotMainNT := by
  elaborate_circuit


/-- **The slot row, any N and a.** Sound for any witness: its push carries `WalkGNT 0`. -/
def slotNT (hp : 2 ^ (a + 1) < p) : GeneralFormalCircuit (F p) (SRowN N a) unit where
  name := "slotNT"
  main := slotMainNT
  elaborated := slotElaboratedNT
  ProverAssumptions r _ _ := SlotOKN r
  Spec _ _ _ := True
  channelsWithRequirements := [(walkChannelNT N a 0).toRaw]
  soundness := by
    circuit_proof_start [slotMainNT, walkChannelNT]
    obtain ⟨hcfg, hb, hlf, hc, he, hi⟩ := h_input
    subst hcfg hb hlf hc he hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := h_holds
    have eV : ∀ {m : ℕ} (x : ProvableVector (fields m) N (Expression (F p))) (j : ℕ) (hj : j < N),
        (eval env x)[j] = x[j].map (Expression.eval env) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine walkGT_zero (slotSound hp ⟨input_var_cfg.map (Expression.eval env), eval env input_var_b,
      eval env input_var_lf, eval env input_var_c, input_var_e.map (Expression.eval env),
      input_var_i.map (Expression.eval env)⟩ ⟨fun y => by simpa [eV] using h1 y, fun y => by simpa [eV] using h2 y,
      fun k hk => ?_, fun k hk => ?_, fun k hk q => ?_⟩)
    · have := h3 k
      simp only [show ¬ k.val = 0 by omega, circuit_norm, eval_placeE] at this
      simpa [eV] using this
    · have := h4 k
      simp only [show ¬ k.val = 0 by omega, circuit_norm, eval_placeE] at this
      simpa [eV] using this
    · have := h5 (finProdFinEquiv (k, q))
      simp only [jqm, Equiv.symm_apply_apply, Fin.eta, show ¬ k.val = 0 by omega, 
        circuit_norm] at this
      simpa [eV] using this
  completeness := by
    circuit_proof_start [slotMainNT, walkChannelNT]
    obtain ⟨hcfg, hb, hlf, hc, he, hi⟩ := h_input
    subst hcfg hb hlf hc he hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := h_assumptions
    have eV : ∀ {m : ℕ} (x : ProvableVector (fields m) N (Expression (F p))) (j : ℕ) (hj : j < N),
        (eval env.toEnvironment x)[j] = x[j].map (Expression.eval env.toEnvironment) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine ⟨fun y => by simpa [eV] using h1 y, fun y => by simpa [eV] using h2 y,
      fun k => ?_, fun k => ?_, fun y => ?_⟩
    · by_cases hk : k.val = 0
      · simp [hk, circuit_norm]
      · have := h3 k (by omega)
        simp only [hk, circuit_norm, eval_placeE]
        simpa [eV] using this
    · by_cases hk : k.val = 0
      · simp [hk, circuit_norm]
      · have := h4 k (by omega)
        simp only [hk, circuit_norm, eval_placeE]
        simpa [eV] using this
    · by_cases hk : (jqm 32 y).1.val = 0
      · simp [Fin.eta, hk, circuit_norm]
      · have := h5 (jqm 32 y).1 (by omega) (jqm 32 y).2
        simp only [Fin.eta, hk, circuit_norm]
        simpa [eV] using this


end

/-! ### The forest root row -/

/-- A forest opening's public result: configuration digest, positions as bits, leaf digests, and
the T trees' roots. -/
structure OMsgFT (N a T : ℕ) (F : Type) where
  cfg : Vector F 32
  b : ProvableVector (fields a) N F
  lf : ProvableVector (fields 32) N F
  R : ProvableVector (fields 32) T F
deriving ProvableStruct

/-- The root of tree x (as bytes; empty past the last tree). -/
def rootOfT (m : OMsgFT N a T (F p)) (x : ℕ) : ByteArray :=
  if h : x < T then toBA m.R[x] else ByteArray.empty

/-- **The forest open channel's guarantee**: positions are sorted bits, each slot lies in one of the
T trees, and the walk guarantee at level d holds with each slot's top value its tree's root. -/
def ForestGT (d : ℕ) (m : OMsgFT N a T (F p)) : Prop :=
  (∀ k : Fin N, BitsN m.b[k]) ∧ Monotone (fun k : Fin N => posN m.b[k]) ∧
    (∀ k : Fin N, posN m.b[k] / 2 ^ d < T) ∧
    WalkOK (vhT (toBA m.cfg)) a d (fun k => posN m.b[k]) (fun k => toBA m.lf[k])
      (fun k => rootOfT m (posN m.b[k] / 2 ^ d))

def openChannelFT (N a T d : ℕ) : Channel (F p) (OMsgFT N a T) where
  name := "openT"
  Guarantees m _ := ForestGT d m

/-- The forest root row's cellsT: the opening, the slots' top values, the tree selectors. -/
structure FRowT (N a T : ℕ) (F : Type) where
  m : OMsgFT N a T F
  v : ProvableVector (fields 32) N F
  sel : ProvableVector (fields T) N F
deriving ProvableStruct

def frootMainT (d : ℕ) (r : Var (FRowT N a T) (F p)) : Circuit (F p) Unit := do
  (walkChannelNT N a d).pull ⟨r.m.cfg, r.m.b, r.m.lf, r.v⟩
  Circuit.forEach (Vector.ofFn fun k : Fin N =>
    exprSumL (List.ofFn fun t : Fin T => r.sel[k][t]) - 1) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * T) =>
    r.sel[(jqm T y).1][(jqm T y).2] * (r.sel[(jqm T y).1][(jqm T y).2] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun y : Fin (N * T) =>
    r.sel[(jqm T y).1][(jqm T y).2] *
      (placeE d r.m.b[(jqm T y).1] - Expression.const (((jqm T y).2.val : ℕ) : F p))) assertZero
  Circuit.forEach (Vector.ofFn fun z : Fin (N * T * 32) =>
    r.sel[(jqm T (jqm (N := N * T) 32 z).1).1][(jqm T (jqm (N := N * T) 32 z).1).2] *
      (r.v[(jqm T (jqm (N := N * T) 32 z).1).1][(jqm (N := N * T) 32 z).2] -
        r.m.R[(jqm T (jqm (N := N * T) 32 z).1).2][(jqm (N := N * T) 32 z).2])) assertZero
  (openChannelFT N a T d).push r.m

instance frootElaboratedT (d : ℕ) : ElaboratedCircuit (F p) (FRowT N a T) unit (frootMainT d) := by
  elaborate_circuit

/-- What the forest root row's constraints say, on values. -/
def FRootOKT (d : ℕ) (x : FRowT N a T (F p)) : Prop :=
  (∀ k : Fin N, ∑ t : Fin T, x.sel[k][t] - 1 = 0) ∧
  (∀ y : Fin (N * T), x.sel[(jqm T y).1][(jqm T y).2] * (x.sel[(jqm T y).1][(jqm T y).2] - 1) = 0) ∧
  (∀ y : Fin (N * T), x.sel[(jqm T y).1][(jqm T y).2] *
    (plF x.m.b[(jqm T y).1] (a - d) d - (((jqm T y).2.val : ℕ) : F p)) = 0) ∧
  ∀ z : Fin (N * T * 32),
    x.sel[(jqm T (jqm (N := N * T) 32 z).1).1][(jqm T (jqm (N := N * T) 32 z).1).2] *
      (x.v[(jqm T (jqm (N := N * T) 32 z).1).1][(jqm (N := N * T) 32 z).2] -
        x.m.R[(jqm T (jqm (N := N * T) 32 z).1).2][(jqm (N := N * T) 32 z).2]) = 0

omit [Fact p.Prime] p_large_enough in
theorem rootOf_eqT {m : OMsgFT N a T (F p)} {x : ℕ} (t : Fin T) (h : x = t.val) :
    rootOfT m x = toBA m.R[t] := by
  subst h; simp [rootOfT]

omit p_large_enough in
/-- **The forest root row on values.** The pulled guarantee at level d and the constraints give
`ForestGT`. -/
theorem frootSoundT {d : ℕ} (hd : d ≤ a) (hp : 2 ^ a < p) (hT : T < p) (x : FRowT N a T (F p))
    (hw : WalkGNT d (⟨x.m.cfg, x.m.b, x.m.lf, x.v⟩ : WMsgN N a (F p))) (h : FRootOKT d x) :
    ForestGT d x.m := by
  obtain ⟨hb, hm, hwk⟩ := hw
  obtain ⟨h1, h2, h3, h4⟩ := h
  have one : ∀ k : Fin N, ∃ t : Fin T, posN x.m.b[k] / 2 ^ d = t.val ∧ x.v[k] = x.m.R[t] := by
    intro k
    have hs : ∃ t : Fin T, x.sel[k][t] = 1 := by
      by_contra hne
      push Not at hne
      have h0 : ∀ t : Fin T, x.sel[k][t] = 0 := fun t => by
        have := h2 (finProdFinEquiv (k, t))
        simp only [jqm, Equiv.symm_apply_apply] at this
        exact (bool_of this).resolve_right (hne t)
      have := h1 k
      rw [Finset.sum_eq_zero (fun t _ => h0 t), zero_sub, neg_eq_zero] at this
      exact one_ne_zero this
    obtain ⟨t, ht⟩ := hs
    refine ⟨t, ?_, ?_⟩
    · have := h3 (finProdFinEquiv (k, t))
      simp only [jqm, Equiv.symm_apply_apply] at this
      rw [ht, one_mul, sub_eq_zero, plF_eq (hb k), plN_sub (hb k) d hd] at this
      have l1 : posN x.m.b[k] / 2 ^ d < p :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (posN_lt (hb k)) hp)
      exact (castN_inj l1 (lt_trans t.isLt hT)).1 this
    · refine vec_ext fun c => ?_
      have := h4 (finProdFinEquiv (finProdFinEquiv (k, t), c))
      simp only [jqm, Equiv.symm_apply_apply] at this
      rw [ht, one_mul, sub_eq_zero] at this
      exact this
  have hlt : ∀ k : Fin N, posN x.m.b[k] / 2 ^ d < T := fun k => by
    obtain ⟨t, e, -⟩ := one k; rw [e]; exact t.isLt
  refine ⟨hb, hm, hlt, ?_⟩
  have hv : (fun k : Fin N => toBA x.v[k]) = fun k => rootOfT x.m (posN x.m.b[k] / 2 ^ d) := by
    funext k
    obtain ⟨t, e, ev⟩ := one k
    rw [rootOf_eqT t e, ← ev]
  rw [← hv]
  exact hwk

/-- **The forest root row.** It pulls `walk d`, checks each slot's top value against its tree's
root, and pushes `openF`. Sound for any witness. -/
def frootT (d : ℕ) (hd : d ≤ a) (hp : 2 ^ a < p) (hT : T < p) :
    GeneralFormalCircuit (F p) (FRowT N a T) unit where
  name := "rootT"
  main := frootMainT d
  elaborated := frootElaboratedT d
  ProverAssumptions x _ _ := WalkGNT d (⟨x.m.cfg, x.m.b, x.m.lf, x.v⟩ : WMsgN N a (F p)) ∧
    FRootOKT d x
  Spec _ _ _ := True
  channelsWithRequirements := [(openChannelFT N a T d).toRaw]
  soundness := by
    circuit_proof_start [frootMainT, walkChannelNT, openChannelFT]
    obtain ⟨⟨hc, hb, hl, hR⟩, hv, hs⟩ := h_input
    subst hc hb hl hR hv hs
    obtain ⟨hW, h1, h2, h3, h4⟩ := h_holds
    have eV : ∀ {m n : ℕ} (x : ProvableVector (fields m) n (Expression (F p))) (j : ℕ) (hj : j < n),
        (eval env x)[j] = x[j].map (Expression.eval env) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine frootSoundT hd hp hT ⟨⟨input_var_m_cfg.map (Expression.eval env), eval env input_var_m_b,
      eval env input_var_m_lf, eval env input_var_m_R⟩, eval env input_var_v,
      eval env input_var_sel⟩ hW ⟨fun k => ?_, fun y => ?_, fun y => ?_,
      fun z => ?_⟩
    · have := h1 k
      simp only [eval_exprSumL, List.map_ofFn, List.sum_ofFn] at this
      simpa [eV] using this
    · simpa [eV] using h2 y
    · have := h3 y
      simp only [eval_placeE] at this
      simpa [eV, circuit_norm] using this
    · simpa [eV] using h4 z
  completeness := by
    circuit_proof_start [frootMainT, walkChannelNT, openChannelFT]
    obtain ⟨⟨hc, hb, hl, hR⟩, hv, hs⟩ := h_input
    subst hc hb hl hR hv hs
    obtain ⟨hW, h1, h2, h3, h4⟩ := h_assumptions
    have eV : ∀ {m n : ℕ} (x : ProvableVector (fields m) n (Expression (F p))) (j : ℕ) (hj : j < n),
        (eval env.toEnvironment x)[j] = x[j].map (Expression.eval env.toEnvironment) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine ⟨hW, fun k => ?_, fun y => ?_, fun y => ?_, fun z => ?_⟩
    · simp only [eval_exprSumL, List.map_ofFn, List.sum_ofFn]
      simpa [eV] using h1 k
    · simpa [eV] using h2 y
    · simp only [eval_placeE]
      simpa [eV, circuit_norm] using h3 y
    · simpa [eV] using h4 z

omit p_large_enough in
/-- **A forest opening against the pure forest walk.** Under `ForestGT` (what `soundness` gives), let
idx be the opened leaves' numbers (strictly increasing, exactly the slots' positions) and leafD
their digests, each the slot's public leaf digest. Then the body of FlashProve's `runForest`
(`forestBody`), at FlashProve's vertex hash under cfg and with the public roots, says yes with some
`need d idx` sibling digests. -/
theorem forestBody_of_forestGT {d : ℕ} (hd : d ≤ a) {m : OMsgFT N a T (F p)} (hG : ForestGT d m)
    (idx : List ℕ) (hidx : idx.Pairwise (· < ·)) (hmem : ∀ x, x ∈ idx ↔ ∃ k : Fin N, posN m.b[k] = x)
    (leafD : List ByteArray) (hlen : leafD.length = idx.length)
    (hleaf : ∀ (n : ℕ) (hn : n < idx.length) (k : Fin N), posN m.b[k] = idx[n] →
      leafD[n]'(hlen ▸ hn) = toBA m.lf[k]) :
    ∃ s : List ByteArray, s.length = need d idx ∧
      forestBody (vhT (toBA m.cfg)) d idx leafD (rootOfT m) s = true :=
  forestBody_of_walkOK _ hd hG.2.1 hG.2.2.2 (rootOfT m) (fun _ => rfl) idx hidx hmem leafD hlen hleaf

/-! ### Components -/

/-- A message's cellsT as witness cellsT. -/
def cellsT {m : ℕ} (v : Vector (Expression (F p)) m) : Vector (Cell (F p)) m := v.map Slice.cell
def cellsVT {m n : ℕ} (v : ProvableVector (fields m) n (Expression (F p))) :
    ProvableVector (fields m) n (Cell (F p)) := v.map cellsT
def zeroVT (m n : ℕ) : ProvableVector (fields m) n (Cell (F p)) :=
  Vector.replicate n (Vector.replicate m (0 : Cell (F p)))
def zeroET (n : ℕ) : Vector (Cell (F p)) n := Vector.replicate n (0 : Cell (F p))

/-- The forest root row, one per pulled forest opening. Its top values and selectors are not
generated yet (zeros). -/
def frootCompT (d : ℕ) (hd : d ≤ a) (hp : 2 ^ a < p) (hT : T < p) : Component (F p) where
  circuit := frootT (N := N) d hd hp hT
  generation := .demand {
    trigger := .pull
    channel := openChannelFT N a T d
    input msg := pure ⟨⟨cellsT msg.cfg, cellsVT msg.b, cellsVT msg.lf, cellsVT msg.R⟩, zeroVT 32 N,
      zeroVT T N⟩
  }

variable [NeZero N]

/-- A level row; only the message's cellsT are filled (witness generation not done). -/
def levelCompNT (t : ℕ) (ht : t < a) (hp : 2 ^ a < p) : Component (F p) where
  circuit := rowNT (N := N) t ht hp
  generation := .demand {
    trigger := .pull
    channel := walkChannelNT N a (t + 1)
    input msg := pure ⟨⟨cellsT msg.cfg, cellsVT msg.b, cellsVT msg.lf, zeroVT 32 N⟩, cellsVT msg.v,
      zeroVT 32 N, zeroVT 32 N, zeroVT 32 N, zeroET N, zeroET N, zeroVT N N, zeroVT N N⟩
  }

/-- The slot row; the difference bits and flags are not generated (zeros). -/
def slotCompNT (hp : 2 ^ (a + 1) < p) : Component (F p) where
  circuit := slotNT (N := N) (a := a) hp
  generation := .demand {
    trigger := .pull
    channel := walkChannelNT N a 0
    input msg := pure ⟨cellsT msg.cfg, cellsVT msg.b, cellsVT msg.lf, zeroVT a N, zeroET N, zeroET N⟩
  }

/-! ### The verifier and the ensemble -/

def verifierFT (d : ℕ) : Verifier.Program (F p) (OMsgFT N a T) where
  main input := Verifier.pull (openChannelFT N a T d) input
  Spec input _ := ForestGT d input
  soundness data h := by
    simp only [circuit_norm, openChannelFT] at h ⊢
    exact h

omit [Fact p.Prime] p_large_enough in
theorem pow_lt_ofT {a : ℕ} (hp : 2 ^ (a + 1) < p) : 2 ^ a < p :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hp

/-- The tables, pullers before pushers. -/
def tablesFT (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) : List (Component (F p)) :=
  frootCompT (N := N) d hd (pow_lt_ofT hp) hT ::
    (List.ofFn fun i : Fin d => levelCompNT (N := N) (d - 1 - i) (by omega) (pow_lt_ofT hp)) ++
    [slotCompNT (N := N) hp, Slice.vertexComponent, bytes.component, byteXor.component]

/-- The channels, in rank order. -/
def channelsFT (d : ℕ) : List (RawChannel (F p)) :=
  (openChannelFT N a T d).toRaw ::
    (List.ofFn fun i : Fin (d + 1) => (walkChannelNT (p := p) N a (d - i)).toRaw) ++
    [Slice.vertexChannel.toRaw, bytes.channel.toRaw, byteXor.channel.toRaw]

/-! ### The tables' channels and names -/

section
variable {d : ℕ} {hd : d ≤ a} {hp : 2 ^ (a + 1) < p} {hT : T < p}

omit [NeZero N] p_large_enough in
theorem froot_guarT (hp' : 2 ^ a < p) :
    (frootCompT (p := p) (N := N) (T := T) d hd hp' hT).circuit.channelsWithGuarantees =
      [(walkChannelNT N a d).toRaw] := by
  simp [frootCompT, frootT, frootElaboratedT, circuit_norm]
  rfl

omit [NeZero N] p_large_enough in
theorem froot_reqT (hp' : 2 ^ a < p) :
    (frootCompT (p := p) (N := N) (T := T) d hd hp' hT).circuit.channelsWithRequirements =
      [(openChannelFT N a T d).toRaw] := rfl

omit p_large_enough in
theorem level_guarT (t : ℕ) (ht : t < a) (hp' : 2 ^ a < p) :
    (levelCompNT (p := p) (N := N) t ht hp').circuit.channelsWithGuarantees =
      (walkChannelNT N a t).toRaw :: List.ofFn fun _ : Fin N => Slice.vertexChannel.toRaw := by
  simp only [levelCompNT, rowNT, rowElaboratedNT, circuit_norm]
  rfl

omit p_large_enough in
theorem level_reqT (t : ℕ) (ht : t < a) (hp' : 2 ^ a < p) :
    (levelCompNT (p := p) (N := N) t ht hp').circuit.channelsWithRequirements =
      [(walkChannelNT N a (t + 1)).toRaw] := rfl

omit p_large_enough [NeZero N] in
theorem slot_guarNT : (slotCompNT (p := p) (N := N) (a := a) hp).circuit.channelsWithGuarantees = [] := by
  simp [slotCompNT, slotNT, slotElaboratedNT, circuit_norm]
  rfl

omit p_large_enough [NeZero N] in
theorem slot_reqNT : (slotCompNT (p := p) (N := N) (a := a) hp).circuit.channelsWithRequirements =
    [(walkChannelNT N a 0).toRaw] := rfl

theorem length_tablesFT : (tablesFT (p := p) (N := N) (T := T) d hd hp hT).length = d + 5 := by
  simp [tablesFT]

theorem get_frootT (h : 0 < (tablesFT (p := p) (N := N) (T := T) d hd hp hT).length) :
    (tablesFT (p := p) (N := N) (T := T) d hd hp hT)[0] = frootCompT (N := N) d hd (pow_lt_ofT hp) hT := rfl

theorem get_levelT (j : ℕ) (hj : j < d)
    (h : j + 1 < (tablesFT (p := p) (N := N) (T := T) d hd hp hT).length) :
    (tablesFT (p := p) (N := N) (T := T) d hd hp hT)[j + 1] =
      levelCompNT (N := N) (d - 1 - j) (by omega) (pow_lt_ofT hp) := by
  simp only [tablesFT]
  rw [List.getElem_append_left (by simpa using hj), List.getElem_cons_succ, List.getElem_ofFn]

theorem get_restT (k : ℕ) (hk : k < 4)
    (h : d + 1 + k < (tablesFT (p := p) (N := N) (T := T) d hd hp hT).length) :
    (tablesFT (p := p) (N := N) (T := T) d hd hp hT)[d + 1 + k] =
      [slotCompNT (N := N) hp, Slice.vertexComponent, bytes.component, byteXor.component][k] := by
  simp only [tablesFT]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_cons, List.length_ofFn]
  congr 1
  omega

end

section
variable {d : ℕ}

omit [NeZero N] in
theorem walk_memT {t : ℕ} (ht : t ≤ d) :
    (walkChannelNT (p := p) N a t).toRaw ∈ channelsFT (p := p) (N := N) (T := T) (a := a) d := by
  simp only [channelsFT, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inr ⟨⟨d - t, by omega⟩, by simp only; rw [show d - (d - t) = t by omega]⟩)

omit [NeZero N] in
theorem rest_memT : Slice.vertexChannel.toRaw ∈ channelsFT (p := p) (N := N) (T := T) (a := a) d ∧
    bytes.channel.toRaw ∈ channelsFT (p := p) (N := N) (T := T) (a := a) d ∧
    byteXor.channel.toRaw ∈ channelsFT (p := p) (N := N) (T := T) (a := a) d ∧
    (openChannelFT N a T d).toRaw ∈ channelsFT (p := p) (N := N) (T := T) (a := a) d := by
  simp [channelsFT]

omit p_large_enough [NeZero N] in
theorem verifierF_guarT : (verifierFT (p := p) (N := N) (a := a) (T := T) d).channelsWithGuarantees =
    [(openChannelFT N a T d).toRaw] := by
  simp [verifierFT, circuit_norm]

omit p_large_enough [NeZero N] in
theorem verifierF_reqT : (verifierFT (p := p) (N := N) (a := a) (T := T) d).channelsWithRequirements =
    [] := by
  simp [verifierFT, circuit_norm]

end

omit [NeZero N] in
theorem lookup_namesT : (bytes (p := p)).component.circuit.name = "bytes" ∧
    (byteXor (p := p)).component.circuit.name = "byte_xor" ∧
    (bytes (p := p)).channel.toRaw.name = "bytes" ∧ (byteXor (p := p)).channel.toRaw.name = "byte_xor" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The forest ensemble** (any N ≥ 1 slots, a bits, depth d ≤ a, T trees). -/
def ensembleFT (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) : Ensemble (F p) (OMsgFT N a T) where
  tables := tablesFT d hd hp hT
  unique_names := by
    have e : (tablesFT (p := p) (N := N) (T := T) d hd hp hT).map (fun t : Component (F p) => t.circuit.name) =
        ("rootT" :: List.ofFn fun i : Fin d => "levelT" ++ toString (d - 1 - i)) ++
          ["slotNT", "vertex", "bytes", "byte_xor"] := by
      simp [tablesFT, List.map_ofFn, Function.comp_def, frootCompT, frootT, levelCompNT, rowNT,
        slotCompNT, slotNT, Slice.vertexComponent, Slice.row, lookup_namesT]
    rw [e]
    refine nodup_names (c := 'l') "levelT" "rootT" _ (fun i : Fin d => d - 1 - i)
      (fun i j h => Fin.ext (by simp only at h; omega)) (by decide) (by decide) ?_ ?_ ?_
    all_goals decide
  channels := channelsFT d
  unique_channel_names := by
    have e : (channelsFT (p := p) (N := N) (T := T) (a := a) d).map (fun c : RawChannel (F p) => c.name) =
        ("openT" :: List.ofFn fun i : Fin (d + 1) => "walkT" ++ toString (d - i)) ++
          ["vertex", "bytes", "byte_xor"] := by
      simp [channelsFT, List.map_ofFn, Function.comp_def, walkChannelNT, openChannelFT, Channel.toRaw,
        Slice.vertexChannel]
      exact ⟨rfl, rfl⟩
    rw [e]
    refine nodup_names (c := 'w') "walkT" "openT" _ (fun i : Fin (d + 1) => d - i)
      (fun i j h => Fin.ext (by simp only at h; omega)) (by decide) (by decide) ?_ ?_ ?_
    all_goals decide
  verifier := verifierFT d
  tables_channels := by
    intro t ht c hc
    have hp' := pow_lt_ofT hp
    obtain ⟨rv, rb, rx, ro⟩ := rest_memT (p := p) (N := N) (T := T) (a := a) (d := d)
    simp only [tablesFT, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil,
      or_false] at ht
    rw [GeneralFormalCircuit.channels, List.mem_append] at hc
    rcases ht with (rfl | ⟨i, rfl⟩) | rfl | rfl | rfl | rfl
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq (froot_guarT hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact walk_memT le_rfl
      · have h := Proto.mem_of_eq (froot_reqT hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact ro
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq (level_guarT _ _ hp') hc
        simp only [List.mem_cons, List.mem_ofFn] at h
        rcases h with h | ⟨_, h⟩
        · rw [h]; exact walk_memT (by omega)
        · rw [← h]; exact rv
      · have h := Proto.mem_of_eq (level_reqT _ _ hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact walk_memT (by omega)
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq slot_guarNT hc
        simp at h
      · have h := Proto.mem_of_eq slot_reqNT hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact walk_memT (by omega)
    · obtain ⟨g4, r4⟩ := (Proto.comp_channels (p := p)).2.2.2.2.2.2
      rcases hc with hc | hc
      · have h := Proto.mem_of_eq g4 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact rb
        · exact rx
      · have h := Proto.mem_of_eq r4 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact rv
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq Proto.bytes_guar hc
        simp at h
      · have h := Proto.mem_of_eq Proto.bytes_req hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact rb
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq Proto.byteXor_guar hc
        simp at h
      · have h := Proto.mem_of_eq Proto.byteXor_req hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact rx
  verifier_channels := by
    intro c hc
    simp only [Verifier.Program.channels, verifierF_guarT, verifierF_reqT, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [hc]; exact (rest_memT (p := p) (N := N) (T := T) (a := a) (d := d)).2.2.2

/-! ### Soundness -/

open Classical in
/-- The channels' rank: `openF` first, then the walk from level d down to level 0, then the vertex
hash and the lookups. Table i pushes only rank-i channels and pulls only channels of higher rank. -/
noncomputable def rankFT (d : ℕ) (c : RawChannel (F p)) : ℕ :=
  if c.name = "openT" then 0 else if c.name = "vertex" then d + 2 else if c.name = "bytes" then d + 3
  else if c.name = "byte_xor" then d + 4
  else if h : ∃ t, c.name = "walkT" ++ toString t then d - Nat.find h + 1 else 0

section
variable {d : ℕ}

omit p_large_enough [NeZero N] in
theorem rankF_openT : rankFT (p := p) d (openChannelFT N a T d).toRaw = 0 := by
  rw [rankFT, if_pos (show (openChannelFT (p := p) N a T d).toRaw.name = "openT" from rfl)]

omit p_large_enough in
theorem rankF_vertexT : rankFT (p := p) d Slice.vertexChannel.toRaw = d + 2 := by
  rw [rankFT, show Slice.vertexChannel.toRaw.name = "vertex" from rfl, if_neg (by decide), if_pos rfl]

theorem rankF_bytesT : rankFT (p := p) d bytes.channel.toRaw = d + 3 := by
  rw [rankFT, (lookup_namesT (p := p)).2.2.1, if_neg (by decide), if_neg (by decide),
    if_pos rfl]

theorem rankF_byteXorT : rankFT (p := p) d byteXor.channel.toRaw = d + 4 := by
  rw [rankFT, (lookup_namesT (p := p)).2.2.2, if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl]

omit p_large_enough [NeZero N] in
theorem rankF_walkT (t : ℕ) : rankFT (p := p) d (walkChannelNT N a t).toRaw = d - t + 1 := by
  have hn : (walkChannelNT (p := p) N a t).toRaw.name = "walkT" ++ toString t := rfl
  have hw : ("walkT" : String).toList.head? = some 'w' := by decide
  have h : ∃ t', (walkChannelNT (p := p) N a t).toRaw.name = "walkT" ++ toString t' := ⟨t, hn⟩
  rw [rankFT, hn, if_neg (ne_of_head hw (by decide)), if_neg (ne_of_head hw (by decide)),
    if_neg (ne_of_head hw (by decide)), if_neg (ne_of_head hw (by decide)), ← hn, dif_pos h]
  have hs := Nat.find_spec h
  rw [← name_inj "walkT" (hn.symm.trans hs)]

end

/-- **Ensemble soundness, any N, a, d ≤ a, T.** For any balance check: if a witness for the public
forest opening satisfies all table constraints and balances every channel, the public opening
satisfies `ForestGT`: sorted bit positions in the T trees, and a valuation consistent along every
path under FlashProve's vertex hash with the public leaf digests at the leaves and each tree's
public root at its top. -/
theorem soundnessFT (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) (balance : Balance (F p)) :
    (ensembleFT (N := N) d hd hp hT).Soundness balance (fun _ _ => True) (ForestGT d) := by
  have hp' := pow_lt_ofT hp
  obtain ⟨g4, r4⟩ := (Proto.comp_channels (p := p)).2.2.2.2.2.2
  apply Ensemble.soundness_of_tableSoundness_and_specConsistency
  · apply Ensemble.tableSoundness_of_soundChannels
    apply Proto.soundChannels_of_rank _ (rankFT d)
    · intro i hi c hc
      simp only [Air.Flat.ChannelInterface.channelsWithGuarantees_component, ensembleFT] at hc
      have hl : i < d + 5 := by simpa [ensembleFT, length_tablesFT] using hi
      rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ d) ∨ d + 1 ≤ i by omega) with h0 | ⟨h1, h2⟩ | h3
      · subst h0
        rw [get_frootT] at hc
        have h := Proto.mem_of_eq (froot_guarT hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h, rankF_walkT]; omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [get_levelT j (by omega)] at hc
        have h := Proto.mem_of_eq (level_guarT _ _ hp') hc
        simp only [List.mem_cons, List.mem_ofFn] at h
        rcases h with h | ⟨_, h⟩
        · rw [h, rankF_walkT]; omega
        · rw [← h, rankF_vertexT]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = d + 1 + k := ⟨i - d - 1, by omega⟩
        rw [get_restT k (by omega)] at hc
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · have h := Proto.mem_of_eq slot_guarNT hc; simp at h
        · have h := Proto.mem_of_eq g4 hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · rw [rankF_bytesT]; omega
          · rw [rankF_byteXorT]; omega
        · have h := Proto.mem_of_eq Proto.bytes_guar hc; simp at h
        · have h := Proto.mem_of_eq Proto.byteXor_guar hc; simp at h
    · intro i hi c hc
      simp only [Air.Flat.ChannelInterface.channelsWithRequirements_component, ensembleFT] at hc
      have hl : i < d + 5 := by simpa [ensembleFT, length_tablesFT] using hi
      rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ d) ∨ d + 1 ≤ i by omega) with h0 | ⟨h1, h2⟩ | h3
      · subst h0
        rw [get_frootT] at hc
        have h := Proto.mem_of_eq (froot_reqT hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h, rankF_openT]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [get_levelT j (by omega)] at hc
        have h := Proto.mem_of_eq (level_reqT _ _ hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h, rankF_walkT]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = d + 1 + k := ⟨i - d - 1, by omega⟩
        rw [get_restT k (by omega)] at hc
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · have h := Proto.mem_of_eq slot_reqNT hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_walkT]; omega
        · have h := Proto.mem_of_eq r4 hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_vertexT]
        · have h := Proto.mem_of_eq Proto.bytes_req hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_bytesT]
        · have h := Proto.mem_of_eq Proto.byteXor_req hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_byteXorT]
    · exact verifierF_reqT
    · intro c hc
      simp only [ensembleFT, channelsFT, List.mem_append, List.mem_cons, List.mem_ofFn,
        List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | ⟨i, rfl⟩) | rfl | rfl | rfl <;> infer_instance
  · intro _ _ _ t ht input data
    simp only [ensembleFT, tablesFT, List.mem_append, List.mem_cons, List.mem_ofFn,
      List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | ⟨i, rfl⟩) | rfl | rfl | rfl | rfl <;> trivial
  · intro witness h
    have hv := h.1
    simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hv
    exact hv

/-! ### Against the compiled verifier's `runForest` -/

section
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

omit p_large_enough [NeZero N] in
/-- **A forest opening against `runForest`.** Under `ForestGT` (what `soundnessFT` gives), let φ map
byte digests to the oracle's digests so that FlashProve's vertex hash under cfg becomes g's node
hash, the forest's tree roots be the images of the public roots, its opened leaf numbers strictly
increasing and exactly the slots' positions, and each check's leaf hash under g the image of its
slot's public leaf digest. Then for some `Fo.need` sibling digests, `runForest Fo` says yes under g.
(The hash map φ is the bridge from bytes to `typedOracleFamily`; FlashProve states none,
`Joined/WalkAt.lean`: "Nothing says how g comes from a hash on strings".) -/
theorem runForest_of_forestGT {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}
    (g : Fam (typedOracleFamily lam K L)) (Fo : Forest lam L) {d : ℕ} (hFd : Fo.depth = d)
    (hd : d ≤ a) {m : OMsgFT N a T (F p)} (hG : ForestGT d m) (φ : ByteArray → Dig lam)
    (hφ : ∀ x y, φ (vhT (toBA m.cfg) x y) = nodeG g (φ x) (φ y))
    (hR : ∀ x, Fo.treeRoot x = φ (rootOfT m x)) (hidx : Fo.idx.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ Fo.idx ↔ ∃ k : Fin N, posN m.b[k] = x)
    (hleaf : ∀ e ∈ Fo.cs, ∀ k : Fin N, posN m.b[k] = e.1 * 2 ^ Fo.depth + e.2.j →
      g OracleName.leaf e.2.inp = φ (toBA m.lf[k])) :
    ∃ s : List (Dig lam), s.length = Fo.need ∧ (runForest (K := K) Fo s).det g = true := by
  subst hFd
  exact runForest_of_walkOK g Fo hd hG.2.1 (walkOK_map _ _ φ hφ hG.2.2.2) (fun k => (hR _).symm)
    hidx hmem hleaf

end


/-! ### Against `runForest`, with the compiled verifier's node law -/

section
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

omit p_large_enough [NeZero N] in
/-- **A forest opening against `runForest`, from the node law.** Under `ForestGT` (what
`soundnessFT` gives): if g's node hash of two 32-byte digests is the digest of FlashProve's vertex
hash under the public cfg (the compiled verifier's law `NodeIs`, see `nodeLaw_*`), the forest's tree
roots are the public roots' digests, its opened leaf numbers strictly increasing and exactly the
slots' positions, and each check's leaf hash under g the digest of its slot's public leaf digest,
then for some `Fo.need` sibling digests `runForest Fo` says yes under g. No hypothesis on any map. -/
theorem runForest_of_nodeLaw {I X : Type} {K : ℕ} {L : BatchProtocolWithLeafBody I X}
    (g : Fam (typedOracleFamily 256 K L)) (Fo : Forest 256 L) {d : ℕ} (hFd : Fo.depth = d)
    (hd : d ≤ a) {m : OMsgFT N a T (F p)} (hG : ForestGT d m)
    (hnode : ∀ l r : ByteArray, l.size = 32 → r.size = 32 →
      nodeG g (_root_.Run.bytesToDig l) (_root_.Run.bytesToDig r) =
        _root_.Run.bytesToDig (vh (toBA m.cfg) l r))
    (hR : ∀ x, Fo.treeRoot x = _root_.Run.bytesToDig (rootOfT m x))
    (hidx : Fo.idx.Pairwise (· < ·)) (hmem : ∀ x, x ∈ Fo.idx ↔ ∃ k : Fin N, posN m.b[k] = x)
    (hleaf : ∀ e ∈ Fo.cs, ∀ k : Fin N, posN m.b[k] = e.1 * 2 ^ Fo.depth + e.2.j →
      g OracleName.leaf e.2.inp = _root_.Run.bytesToDig (toBA m.lf[k])) :
    ∃ s : List (Dig 256), s.length = Fo.need ∧ (runForest (K := K) Fo s).det g = true :=
  runForest_of_forestGT g Fo hFd hd hG _root_.Run.bytesToDig
    (vhT_hom (nodeG g) _ hnode) hR hidx hmem hleaf

end

end FlashVerify.Merkle.GridRowT
