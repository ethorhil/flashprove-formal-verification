import FlashVerify.Lane.Head.MerkleGrid.Row

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2, stage 2a: the slot-row circuit (`SlotRowGadget`)

Card RC-2 stage 2a (Head lane). The circuits whose constraints `MerkleGrid/Row.lean` reads:

* `slotC` (one slot, `SIn`): bits, links with inverses, order, copies, crosses, one `vertex` pull per
  level gated by `en`, the tree selector. Sound and complete for its value statement `SlotOK`.
* `rowC N` (a `SlotRow N a T d`): the row's flags, one `slotC` per slot (slot 0 has no predecessor:
  gate 0; no cursor since 2b), the push of `msg` (multiplicity `mult`) on `gridChannel N a T d` and of
  each `slotMsg k` (multiplicity `mults[k]`) on `slotChannelOf a T d`. Soundness: `RowOK` (`rowOK_of`)
  and the pushes' guarantees (`push`, `pushOne`). Completeness: from `RowHonest`.
* `gadget N a T d … : SlotRowGadget N a T d`.
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open FlashVerify.Merkle (exprSumL eval_exprSumL)
open FlashVerify.Merkle.GridRow (plF placeE posN BitsN eval_placeE)
open FlashVerify.Merkle.Proto (bool_of)

variable {a T d : ℕ}

/-- `(t, q)` of a flat index below `m * 32`. -/
def jq {m : ℕ} (z : Fin (m * 32)) : Fin m × Fin 32 := finProdFinEquiv.symm z

theorem jq_pair {m : ℕ} (t : Fin m) (q : Fin 32) : jq (finProdFinEquiv (t, q)) = (t, q) := by
  simp [jq]

theorem jq_mk {m : ℕ} (t : Fin m) (q : Fin 32) (h : q.val + 32 * t.val < m * 32) :
    jq ⟨q.val + 32 * t.val, h⟩ = (t, q) := by
  rw [show (⟨q.val + 32 * t.val, h⟩ : Fin (m * 32)) = finProdFinEquiv (t, q) from
    Fin.ext (by simp [finProdFinEquiv_apply_val])]
  exact jq_pair t q

/-! ## Evaluation lemmas -/

theorem eval_linkV (env : Environment (F P)) (link : Vector (Expression (F P)) a) (j : ℕ) :
    Expression.eval env (linkV link j) = linkV (link.map (Expression.eval env)) j := by
  unfold linkV; split <;> simp [circuit_norm]

theorem eval_bitV (env : Environment (F P)) (b : Vector (Expression (F P)) a) (t : ℕ) :
    Expression.eval env (bitV b t) = bitV (b.map (Expression.eval env)) t := by
  unfold bitV; split <;> simp [circuit_norm]

theorem eval_pv {m n : ℕ} (env : Environment (F P)) (x : ProvableVector (fields m) n (Expression (F P)))
    (j : ℕ) (hj : j < n) : (eval env x)[j] = x[j].map (Expression.eval env) := by
  rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]

theorem eval_pv_get {m n : ℕ} (env : Environment (F P))
    (x : ProvableVector (fields m) n (Expression (F P))) (j : ℕ) (hj : j < n) (q : ℕ) (hq : q < m) :
    Expression.eval env (x[j][q]) = (eval env x)[j][q] := by
  rw [eval_pv env x j hj]; simp

theorem eval_nodeV (env : Environment (F P)) (lf : Vector (Expression (F P)) 32)
    (par : ProvableVector (fields 32) d (Expression (F P))) (t : ℕ) :
    (nodeV lf par t).map (Expression.eval env) = nodeV (lf.map (Expression.eval env)) (eval env par) t := by
  unfold nodeV
  by_cases h0 : t = 0
  · simp [h0]
  · by_cases h1 : t - 1 < d
    · simp only [h0, h1, if_false, dif_pos]
      rw [eval_pv env par _ h1]
    · simp [h0, h1]

theorem eval_nodeV_get (env : Environment (F P)) (lf : Vector (Expression (F P)) 32)
    (par : ProvableVector (fields 32) d (Expression (F P))) (t : ℕ) (q : ℕ) (hq : q < 32) :
    Expression.eval env ((nodeV lf par t)[q]) =
      (nodeV (lf.map (Expression.eval env)) (eval env par) t)[q] := by
  rw [← eval_nodeV]; simp

/-- A vertex message literal's value. -/
theorem eval_vlit (env : Environment (F P)) (c l r o : Vector (Expression (F P)) 32) :
    ProvableStruct.eval env (⟨c, l, r, o⟩ : Slice.Msg (Expression (F P))) =
      ⟨c.map (Expression.eval env), l.map (Expression.eval env), r.map (Expression.eval env),
        o.map (Expression.eval env)⟩ := by
  simp [circuit_norm, explicit_provable_type]

/-- A slot variable's value. -/
theorem eval_slot (env : Environment (F P)) (x : Var (Slot a d) (F P)) :
    ProvableStruct.eval env x = ⟨x.b.map (Expression.eval env), x.lf.map (Expression.eval env),
      x.sib.map (eval env), x.par.map (eval env)⟩ := by
  obtain ⟨b, lf, sib, par⟩ := x
  simp [circuit_norm, eval_vector]

theorem eval_lV (env : Environment (F P)) (n s : Vector (Expression (F P)) 32) (bt : Expression (F P)) :
    (lV n s bt).map (Expression.eval env) =
      lV (n.map (Expression.eval env)) (s.map (Expression.eval env)) (Expression.eval env bt) := by
  ext q hq; simp [lV, circuit_norm]

theorem eval_rV (env : Environment (F P)) (n s : Vector (Expression (F P)) 32) (bt : Expression (F P)) :
    (rV n s bt).map (Expression.eval env) =
      rV (n.map (Expression.eval env)) (s.map (Expression.eval env)) (Expression.eval env bt) := by
  ext q hq; simp [rV, circuit_norm]

/-! ## One slot -/

def slotMain (x : Var (SIn a T d) (F P)) : Circuit (F P) Unit := do
  assertZero (x.en * (x.en - 1))
  Circuit.forEach x.b fun v => assertZero (v * (v - 1))
  Circuit.forEach (Vector.ofFn fun h : Fin a =>
    x.g * (x.link[h] * (placeE h.val x.b - placeE h.val x.yb))) assertZero
  Circuit.forEach (Vector.ofFn fun h : Fin a =>
    x.g * ((placeE h.val x.b - placeE h.val x.yb) * x.inv[h] - (1 - x.link[h]))) assertZero
  Circuit.forEach (Vector.ofFn fun h : Fin a =>
    x.g * ((linkV x.link (h.val + 1) - x.link[h]) * x.yb[h])) assertZero
  Circuit.forEach (Vector.ofFn fun z : Fin (d * 32) =>
    x.g * (linkV x.link (jq z).1.val *
      ((nodeV x.lf x.par (jq z).1.val)[(jq z).2] - (nodeV x.ylf x.ypar (jq z).1.val)[(jq z).2])))
    assertZero
  Circuit.forEach (Vector.ofFn fun z : Fin (d * 32) =>
    x.g * (linkV x.link (jq z).1.val * (x.sib[(jq z).1][(jq z).2] - x.ysib[(jq z).1][(jq z).2])))
    assertZero
  Circuit.forEach (Vector.ofFn fun z : Fin (d * 32) =>
    x.g * ((linkV x.link ((jq z).1.val + 1) - linkV x.link (jq z).1.val) *
      ((nodeV x.lf x.par (jq z).1.val)[(jq z).2] - x.ysib[(jq z).1][(jq z).2]))) assertZero
  Circuit.forEach (Vector.ofFn fun z : Fin (d * 32) =>
    x.g * ((linkV x.link ((jq z).1.val + 1) - linkV x.link (jq z).1.val) *
      (x.sib[(jq z).1][(jq z).2] - (nodeV x.ylf x.ypar (jq z).1.val)[(jq z).2]))) assertZero
  Circuit.forEach (Vector.ofFn fun t : Fin d => vMsg x t) fun m => Slice.vertexChannel.pullIf x.en m
  assertZero (x.en * (exprSumL (List.ofFn fun i : Fin T => x.sel[i]) - 1))
  Circuit.forEach (Vector.ofFn fun i : Fin T => x.sel[i] * (x.sel[i] - 1)) assertZero
  Circuit.forEach (Vector.ofFn fun i : Fin T =>
    x.sel[i] * (placeE d x.b - Expression.const ((i.val : ℕ) : F P))) assertZero
  Circuit.forEach (Vector.ofFn fun z : Fin (T * 32) =>
    x.sel[(jq z).1] * ((nodeV x.lf x.par d)[(jq z).2] - x.R[(jq z).1][(jq z).2])) assertZero

instance slotElaborated : ElaboratedCircuit (F P) (SIn a T d) unit (slotMain (a := a) (T := T) (d := d)) := by
  elaborate_circuit

set_option maxHeartbeats 8000000 in
theorem slotSoundness :
    GeneralFormalCircuit.Soundness (Input := SIn a T d) (Output := unit) (F P)
      (slotMain (a := a) (T := T) (d := d)) (fun _ _ => True) (fun x _ _ => SlotOK x) := by
  circuit_proof_start [slotMain, Slice.vertexChannel]
  obtain ⟨hcfg, hR, hb, hlf, hsib, hpar, hyb, hylf, hysib, hypar, hlink, hinv, hsel, hen, hg⟩ :=
    h_input
  subst hcfg hR hb hlf hsib hpar hyb hylf hysib hypar hlink hinv hsel hen hg
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h_holds
  refine ⟨⟨h1, fun h => by simpa using h2 h, fun h => by simpa [eval_placeE] using h3 h,
    fun h => by simpa [eval_placeE] using h4 h, fun h => by simpa [eval_linkV] using h5 h,
    fun t q => ?_, fun t q => ?_, fun t q => ?_, fun t q => ?_, fun t he => ?_, ?_,
    fun i => by simpa using h12 i, fun i => by simpa [eval_placeE] using h13 i,
    fun i q => ?_⟩, ?_⟩
  · have := h6 (finProdFinEquiv (t, q))
    simp only [Fin.eta, jq_pair] at this
    simpa [eval_linkV, eval_nodeV_get] using this
  · have := h7 (finProdFinEquiv (t, q))
    simp only [Fin.eta, jq_pair] at this
    simpa [eval_linkV, eval_pv_get] using this
  · have := h8 (finProdFinEquiv (t, q))
    simp only [Fin.eta, jq_pair] at this
    simpa [eval_linkV, eval_nodeV_get, eval_pv_get] using this
  · have := h9 (finProdFinEquiv (t, q))
    simp only [Fin.eta, jq_pair] at this
    simpa [eval_linkV, eval_nodeV_get, eval_pv_get] using this
  · have := h10 t he
    simp only [vMsg, eval_vlit] at this
    simpa [vMsg, eval_lV, eval_rV, eval_nodeV, eval_bitV, eval_pv] using this
  · have := h11
    simp only [eval_exprSumL, List.map_ofFn, List.sum_ofFn] at this
    simpa using this
  · have := h14 (finProdFinEquiv (i, q))
    simp only [Fin.eta, jq_pair] at this
    simpa [eval_nodeV_get, eval_pv_get] using this
  · exact fun _ => bool_of h1

set_option maxHeartbeats 8000000 in
theorem slotCompleteness :
    GeneralFormalCircuit.Completeness (Input := SIn a T d) (Output := unit) (F P)
      (slotMain (a := a) (T := T) (d := d)) (fun x _ _ => SlotOK x) (fun _ _ _ => True) := by
  circuit_proof_start [slotMain, Slice.vertexChannel]
  obtain ⟨hcfg, hR, hb, hlf, hsib, hpar, hyb, hylf, hysib, hypar, hlink, hinv, hsel, hen, hg⟩ :=
    h_input
  subst hcfg hR hb hlf hsib hpar hyb hylf hysib hypar hlink hinv hsel hen hg
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h_assumptions
  refine ⟨h1, fun h => by simpa using h2 h, fun h => by simpa [eval_placeE] using h3 h,
    fun h => by simpa [eval_placeE] using h4 h, fun h => by simpa [eval_linkV] using h5 h,
    fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun t he => ?_, ?_,
    fun i => by simpa using h12 i, fun i => by simpa [eval_placeE] using h13 i, fun z => ?_⟩
  · simpa [Fin.eta, eval_linkV, eval_nodeV_get] using h6 (jq z).1 (jq z).2
  · simpa [Fin.eta, eval_linkV, eval_pv_get] using h7 (jq z).1 (jq z).2
  · simpa [Fin.eta, eval_linkV, eval_nodeV_get, eval_pv_get] using h8 (jq z).1 (jq z).2
  · simpa [Fin.eta, eval_linkV, eval_nodeV_get, eval_pv_get] using h9 (jq z).1 (jq z).2
  · simp only [vMsg, eval_vlit]
    simpa [vMsg, eval_lV, eval_rV, eval_nodeV, eval_bitV, eval_pv] using h10 t he
  · simp only [eval_exprSumL, List.map_ofFn, List.sum_ofFn]
    simpa using h11
  · simpa [Fin.eta, eval_nodeV_get, eval_pv_get] using h14 (jq z).1 (jq z).2

/-- **One slot's circuit**: sound for any witness (`SlotOK`, with the vertex facts its pulls give),
complete for cells that meet `SlotOK` (`slotOK_of_honest` gives that from `SlotHonest`). -/
def slotC : GeneralFormalCircuit (F P) (SIn a T d) unit where
  name := "mgSlot"
  main := slotMain
  elaborated := slotElaborated
  Spec x _ _ := SlotOK x
  ProverAssumptions x _ _ := SlotOK x
  channelsWithRequirements := []
  requirementsChannelsLawful := by
    intro input offset
    simp only [slotMain, circuit_norm, seval]
    exact ⟨fun c hc => hc, fun env h _ => bool_of h.1⟩
  soundness := slotSoundness
  completeness := slotCompleteness

/-! ## The row -/

section RowC
variable {N : ℕ}

def rowMain (r : Var (SlotRow N a T d) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  assertZero (r.mult * (1 - r.en))
  Circuit.forEach r.mults fun m => assertZero (m * (1 - r.en))
  Circuit.forEach (Vector.ofFn fun k : Fin N => slotIn r k) fun x => slotC x
  (gridChannel N a T d).emit r.mult r.msg
  Circuit.forEach (Vector.ofFn fun k : Fin N => (r.mults[k], r.slotMsg k)) fun x =>
    (slotChannelOf a T d).emit x.1 x.2

instance rowElaborated : ElaboratedCircuit (F P) (SlotRow N a T d) unit
    (rowMain (N := N) (a := a) (T := T) (d := d)) := by
  elaborate_circuit

theorem eval_slotIn (env : Environment (F P)) (r : Var (SlotRow N a T d) (F P)) (k : Fin N) :
    ProvableStruct.eval env (slotIn r k) = slotIn (ProvableStruct.eval env r) k := by
  obtain ⟨cfg, R, s, link, inv, sel, en, mult, mults⟩ := r
  by_cases hk : k.val = 0
  · simp [slotIn, predOf, gateOf, hk, circuit_norm, eval_vector, eval_slot]
  · simp [slotIn, predOf, gateOf, hk, circuit_norm, eval_vector, eval_slot]

theorem eval_msg (env : Environment (F P)) (r : Var (SlotRow N a T d) (F P)) :
    ProvableStruct.eval env r.msg = (ProvableStruct.eval env r).msg := by
  obtain ⟨cfg, R, s, link, inv, sel, en, mult, mults⟩ := r
  simp [SlotRow.msg, circuit_norm, eval_vector, eval_slot]

theorem eval_slotMsg (env : Environment (F P)) (r : Var (SlotRow N a T d) (F P)) (k : Fin N) :
    ProvableStruct.eval env (r.slotMsg k) = (ProvableStruct.eval env r).slotMsg k := by
  obtain ⟨cfg, R, s, link, inv, sel, en, mult, mults⟩ := r
  simp [SlotRow.slotMsg, circuit_norm, eval_vector, eval_slot]

set_option maxHeartbeats 8000000 in
theorem rowSoundness (ha : 2 ^ a < P) (hT : T < P) (hd : d ≤ a) :
    GeneralFormalCircuit.Soundness (Input := SlotRow N a T d) (Output := unit) (F P)
      (rowMain (N := N) (a := a) (T := T) (d := d)) (fun _ _ => True) (fun r _ _ => RowOK r) := by
  circuit_proof_start [rowMain, slotC, gridChannel, slotChannelOf, forestChannelP]
  obtain ⟨hcfg, hR, hs, hlink, hinv, hsel, hen, hmult, hmults⟩ := h_input
  subst hcfg hR hs hlink hinv hsel hen hmult hmults
  obtain ⟨h1, h3, h4, h6⟩ := h_holds
  have hrow : RowOK (ProvableStruct.eval env (⟨input_var_cfg, input_var_R, input_var_s,
      input_var_link, input_var_inv, input_var_sel,
      input_var_en, input_var_mult, input_var_mults⟩ : Var (SlotRow N a T d) (F P))) := by
    refine rowOK_of ha hT hd _ (by simpa [circuit_norm] using h1)
      (by simpa [circuit_norm] using h3) (fun k => by simpa [circuit_norm] using h4 k) (fun k => ?_)
    have := h6 k
    rw [eval_slotIn] at this
    simpa [circuit_norm] using this
  refine ⟨by simpa [circuit_norm, eval_slot, eval_vector] using hrow, fun hm => ?_, fun k hm => ?_⟩
  · rw [eval_msg]
    exact push N a T d _ hd hrow (by simpa [circuit_norm] using hm)
  · rw [eval_slotMsg]
    exact pushOne N a T d _ _ hd hrow (by simpa [circuit_norm] using hm)

set_option maxHeartbeats 8000000 in
theorem rowCompleteness (ha : 2 ^ a < P) (hd : d ≤ a) :
    GeneralFormalCircuit.Completeness (Input := SlotRow N a T d) (Output := unit) (F P)
      (rowMain (N := N) (a := a) (T := T) (d := d)) (fun r _ _ => RowHonest r)
      (fun _ _ _ => True) := by
  circuit_proof_start [rowMain, slotC, gridChannel, slotChannelOf, forestChannelP]
  obtain ⟨hcfg, hR, hs, hlink, hinv, hsel, hen, hmult, hmults⟩ := h_input
  subst hcfg hR hs hlink hinv hsel hen hmult hmults
  obtain ⟨a1, a3, a4, a6⟩ := h_assumptions
  have bool0 : ∀ {v : F P}, v = 0 ∨ v = 1 → v * (v - 1) = 0 := fun h => by
    rcases h with h | h <;> rw [h] <;> ring
  refine ⟨bool0 a1, flag_mul a3, fun k => by simpa using flag_mul (a4 k), fun k => ?_⟩
  rw [eval_slotIn]
  simpa [circuit_norm] using slotOK_of_honest ha hd (a6 k)

end RowC

/-- **The slot-row circuit** at shape `(N, a, T, d)` (`2^a < P`, `T < P`, `d ≤ a`): sound for any
witness (`RowOK`, and its pushes meet `ForestGTP`), complete for an honest row (`RowHonest`). -/
def rowC (N a T d : ℕ) (ha : 2 ^ a < P) (hT : T < P) (hd : d ≤ a) :
    GeneralFormalCircuit (F P) (SlotRow N a T d) unit where
  name := "mgRow"
  main := rowMain
  elaborated := rowElaborated
  Spec r _ _ := RowOK r
  ProverAssumptions r _ _ := RowHonest r
  channelsWithRequirements := [(gridChannel N a T d).toRaw, (slotChannelOf a T d).toRaw]
  soundness := rowSoundness ha hT hd
  completeness := rowCompleteness ha hd

/-- **`SlotRowGadget`** (the spec's stage-2 target) at shape `(N, a, T, d)`. -/
def gadget (N a T d : ℕ) (ha : 2 ^ a < P) (hT : T < P) (hd : d ≤ a) : SlotRowGadget N a T d where
  circuit := rowC N a T d ha hT hd
  assume _ _ := trivial
  sound _ _ _ h := h

end FlashVerify.Lane.Head.MerkleGrid
