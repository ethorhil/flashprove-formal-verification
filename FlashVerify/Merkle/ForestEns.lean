/-
FlashVerify/Merkle/ForestEns.lean: the ancestor grid for a forest (any number N of slots, a bits
per position, depth d ≤ a, T trees) as an ensemble, with its soundness theorem.

Tables, pullers before pushers: `[root, level (d-1), …, level 0, slot, vertex, bytes, byteXor]`.
- The forest root row pulls `walk d` and checks that each slot's top value is the root of its tree
  (a selector over the T public roots, one-hot by its sum), and pushes the `openF` channel with the
  guarantee `ForestG`.
- The level rows (`rowN`) and the slot row (`slotN`) are those of GridRow.lean.
- The verifier pulls the public forest opening from `openF`.

`soundness`: the ensemble accepts ⇒ `ForestG` of the public opening. `forestBody_of_forestG`: then the
pure forest walk (the body of FlashProve's `runForest`, `forestBody` in Forest.lean) says yes with
some `need` sibling digests, at the hash `vh cfg` (FlashProve's vertex hash, `formatHash 166`).
Channel names carry the level's number; `toString_inj` (Nat.repr is injective) keeps them apart.
-/
import FlashVerify.Merkle.Forest
import FlashVerify.Merkle.GridRow
import FlashVerify.Merkle.Proto2

/-! ### Names -/

namespace FlashVerify.Merkle

theorem digitChar_inj : ∀ n < 10, ∀ m < 10, Nat.digitChar n = Nat.digitChar m → n = m := by
  decide

theorem toDigits_inj : ∀ n m : ℕ, Nat.toDigits 10 n = Nat.toDigits 10 m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m h
    rw [Nat.toDigits_eq_if (by norm_num), Nat.toDigits_eq_if (n := m) (by norm_num)] at h
    by_cases hn : n < 10 <;> by_cases hm : m < 10 <;> simp only [hn, hm, if_true, if_false] at h
    · exact digitChar_inj n hn m hm (List.singleton_inj.1 h)
    · have h1 := congrArg List.length h
      have h2 := Nat.length_toDigits_pos (b := 10) (n := m / 10)
      simp only [List.length_singleton, List.length_append] at h1
      omega
    · have h1 := congrArg List.length h
      have h2 := Nat.length_toDigits_pos (b := 10) (n := n / 10)
      simp only [List.length_singleton, List.length_append] at h1
      omega
    · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      have e1 := ih (n / 10) (by omega) (m / 10) h1
      have e2 := digitChar_inj (n % 10) (Nat.mod_lt _ (by norm_num)) (m % 10)
        (Nat.mod_lt _ (by norm_num)) (List.singleton_inj.1 h2)
      omega

/-- **`Nat.repr` is injective.** -/
theorem toString_inj {n m : ℕ} (h : toString n = toString m) : n = m := by
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits] at h
  exact toDigits_inj n m (String.ofList_injective h)

theorem name_inj (pre : String) {n m : ℕ} (h : pre ++ toString n = pre ++ toString m) : n = m :=
  toString_inj ((String.append_right_inj pre).1 h)

/-- Two names with different first letters differ. -/
theorem ne_of_head {pre x s : String} {c : Char} (hp : pre.toList.head? = some c)
    (hs : s.toList.head? ≠ some c) : pre ++ x ≠ s := by
  intro e
  apply hs
  rw [← e, String.toList_append]
  cases h : pre.toList with
  | nil => rw [h] at hp; exact absurd hp (by simp)
  | cons y l => rw [h] at hp; simpa using hp

/-- Names: one with each number after a prefix, and some others with other first letters, are
distinct. -/
theorem nodup_names {c : Char} (pre first : String) (rest : List String) {m : ℕ} (f : Fin m → ℕ)
    (hf : Function.Injective f) (hpre : pre.toList.head? = some c)
    (h1 : first.toList.head? ≠ some c) (h2 : ∀ s ∈ rest, s.toList.head? ≠ some c)
    (h3 : first ∉ rest) (h4 : rest.Nodup) :
    ((first :: List.ofFn fun i => pre ++ toString (f i)) ++ rest).Nodup := by
  rw [List.nodup_append, List.nodup_cons, List.nodup_ofFn]
  refine ⟨⟨fun hm => ?_, fun i j h => hf (name_inj pre h)⟩, h4, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_ofFn.1 hm
    exact ne_of_head hpre h1 hi
  · intro x hx y hy hxy
    subst hxy
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h3 hy
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact ne_of_head hpre (h2 _ hy) rfl

end FlashVerify.Merkle

namespace FlashVerify.Merkle.GridRow
open FlashVerify.Merkle FlashVerify.Bytes Octopus Proto
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] {N a T : ℕ}

/-! ### The forest root row -/

/-- A forest opening's public result: configuration digest, positions as bits, leaf digests, and
the T trees' roots. -/
structure OMsgF (N a T : ℕ) (F : Type) where
  cfg : Vector F 32
  b : ProvableVector (fields a) N F
  lf : ProvableVector (fields 32) N F
  R : ProvableVector (fields 32) T F
deriving ProvableStruct

/-- The root of tree x (as bytes; empty past the last tree). -/
def rootOf (m : OMsgF N a T (F p)) (x : ℕ) : ByteArray :=
  if h : x < T then toBA m.R[x] else ByteArray.empty

/-- **The forest open channel's guarantee**: positions are sorted bits, each slot lies in one of the
T trees, and the walk guarantee at level d holds with each slot's top value its tree's root. -/
def ForestG (d : ℕ) (m : OMsgF N a T (F p)) : Prop :=
  (∀ k : Fin N, BitsN m.b[k]) ∧ Monotone (fun k : Fin N => posN m.b[k]) ∧
    (∀ k : Fin N, posN m.b[k] / 2 ^ d < T) ∧
    WalkOK (vh (toBA m.cfg)) a d (fun k => posN m.b[k]) (fun k => toBA m.lf[k])
      (fun k => rootOf m (posN m.b[k] / 2 ^ d))

def openChannelF (N a T d : ℕ) : Channel (F p) (OMsgF N a T) where
  name := "openF"
  Guarantees m _ := ForestG d m

/-- The forest root row's cells: the opening, the slots' top values, the tree selectors. -/
structure FRow (N a T : ℕ) (F : Type) where
  m : OMsgF N a T F
  v : ProvableVector (fields 32) N F
  sel : ProvableVector (fields T) N F
deriving ProvableStruct

def frootMain (d : ℕ) (r : Var (FRow N a T) (F p)) : Circuit (F p) Unit := do
  (walkChannelN N a d).pull ⟨r.m.cfg, r.m.b, r.m.lf, r.v⟩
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
  (openChannelF N a T d).push r.m

instance frootElaborated (d : ℕ) : ElaboratedCircuit (F p) (FRow N a T) unit (frootMain d) := by
  elaborate_circuit

/-- What the forest root row's constraints say, on values. -/
def FRootOK (d : ℕ) (x : FRow N a T (F p)) : Prop :=
  (∀ k : Fin N, ∑ t : Fin T, x.sel[k][t] - 1 = 0) ∧
  (∀ y : Fin (N * T), x.sel[(jqm T y).1][(jqm T y).2] * (x.sel[(jqm T y).1][(jqm T y).2] - 1) = 0) ∧
  (∀ y : Fin (N * T), x.sel[(jqm T y).1][(jqm T y).2] *
    (plF x.m.b[(jqm T y).1] (a - d) d - (((jqm T y).2.val : ℕ) : F p)) = 0) ∧
  ∀ z : Fin (N * T * 32),
    x.sel[(jqm T (jqm (N := N * T) 32 z).1).1][(jqm T (jqm (N := N * T) 32 z).1).2] *
      (x.v[(jqm T (jqm (N := N * T) 32 z).1).1][(jqm (N := N * T) 32 z).2] -
        x.m.R[(jqm T (jqm (N := N * T) 32 z).1).2][(jqm (N := N * T) 32 z).2]) = 0

omit [Fact p.Prime] p_large_enough in
theorem rootOf_eq {m : OMsgF N a T (F p)} {x : ℕ} (t : Fin T) (h : x = t.val) :
    rootOf m x = toBA m.R[t] := by
  subst h; simp [rootOf]

omit p_large_enough in
/-- **The forest root row on values.** The pulled guarantee at level d and the constraints give
`ForestG`. -/
theorem frootSound {d : ℕ} (hd : d ≤ a) (hp : 2 ^ a < p) (hT : T < p) (x : FRow N a T (F p))
    (hw : WalkGN d (⟨x.m.cfg, x.m.b, x.m.lf, x.v⟩ : WMsgN N a (F p))) (h : FRootOK d x) :
    ForestG d x.m := by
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
  have hv : (fun k : Fin N => toBA x.v[k]) = fun k => rootOf x.m (posN x.m.b[k] / 2 ^ d) := by
    funext k
    obtain ⟨t, e, ev⟩ := one k
    rw [rootOf_eq t e, ← ev]
  rw [← hv]
  exact hwk

/-- **The forest root row.** It pulls `walk d`, checks each slot's top value against its tree's
root, and pushes `openF`. Sound for any witness. -/
def froot (d : ℕ) (hd : d ≤ a) (hp : 2 ^ a < p) (hT : T < p) :
    GeneralFormalCircuit (F p) (FRow N a T) unit where
  name := "rootF"
  main := frootMain d
  elaborated := frootElaborated d
  ProverAssumptions x _ _ := WalkGN d (⟨x.m.cfg, x.m.b, x.m.lf, x.v⟩ : WMsgN N a (F p)) ∧
    FRootOK d x
  Spec _ _ _ := True
  channelsWithRequirements := [(openChannelF N a T d).toRaw]
  soundness := by
    circuit_proof_start [frootMain, walkChannelN, openChannelF]
    obtain ⟨⟨hc, hb, hl, hR⟩, hv, hs⟩ := h_input
    subst hc hb hl hR hv hs
    obtain ⟨hW, h1, h2, h3, h4⟩ := h_holds
    have eV : ∀ {m n : ℕ} (x : ProvableVector (fields m) n (Expression (F p))) (j : ℕ) (hj : j < n),
        (eval env x)[j] = x[j].map (Expression.eval env) :=
      fun x j hj => by rw [← getElem_eval_vector]; simp [circuit_norm, explicit_provable_type]
    refine frootSound hd hp hT ⟨⟨input_var_m_cfg.map (Expression.eval env), eval env input_var_m_b,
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
    circuit_proof_start [frootMain, walkChannelN, openChannelF]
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
/-- **A forest opening against the pure forest walk.** Under `ForestG` (what `soundness` gives), let
idx be the opened leaves' numbers (strictly increasing, exactly the slots' positions) and leafD
their digests, each the slot's public leaf digest. Then the body of FlashProve's `runForest`
(`forestBody`), at FlashProve's vertex hash under cfg and with the public roots, says yes with some
`need d idx` sibling digests. -/
theorem forestBody_of_forestG {d : ℕ} (hd : d ≤ a) {m : OMsgF N a T (F p)} (hG : ForestG d m)
    (idx : List ℕ) (hidx : idx.Pairwise (· < ·)) (hmem : ∀ x, x ∈ idx ↔ ∃ k : Fin N, posN m.b[k] = x)
    (leafD : List ByteArray) (hlen : leafD.length = idx.length)
    (hleaf : ∀ (n : ℕ) (hn : n < idx.length) (k : Fin N), posN m.b[k] = idx[n] →
      leafD[n]'(hlen ▸ hn) = toBA m.lf[k]) :
    ∃ s : List ByteArray, s.length = need d idx ∧
      forestBody (vh (toBA m.cfg)) d idx leafD (rootOf m) s = true :=
  forestBody_of_walkOK _ hd hG.2.1 hG.2.2.2 (rootOf m) (fun _ => rfl) idx hidx hmem leafD hlen hleaf

/-! ### Components -/

/-- A message's cells as witness cells. -/
def cells {m : ℕ} (v : Vector (Expression (F p)) m) : Vector (Cell (F p)) m := v.map Slice.cell
def cellsV {m n : ℕ} (v : ProvableVector (fields m) n (Expression (F p))) :
    ProvableVector (fields m) n (Cell (F p)) := v.map cells
def zeroV (m n : ℕ) : ProvableVector (fields m) n (Cell (F p)) :=
  Vector.replicate n (Vector.replicate m (0 : Cell (F p)))
def zeroE (n : ℕ) : Vector (Cell (F p)) n := Vector.replicate n (0 : Cell (F p))

/-- The forest root row, one per pulled forest opening. Its top values and selectors are not
generated yet (zeros). -/
def frootComp (d : ℕ) (hd : d ≤ a) (hp : 2 ^ a < p) (hT : T < p) : Component (F p) where
  circuit := froot (N := N) d hd hp hT
  generation := .demand {
    trigger := .pull
    channel := openChannelF N a T d
    input msg := pure ⟨⟨cells msg.cfg, cellsV msg.b, cellsV msg.lf, cellsV msg.R⟩, zeroV 32 N,
      zeroV T N⟩
  }

variable [NeZero N]

/-- A level row; only the message's cells are filled (witness generation not done). -/
def levelCompN (t : ℕ) (ht : t < a) (hp : 2 ^ a < p) : Component (F p) where
  circuit := rowN (N := N) t ht hp
  generation := .demand {
    trigger := .pull
    channel := walkChannelN N a (t + 1)
    input msg := pure ⟨⟨cells msg.cfg, cellsV msg.b, cellsV msg.lf, zeroV 32 N⟩, cellsV msg.v,
      zeroV 32 N, zeroV 32 N, zeroV 32 N, zeroE N, zeroE N, zeroV N N, zeroV N N⟩
  }

/-- The slot row; the difference bits and flags are not generated (zeros). -/
def slotCompN (hp : 2 ^ (a + 1) < p) : Component (F p) where
  circuit := slotN (N := N) (a := a) hp
  generation := .demand {
    trigger := .pull
    channel := walkChannelN N a 0
    input msg := pure ⟨cells msg.cfg, cellsV msg.b, cellsV msg.lf, zeroV a N, zeroE N, zeroE N⟩
  }

/-! ### The verifier and the ensemble -/

def verifierF (d : ℕ) : Verifier.Program (F p) (OMsgF N a T) where
  main input := Verifier.pull (openChannelF N a T d) input
  Spec input _ := ForestG d input
  soundness data h := by
    simp only [circuit_norm, openChannelF] at h ⊢
    exact h

omit [Fact p.Prime] p_large_enough in
theorem pow_lt_of {a : ℕ} (hp : 2 ^ (a + 1) < p) : 2 ^ a < p :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hp

/-- The tables, pullers before pushers. -/
def tablesF (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) : List (Component (F p)) :=
  frootComp (N := N) d hd (pow_lt_of hp) hT ::
    (List.ofFn fun i : Fin d => levelCompN (N := N) (d - 1 - i) (by omega) (pow_lt_of hp)) ++
    [slotCompN (N := N) hp, Slice.vertexComponent, bytes.component, byteXor.component]

/-- The channels, in rank order. -/
def channelsF (d : ℕ) : List (RawChannel (F p)) :=
  (openChannelF N a T d).toRaw ::
    (List.ofFn fun i : Fin (d + 1) => (walkChannelN (p := p) N a (d - i)).toRaw) ++
    [Slice.vertexChannel.toRaw, bytes.channel.toRaw, byteXor.channel.toRaw]

/-! ### The tables' channels and names -/

section
variable {d : ℕ} {hd : d ≤ a} {hp : 2 ^ (a + 1) < p} {hT : T < p}

omit [NeZero N] p_large_enough in
theorem froot_guar (hp' : 2 ^ a < p) :
    (frootComp (p := p) (N := N) (T := T) d hd hp' hT).circuit.channelsWithGuarantees =
      [(walkChannelN N a d).toRaw] := by
  simp [frootComp, froot, frootElaborated, circuit_norm]
  rfl

omit [NeZero N] p_large_enough in
theorem froot_req (hp' : 2 ^ a < p) :
    (frootComp (p := p) (N := N) (T := T) d hd hp' hT).circuit.channelsWithRequirements =
      [(openChannelF N a T d).toRaw] := rfl

omit p_large_enough in
theorem level_guar (t : ℕ) (ht : t < a) (hp' : 2 ^ a < p) :
    (levelCompN (p := p) (N := N) t ht hp').circuit.channelsWithGuarantees =
      (walkChannelN N a t).toRaw :: List.ofFn fun _ : Fin N => Slice.vertexChannel.toRaw := by
  simp only [levelCompN, rowN, rowElaboratedN, circuit_norm]
  rfl

omit p_large_enough in
theorem level_req (t : ℕ) (ht : t < a) (hp' : 2 ^ a < p) :
    (levelCompN (p := p) (N := N) t ht hp').circuit.channelsWithRequirements =
      [(walkChannelN N a (t + 1)).toRaw] := rfl

omit p_large_enough [NeZero N] in
theorem slot_guarN : (slotCompN (p := p) (N := N) (a := a) hp).circuit.channelsWithGuarantees = [] := by
  simp [slotCompN, slotN, slotElaboratedN, circuit_norm]
  rfl

omit p_large_enough [NeZero N] in
theorem slot_reqN : (slotCompN (p := p) (N := N) (a := a) hp).circuit.channelsWithRequirements =
    [(walkChannelN N a 0).toRaw] := rfl

theorem length_tablesF : (tablesF (p := p) (N := N) (T := T) d hd hp hT).length = d + 5 := by
  simp [tablesF]

theorem get_froot (h : 0 < (tablesF (p := p) (N := N) (T := T) d hd hp hT).length) :
    (tablesF (p := p) (N := N) (T := T) d hd hp hT)[0] = frootComp (N := N) d hd (pow_lt_of hp) hT := rfl

theorem get_level (j : ℕ) (hj : j < d)
    (h : j + 1 < (tablesF (p := p) (N := N) (T := T) d hd hp hT).length) :
    (tablesF (p := p) (N := N) (T := T) d hd hp hT)[j + 1] =
      levelCompN (N := N) (d - 1 - j) (by omega) (pow_lt_of hp) := by
  simp only [tablesF]
  rw [List.getElem_append_left (by simpa using hj), List.getElem_cons_succ, List.getElem_ofFn]

theorem get_rest (k : ℕ) (hk : k < 4)
    (h : d + 1 + k < (tablesF (p := p) (N := N) (T := T) d hd hp hT).length) :
    (tablesF (p := p) (N := N) (T := T) d hd hp hT)[d + 1 + k] =
      [slotCompN (N := N) hp, Slice.vertexComponent, bytes.component, byteXor.component][k] := by
  simp only [tablesF]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_cons, List.length_ofFn]
  congr 1
  omega

end

section
variable {d : ℕ}

omit [NeZero N] in
theorem walk_mem {t : ℕ} (ht : t ≤ d) :
    (walkChannelN (p := p) N a t).toRaw ∈ channelsF (p := p) (N := N) (T := T) (a := a) d := by
  simp only [channelsF, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inr ⟨⟨d - t, by omega⟩, by simp only; rw [show d - (d - t) = t by omega]⟩)

omit [NeZero N] in
theorem rest_mem : Slice.vertexChannel.toRaw ∈ channelsF (p := p) (N := N) (T := T) (a := a) d ∧
    bytes.channel.toRaw ∈ channelsF (p := p) (N := N) (T := T) (a := a) d ∧
    byteXor.channel.toRaw ∈ channelsF (p := p) (N := N) (T := T) (a := a) d ∧
    (openChannelF N a T d).toRaw ∈ channelsF (p := p) (N := N) (T := T) (a := a) d := by
  simp [channelsF]

omit p_large_enough [NeZero N] in
theorem verifierF_guar : (verifierF (p := p) (N := N) (a := a) (T := T) d).channelsWithGuarantees =
    [(openChannelF N a T d).toRaw] := by
  simp [verifierF, circuit_norm]

omit p_large_enough [NeZero N] in
theorem verifierF_req : (verifierF (p := p) (N := N) (a := a) (T := T) d).channelsWithRequirements =
    [] := by
  simp [verifierF, circuit_norm]

end

omit [NeZero N] in
theorem lookup_names : (bytes (p := p)).component.circuit.name = "bytes" ∧
    (byteXor (p := p)).component.circuit.name = "byte_xor" ∧
    (bytes (p := p)).channel.toRaw.name = "bytes" ∧ (byteXor (p := p)).channel.toRaw.name = "byte_xor" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The forest ensemble** (any N ≥ 1 slots, a bits, depth d ≤ a, T trees). -/
def ensembleF (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) : Ensemble (F p) (OMsgF N a T) where
  tables := tablesF d hd hp hT
  unique_names := by
    have e : (tablesF (p := p) (N := N) (T := T) d hd hp hT).map (fun t : Component (F p) => t.circuit.name) =
        ("rootF" :: List.ofFn fun i : Fin d => "levelN" ++ toString (d - 1 - i)) ++
          ["slotN", "vertex", "bytes", "byte_xor"] := by
      simp [tablesF, List.map_ofFn, Function.comp_def, frootComp, froot, levelCompN, rowN,
        slotCompN, slotN, Slice.vertexComponent, Slice.row, lookup_names]
    rw [e]
    refine nodup_names (c := 'l') "levelN" "rootF" _ (fun i : Fin d => d - 1 - i)
      (fun i j h => Fin.ext (by simp only at h; omega)) (by decide) (by decide) ?_ ?_ ?_
    all_goals decide
  channels := channelsF d
  unique_channel_names := by
    have e : (channelsF (p := p) (N := N) (T := T) (a := a) d).map (fun c : RawChannel (F p) => c.name) =
        ("openF" :: List.ofFn fun i : Fin (d + 1) => "walkN" ++ toString (d - i)) ++
          ["vertex", "bytes", "byte_xor"] := by
      simp [channelsF, List.map_ofFn, Function.comp_def, walkChannelN, openChannelF, Channel.toRaw,
        Slice.vertexChannel]
      exact ⟨rfl, rfl⟩
    rw [e]
    refine nodup_names (c := 'w') "walkN" "openF" _ (fun i : Fin (d + 1) => d - i)
      (fun i j h => Fin.ext (by simp only at h; omega)) (by decide) (by decide) ?_ ?_ ?_
    all_goals decide
  verifier := verifierF d
  tables_channels := by
    intro t ht c hc
    have hp' := pow_lt_of hp
    obtain ⟨rv, rb, rx, ro⟩ := rest_mem (p := p) (N := N) (T := T) (a := a) (d := d)
    simp only [tablesF, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil,
      or_false] at ht
    rw [GeneralFormalCircuit.channels, List.mem_append] at hc
    rcases ht with (rfl | ⟨i, rfl⟩) | rfl | rfl | rfl | rfl
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq (froot_guar hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact walk_mem le_rfl
      · have h := Proto.mem_of_eq (froot_req hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact ro
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq (level_guar _ _ hp') hc
        simp only [List.mem_cons, List.mem_ofFn] at h
        rcases h with h | ⟨_, h⟩
        · rw [h]; exact walk_mem (by omega)
        · rw [← h]; exact rv
      · have h := Proto.mem_of_eq (level_req _ _ hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact walk_mem (by omega)
    · rcases hc with hc | hc
      · have h := Proto.mem_of_eq slot_guarN hc
        simp at h
      · have h := Proto.mem_of_eq slot_reqN hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h]; exact walk_mem (by omega)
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
    simp only [Verifier.Program.channels, verifierF_guar, verifierF_req, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [hc]; exact (rest_mem (p := p) (N := N) (T := T) (a := a) (d := d)).2.2.2

/-! ### Soundness -/

open Classical in
/-- The channels' rank: `openF` first, then the walk from level d down to level 0, then the vertex
hash and the lookups. Table i pushes only rank-i channels and pulls only channels of higher rank. -/
noncomputable def rankF (d : ℕ) (c : RawChannel (F p)) : ℕ :=
  if c.name = "openF" then 0 else if c.name = "vertex" then d + 2 else if c.name = "bytes" then d + 3
  else if c.name = "byte_xor" then d + 4
  else if h : ∃ t, c.name = "walkN" ++ toString t then d - Nat.find h + 1 else 0

section
variable {d : ℕ}

omit p_large_enough [NeZero N] in
theorem rankF_open : rankF (p := p) d (openChannelF N a T d).toRaw = 0 := by
  rw [rankF, if_pos (show (openChannelF (p := p) N a T d).toRaw.name = "openF" from rfl)]

omit p_large_enough in
theorem rankF_vertex : rankF (p := p) d Slice.vertexChannel.toRaw = d + 2 := by
  rw [rankF, show Slice.vertexChannel.toRaw.name = "vertex" from rfl, if_neg (by decide), if_pos rfl]

theorem rankF_bytes : rankF (p := p) d bytes.channel.toRaw = d + 3 := by
  rw [rankF, (lookup_names (p := p)).2.2.1, if_neg (by decide), if_neg (by decide),
    if_pos rfl]

theorem rankF_byteXor : rankF (p := p) d byteXor.channel.toRaw = d + 4 := by
  rw [rankF, (lookup_names (p := p)).2.2.2, if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos rfl]

omit p_large_enough [NeZero N] in
theorem rankF_walk (t : ℕ) : rankF (p := p) d (walkChannelN N a t).toRaw = d - t + 1 := by
  have hn : (walkChannelN (p := p) N a t).toRaw.name = "walkN" ++ toString t := rfl
  have hw : ("walkN" : String).toList.head? = some 'w' := by decide
  have h : ∃ t', (walkChannelN (p := p) N a t).toRaw.name = "walkN" ++ toString t' := ⟨t, hn⟩
  rw [rankF, hn, if_neg (ne_of_head hw (by decide)), if_neg (ne_of_head hw (by decide)),
    if_neg (ne_of_head hw (by decide)), if_neg (ne_of_head hw (by decide)), ← hn, dif_pos h]
  have hs := Nat.find_spec h
  rw [← name_inj "walkN" (hn.symm.trans hs)]

end

/-- **Ensemble soundness, any N, a, d ≤ a, T.** For any balance check: if a witness for the public
forest opening satisfies all table constraints and balances every channel, the public opening
satisfies `ForestG`: sorted bit positions in the T trees, and a valuation consistent along every
path under FlashProve's vertex hash with the public leaf digests at the leaves and each tree's
public root at its top. -/
theorem soundnessF (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) (balance : Balance (F p)) :
    (ensembleF (N := N) d hd hp hT).Soundness balance (fun _ _ => True) (ForestG d) := by
  have hp' := pow_lt_of hp
  obtain ⟨g4, r4⟩ := (Proto.comp_channels (p := p)).2.2.2.2.2.2
  apply Ensemble.soundness_of_tableSoundness_and_specConsistency
  · apply Ensemble.tableSoundness_of_soundChannels
    apply Proto.soundChannels_of_rank _ (rankF d)
    · intro i hi c hc
      simp only [Air.Flat.ChannelInterface.channelsWithGuarantees_component, ensembleF] at hc
      have hl : i < d + 5 := by simpa [ensembleF, length_tablesF] using hi
      rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ d) ∨ d + 1 ≤ i by omega) with h0 | ⟨h1, h2⟩ | h3
      · subst h0
        rw [get_froot] at hc
        have h := Proto.mem_of_eq (froot_guar hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h, rankF_walk]; omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [get_level j (by omega)] at hc
        have h := Proto.mem_of_eq (level_guar _ _ hp') hc
        simp only [List.mem_cons, List.mem_ofFn] at h
        rcases h with h | ⟨_, h⟩
        · rw [h, rankF_walk]; omega
        · rw [← h, rankF_vertex]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = d + 1 + k := ⟨i - d - 1, by omega⟩
        rw [get_rest k (by omega)] at hc
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · have h := Proto.mem_of_eq slot_guarN hc; simp at h
        · have h := Proto.mem_of_eq g4 hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · rw [rankF_bytes]; omega
          · rw [rankF_byteXor]; omega
        · have h := Proto.mem_of_eq Proto.bytes_guar hc; simp at h
        · have h := Proto.mem_of_eq Proto.byteXor_guar hc; simp at h
    · intro i hi c hc
      simp only [Air.Flat.ChannelInterface.channelsWithRequirements_component, ensembleF] at hc
      have hl : i < d + 5 := by simpa [ensembleF, length_tablesF] using hi
      rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ d) ∨ d + 1 ≤ i by omega) with h0 | ⟨h1, h2⟩ | h3
      · subst h0
        rw [get_froot] at hc
        have h := Proto.mem_of_eq (froot_req hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h, rankF_open]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [get_level j (by omega)] at hc
        have h := Proto.mem_of_eq (level_req _ _ hp') hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rw [h, rankF_walk]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = d + 1 + k := ⟨i - d - 1, by omega⟩
        rw [get_rest k (by omega)] at hc
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
        · have h := Proto.mem_of_eq slot_reqN hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_walk]; omega
        · have h := Proto.mem_of_eq r4 hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_vertex]
        · have h := Proto.mem_of_eq Proto.bytes_req hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_bytes]
        · have h := Proto.mem_of_eq Proto.byteXor_req hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rw [h, rankF_byteXor]
    · exact verifierF_req
    · intro c hc
      simp only [ensembleF, channelsF, List.mem_append, List.mem_cons, List.mem_ofFn,
        List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | ⟨i, rfl⟩) | rfl | rfl | rfl <;> infer_instance
  · intro _ _ _ t ht input data
    simp only [ensembleF, tablesF, List.mem_append, List.mem_cons, List.mem_ofFn,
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
/-- **A forest opening against `runForest`.** Under `ForestG` (what `soundnessF` gives), let φ map
byte digests to the oracle's digests so that FlashProve's vertex hash under cfg becomes g's node
hash, the forest's tree roots be the images of the public roots, its opened leaf numbers strictly
increasing and exactly the slots' positions, and each check's leaf hash under g the image of its
slot's public leaf digest. Then for some `Fo.need` sibling digests, `runForest Fo` says yes under g.
(The hash map φ is the bridge from bytes to `typedOracleFamily`; FlashProve states none,
`Joined/WalkAt.lean`: "Nothing says how g comes from a hash on strings".) -/
theorem runForest_of_forestG {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}
    (g : Fam (typedOracleFamily lam K L)) (Fo : Forest lam L) {d : ℕ} (hFd : Fo.depth = d)
    (hd : d ≤ a) {m : OMsgF N a T (F p)} (hG : ForestG d m) (φ : ByteArray → Dig lam)
    (hφ : ∀ x y, φ (vh (toBA m.cfg) x y) = nodeG g (φ x) (φ y))
    (hR : ∀ x, Fo.treeRoot x = φ (rootOf m x)) (hidx : Fo.idx.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ Fo.idx ↔ ∃ k : Fin N, posN m.b[k] = x)
    (hleaf : ∀ e ∈ Fo.cs, ∀ k : Fin N, posN m.b[k] = e.1 * 2 ^ Fo.depth + e.2.j →
      g OracleName.leaf e.2.inp = φ (toBA m.lf[k])) :
    ∃ s : List (Dig lam), s.length = Fo.need ∧ (runForest (K := K) Fo s).det g = true := by
  subst hFd
  exact runForest_of_walkOK g Fo hd hG.2.1 (walkOK_map _ _ φ hφ hG.2.2.2) (fun k => (hR _).symm)
    hidx hmem hleaf

end

end FlashVerify.Merkle.GridRow
