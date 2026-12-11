import FlashVerify.Lane.Head.MerkleGrid.Check

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2, stage 2b (1): a tree reader that pulls one-slot openings (route B)

Card RC-2 stage 2b (Head lane). RC-1's `tree` reader pulls one `N`-slot message
(`openChannelOf N a`). With one grid slot per row (route B's default, Prox: full-`N` rows are too
wide), the grid pushes 1-slot messages (`slotChannelOf a 1 a`), so a reader of `N` slots pulls `N` of
them and joins them with `joinFB` (`JoinFact`, up to a vertex collision, which is a BLAKE2b
collision by the premise `VertexCollision → Blake2bCollision`).

* `ordC`: the order check of two neighbouring slots (`a` difference bits): `pos[j-1] ≤ pos[j]`.
  RC-1's reader got the order from the `N`-slot message's guarantee; 1-slot guarantees do not give it.
* `treeB … : TreeReaderB cfg start sh key N Coll`: RC-1's slot rows (`RoundChannel.slotC`) and set
  check (`permC`) unchanged, the order check, and `N` pulls of `oneMsg j` (slot `j`'s bits, leaf,
  path, the root, the configuration). Sound (`treeB_sound`): `SlotsOK ∧ TreeOpened` for the joined
  `N`-slot message `omsg` (the same one RC-1's reader pulls), **or** `Coll`.
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel (TIn SlotSpec SlotPA PermOK permIn baOf cfgE cfgF omsg SlotsOK
  TreeOpened TreeSpec)
open FlashVerify.Merkle.GridRow (plE plF plN posN BitsN eval_plE plF_eq castN_inj prev posN_lt)
open FlashVerify.Merkle.Proto (bool_of)
open FlashVerify.Transcript.Call (wordsBA)

/-! ## The order check -/

/-- The order check's cells: the previous slot's bits, the slot's bits, the difference bits, the gate
(`0` for slot 0). -/
structure OIn (a : ℕ) (F : Type) where
  yb : Vector F a
  b : Vector F a
  dl : Vector F a
  g : F
deriving ProvableStruct

section Ord
variable (a : ℕ)

def ordMain (x : Var (OIn a) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach x.dl fun v => assertZero (v * (v - 1))
  assertZero (x.g * (plE x.b a 0 - plE x.yb a 0 - plE x.dl a 0))

instance ordElaborated : ElaboratedCircuit (F P) (OIn a) unit (ordMain a) := by
  elaborate_circuit

/-- **The order check on values**: difference bits, and (gated) `pos = pos_prev + diff`. -/
def OrdOK (x : OIn a (F P)) : Prop :=
  (∀ i : Fin a, x.dl[i] * (x.dl[i] - 1) = 0) ∧ x.g * (plF x.b a 0 - plF x.yb a 0 - plF x.dl a 0) = 0

theorem ordSoundness :
    GeneralFormalCircuit.Soundness (Input := OIn a) (Output := unit) (F P) (ordMain a)
      (fun _ _ => True) (fun x _ _ => OrdOK a x) := by
  circuit_proof_start [ordMain, OrdOK]
  obtain ⟨hyb, hb, hdl, hg⟩ := h_input
  subst hyb hb hdl hg
  obtain ⟨h1, h2⟩ := h_holds
  exact ⟨fun i => by simpa using h1 i, by simpa [eval_plE] using h2⟩

theorem ordCompleteness :
    GeneralFormalCircuit.Completeness (Input := OIn a) (Output := unit) (F P) (ordMain a)
      (fun x _ _ => OrdOK a x) (fun _ _ _ => True) := by
  circuit_proof_start [ordMain, OrdOK]
  obtain ⟨hyb, hb, hdl, hg⟩ := h_input
  subst hyb hb hdl hg
  obtain ⟨h1, h2⟩ := h_assumptions
  exact ⟨fun i => by simpa using h1 i, by simpa [eval_plE] using h2⟩

/-- **The order check**: sound for any witness (`OrdOK`), complete for cells that meet it. -/
def ordC : GeneralFormalCircuit (F P) (OIn a) unit where
  name := "mgOrd"
  main := ordMain a
  elaborated := ordElaborated a
  Spec x _ _ := OrdOK a x
  ProverAssumptions x _ _ := OrdOK a x
  soundness := ordSoundness a
  completeness := ordCompleteness a

variable {a}

/-- **The order check's meaning**: with the gate on and both positions spelled by bits,
`pos_prev ≤ pos` (`2^(a+1) < P`: no wrap-around). -/
theorem ord_le (hA : 2 ^ (a + 1) < P) {x : OIn a (F P)} (h : OrdOK a x) (hg : x.g = 1)
    (hb : BitsN x.b) (hyb : BitsN x.yb) : posN x.yb ≤ posN x.b := by
  obtain ⟨h1, h2⟩ := h
  have hdl : BitsN x.dl := fun i => bool_of (h1 i)
  rw [hg, one_mul, plF_eq hb, plF_eq hyb, plF_eq hdl, sub_sub, sub_eq_zero, ← Nat.cast_add] at h2
  have l1 : plN x.b a 0 < 2 ^ a := posN_lt hb
  have l2 : plN x.yb a 0 < 2 ^ a := posN_lt hyb
  have l3 : plN x.dl a 0 < 2 ^ a := posN_lt hdl
  have hp : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  have e := (castN_inj (by omega) (by omega)).1 h2
  show plN x.yb a 0 ≤ plN x.b a 0
  omega

end Ord

/-! ## The reader -/

/-- **The route-B reader's cells**: RC-1's reader cells `t` and the order check's difference bits
`dl[j]` (slot `j` against slot `j - 1`; `dl[0]` unused). -/
structure JIn (W s8 a nb N : ℕ) (F : Type) where
  t : TIn W s8 a nb N F
  dl : ProvableVector (fields a) N F
deriving ProvableStruct

section Reader
variable {W s8 a nb N : ℕ}

/-- Slot `j`'s order-check cells. -/
def ordIn {F : Type} [Zero F] [One F] (r : JIn W s8 a nb N F) (j : Fin N) : OIn a F :=
  ⟨r.t.b[prev j], r.t.b[j], r.dl[j], if j.val = 0 then 0 else 1⟩

/-- **Slot `j`'s pulled 1-slot message** (configuration cells `cf`): its bits, its leaf, the root, its
path. Exactly a grid row's `slotMsg 0` at `T = 1`, `d = a`. -/
def oneMsg {F : Type} (cf : Vector F 32) (r : TIn W s8 a nb N F) (j : Fin N) : OMsgP 1 a 1 a F :=
  ⟨⟨cf, #v[r.b[j]], #v[r.lf[j]], #v[r.root]⟩, #v[r.paths[j]]⟩

/-- The `N` pulled messages, joined, are RC-1's `N`-slot message. -/
theorem joinVec_oneMsg (cf : Vector (F P) 32) (r : TIn W s8 a nb N (F P)) :
    joinVec cf #v[r.root] (oneMsg cf r) = omsg cf r := by
  simp only [joinVec, oneMsg, omsg]
  congr 1
  · congr 1
    · ext j hj; simp
    · ext j hj; simp
  · ext j hj; simp

theorem eval_ordIn (env : Environment (F P)) (r : Var (JIn W s8 a nb N) (F P)) (j : Fin N) :
    ProvableStruct.eval env (ordIn r j) = ordIn (ProvableStruct.eval env r) j := by
  obtain ⟨⟨slots, salts, b, lf, inv, paths, root, dp, db, S⟩, dl⟩ := r
  by_cases hj : j.val = 0
  · simp [ordIn, hj, circuit_norm, eval_vector]
  · simp [ordIn, hj, circuit_norm, eval_vector]

theorem eval_oneMsg (env : Environment (F P)) (cv : Vector UInt8 32)
    (r : Var (TIn W s8 a nb N) (F P)) (j : Fin N) :
    ProvableStruct.eval env (oneMsg (cfgE cv) r j) = oneMsg (cfgF cv) (ProvableStruct.eval env r) j := by
  obtain ⟨slots, salts, b, lf, inv, paths, root, dp, db, S⟩ := r
  simp [oneMsg, cfgE, cfgF, circuit_norm, eval_vector, explicit_provable_type]

end Reader

section TreeB

variable (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
  (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)

/-- The route-B reader's row: RC-1's slots and set check, the order check, `N` one-slot pulls. -/
def treeBMain (r : Var (JIn sh.W s8 sh.a nb N) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.finRange N) fun j =>
    RoundChannel.slotC sh s8 key sw h4 h64 ha (RoundChannel.slotIn r.t j)
  RoundChannel.permC sh.W N sh.a nb (permIn r.t)
  Circuit.forEach (Vector.finRange N) fun j => ordC sh.a (ordIn r j)
  Circuit.forEach (Vector.finRange N) fun j =>
    (slotChannelOf sh.a 1 sh.a).pull (oneMsg (cfgE cv) r.t j)

instance treeBElaborated : ElaboratedCircuit (F P) (JIn sh.W s8 sh.a nb N) unit
    (treeBMain sh s8 key nb N sw cv h4 h64 ha) := by
  elaborate_circuit

/-- **The route-B reader on values**: every slot's facts, the set check, the order checks, and the
`N` one-slot forest facts. -/
def TreeBSpec (r : JIn sh.W s8 sh.a nb N (F P)) : Prop :=
  (∀ j : Fin N, SlotSpec sh s8 key sw (RoundChannel.slotIn r.t j)) ∧
    PermOK sh.W N sh.a nb (permIn r.t) ∧ (∀ j : Fin N, OrdOK sh.a (ordIn r j)) ∧
    ∀ j : Fin N, ForestGTP sh.a (oneMsg (cfgF cv) r.t j)

/-- What an honest prover's cells satisfy. -/
def TreeBPA (r : JIn sh.W s8 sh.a nb N (F P)) : Prop :=
  (∀ j : Fin N, SlotPA sh s8 key sw (RoundChannel.slotIn r.t j)) ∧
    PermOK sh.W N sh.a nb (permIn r.t) ∧ (∀ j : Fin N, OrdOK sh.a (ordIn r j)) ∧
    ∀ j : Fin N, ForestGTP sh.a (oneMsg (cfgF cv) r.t j)

theorem treeBSoundness :
    GeneralFormalCircuit.Soundness (Input := JIn sh.W s8 sh.a nb N) (Output := unit) (F P)
      (treeBMain sh s8 key nb N sw cv h4 h64 ha) (fun _ _ => True)
      (fun r _ _ => TreeBSpec sh s8 key nb N sw cv r) := by
  circuit_proof_start [treeBMain, RoundChannel.slotC, RoundChannel.permC, ordC, slotChannelOf,
    forestChannelP, TreeBSpec]
  obtain ⟨⟨hsl, hsa, hb, hlf, hinv, hpa, hroot, hdp, hdb, hS⟩, hdl⟩ := h_input
  subst hsl hsa hb hlf hinv hpa hroot hdp hdb hS hdl
  obtain ⟨hSl, hP, hO, hF⟩ := h_holds
  refine ⟨fun j => ?_, ?_, fun j => ?_, fun j => ?_⟩
  · have := hSl j
    rw [RoundChannel.eval_slotIn] at this
    simpa [circuit_norm] using this
  · rw [RoundChannel.eval_permIn] at hP
    simpa [circuit_norm] using hP
  · have := hO j
    rw [eval_ordIn] at this
    simpa [circuit_norm] using this
  · have := hF j
    rw [eval_oneMsg] at this
    simpa [circuit_norm] using this

theorem treeBCompleteness :
    GeneralFormalCircuit.Completeness (Input := JIn sh.W s8 sh.a nb N) (Output := unit) (F P)
      (treeBMain sh s8 key nb N sw cv h4 h64 ha) (fun r _ _ => TreeBPA sh s8 key nb N sw cv r)
      (fun _ _ _ => True) := by
  circuit_proof_start [treeBMain, RoundChannel.slotC, RoundChannel.permC, ordC, slotChannelOf,
    forestChannelP, TreeBPA]
  obtain ⟨⟨hsl, hsa, hb, hlf, hinv, hpa, hroot, hdp, hdb, hS⟩, hdl⟩ := h_input
  subst hsl hsa hb hlf hinv hpa hroot hdp hdb hS hdl
  obtain ⟨hSl, hP, hO, hF⟩ := h_assumptions
  refine ⟨fun j => ?_, ?_, fun j => ?_, fun j => ?_⟩
  · rw [RoundChannel.eval_slotIn]
    simpa [circuit_norm] using hSl j
  · rw [RoundChannel.eval_permIn]
    simpa [circuit_norm] using hP
  · rw [eval_ordIn]
    simpa [circuit_norm] using hO j
  · rw [eval_oneMsg]
    simpa [circuit_norm] using hF j

/-- **The route-B reader row**.

**STORED TREES ONLY.** The leaf-hash start `sw` is a CONSTANT here, which is sound only for trees
whose leaves hash under the configuration's digest (STORED trees, FORMAT.md hash table entry 174).
A SENT (own) tree's start is its chain's run value, per-proof and prover-chosen (FORMAT.md R4.5 case
(a)), while `MainStatementB` fixes one circuit family for all proofs: **sent trees MUST use the
start-from-cells variants in `RoundChannel/SlotStart.lean`** (lead's ruling, 14 Nov). -/
def treeBC : GeneralFormalCircuit (F P) (JIn sh.W s8 sh.a nb N) unit where
  name := "mgReader"
  main := treeBMain sh s8 key nb N sw cv h4 h64 ha
  elaborated := treeBElaborated sh s8 key nb N sw cv h4 h64 ha
  Spec r _ _ := TreeBSpec sh s8 key nb N sw cv r
  ProverAssumptions r _ _ := TreeBPA sh s8 key nb N sw cv r
  soundness := treeBSoundness sh s8 key nb N sw cv h4 h64 ha
  completeness := treeBCompleteness sh s8 key nb N sw cv h4 h64 ha

end TreeB

/-! ## Its meaning: opened, or a collision -/

section Meaning

variable {sh : Fmt.Shape} {s8 key nb N : ℕ} {sw : Vector UInt64 4} {cv : Vector UInt8 32}

/-- **The route-B reader's soundness.** Its row spec gives RC-1's `SlotsOK` and `TreeOpened` for the
joined `N`-slot message (real Merkle openings: `TreeOpened.forest` is `ForestGTP`), or a
`Blake2bCollision` (through `joinFB`, from the premise `hB`). -/
theorem treeB_sound {Blake2bCollision : Prop}
    (hB : ∀ c : ByteArray, VertexCollision c → Blake2bCollision) [NeZero N] (hN : N < P)
    (han : sh.a ≤ nb) (hnb : 2 ^ nb < P) (hA : 2 ^ (sh.a + 1) < P) (hkey : key < P)
    (r : JIn sh.W s8 sh.a nb N (F P)) (h : TreeBSpec sh s8 key nb N sw cv r) :
    (SlotsOK key sh.a (r.t.dp.toList.map posOf) r.t.slots.toList ∧
      TreeOpened (baOf cv) (wordsBA sw.toList) (digestOf r.t.root) sh r.t.slots
        (fun j => wordsBA ((r.t.salts[j]).toList.map wordOf)) (omsg (cfgF cv) r.t)) ∨
      Blake2bCollision := by
  obtain ⟨hS, hP, hO, hF⟩ := h
  have hbits : ∀ j : Fin N, BitsN r.t.b[j] := fun j => by
    obtain ⟨V, ⟨hb, -⟩, -⟩ := hF j
    simpa [oneMsg] using hb 0
  have hsort : Monotone fun j : Fin N => posN (oneMsg (cfgF cv) r.t j).base.b[0] := by
    refine Merkle.GridRow.mono_of_prev fun j hj => ?_
    have := ord_le hA (hO j) (by simp [ordIn, Nat.pos_iff_ne_zero.1 hj]) (hbits j) (hbits (prev j))
    simpa [ordIn, oneMsg] using this
  rcases joinFB hB (cfgF cv) #v[r.t.root] (oneMsg (cfgF cv) r.t) (Nat.le_refl _)
    (fun _ => rfl) (fun _ => rfl) hF hsort with hJ | hC
  · rw [joinVec_oneMsg] at hJ
    exact Or.inl (RoundChannel.tree_sound hN han hnb hA hkey r.t ⟨hS, hP, hJ⟩)
  · exact Or.inr hC

end Meaning

/-! ## The package (what a kind plugs in, as RC-1's `TreeReader`) -/

/-- **A route-B tree reader**: as RC-1's `TreeReader`, but it pulls one 1-slot opening per slot
(`oneOf i j`, on `slotChannelOf sh.a 1 sh.a`), so its soundness ends in `TreeOpened` for the joined
message `msgOf i` **or** `Coll` (the main theorem's `Blake2bCollision`). -/
structure TreeReaderB (cfg start : ByteArray) (sh : Fmt.Shape) (key N : ℕ) (Coll : Prop) where
  In : TypeMap
  [instIn : ProvableType In]
  slotsOf : In (F P) → Vector (ColCells sh.W (F P)) N
  possOf : In (F P) → List ℕ
  saltsOf : In (F P) → Fin N → ByteArray
  rootIn : In (F P) → ByteArray
  /-- the pulled 1-slot messages -/
  oneOf : In (F P) → Fin N → OMsgP 1 sh.a 1 sh.a (F P)
  /-- the joined `N`-slot message (a value; `= joinVec … (oneOf i)`) -/
  msgOf : In (F P) → RoundChannel.OpenMsgOf N sh.a (F P)
  circuit : GeneralFormalCircuit (F P) In unit
  assume : ∀ i data, circuit.Assumptions i data
  sound : ∀ (i : In (F P)) (o : unit (F P)) (data : ProverData (F P)), circuit.Spec i o data →
    (SlotsOK key sh.a (possOf i) (slotsOf i).toList ∧
      TreeOpened cfg start (rootIn i) sh (slotsOf i) (saltsOf i) (msgOf i)) ∨ Coll

attribute [instance] TreeReaderB.instIn

/-- **The route-B tree reader** for one tree of shape `sh`, `N` slots (as RC-1's `tree`). -/
def treeB {Blake2bCollision : Prop} (hB : ∀ c : ByteArray, VertexCollision c → Blake2bCollision)
    (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
    (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)
    (hN : N < P) (han : sh.a ≤ nb) (hnb : 2 ^ nb < P) (hA : 2 ^ (sh.a + 1) < P) (hkey : key < P) :
    TreeReaderB (baOf cv) (wordsBA sw.toList) sh key N Blake2bCollision where
  In := JIn sh.W s8 sh.a nb N
  slotsOf i := i.t.slots
  possOf i := i.t.dp.toList.map posOf
  saltsOf i j := wordsBA ((i.t.salts[j]).toList.map wordOf)
  rootIn i := digestOf i.t.root
  oneOf i := oneMsg (cfgF cv) i.t
  msgOf i := omsg (cfgF cv) i.t
  circuit := treeBC sh s8 key nb N sw cv h4 h64 ha
  assume _ _ := trivial
  sound i _ _ h := treeB_sound hB hN han hnb hA hkey i h

end FlashVerify.Lane.Head.MerkleGrid
