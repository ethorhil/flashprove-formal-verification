import FlashVerify.Lane.Prox.RecordSelect
import FlashVerify.Lane.Prox.RecordNat
import FlashVerify.Lane.Enc.ReadOldLive

/-!
# PX-R3: live switch reads from part-state cells

The SW-3d interface is imported from Encoding's ReadOldLive, including its
LiveRep and the separate advice predicate. This module contains the source
representation and checked indexed reads, producing Encoding's own LiveRep.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace FlashVerify.Lane.Prox.PartState.Live
open FlashVerify.E3
open FlashVerify.Lane.Enc.ReadOld.Live
open OnBytes
open _root_.Tw.K2 (SwIn)

/-! ## A scalar read, with a checked prefix and an arbitrary default

The second extension coordinate carries presence, so a zero data cell remains
distinguishable from an absent entry. All indices are cells, never layout
parameters. RecordSelect computes the selectors and prefix masks.
-/

structure ReadInput (n : Nat) (F : Type) where
  count : F
  index : F
  fallback : F
  data : Vector F n
deriving ProvableStruct

def packed {n : Nat} {E : Type} [Zero E] [One E] (data : Vector E n) : Vector (Ext E) n :=
  data.map fun v => ⟨v, 1, 0⟩

theorem packed_eval {n : Nat} (env : Environment (F P)) (data : Vector (Expression (F P)) n) :
    eval env (packed data) = packed (data.map env) := by
  ext j hj
  rw [← getElem_eval_vector]
  rw [ProvableStruct.eval_eq_eval]
  simp [packed, Record.ext_eval, circuit_norm]

def readMain (n : Nat) (hn : n ≤ P) (x : Var (ReadInput n) (F P)) :
    Circuit (F P) (Expression (F P)) := do
  let a ← Record.clip n hn ⟨x.count, packed x.data⟩
  let o ← Record.select n ⟨x.index, a⟩
  return o.c0 + (1 - o.c1) * x.fallback

instance readElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (ReadInput n) field (readMain n hn) := by
  elaborate_circuit

def readValue {n : Nat} (x : ReadInput n (F P)) : F P :=
  (x.data.toList.take x.count.val).getD x.index.val x.fallback

theorem read_value {n : Nat} (hn : n ≤ P) (x : ReadInput n (F P))
    (a : Vector (Ext (F P)) n) (o : Ext (F P))
    (ha : Record.clipSpec ⟨x.count, packed x.data⟩ a)
    (ho : Record.selectSpec ⟨x.index, a⟩ o) :
    o.c0 + (1 - o.c1) * x.fallback = readValue x := by
  have hs := ho
  rw [Record.selectSpec, Record.selectSum_getD hn] at hs
  by_cases hi : x.index.val < n
  · have hget : a.toList.getD x.index.val ⟨0, 0, 0⟩ = a[x.index.val] := by
      simp [List.getD_eq_getElem?_getD, hi]
    have hc' := ha ⟨x.index.val, hi⟩
    simp only [Fin.getElem_fin] at hc'
    rw [hget, hc'] at hs
    by_cases hc : x.index.val < x.count.val
    · rw [if_pos hc] at hs
      have h0 := congrArg Code.Cubic.c0 hs
      have h1 := congrArg Code.Cubic.c1 hs
      simp only [toE, packed, Vector.getElem_map] at h0 h1
      simp [h0, h1, readValue, List.getD_eq_getElem?_getD, List.getElem?_take, hi, hc]
    · rw [if_neg hc] at hs
      have h0 := congrArg Code.Cubic.c0 hs
      have h1 := congrArg Code.Cubic.c1 hs
      simp only [toE, Code.Cubic.zero_c0, Code.Cubic.zero_c1] at h0 h1
      simp [h0, h1, readValue, List.getD_eq_getElem?_getD, List.getElem?_take, hi, hc]
  · have hget : a.toList.getD x.index.val ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hget] at hs
    have h0 := congrArg Code.Cubic.c0 hs
    have h1 := congrArg Code.Cubic.c1 hs
    simp only [toE] at h0 h1
    simp [h0, h1, readValue, List.getD_eq_getElem?_getD, List.getElem?_take, hi]

theorem read_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (Input := ReadInput n) (Output := field) (F P) (readMain n hn)
      (fun _ => True) (fun x o => o = readValue x) := by
  circuit_proof_start [readMain, Record.clip, Record.select]
  obtain ⟨hc, hi, hf, hd⟩ := h_input
  obtain ⟨ha, ho⟩ := h_holds
  apply read_value hn ⟨input_count, input_index, input_fallback, input_data⟩ _ _ ?_ ho
  simpa only [Record.clipSpec, Fin.getElem_fin, packed_eval, ← eval_vector, hd] using ha

theorem read_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (Input := ReadInput n) (Output := field) (F P) (readMain n hn)
      (fun _ => True) := by
  circuit_proof_start [readMain, Record.clip, Record.select]

def read (n : Nat) (hn : n ≤ P) : FormalCircuit (F P) (ReadInput n) field where
  main := readMain n hn
  Spec x o := o = readValue x
  soundness := read_soundness n hn
  completeness := read_completeness n hn

/-! ## Source cells

`N` is a capacity, shared here by the four independently sized source arrays.
The layout's four lengths remain independent. The tree's key is its array
index; the selected tree key in LiveIn is a free cell. Groups are zero padded;
tree part IDs are padded with the first part, including the empty-tree zero.
-/

structure OracleCells (G : Nat) (F : Type) where
  mainRows : F
  maskRows : F
  answers : F
  gLen : F
  g : Vector F G
deriving ProvableStruct

structure TreeCells (NP : Nat) (F : Type) where
  nParts : F
  oneList : F
  lists : F
  logN : F
  parts : Vector F NP
deriving ProvableStruct

structure PlaceCells (F : Type) where
  tree : F
  part : F
deriving ProvableStruct

structure Cells (N NP G : Nat) (F : Type) where
  s : ScalC F
  fresh : F
  members : Vector F N
  mem : Vector (MemC F) N
  oracleCount : F
  placeCount : F
  treeCount : F
  oracles : Vector (OracleCells G F) N
  places : Vector (PlaceCells F) N
  trees : Vector (TreeCells NP F) N
deriving ProvableStruct

def optionAbs (tag value : F P) : Option Nat := if tag = 1 then some value.val else none
def oracleAbs {G : Nat} (x : OracleCells G (F P)) : Oracle where
  shape := { mainRows := x.mainRows.val, maskRows := x.maskRows.val, answers := x.answers.val }
  groups := (x.g.toList.take x.gLen.val).map ZMod.val
def treeAbs {NP : Nat} (x : TreeCells NP (F P)) : Tree where
  shape := { logN := x.logN.val }
  parts := (x.parts.toList.take x.nParts.val).toArray.map ZMod.val
  oneList := decide (x.oneList = 1)
  lists := x.lists.val
def statementAbs {N NP G : Nat} (x : Cells N NP G (F P)) : Statement where
  oracles := (x.oracles.toList.take x.oracleCount.val).toArray.map oracleAbs
def bookAbs {N NP G : Nat} (x : Cells N NP G (F P)) : TreeBook where
  trees := (x.trees.toList.take x.treeCount.val).toArray.map treeAbs
  place := (x.places.toList.take x.placeCount.val).toArray.map fun p => (p.tree.val, p.part.val)
def layoutAbs {N NP G : Nat} (x : Cells N NP G (F P)) : GroupLayout where
  k := x.s.k.val
  h := x.s.h.val
  members := (x.members.toList.take x.s.memSize.val).toArray.map ZMod.val
  kept := (x.mem.toList.take x.s.keptSize.val).toArray.map fun a => decide (a.kept = 1)
  mainFirst := (x.mem.toList.take x.s.mfSize.val).toArray.map fun a => optionAbs a.mfS a.mfV
  maskFirst := (x.mem.toList.take x.s.kfSize.val).toArray.map fun a => optionAbs a.kfS a.kfV

/-- Root representation: every source array row, at its fixed natural key.
These are data equalities, with no selected lookup, guard or verdict premise.
Fields not read by SW-3d are framed out. Counts are checked separately below.
-/
structure OracleRep {G : Nat} (x : OracleCells G (F P)) (S : Statement) (o : Nat) : Prop where
  mainRows : x.mainRows.val = mainRowsOf S o
  maskRows : x.maskRows.val = maskRowsOf S o
  answers : x.answers.val = answersOf S o
  gLen : x.gLen.val = (groupsOf S o).length
  g : ∀ j : Fin G, x.g[j].val = (groupsOf S o).getD j 0

structure SourceTreeRep {NP : Nat} (x : TreeCells NP (F P)) (B : TreeBook) (t : Nat) : Prop where
  nParts : x.nParts.val = (treeAt B t).parts.size
  oneList : x.oneList.val = bn (treeAt B t).oneList
  lists : x.lists.val = (treeAt B t).lists
  logN : x.logN.val = (treeAt B t).shape.logN
  parts : ∀ p : Fin NP, x.parts[p].val = partAt (treeAt B t) p

structure PartStateRep {N NP G : Nat} (a : Cells N NP G (F P)) (i : SwIn) : Prop where
  scal : ScalRep a.s i.old
  fresh : a.fresh.val = i.old.fresh
  oracleCount : a.oracleCount.val = i.st.oracles.size
  placeCount : a.placeCount.val = i.book.place.size
  treeCount : a.treeCount.val = i.book.trees.size
  members : ∀ w : Fin N, a.members[w].val = i.old.layout.members.getD w 0
  mem : ∀ w : Fin N, MemRep a.mem[w] i.old.layout w
  oracles : ∀ o : Fin N, OracleRep a.oracles[o] i.st o
  places : ∀ o : Fin N, a.places[o].tree.val = ((i.book.place[o]?).getD (0, 0)).1 ∧
    a.places[o].part.val = ((i.book.place[o]?).getD (0, 0)).2
  trees : ∀ t : Fin N, SourceTreeRep a.trees[t] i.book t

/-- Exact scalar read against a root array. In particular the out-of-range
case needs no successful-lookup hypothesis. The capacity is checked, not an
assumption about the selected cell index. -/
theorem read_array {N : Nat} {α : Type} (rows : Array α) (d : α) (f : α → Nat)
    (count index fallback : F P) (data : Vector (F P) N)
    (hcount : count.val = rows.size) (hcap : count.val ≤ N)
    (hdefault : fallback.val = f d)
    (hdata : ∀ k : Fin N, data[k].val = f (rows.getD k d)) :
    (readValue ⟨count, index, fallback, data⟩).val = f (rows.getD index.val d) := by
  by_cases hi : index.val < rows.size
  · have hin : index.val < N := by omega
    simpa [readValue, List.getD_eq_getElem?_getD, List.getElem?_take, hin,
      show index.val < count.val by omega] using hdata ⟨index.val, hin⟩
  · simp [readValue, List.getD_eq_getElem?_getD, List.getElem?_take,
      show ¬index.val < count.val by omega, Array.getD, hi, hdefault]

def q {N : Nat} {E : Type} [Zero E] (count index : E) (data : Vector E N) : ReadInput N E :=
  ⟨count, index, 0, data⟩

def presentQ {N : Nat} {E : Type} [Zero E] [One E] (count index : E) : ReadInput N E :=
  q count index (Vector.replicate N 1)

theorem read_present {N : Nat} {α : Type} (rows : Array α) (count index : F P)
    (hcount : count.val = rows.size) (hcap : count.val ≤ N) :
    (readValue (presentQ (N := N) count index)).val = bn (rows[index.val]?).isSome := by
  by_cases hi : index.val < rows.size
  · have hin : index.val < N := by omega
    simp [readValue, presentQ, q, List.getD_eq_getElem?_getD, List.getElem?_take,
      hin, show index.val < count.val by omega, Array.getElem?_eq_getElem hi, bn, ZMod.val_one]
  · simp [readValue, presentQ, q, List.getD_eq_getElem?_getD, List.getElem?_take,
      show ¬index.val < count.val by omega,
      Array.getElem?_eq_none (by omega : rows.size ≤ index.val), bn]

/-! ## Read assertions and their batch circuit -/

abbrev Query (N : Nat) := ProvablePair (ReadInput N) field

def queryMain (N : Nat) (hN : N ≤ P) (x : Var (Query N) (F P)) : Circuit (F P) Unit := do
  let value ← read N hN x.1
  assertZero (x.2 - value)

instance queryElaborated (N : Nat) (hN : N ≤ P) :
    ElaboratedCircuit (F P) (Query N) unit (queryMain N hN) := by
  elaborate_circuit

def QuerySpec {N : Nat} (x : ReadInput N (F P) × F P) : Prop := x.2 = readValue x.1

theorem query_soundness (N : Nat) (hN : N ≤ P) :
    GeneralFormalCircuit.Soundness (Input := Query N) (Output := unit) (F P) (queryMain N hN)
      (fun _ _ => True) (fun x _ _ => QuerySpec x) := by
  circuit_proof_start [queryMain, read]
  obtain ⟨hr, he⟩ := h_holds
  rw [← h_input]
  exact (sub_eq_zero.1 he).trans hr

theorem query_completeness (N : Nat) (hN : N ≤ P) :
    GeneralFormalCircuit.Completeness (Input := Query N) (Output := unit) (F P) (queryMain N hN)
      (fun x _ _ => QuerySpec x) (fun x _ _ => QuerySpec x) := by
  circuit_proof_start [queryMain, read]
  have hr := h_env
  refine ⟨?_, h_assumptions⟩
  rw [← h_input] at h_assumptions
  change env.toEnvironment input_var.2 = readValue (ProvableStruct.eval env.toEnvironment input_var.1)
    at h_assumptions
  rw [hr]
  exact sub_eq_zero.mpr h_assumptions

def query (N : Nat) (hN : N ≤ P) : GeneralFormalCircuit (F P) (Query N) unit where
  main := queryMain N hN
  Assumptions _ _ := True
  Spec x _ _ := QuerySpec x
  ProverAssumptions x _ _ := QuerySpec x
  ProverSpec x _ _ := QuerySpec x
  soundness := query_soundness N hN
  completeness := query_completeness N hN

def batchMain (N Q : Nat) (hN : N ≤ P) (x : Var (ProvableVector (Query N) Q) (F P)) :
    Circuit (F P) Unit := do
  Circuit.forEach x fun r => query N hN r

instance batchElaborated (N Q : Nat) (hN : N ≤ P) :
    ElaboratedCircuit (F P) (ProvableVector (Query N) Q) unit (batchMain N Q hN) := by
  elaborate_circuit

def BatchSpec {N Q : Nat} (x : Vector (ReadInput N (F P) × F P) Q) : Prop :=
  ∀ k : Fin Q, QuerySpec x[k]

theorem query_eval {N : Nat} (env : Environment (F P)) (v : Var (Query N) (F P)) :
    eval env v = (ProvableStruct.eval env v.1, env v.2) := by
  simp only [circuit_norm, explicit_provable_type]

theorem batch_soundness (N Q : Nat) (hN : N ≤ P) :
    GeneralFormalCircuit.Soundness (Input := ProvableVector (Query N) Q) (Output := unit) (F P)
      (batchMain N Q hN) (fun _ _ => True) (fun x _ _ => BatchSpec x) := by
  circuit_proof_start [batchMain, query]
  intro k
  have h := h_holds k
  have he := getElem_eval_vector env input_var k.val k.isLt
  rw [h_input] at he
  rw [query_eval] at he
  simpa only [he, Fin.getElem_fin] using h

theorem batch_completeness (N Q : Nat) (hN : N ≤ P) :
    GeneralFormalCircuit.Completeness (Input := ProvableVector (Query N) Q) (Output := unit) (F P)
      (batchMain N Q hN) (fun x _ _ => BatchSpec x) (fun x _ _ => BatchSpec x) := by
  circuit_proof_start [batchMain, query]
  refine ⟨?_, h_assumptions⟩
  intro k
  have he := getElem_eval_vector env.toEnvironment input_var k.val k.isLt
  rw [h_input] at he
  rw [query_eval] at he
  simpa only [he, Fin.getElem_fin] using h_assumptions k

def batch (N Q : Nat) (hN : N ≤ P) :
    GeneralFormalCircuit (F P) (ProvableVector (Query N) Q) unit where
  main := batchMain N Q hN
  Assumptions _ _ := True
  Spec x _ _ := BatchSpec x
  ProverAssumptions x _ _ := BatchSpec x
  ProverSpec x _ _ := BatchSpec x
  soundness := batch_soundness N Q hN
  completeness := batch_completeness N Q hN

/-! ## Selected cells and exact upstream values -/

structure Capacities {N NP G : Nat} (a : Cells N NP G (F P)) : Prop where
  members : a.s.memSize.val ≤ N
  kept : a.s.keptSize.val ≤ N
  mainFirst : a.s.mfSize.val ≤ N
  maskFirst : a.s.kfSize.val ≤ N
  oracles : a.oracleCount.val ≤ N
  places : a.placeCount.val ≤ N
  trees : a.treeCount.val ≤ N

def memberQ {N NP G : Nat} {E : Type} [Zero E] (a : Cells N NP G E) (w : E) : ReadInput N E :=
  q a.s.memSize w a.members
def memQ {N NP G : Nat} {E : Type} [Zero E] (a : Cells N NP G E) (w : E) :
    MemC (ReadInput N E) :=
  ⟨q a.s.keptSize w (a.mem.map (·.kept)), q a.s.mfSize w (a.mem.map (·.mfS)),
    q a.s.mfSize w (a.mem.map (·.mfV)), q a.s.kfSize w (a.mem.map (·.kfS)),
    q a.s.kfSize w (a.mem.map (·.kfV))⟩
def memRead {N NP G : Nat} (a : Cells N NP G (F P)) (w : F P) : MemC (F P) :=
  let r := memQ a w
  ⟨readValue r.kept, readValue r.mfS, readValue r.mfV, readValue r.kfS, readValue r.kfV⟩

def slotQ {N NP G : Nat} {E : Type} [Zero E] [One E] (a : Cells N NP G E) (o : E) :
    Vector (ReadInput N E) 5 :=
  #v[presentQ a.placeCount o, q a.placeCount o (a.places.map (·.tree)),
    presentQ a.oracleCount o, q a.oracleCount o (a.oracles.map (·.mainRows)),
    q a.oracleCount o (a.oracles.map (·.maskRows))]
def slotRead {N NP G : Nat} (a : Cells N NP G (F P)) (o : F P) : SlotC (F P) :=
  let r := slotQ a o
  ⟨o, readValue r[0], readValue r[1], readValue r[2], readValue r[3], readValue r[4]⟩

def partQ {N NP G : Nat} {E : Type} [Zero E] (a : Cells N NP G E) (o : E) :
    Vector (ReadInput N E) (2 + G) :=
  #v[q a.oracleCount o (a.oracles.map (·.answers)),
    q a.oracleCount o (a.oracles.map (·.gLen))] ++
    Vector.ofFn (fun j : Fin G => q a.oracleCount o (a.oracles.map fun c => c.g[j]))
def partRead {N NP G : Nat} (a : Cells N NP G (F P)) (o : F P) : PartC G (F P) :=
  ⟨o, readValue (q a.oracleCount o (a.oracles.map (·.answers))),
    readValue (q a.oracleCount o (a.oracles.map (·.gLen))),
    Vector.ofFn fun j : Fin G => readValue (q a.oracleCount o (a.oracles.map fun c => c.g[j]))⟩

def treeQ {N NP G : Nat} {E : Type} [Zero E] [One E] (a : Cells N NP G E) (t : E) :
    Vector (ReadInput N E) 5 :=
  #v[presentQ a.treeCount t, q a.treeCount t (a.trees.map (·.nParts)),
    q a.treeCount t (a.trees.map (·.oneList)), q a.treeCount t (a.trees.map (·.lists)),
    q a.treeCount t (a.trees.map (·.logN))]
def partKeyQ {N NP G : Nat} {E : Type} [Zero E] (a : Cells N NP G E) (t : E) (p : Fin NP) :
    ReadInput N E := q a.treeCount t (a.trees.map fun c => c.parts[p])
def treeRead {N NP G : Nat} (a : Cells N NP G (F P)) (t : F P) : TreeC NP G (F P) :=
  let r := treeQ a t
  ⟨t, readValue r[0], readValue r[1], readValue r[2], readValue r[3], readValue r[4],
    Vector.ofFn fun p : Fin NP => partRead a (readValue (partKeyQ a t p))⟩

theorem member_read {N NP G : Nat} {a : Cells N NP G (F P)} {i : SwIn}
    (R : PartStateRep a i) (C : Capacities a) (w : F P) :
    (readValue (memberQ a w)).val = i.old.layout.members.getD w.val 0 := by
  exact read_array _ 0 id _ w 0 a.members R.scal.memSize C.members rfl R.members

theorem mem_read {N NP G : Nat} {a : Cells N NP G (F P)} {i : SwIn}
    (R : PartStateRep a i) (C : Capacities a) (w : F P) :
    MemRep (memRead a w) i.old.layout w.val := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply read_array i.old.layout.kept false bn _ w 0 _ R.scal.keptSize C.kept rfl
    intro k; simpa using (R.mem k).kept
  · apply read_array i.old.layout.mainFirst none (fun v => bn v.isSome) _ w 0 _
      R.scal.mfSize C.mainFirst rfl
    intro k; simpa using (R.mem k).mfS
  · apply read_array i.old.layout.mainFirst none (fun v => v.getD 0) _ w 0 _
      R.scal.mfSize C.mainFirst rfl
    intro k; simpa using (R.mem k).mfV
  · apply read_array i.old.layout.maskFirst none (fun v => bn v.isSome) _ w 0 _
      R.scal.kfSize C.maskFirst rfl
    intro k; simpa using (R.mem k).kfS
  · apply read_array i.old.layout.maskFirst none (fun v => v.getD 0) _ w 0 _
      R.scal.kfSize C.maskFirst rfl
    intro k; simpa using (R.mem k).kfV

theorem mainRows_getD (S : Statement) (o : Nat) :
    mainRowsOf S o = (S.oracles.getD o default).shape.mainRows := by
  cases h : S.oracles[o]? <;> simp [mainRowsOf, Array.getD_eq_getD_getElem?, h]
  rfl
theorem maskRows_getD (S : Statement) (o : Nat) :
    maskRowsOf S o = (S.oracles.getD o default).shape.maskRows := by
  cases h : S.oracles[o]? <;> simp [maskRowsOf, Array.getD_eq_getD_getElem?, h]
  rfl
theorem answers_getD (S : Statement) (o : Nat) :
    answersOf S o = (S.oracles.getD o default).shape.answers := by
  cases h : S.oracles[o]? <;> simp [answersOf, Array.getD_eq_getD_getElem?, h]
  rfl
theorem groups_getD (S : Statement) (o : Nat) :
    groupsOf S o = (S.oracles.getD o default).groups := by
  cases h : S.oracles[o]? <;> simp [groupsOf, Array.getD_eq_getD_getElem?, h]
  rfl

theorem treeAt_getD (B : TreeBook) (t : Nat) : treeAt B t = B.trees.getD t default := by
  simp only [treeAt, Array.getD_eq_getD_getElem?]

theorem slot_read {N NP G : Nat} {a : Cells N NP G (F P)} {i : SwIn}
    (R : PartStateRep a i) (C : Capacities a) (o : F P) :
    SlotRep (slotRead a o) i.st i.book o.val := by
  refine ⟨rfl, read_present _ _ _ R.placeCount C.places, ?_,
    read_present _ _ _ R.oracleCount C.oracles, ?_, ?_⟩
  · change (readValue (q a.placeCount o (a.places.map (·.tree)))).val = _
    have h := read_array i.book.place (0, 0) Prod.fst _ o 0 (a.places.map (·.tree)) R.placeCount C.places rfl
      (fun k => by simpa [Array.getD_eq_getD_getElem?] using (R.places k).1)
    simpa [Array.getD_eq_getD_getElem?] using h
  · change (readValue (q a.oracleCount o (a.oracles.map (·.mainRows)))).val = _
    rw [mainRows_getD]
    apply read_array i.st.oracles default (fun v => v.shape.mainRows) _ o 0 _
      R.oracleCount C.oracles rfl
    intro k; simpa [mainRows_getD] using (R.oracles k).mainRows
  · change (readValue (q a.oracleCount o (a.oracles.map (·.maskRows)))).val = _
    rw [maskRows_getD]
    apply read_array i.st.oracles default (fun v => v.shape.maskRows) _ o 0 _
      R.oracleCount C.oracles rfl
    intro k; simpa [maskRows_getD] using (R.oracles k).maskRows

theorem part_read {N NP G : Nat} {a : Cells N NP G (F P)} {i : SwIn}
    (R : PartStateRep a i) (C : Capacities a) (o : F P) :
    PartRep (partRead a o) i.st o.val := by
  refine ⟨rfl, ?_, ?_, fun j => ?_⟩
  · rw [answers_getD]
    apply read_array i.st.oracles default (fun v => v.shape.answers) _ o 0 _
      R.oracleCount C.oracles rfl
    intro k; simpa [answers_getD] using (R.oracles k).answers
  · rw [groups_getD]
    apply read_array i.st.oracles default (fun v => v.groups.length) _ o 0 _
      R.oracleCount C.oracles rfl
    intro k; simpa [groups_getD] using (R.oracles k).gLen
  · simp only [partRead, Vector.getElem_ofFn, Fin.getElem_fin]
    rw [groups_getD]
    apply read_array i.st.oracles default (fun v => v.groups.getD j 0) _ o 0 _
      R.oracleCount C.oracles rfl
    intro k; simpa [groups_getD] using (R.oracles k).g j

theorem partKey_read {N NP G : Nat} {a : Cells N NP G (F P)} {i : SwIn}
    (R : PartStateRep a i) (C : Capacities a) (t : F P) (p : Fin NP) :
    (readValue (partKeyQ a t p)).val = partAt (treeAt i.book t.val) p := by
  rw [treeAt_getD]
  apply read_array i.book.trees default (fun v => partAt v p) _ t 0 _
    R.treeCount C.trees rfl
  intro k; simpa [treeAt_getD] using (R.trees k).parts p

theorem tree_read {N NP G : Nat} {a : Cells N NP G (F P)} {i : SwIn}
    (R : PartStateRep a i) (C : Capacities a) (t : F P) :
    TreeRep (treeRead a t) i.st i.book := by
  refine ⟨read_present _ _ _ R.treeCount C.trees, ?_, ?_, ?_, ?_, fun p => ?_⟩
  · dsimp only [treeRead, treeQ]
    rw [treeAt_getD]
    apply read_array i.book.trees default (fun v => v.parts.size) _ t 0 _
      R.treeCount C.trees rfl
    intro k; simpa [treeAt, Array.getD_eq_getD_getElem?] using (R.trees k).nParts
  · dsimp only [treeRead, treeQ]
    rw [treeAt_getD]
    apply read_array i.book.trees default (fun v => bn v.oneList) _ t 0 _
      R.treeCount C.trees rfl
    intro k; simpa [treeAt, Array.getD_eq_getD_getElem?] using (R.trees k).oneList
  · dsimp only [treeRead, treeQ]
    rw [treeAt_getD]
    apply read_array i.book.trees default (fun v => v.lists) _ t 0 _
      R.treeCount C.trees rfl
    intro k; simpa [treeAt, Array.getD_eq_getD_getElem?] using (R.trees k).lists
  · dsimp only [treeRead, treeQ]
    rw [treeAt_getD]
    apply read_array i.book.trees default (fun v => v.shape.logN) _ t 0 _
      R.treeCount C.trees rfl
    intro k; simpa [treeAt, Array.getD_eq_getD_getElem?] using (R.trees k).logN
  · have h := part_read R C (readValue (partKeyQ a t p))
    rw [partKey_read R C t p] at h
    simpa only [treeRead, Fin.getElem_fin, Vector.getElem_ofFn] using h

/-- The concrete selected cells. The advice and tree keys remain free inputs.
There is no kp/hp/L index on SW-3d's LiveRep; those parameterize LiveSpec only.
-/
def selectLive {N NP G : Nat} (m nT : Nat) (a : Cells N NP G (F P))
    (keys : Vector (F P) nT) (madv : Vector (MemA (F P)) m) (tadv : Vector (TreeA G (F P)) nT) :
    LiveIn m nT NP G (F P) :=
  ⟨a.s, Vector.ofFn (fun w : Fin m => memRead a (w.val : F P)),
    Vector.ofFn (fun w : Fin m => slotRead a (readValue (memberQ a (w.val : F P)))),
    slotRead a a.fresh, keys.map (treeRead a), madv, tadv⟩

theorem liveRep_selectLive {N m nT NP G : Nat} {a : Cells N NP G (F P)} {i : SwIn}
    (hm : m ≤ P) (R : PartStateRep a i) (C : Capacities a)
    (keys : Vector (F P) nT) (ma : Vector (MemA (F P)) m) (ta : Vector (TreeA G (F P)) nT) :
    LiveRep (selectLive m nT a keys ma ta) i := by
  refine ⟨R.scal, fun w => ?_, fun w => ?_, ?_, fun s => ?_⟩
  · have h := mem_read R C (w.val : F P)
    simpa [selectLive, ZMod.val_natCast_of_lt (show w.val < P by omega)] using h
  · have h := slot_read R C (readValue (memberQ a (w.val : F P)))
    rw [member_read R C, ZMod.val_natCast_of_lt (show w.val < P by omega)] at h
    simpa [selectLive] using h
  · have h := slot_read R C a.fresh
    rw [R.fresh] at h
    exact h
  · simpa [selectLive] using tree_read R C keys[s]

/-- Soundness of all selected live-record cells, with the exact SW-3d type.
The equality is supplied by the read-query assertions, not by an upstream
predicate or a successful lookup. See query_soundness and batch_soundness.
-/
theorem liveRep_of_select_eq {N m nT NP G : Nat} {a : Cells N NP G (F P)}
    {x : LiveIn m nT NP G (F P)} {i : SwIn} (hm : m ≤ P)
    (R : PartStateRep a i) (C : Capacities a)
    (hreads : x = selectLive m nT a (x.tree.map (·.key)) x.madv x.tadv) : LiveRep x i := by
  rw [hreads]
  exact liveRep_selectLive hm R C _ _ _

/-! The query lists contain only cell expressions. In particular no .val,
upstream record, or witness-dependent layout occurs in their construction. -/

def memQueries {N NP G : Nat} {E : Type} [Zero E] (a : Cells N NP G E) (w : E) (y : MemC E) :
    List (ReadInput N E × E) :=
  let r := memQ a w
  [(r.kept, y.kept), (r.mfS, y.mfS), (r.mfV, y.mfV), (r.kfS, y.kfS), (r.kfV, y.kfV)]
def slotQueries {N NP G : Nat} {E : Type} [Zero E] [One E] (a : Cells N NP G E) (y : SlotC E) :
    List (ReadInput N E × E) :=
  let r := slotQ a y.key
  [(r[0], y.placed), (r[1], y.tree), (r[2], y.stated), (r[3], y.mainRows), (r[4], y.maskRows)]
def partQueries {N NP G : Nat} {E : Type} [Zero E] (a : Cells N NP G E) (y : PartC G E) :
    List (ReadInput N E × E) :=
  [(q a.oracleCount y.key (a.oracles.map (·.answers)), y.answers),
    (q a.oracleCount y.key (a.oracles.map (·.gLen)), y.gLen)] ++
    List.ofFn (fun j : Fin G => (q a.oracleCount y.key (a.oracles.map fun c => c.g[j]), y.g[j]))
def treeQueries {N NP G : Nat} {E : Type} [Zero E] [One E] (a : Cells N NP G E)
    (y : TreeC NP G E) : List (ReadInput N E × E) :=
  let r := treeQ a y.key
  [(r[0], y.treeIn), (r[1], y.nParts), (r[2], y.oneList), (r[3], y.lists), (r[4], y.logN)] ++
    (List.ofFn fun p : Fin NP =>
      (partKeyQ a y.key p, y.parts[p].key) :: partQueries a y.parts[p]).flatten

def queryList {N m nT NP G : Nat} {E : Type} [Zero E] [One E] [NatCast E]
    (a : Cells N NP G E) (x : LiveIn m nT NP G E) : List (ReadInput N E × E) :=
  (List.ofFn fun w : Fin m =>
    (memberQ a (w.val : E), x.slot[w].key) :: memQueries a (w.val : E) x.mem[w] ++
      slotQueries a x.slot[w]).flatten ++ slotQueries a x.fresh ++
    (List.ofFn fun s : Fin nT => treeQueries a x.tree[s]).flatten

def queryCount (m nT NP G : Nat) : Nat := m * 11 + 5 + nT * (5 + NP * (3 + G))

theorem queryList_length {N m nT NP G : Nat} {E : Type} [Zero E] [One E] [NatCast E]
    (a : Cells N NP G E) (x : LiveIn m nT NP G E) :
    (queryList a x).length = queryCount m nT NP G := by
  simp [queryList, memQueries, slotQueries, treeQueries, partQueries, queryCount,
    List.length_flatten, List.map_ofFn, Function.comp_def]
  ring

def queries {N m nT NP G : Nat} {E : Type} [Zero E] [One E] [NatCast E]
    (a : Cells N NP G E) (x : LiveIn m nT NP G E) :
    Vector (ReadInput N E × E) (queryCount m nT NP G) :=
  ⟨(queryList a x).toArray, by simpa using queryList_length a x⟩

theorem batchSpec_queries {N m nT NP G : Nat} (a : Cells N NP G (F P))
    (x : LiveIn m nT NP G (F P)) :
    BatchSpec (queries a x) ↔ ∀ r ∈ queryList a x, QuerySpec r := by
  constructor
  · intro h r hr
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hr
    have h' := h ⟨j, by simpa [← queryList_length a x] using hj⟩
    simpa [queries, he] using h'
  · intro h j
    apply h
    exact List.getElem_mem (by simpa [queryList_length a x] using j.isLt)

theorem memQueries_iff {N NP G : Nat} (a : Cells N NP G (F P)) (w : F P) (y : MemC (F P)) :
    (∀ r ∈ memQueries a w y, QuerySpec r) ↔ y = memRead a w := by
  cases y
  simp [memQueries, memRead, QuerySpec, MemC.mk.injEq]

theorem slotQueries_iff {N NP G : Nat} (a : Cells N NP G (F P)) (y : SlotC (F P)) :
    (∀ r ∈ slotQueries a y, QuerySpec r) ↔ y = slotRead a y.key := by
  cases y
  simp [slotQueries, slotRead, QuerySpec, SlotC.mk.injEq]

theorem partQueries_iff {N NP G : Nat} (a : Cells N NP G (F P)) (y : PartC G (F P)) :
    (∀ r ∈ partQueries a y, QuerySpec r) ↔ y = partRead a y.key := by
  simp only [partQueries, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    forall_const, false_implies,
    List.forall_mem_ofFn_iff, and_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    cases y
    congr 1
    all_goals first
      | exact h1
      | exact h2
      | (ext j hj; simpa [partRead, QuerySpec] using h3 ⟨j, hj⟩)
  · intro h
    rw [h]
    simp [partRead, QuerySpec]

theorem treeQueries_iff {N NP G : Nat} (a : Cells N NP G (F P)) (y : TreeC NP G (F P)) :
    (∀ r ∈ treeQueries a y, QuerySpec r) ↔ y = treeRead a y.key := by
  simp only [treeQueries, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    forall_const, false_implies,
    List.forall_mem_flatten, List.forall_mem_ofFn_iff, partQueries_iff, and_true]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hp⟩
    cases y
    congr 1
    all_goals first
      | exact h1
      | exact h2
      | exact h3
      | exact h4
      | exact h5
      | (ext j hj
         obtain ⟨hk, hr⟩ := hp ⟨j, hj⟩
         change _ = readValue _ at hk
         simp only [Fin.getElem_fin] at hk hr
         simpa only [treeRead, Fin.getElem_fin, Vector.getElem_ofFn, hk] using hr)
  · intro h
    rw [h]
    simp only [treeRead, Fin.getElem_fin, Vector.getElem_ofFn]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

structure ReadChecks {N m nT NP G : Nat} (a : Cells N NP G (F P))
    (x : LiveIn m nT NP G (F P)) : Prop where
  scal : x.s = a.s
  fresh : x.fresh.key = a.fresh
  reads : BatchSpec (queries a x)

theorem select_eq_of_checks {N m nT NP G : Nat} {a : Cells N NP G (F P)}
    {x : LiveIn m nT NP G (F P)} (H : ReadChecks a x) :
    x = selectLive m nT a (x.tree.map (·.key)) x.madv x.tadv := by
  have hr := (batchSpec_queries a x).1 H.reads
  simp only [queryList, List.forall_mem_append, List.forall_mem_flatten,
    List.forall_mem_ofFn_iff, List.forall_mem_cons, memQueries_iff, slotQueries_iff,
    treeQueries_iff] at hr
  obtain ⟨⟨hm, hf⟩, ht⟩ := hr
  cases x
  congr 1
  · exact H.scal
  · ext j hj
    simpa [selectLive] using (hm ⟨j, hj⟩).1.2
  · ext j hj
    obtain ⟨⟨hk, _⟩, hs⟩ := hm ⟨j, hj⟩
    change _ = readValue _ at hk
    simp only [Fin.getElem_fin] at hk hs
    simpa only [selectLive, Fin.getElem_fin, Vector.getElem_ofFn, hk] using hs
  · have hfkey := H.fresh
    dsimp only at hfkey
    simpa only [hfkey] using hf
  · ext j hj
    simpa [selectLive] using ht ⟨j, hj⟩

/-- All SW-3d LiveRep fields, obtained from the source array cells through
RecordSelect. No predicate value, successful read, or bound on a read key is
assumed. The seven source capacities are checked by bound below.
-/
theorem liveRep_of_partState {N m nT NP G : Nat} {a : Cells N NP G (F P)}
    {x : LiveIn m nT NP G (F P)} {i : SwIn} (hm : m ≤ P)
    (R : PartStateRep a i) (C : Capacities a) (H : ReadChecks a x) : LiveRep x i :=
  liveRep_of_select_eq hm R C (select_eq_of_checks H)

/-! ## Checked capacities -/

def boundMain (cap : Nat) (count : Expression (F P)) : Circuit (F P) Unit := do
  let bad ← Record.natLT ⟨Expression.const (cap : F P), count⟩
  assertZero (bad - 0)

instance boundElaborated (cap : Nat) : ElaboratedCircuit (F P) field unit (boundMain cap) := by
  elaborate_circuit

theorem bound_soundness (cap : Nat) (hc : cap < 2 ^ 32) :
    GeneralFormalCircuit.Soundness (Input := field) (Output := unit) (F P) (boundMain cap)
      (fun _ _ => True) (fun count _ _ => count.val ≤ cap) := by
  circuit_proof_start [boundMain, Record.natLT]
  obtain ⟨⟨_, _⟩, hb⟩ := h_holds.1
  have hcap : (cap : F P).val = cap := ZMod.val_natCast_of_lt
    (lt_trans hc (Record.record_pow_lt 32 (by omega)))
  simp only [hcap] at hb
  by_contra hn
  rw [if_pos (by omega : cap < input.val)] at hb
  exact one_ne_zero (hb.symm.trans h_holds.2)

theorem bound_completeness (cap : Nat) (hc : cap < 2 ^ 32) :
    GeneralFormalCircuit.Completeness (Input := field) (Output := unit) (F P) (boundMain cap)
      (fun count _ _ => count.val ≤ cap) (fun count _ _ => count.val ≤ cap) := by
  circuit_proof_start [boundMain, Record.natLT]
  have hcap : (cap : F P).val = cap := ZMod.val_natCast_of_lt
    (lt_trans hc (Record.record_pow_lt 32 (by omega)))
  have hs : Record.natSmall (⟨(cap : F P), input⟩ : Record.NatCompare (F P)) :=
    ⟨by simpa [hcap] using hc, by dsimp only; omega⟩
  refine ⟨⟨hs, ?_⟩, h_assumptions⟩
  have ho := (h_env hs).2
  simpa [hcap, show ¬cap < input.val by omega] using ho

def bound (cap : Nat) (hc : cap < 2 ^ 32) : GeneralFormalCircuit (F P) field unit where
  main := boundMain cap
  Assumptions _ _ := True
  Spec count _ _ := count.val ≤ cap
  ProverAssumptions count _ _ := count.val ≤ cap
  ProverSpec count _ _ := count.val ≤ cap
  soundness := bound_soundness cap hc
  completeness := bound_completeness cap hc

def counts {N NP G : Nat} {E : Type} (a : Cells N NP G E) : Vector E 7 :=
  #v[a.s.memSize, a.s.keptSize, a.s.mfSize, a.s.kfSize, a.oracleCount, a.placeCount, a.treeCount]

theorem capacities_iff {N NP G : Nat} (a : Cells N NP G (F P)) :
    Capacities a ↔ ∀ k : Fin 7, (counts a)[k].val ≤ N := by
  constructor
  · intro h k
    have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨
        k.val = 6 := by omega
    rcases hk with hk | hk | hk | hk | hk | hk | hk <;>
      simp only [Fin.getElem_fin, hk, counts] <;> first
      | exact h.members | exact h.kept | exact h.mainFirst | exact h.maskFirst
      | exact h.oracles | exact h.places | exact h.trees
  · intro h
    exact ⟨h ⟨0, by omega⟩, h ⟨1, by omega⟩, h ⟨2, by omega⟩,
      h ⟨3, by omega⟩, h ⟨4, by omega⟩, h ⟨5, by omega⟩, h ⟨6, by omega⟩⟩

/-! ## Completeness for the same representation -/

theorem cell_same {a b : F P} {v : Nat} (ha : a.val = v) (hb : b.val = v) : a = b :=
  ZMod.val_injective P (ha.trans hb.symm)

theorem scal_rep_unique {x y : ScalC (F P)} {o : SingleRows}
    (R : ScalRep x o) (S : ScalRep y o) : x = y := by
  cases x; cases y
  simp only [ScalC.mk.injEq]
  exact ⟨cell_same R.masks S.masks, cell_same R.k S.k, cell_same R.h S.h,
    cell_same R.gammaLen S.gammaLen, cell_same R.memSize S.memSize,
    cell_same R.keptSize S.keptSize, cell_same R.mfSize S.mfSize,
    cell_same R.kfSize S.kfSize, cell_same R.keptRows S.keptRows⟩

theorem mem_rep_unique {x y : MemC (F P)} {l : GroupLayout} {w : Nat}
    (R : MemRep x l w) (S : MemRep y l w) : x = y := by
  cases x; cases y
  simp only [MemC.mk.injEq]
  exact ⟨cell_same R.kept S.kept, cell_same R.mfS S.mfS, cell_same R.mfV S.mfV,
    cell_same R.kfS S.kfS, cell_same R.kfV S.kfV⟩

theorem slot_rep_unique {x y : SlotC (F P)} {s : Statement} {b : TreeBook} {o : Nat}
    (R : SlotRep x s b o) (S : SlotRep y s b o) : x = y := by
  cases x; cases y
  simp only [SlotC.mk.injEq]
  exact ⟨cell_same R.key S.key, cell_same R.placed S.placed, cell_same R.tree S.tree,
    cell_same R.stated S.stated, cell_same R.mainRows S.mainRows, cell_same R.maskRows S.maskRows⟩

theorem part_rep_unique {G : Nat} {x y : PartC G (F P)} {s : Statement} {o : Nat}
    (R : PartRep x s o) (S : PartRep y s o) : x = y := by
  cases x; cases y
  simp only [PartC.mk.injEq]
  refine ⟨cell_same R.key S.key, cell_same R.answers S.answers, cell_same R.gLen S.gLen, ?_⟩
  ext j hj
  exact cell_same (R.g ⟨j, hj⟩) (S.g ⟨j, hj⟩)

theorem tree_rep_unique {NP G : Nat} {x y : TreeC NP G (F P)} {s : Statement} {b : TreeBook}
    (hk : x.key = y.key) (R : TreeRep x s b) (S : TreeRep y s b) : x = y := by
  cases x with
  | mk key ti np ol ls ln ps =>
    cases y with
    | mk key' ti' np' ol' ls' ln' ps' =>
      dsimp only at hk
      subst key'
      simp only [TreeC.mk.injEq]
      refine ⟨True.intro, cell_same R.treeIn S.treeIn, cell_same R.nParts S.nParts,
        cell_same R.oneList S.oneList, cell_same R.lists S.lists, cell_same R.logN S.logN, ?_⟩
      ext j hj
      exact part_rep_unique (R.parts ⟨j, hj⟩) (S.parts ⟨j, hj⟩)

theorem live_rep_unique {m nT NP G : Nat} {x y : LiveIn m nT NP G (F P)} {i : SwIn}
    (R : LiveRep x i) (S : LiveRep y i) (hk : x.tree.map (·.key) = y.tree.map (·.key))
    (hma : x.madv = y.madv) (hta : x.tadv = y.tadv) : x = y := by
  cases x; cases y
  simp only [LiveIn.mk.injEq]
  refine ⟨scal_rep_unique R.scal S.scal, ?_, ?_, slot_rep_unique R.fresh S.fresh, ?_, hma, hta⟩
  · ext j hj; exact mem_rep_unique (R.mem ⟨j, hj⟩) (S.mem ⟨j, hj⟩)
  · ext j hj; exact slot_rep_unique (R.slot ⟨j, hj⟩) (S.slot ⟨j, hj⟩)
  · ext j hj
    apply tree_rep_unique _ (R.tree ⟨j, hj⟩) (S.tree ⟨j, hj⟩)
    simpa using congrArg (fun v => v[j]) hk

theorem checks_selectLive {N m nT NP G : Nat} (a : Cells N NP G (F P))
    (keys : Vector (F P) nT) (ma : Vector (MemA (F P)) m) (ta : Vector (TreeA G (F P)) nT) :
    ReadChecks a (selectLive m nT a keys ma ta) := by
  refine ⟨rfl, rfl, (batchSpec_queries _ _).2 ?_⟩
  simp only [queryList, List.forall_mem_append, List.forall_mem_flatten,
    List.forall_mem_ofFn_iff, List.forall_mem_cons, memQueries_iff, slotQueries_iff, treeQueries_iff]
  simp [selectLive, slotRead, treeRead, QuerySpec]

theorem checks_of_liveRep {N m nT NP G : Nat} {a : Cells N NP G (F P)}
    {x : LiveIn m nT NP G (F P)} {i : SwIn} (hm : m ≤ P)
    (R : PartStateRep a i) (C : Capacities a) (S : LiveRep x i) : ReadChecks a x := by
  have he : x = selectLive m nT a (x.tree.map (·.key)) x.madv x.tadv := by
    apply live_rep_unique S (liveRep_selectLive hm R C _ _ _) _ rfl rfl
    ext j hj
    simp [selectLive, treeRead]
  rw [he]
  exact checks_selectLive _ _ _ _

/-- Soundness and completeness on the identical SW-3d LiveRep. Honest tree
key coverage, nonempty parts and the shared-groups bound remain LiveFits,
exactly as in Encoding; none is added to this soundness theorem. -/
theorem liveRep_iff_checks {N m nT NP G : Nat} {a : Cells N NP G (F P)}
    {x : LiveIn m nT NP G (F P)} {i : SwIn} (hm : m ≤ P)
    (R : PartStateRep a i) (C : Capacities a) : LiveRep x i ↔ ReadChecks a x :=
  ⟨checks_of_liveRep hm R C, liveRep_of_partState hm R C⟩

/-! ## One checked bundle for composition

The three bundle inputs must be wired with bundleOf. That constructor contains
only arithmetic and fixed vector/list operations, so it is available on circuit
expressions too. The circuit checks the seven capacities, all indexed reads,
and the ten direct scalar equalities; its soundness assumes True.
-/

def equations {N m nT NP G : Nat} {E : Type} [Sub E]
    (a : Cells N NP G E) (x : LiveIn m nT NP G E) : Vector E 10 :=
  #v[x.s.masks - a.s.masks, x.s.k - a.s.k, x.s.h - a.s.h,
    x.s.gammaLen - a.s.gammaLen, x.s.memSize - a.s.memSize, x.s.keptSize - a.s.keptSize,
    x.s.mfSize - a.s.mfSize, x.s.kfSize - a.s.kfSize, x.s.keptRows - a.s.keptRows,
    x.fresh.key - a.fresh]

theorem equations_iff {N m nT NP G : Nat} (a : Cells N NP G (F P))
    (x : LiveIn m nT NP G (F P)) :
    (∀ j : Fin 10, (equations a x)[j] = 0) ↔ x.s = a.s ∧ x.fresh.key = a.fresh := by
  constructor
  · intro h
    have h0 := sub_eq_zero.1 (h ⟨0, by omega⟩)
    have h1 := sub_eq_zero.1 (h ⟨1, by omega⟩)
    have h2 := sub_eq_zero.1 (h ⟨2, by omega⟩)
    have h3 := sub_eq_zero.1 (h ⟨3, by omega⟩)
    have h4 := sub_eq_zero.1 (h ⟨4, by omega⟩)
    have h5 := sub_eq_zero.1 (h ⟨5, by omega⟩)
    have h6 := sub_eq_zero.1 (h ⟨6, by omega⟩)
    have h7 := sub_eq_zero.1 (h ⟨7, by omega⟩)
    have h8 := sub_eq_zero.1 (h ⟨8, by omega⟩)
    have h9 := sub_eq_zero.1 (h ⟨9, by omega⟩)
    refine ⟨?_, h9⟩
    cases hx : x.s
    cases ha : a.s
    simp only [hx, ha, equations] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    congr 1
  · rintro ⟨hs, hf⟩
    have he : equations a x = Vector.replicate 10 0 := by simp [equations, hs, hf]; rfl
    intro j; simp [he]

structure Bundle (N Q : Nat) (F : Type) where
  reads : ProvableVector (Query N) Q F
  counts : Vector F 7
  equations : Vector F 10
deriving ProvableStruct

def bundleOf {N m nT NP G : Nat} {E : Type} [Zero E] [One E] [NatCast E] [Sub E]
    (a : Cells N NP G E) (x : LiveIn m nT NP G E) : Bundle N (queryCount m nT NP G) E :=
  ⟨queries a x, counts a, equations a x⟩

def BundleSpec {N Q : Nat} (b : Bundle N Q (F P)) : Prop :=
  BatchSpec b.reads ∧ (∀ j : Fin 7, b.counts[j].val ≤ N) ∧
    ∀ j : Fin 10, b.equations[j] = 0

def bundleMain (N Q : Nat) (hN : N < 2 ^ 32) (b : Var (Bundle N Q) (F P)) :
    Circuit (F P) Unit := do
  batch N Q (le_trans (Nat.le_of_lt hN) (Nat.le_of_lt (Record.record_pow_lt 32 (by omega)))) b.reads
  Circuit.forEach b.counts fun c => bound N hN c
  Circuit.forEach b.equations fun e => assertZero (e - 0)

instance bundleElaborated (N Q : Nat) (hN : N < 2 ^ 32) :
    ElaboratedCircuit (F P) (Bundle N Q) unit (bundleMain N Q hN) := by
  elaborate_circuit

theorem field_at {n : Nat} (env : Environment (F P)) (xs : Vector (Expression (F P)) n)
    (ys : Vector (F P) n) (h : xs.map env = ys) (j : Fin n) : env xs[j] = ys[j] := by
  simpa using congrArg (fun v : Vector (F P) n => v[j]) h

theorem bundle_soundness (N Q : Nat) (hN : N < 2 ^ 32) :
    GeneralFormalCircuit.Soundness (Input := Bundle N Q) (Output := unit) (F P)
      (bundleMain N Q hN) (fun _ _ => True) (fun b _ _ => BundleSpec b) := by
  circuit_proof_start [bundleMain, batch, bound]
  obtain ⟨hr, hc, he⟩ := h_holds
  obtain ⟨er, ec, ee⟩ := h_input
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · simpa only [er] using hr
  · have hj := field_at env _ _ ec j
    simpa only [Fin.getElem_fin, ← hj] using hc j
  · have hj := field_at env _ _ ee j
    simpa only [Fin.getElem_fin, ← hj, sub_zero] using he j

theorem bundle_completeness (N Q : Nat) (hN : N < 2 ^ 32) :
    GeneralFormalCircuit.Completeness (Input := Bundle N Q) (Output := unit) (F P)
      (bundleMain N Q hN) (fun b _ _ => BundleSpec b) (fun b _ _ => BundleSpec b) := by
  circuit_proof_start [bundleMain, batch, bound]
  have hA := h_assumptions
  obtain ⟨hr, hc, he⟩ := hA
  obtain ⟨er, ec, ee⟩ := h_input
  refine ⟨⟨?_, fun j => ?_, fun j => ?_⟩, h_assumptions⟩
  · simpa only [er] using hr
  · have hj := field_at env.toEnvironment _ _ ec j
    simpa only [Fin.getElem_fin, ← hj] using hc j
  · have hj := field_at env.toEnvironment _ _ ee j
    simpa only [Fin.getElem_fin, ← hj, sub_zero] using he j

def circuit (N Q : Nat) (hN : N < 2 ^ 32) : GeneralFormalCircuit (F P) (Bundle N Q) unit where
  main := bundleMain N Q hN
  Assumptions _ _ := True
  Spec b _ _ := BundleSpec b
  ProverAssumptions b _ _ := BundleSpec b
  ProverSpec b _ _ := BundleSpec b
  soundness := bundle_soundness N Q hN
  completeness := bundle_completeness N Q hN

theorem bundleOf_spec_iff {N m nT NP G : Nat} (a : Cells N NP G (F P))
    (x : LiveIn m nT NP G (F P)) :
    BundleSpec (bundleOf a x) ↔ Capacities a ∧ ReadChecks a x := by
  change (BatchSpec (queries a x) ∧ (∀ j : Fin 7, (counts a)[j].val ≤ N) ∧
    ∀ j : Fin 10, (equations a x)[j] = 0) ↔ _
  rw [← capacities_iff, equations_iff]
  constructor
  · rintro ⟨hr, hc, hs, hf⟩; exact ⟨hc, hs, hf, hr⟩
  · rintro ⟨hc, hs, hf, hr⟩; exact ⟨hr, hc, hs, hf⟩

theorem liveRep_of_bundle {N m nT NP G : Nat} {a : Cells N NP G (F P)}
    {x : LiveIn m nT NP G (F P)} {i : SwIn} (hm : m ≤ P)
    (R : PartStateRep a i) (B : BundleSpec (bundleOf a x)) : LiveRep x i := by
  obtain ⟨C, H⟩ := (bundleOf_spec_iff a x).1 B
  exact liveRep_of_partState hm R C H

theorem bundle_of_liveRep {N m nT NP G : Nat} {a : Cells N NP G (F P)}
    {x : LiveIn m nT NP G (F P)} {i : SwIn} (hm : m ≤ P)
    (R : PartStateRep a i) (C : Capacities a) (S : LiveRep x i) : BundleSpec (bundleOf a x) :=
  (bundleOf_spec_iff a x).2 ⟨C, checks_of_liveRep hm R C S⟩

/-! ## Source metadata validation

Run metadata on metadataOf before decoding/reading a source state. It checks
the inner active lengths, Boolean tags and the zero payload of absent options.
The outer seven lengths are checked by circuit. Padding is data in
PartStateRep: groups use zero and tree part slots repeat part 0.
-/

def tagCount (N : Nat) : Nat := N * 5 + N

structure Metadata (N : Nat) (F : Type) where
  groups : Vector F N
  parts : Vector F N
  tags : Vector F (tagCount N)
deriving ProvableStruct

def metadataOf {N NP G : Nat} {E : Type} [Zero E] [One E] [Sub E] [Mul E]
    (a : Cells N NP G E) : Metadata N E :=
  ⟨a.oracles.map (·.gLen), a.trees.map (·.nParts),
    (a.mem.map fun v => #v[v.kept * (v.kept - 1), v.mfS * (v.mfS - 1),
      (1 - v.mfS) * v.mfV, v.kfS * (v.kfS - 1), (1 - v.kfS) * v.kfV]).flatten ++
      a.trees.map (fun v => v.oneList * (v.oneList - 1))⟩

def MetadataSpec {N : Nat} (NP G : Nat) (a : Metadata N (F P)) : Prop :=
  (∀ j : Fin N, a.groups[j].val ≤ G) ∧ (∀ j : Fin N, a.parts[j].val ≤ NP) ∧
    ∀ j : Fin (tagCount N), a.tags[j] = 0

def metadataMain (N NP G : Nat) (hNP : NP < 2 ^ 32) (hG : G < 2 ^ 32)
    (a : Var (Metadata N) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach a.groups fun len => bound G hG len
  Circuit.forEach a.parts fun len => bound NP hNP len
  Circuit.forEach a.tags fun e => assertZero (e - 0)

instance metadataElaborated (N NP G : Nat) (hNP : NP < 2 ^ 32) (hG : G < 2 ^ 32) :
    ElaboratedCircuit (F P) (Metadata N) unit (metadataMain N NP G hNP hG) := by
  elaborate_circuit

theorem metadata_soundness (N NP G : Nat) (hNP : NP < 2 ^ 32) (hG : G < 2 ^ 32) :
    GeneralFormalCircuit.Soundness (Input := Metadata N) (Output := unit) (F P)
      (metadataMain N NP G hNP hG) (fun _ _ => True) (fun a _ _ => MetadataSpec NP G a) := by
  circuit_proof_start [metadataMain, bound]
  obtain ⟨hg, hp, ht⟩ := h_holds
  obtain ⟨eg, ep, et⟩ := h_input
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · have hj := field_at env _ _ eg j
    simpa only [Fin.getElem_fin, ← hj] using hg j
  · have hj := field_at env _ _ ep j
    simpa only [Fin.getElem_fin, ← hj] using hp j
  · have hj := field_at env _ _ et j
    simpa only [Fin.getElem_fin, ← hj, sub_zero] using ht j

theorem metadata_completeness (N NP G : Nat) (hNP : NP < 2 ^ 32) (hG : G < 2 ^ 32) :
    GeneralFormalCircuit.Completeness (Input := Metadata N) (Output := unit) (F P)
      (metadataMain N NP G hNP hG) (fun a _ _ => MetadataSpec NP G a)
      (fun a _ _ => MetadataSpec NP G a) := by
  circuit_proof_start [metadataMain, bound]
  have hA := h_assumptions
  obtain ⟨hg, hp, ht⟩ := hA
  obtain ⟨eg, ep, et⟩ := h_input
  refine ⟨⟨fun j => ?_, fun j => ?_, fun j => ?_⟩, h_assumptions⟩
  · have hj := field_at env.toEnvironment _ _ eg j
    simpa only [Fin.getElem_fin, ← hj] using hg j
  · have hj := field_at env.toEnvironment _ _ ep j
    simpa only [Fin.getElem_fin, ← hj] using hp j
  · have hj := field_at env.toEnvironment _ _ et j
    simpa only [Fin.getElem_fin, ← hj, sub_zero] using ht j

def metadata (N NP G : Nat) (hNP : NP < 2 ^ 32) (hG : G < 2 ^ 32) :
    GeneralFormalCircuit (F P) (Metadata N) unit where
  main := metadataMain N NP G hNP hG
  Assumptions _ _ := True
  Spec a _ _ := MetadataSpec NP G a
  ProverAssumptions a _ _ := MetadataSpec NP G a
  ProverSpec a _ _ := MetadataSpec NP G a
  soundness := metadata_soundness N NP G hNP hG
  completeness := metadata_completeness N NP G hNP hG

theorem bit_of_gate {b : F P} (h : b * (b - 1) = 0) : b = 0 ∨ b = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- No non-Boolean option tag, or nonzero absent payload, can be used to
manufacture a different upstream default. -/
theorem option_decode {tag value : F P} (hb : tag * (tag - 1) = 0)
    (hz : (1 - tag) * value = 0) :
    tag.val = bn (optionAbs tag value).isSome ∧ value.val = (optionAbs tag value).getD 0 := by
  rcases bit_of_gate hb with ht | ht
  · subst tag
    simp only [sub_zero, one_mul] at hz
    subst value
    simp [optionAbs, bn]
  · subst tag
    simp [optionAbs, bn, ZMod.val_one]

theorem oracle_decode_length {G : Nat} (a : OracleCells G (F P)) (h : a.gLen.val ≤ G) :
    (oracleAbs a).groups.length = a.gLen.val := by
  simp [oracleAbs, Nat.min_eq_left h]

theorem tree_decode_length {NP : Nat} (a : TreeCells NP (F P)) (h : a.nParts.val ≤ NP) :
    (treeAbs a).parts.size = a.nParts.val := by
  simp [treeAbs, Nat.min_eq_left h]

abbrev FullInput (N Q : Nat) := ProvablePair (Bundle N Q) (Metadata N)

def fullMain (N Q NP G : Nat) (hN : N < 2 ^ 32) (hNP : NP < 2 ^ 32) (hG : G < 2 ^ 32)
    (x : Var (FullInput N Q) (F P)) : Circuit (F P) Unit := do
  metadata N NP G hNP hG x.2
  circuit N Q hN x.1

instance fullElaborated (N Q NP G : Nat) (hN : N < 2 ^ 32) (hNP : NP < 2 ^ 32)
    (hG : G < 2 ^ 32) :
    ElaboratedCircuit (F P) (FullInput N Q) unit (fullMain N Q NP G hN hNP hG) := by
  elaborate_circuit

def FullSpec {N Q : Nat} (NP G : Nat) (x : FullInput N Q (F P)) : Prop :=
  MetadataSpec NP G x.2 ∧ BundleSpec x.1

theorem full_soundness (N Q NP G : Nat) (hN : N < 2 ^ 32) (hNP : NP < 2 ^ 32)
    (hG : G < 2 ^ 32) :
    GeneralFormalCircuit.Soundness (Input := FullInput N Q) (Output := unit) (F P)
      (fullMain N Q NP G hN hNP hG) (fun _ _ => True) (fun x _ _ => FullSpec NP G x) := by
  circuit_proof_start [fullMain, metadata, circuit]
  rw [← h_input]
  exact h_holds

theorem full_completeness (N Q NP G : Nat) (hN : N < 2 ^ 32) (hNP : NP < 2 ^ 32)
    (hG : G < 2 ^ 32) :
    GeneralFormalCircuit.Completeness (Input := FullInput N Q) (Output := unit) (F P)
      (fullMain N Q NP G hN hNP hG) (fun x _ _ => FullSpec NP G x)
      (fun x _ _ => FullSpec NP G x) := by
  circuit_proof_start [fullMain, metadata, circuit]
  refine ⟨?_, h_assumptions⟩
  rw [← h_input] at h_assumptions
  exact h_assumptions

/-- All source-tag/length checks followed by the live reads, in one circuit. -/
def fullCircuit (N Q NP G : Nat) (hN : N < 2 ^ 32) (hNP : NP < 2 ^ 32) (hG : G < 2 ^ 32) :
    GeneralFormalCircuit (F P) (FullInput N Q) unit where
  main := fullMain N Q NP G hN hNP hG
  Assumptions _ _ := True
  Spec x _ _ := FullSpec NP G x
  ProverAssumptions x _ _ := FullSpec NP G x
  ProverSpec x _ _ := FullSpec NP G x
  soundness := full_soundness N Q NP G hN hNP hG
  completeness := full_completeness N Q NP G hN hNP hG

def fullOf {N m nT NP G : Nat} {E : Type} [Zero E] [One E] [NatCast E] [Sub E] [Mul E]
    (a : Cells N NP G E) (x : LiveIn m nT NP G E) : FullInput N (queryCount m nT NP G) E :=
  (bundleOf a x, metadataOf a)

theorem liveRep_of_full {N m nT NP G : Nat} {a : Cells N NP G (F P)}
    {x : LiveIn m nT NP G (F P)} {i : SwIn} (hm : m ≤ P)
    (R : PartStateRep a i) (H : FullSpec NP G (fullOf a x)) : LiveRep x i :=
  liveRep_of_bundle hm R H.2

theorem full_of_liveRep {N m nT NP G : Nat} {a : Cells N NP G (F P)}
    {x : LiveIn m nT NP G (F P)} {i : SwIn} (hm : m ≤ P)
    (R : PartStateRep a i) (C : Capacities a) (M : MetadataSpec NP G (metadataOf a))
    (S : LiveRep x i) : FullSpec NP G (fullOf a x) :=
  ⟨M, bundle_of_liveRep hm R C S⟩

/-! A source state may need larger capacities than the opened trees' SW-3d
view (for example, a different message can have a longer groups list). Taking
fixed prefixes preserves LiveRep; it never truncates the recorded lengths.
Thus the source's global bounds need not strengthen Encoding's LiveFits.
-/

def narrowPart {SG : Nat} (G : Nat) (hG : G ≤ SG) {E : Type} (p : PartC SG E) : PartC G E :=
  ⟨p.key, p.answers, p.gLen, Vector.ofFn fun j : Fin G => p.g[j.val]'(by omega)⟩

def narrowTree {SP SG : Nat} (NP G : Nat) (hNP : NP ≤ SP) (hG : G ≤ SG) {E : Type}
    (t : TreeC SP SG E) : TreeC NP G E :=
  ⟨t.key, t.treeIn, t.nParts, t.oneList, t.lists, t.logN,
    Vector.ofFn fun p : Fin NP => narrowPart G hG (t.parts[p.val]'(by omega))⟩

def narrowLive {m nT SP SG : Nat} (NP G : Nat) (hNP : NP ≤ SP) (hG : G ≤ SG) {E : Type}
    (x : LiveIn m nT SP SG E) : LiveIn m nT NP G E :=
  ⟨x.s, x.mem, x.slot, x.fresh, x.tree.map (narrowTree NP G hNP hG), x.madv,
    x.tadv.map fun a => ⟨a.refLen, a.nn, Vector.ofFn fun j : Fin G => a.ref[j.val]'(by omega)⟩⟩

theorem narrowPart_rep {SG G : Nat} (hG : G ≤ SG) {p : PartC SG (F P)} {S : Statement}
    {o : Nat} (R : PartRep p S o) : PartRep (narrowPart G hG p) S o := by
  refine ⟨R.key, R.answers, R.gLen, fun j => ?_⟩
  simpa [narrowPart] using R.g ⟨j.val, by omega⟩

theorem narrowTree_rep {SP SG NP G : Nat} (hNP : NP ≤ SP) (hG : G ≤ SG)
    {t : TreeC SP SG (F P)} {S : Statement} {B : TreeBook} (R : TreeRep t S B) :
    TreeRep (narrowTree NP G hNP hG t) S B := by
  refine ⟨R.treeIn, R.nParts, R.oneList, R.lists, R.logN, fun p => ?_⟩
  simpa [narrowTree] using narrowPart_rep hG (R.parts ⟨p.val, by omega⟩)

theorem narrowLive_rep {m nT SP SG NP G : Nat} (hNP : NP ≤ SP) (hG : G ≤ SG)
    {x : LiveIn m nT SP SG (F P)} {i : SwIn} (R : LiveRep x i) :
    LiveRep (narrowLive NP G hNP hG x) i := by
  refine ⟨R.scal, R.mem, R.slot, R.fresh, fun s => ?_⟩
  simpa [narrowLive] using narrowTree_rep hNP hG (R.tree s)

/-- Exact SW-3d capacities even when unrelated source records require more
space. The original lengths, tree keys, part-0 padding and defaults survive.
-/
theorem liveRep_of_widePartState {N m nT SP SG NP G : Nat} {a : Cells N SP SG (F P)}
    {x : LiveIn m nT SP SG (F P)} {i : SwIn} (hm : m ≤ P)
    (hNP : NP ≤ SP) (hG : G ≤ SG) (R : PartStateRep a i) (H : FullSpec SP SG (fullOf a x)) :
    LiveRep (narrowLive NP G hNP hG x) i :=
  narrowLive_rep hNP hG (liveRep_of_full hm R H)

end FlashVerify.Lane.Prox.PartState.Live
