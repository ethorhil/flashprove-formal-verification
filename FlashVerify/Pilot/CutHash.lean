import FlashVerify.Log.Absorb

/-!
# Step 4.5 pilot: the cut digest (`stateHash` of a carried state's canonical bytes)

A chunk's public cells `digIn`/`digOut` are `stateHash (enc x)` of its first and last carried cells
(`Compose.ChunkSpecR`), with `enc` the canonical bytes (each cell's `ZMod.val` in 8 little-endian
bytes: `Ledger.stateBytesCanon`, Absorb's `cellBytes`). `CutHash L`: each of the `L` cells to its
canonical word (`Log.CellWord`), then `WHash` over the label `255, 0` and the words from the zero
start; the output's first four words are the digest. Any `L`, so any carried-state size and any
chunk size.
-/

namespace FlashVerify.Pilot.CutHash

open FlashVerify.Narrow
open FlashVerify.Log
open FlashVerify.Transcript.Call (wordsBA wordsBA_append)
open FlashVerify.Draw (P P_eq)

theorem cw_localLength (c : Expression (F P)) (o : ℕ) :
    (CellWord.circuit c).localLength o = 9 := by
  simp only [CellWord.circuit, circuit_norm]

/-- The hashed words: the label, then the cells' words. -/
def hashed {L : ℕ} (ws : Vector (Word (Expression (F P))) L) : Vector (Word (Expression (F P))) (L + 2) :=
  (Vector.append (α := Word (Expression (F P))) (n := 2) (m := L) #v[constW 255, constW 0] ws).cast
    (by omega)

/-- The digest: a chaining value's first four words. -/
def first4 {α : Type} (o : Vector α 8) : Vector α 4 := #v[o[0], o[1], o[2], o[3]]

theorem eval_first4 (env : Environment (F P)) (V : Var (ProvableVector Word 8) (F P)) :
    (eval env (first4 V : Var (ProvableVector Word 4) (F P)) : Vector (Word (F P)) 4) =
      first4 (eval env V : Vector (Word (F P)) 8) := by
  unfold first4
  exact Leaf.eval_take4 env V

def main (L : ℕ) [NeZero L] (x : Var (fields L) (F P)) : Circuit (F P) (Var (ProvableVector Word 4) (F P)) := do
  let ws ← Circuit.mapFinRange L (fun j => CellWord.circuit x[j]) ⟨_, fun j o => cw_localLength _ o⟩
  let o ← WHash.circuit (L + 2) 32 ⟨#v[constW 0, constW 0, constW 0, constW 0], hashed ws⟩
  return first4 o

instance elaborated (L : ℕ) [NeZero L] : ElaboratedCircuit (F P) (fields L) (ProvableVector Word 4) (main L) := by
  elaborate_circuit

/-- **The cut digest's spec**: four `Ok` words spelling `stateHash` of the cells' canonical bytes. -/
def Spec {L : ℕ} (x : Vector (F P) L) (d : Vector (Word (F P)) 4) : Prop :=
  (∀ k : Fin 4, d[k].Ok) ∧
    wordsBA (d.toList.map Word.toU) = Contract.stateHash (cellBytes (x.toList.map ZMod.val))

open FlashVerify.Narrow.GPull (splitV)

theorem toList_cast' {α : Type} {n m : ℕ} (h : n = m) (v : Vector α n) :
    (v.cast h).toList = v.toList := by
  subst h; rfl

theorem toList_append' {α : Type} {n m : ℕ} (v : Vector α n) (w : Vector α m) :
    (Vector.append v w).toList = v.toList ++ w.toList := by
  rcases v with ⟨⟨a⟩, ha⟩
  rcases w with ⟨⟨b⟩, hb⟩
  simp [Vector.append, Vector.toList]

/-- `hashed` on values. -/
def hashedV {L : ℕ} (ws : Vector (Word (F P)) L) : Vector (Word (F P)) (L + 2) :=
  (Vector.append (n := 2) (m := L) #v[splitV 255, splitV 0] ws).cast (by omega)

theorem eval_hashed {L : ℕ} (env : Environment (F P)) (ws : Vector (Word (Expression (F P))) L) :
    (eval env (hashed ws : Var (ProvableVector Word (L + 2)) (F P)) : Vector (Word (F P)) (L + 2)) =
      hashedV (ws.map (ProvableStruct.eval env)) := by
  rw [eval_vector]
  apply Vector.toList_inj.mp
  simp [hashed, hashedV, Vector.toList_map, toList_cast', toList_append',
    ProvableStruct.eval_eq_eval, peval_constW]

theorem toList_hashedV {L : ℕ} (ws : Vector (Word (F P)) L) :
    (hashedV ws).toList = splitV 255 :: splitV 0 :: ws.toList := by
  simp [hashedV, toList_cast', toList_append']

/-- **The cut digest's facts on values give its spec.** -/
theorem cchain {L : ℕ} (h2 : 2 ≤ L) (hL : 8 * (L + 2) < 2 ^ 64) (x : Vector (F P) L) (ws : Vector (Word (F P)) L)
    (hw : ∀ i : Fin L, CellWord.Spec x[i] ws[i]) (O : Vector (Word (F P)) 8)
    (hs : WHash.Spec 32 ⟨#v[splitV 0, splitV 0, splitV 0, splitV 0], hashedV ws⟩ O) :
    Spec x #v[O[0], O[1], O[2], O[3]] := by
  have hws : ws.toList.map Word.toU = (x.toList.map ZMod.val).map UInt64.ofNat := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, Vector.getElem_toList]
    exact Absorb.toU_of_spec (hw ⟨i, by simpa using h1⟩)
  have hb : Fmt.label 255 0 0 ++ cellBytes (x.toList.map ZMod.val) =
      wordsBA ((hashedV ws).toList.map Word.toU) := by
    rw [toList_hashedV, List.map_cons, List.map_cons, hws, cellBytes_words,
      FlashVerify.Narrow.iv_toU, FlashVerify.Narrow.iv_toU]
    rfl
  have e := WHash.spec_bytes (n := 255) (t := 0) (i := 0) hs hb (by omega) (by simpa using hL)
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact hs.1 0
    · exact hs.1 1
    · exact hs.1 2
    · exact hs.1 3
  · rw [show (#v[O[0], O[1], O[2], O[3]] : Vector (Word (F P)) 4).toList = [O[0], O[1], O[2], O[3]]
      from rfl]
    have e2 := Leaf.bytes32_eq (cvW O)
    rw [show Fmt.dlen 255 = 32 from rfl] at e
    rw [e2] at e
    simp only [List.map_cons, List.map_nil]
    rw [show [O[0].toU, O[1].toU, O[2].toU, O[3].toU] = [(cvW O).h0, (cvW O).h1,
      (cvW O).h2, (cvW O).h3] from rfl, e]
    unfold Contract.stateHash Contract.cutLabel
    rw [show Fmt.zeroBytes 32 = wordsBA [0, 0, 0, 0] from Leaf.zeroBytes_eq 4]
    simp only [Vector.toList, List.map_cons, List.map_nil, FlashVerify.Narrow.iv_toU]

theorem eval_zero4 (env : Environment (F P)) :
    (eval env (#v[constW 0, constW 0, constW 0, constW 0] : Var (ProvableVector Word 4) (F P)) :
      Vector (Word (F P)) 4) = #v[splitV 0, splitV 0, splitV 0, splitV 0] := by
  rw [eval_vector]
  simp [ProvableStruct.eval_eq_eval, peval_constW]

theorem soundness (L : ℕ) [NeZero L] (h2 : 2 ≤ L) (hL : 8 * (L + 2) < 2 ^ 64) :
    GeneralFormalCircuit.Soundness (Input := fields L)
    (Output := ProvableVector Word 4) (F P) (main L) (fun _ _ => True) (fun x d _ => Spec x d) := by
  circuit_proof_start [main, CellWord.circuit, WHash.circuit]
  obtain ⟨hw, hs⟩ := h_holds
  rw [eval_hashed, eval_zero4] at hs
  have hw' : ∀ i : Fin L, CellWord.Spec input[i]
      ((Vector.mapFinRange L fun i => pack (varFromOffset U64 (i₀ + ↑i * 9))).map
        (ProvableStruct.eval env))[i] := by
    intro i
    have := hw i
    rw [show Expression.eval env input_var[i.val] = input[i.val] by
      rw [← h_input, Vector.getElem_map]] at this
    simpa [Vector.getElem_map, Vector.getElem_mapFinRange] using this
  have key := cchain h2 hL input _ hw' _ hs
  simp only [eval_first4]
  exact key

theorem completeness (L : ℕ) [NeZero L] (h2 : 2 ≤ L) (hL : 8 * (L + 2) < 2 ^ 64) :
    GeneralFormalCircuit.Completeness (Input := fields L) (Output := ProvableVector Word 4) (F P)
      (main L) (fun _ _ _ => True) (fun x d _ => Spec x d) := by
  circuit_proof_start [main, CellWord.circuit, WHash.circuit, WHash.Assumptions]
  obtain ⟨hw, hs⟩ := h_env
  have hw' : ∀ i : Fin L, CellWord.Spec input[i]
      ((Vector.mapFinRange L fun i => pack (varFromOffset U64 (i₀ + ↑i * 9))).map
        (ProvableStruct.eval env.toEnvironment))[i] := by
    intro i
    have := hw i
    rw [show Expression.eval env.toEnvironment input_var[i.val] = input[i.val] by
      rw [← h_input, Vector.getElem_map]] at this
    simpa [Vector.getElem_map, Vector.getElem_mapFinRange] using this
  have A : (∀ (k : Fin 4), (eval env.toEnvironment
        (#v[constW 0, constW 0, constW 0, constW 0] : Var (ProvableVector Word 4) (F P)) :
          Vector (Word (F P)) 4)[k.val].Ok) ∧
      ∀ (k : Fin (L + 2)), (eval env.toEnvironment (hashed (Vector.mapFinRange L fun i =>
        pack (varFromOffset U64 (i₀ + ↑i * 9)))) : Vector (Word (F P)) (L + 2))[k.val].Ok := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [eval_zero4]; fin_cases k <;> exact (GPull.splitV_ok 0).1
    · rw [eval_hashed]
      generalize (Vector.mapFinRange L fun i => pack (varFromOffset U64 (i₀ + ↑i * 9))).map
        (ProvableStruct.eval env.toEnvironment) = W at hw'
      have e : (hashedV W)[k.val] = (hashedV W).toList[k.val]'(by simp) := by
        simp [Vector.getElem_toList]
      rw [e]
      simp only [toList_hashedV]
      obtain ⟨k, hk⟩ := k
      match k, hk with
      | 0, _ => exact (GPull.splitV_ok 255).1
      | 1, _ => exact (GPull.splitV_ok 0).1
      | j + 2, hj =>
        simp only [List.getElem_cons_succ, Vector.getElem_toList]
        exact (hw' ⟨j, by omega⟩).1
  have hs' := hs A
  rw [eval_hashed, eval_zero4] at hs'
  refine ⟨A, ?_⟩
  have key := cchain h2 hL input _ hw' _ hs'
  simp only [eval_first4]
  exact key

/-- **The cut digest**: `9 L` cells for the words, then `WHash` over `L + 2` words. Sound for any
witness, complete for any cells. -/
def circuit (L : ℕ) [NeZero L] (h2 : 2 ≤ L) (hL : 8 * (L + 2) < 2 ^ 64) :
    GeneralFormalCircuit (F P) (fields L) (ProvableVector Word 4) where
  main := main L
  elaborated := elaborated L
  Spec x d _ := Spec x d
  ProverAssumptions _ _ _ := True
  ProverSpec x d _ := Spec x d
  soundness := soundness L h2 hL
  completeness := completeness L h2 hL

end FlashVerify.Pilot.CutHash
