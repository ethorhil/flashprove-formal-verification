import FlashVerify.Pilot.K7Chunk
import FlashVerify.Narrow.Vertex

/-!
# Step 4.5 pilot: the K7 chunk ensemble and its `ChunkSoundR`

Tables (each table that pulls a channel stands before its pusher): the K7 chunk row (pushes the
chunk fact), the round-fact row (pushes the `REPLY` round), the narrow `blake2b_f`, `blake2b_g` and
`xor64` chips, the `bytes` and `byte_xor` lookups. The verifier pulls the chunk fact at the public
cells `(pub, digIn, digOut)`. Ensemble soundness at every balance check gives
`Compose.ChunkSpecR` for chunk 0 of the one-chunk family: `Ledger.ChunkSoundR` for the K7 part.
-/

namespace FlashVerify.Pilot.K7Ensemble

open FlashVerify.Contract (RoundMsg roundChannel RoundOK ChunkPub PubIn ChunkSpecR)
open FlashVerify.Narrow
open FlashVerify.Pilot.K7Chunk
open Air.Flat
open FlashVerify.Draw (P P_eq)

variable (lab r nb V nP nO : ℕ) (hV : 1 ≤ V) (hbound : V ≤ 2 ^ nb) (hp : 2 ^ (nb + 1) < P)
  (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48)

/-- **The K7 chunk row.** -/
def chunkRow : GeneralFormalCircuit (F P) (In nP nO) unit where
  name := "k7chunk"
  main := main lab r nb V nP nO hV hbound hp
  elaborated := elaborated lab r nb V nP nO hV hbound hp
  Spec _ _ _ := True
  ProverAssumptions i _ _ := i.x.ent = 1 ∧ i.x.rp = 0 ∧ K7.Row.Honest V i.msg ∧
      RoundOK .nothing 0 0 (⟨(lab : F P), (r : F P), i.x.rho, i.msg, i.nonce, i.nxt,
        ⟨#v[], #v[], #v[], #v[]⟩⟩ : RoundMsg 3 eR false (F P))
  channelsWithRequirements := [(chunkChannel lab r V nP nO).toRaw]
  soundness := soundness lab r nb V nP nO hV hbound hp hlab hr
  completeness := completeness lab r nb V nP nO hV hbound hp

theorem chunkRow_guar (c : RawChannel (F P))
    (h : c ∈ (chunkRow lab r nb V nP nO hV hbound hp hlab hr).channelsWithGuarantees) :
    c = (roundChannel 3 eR false .nothing 0 0).toRaw ∨ c = bytes.channel.toRaw ∨
      c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [chunkRow, K7Chunk.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left, List.mem_flatten, List.mem_ofFn] at h
  aesop

/-! ## The round-fact row for `REPLY` -/

theorem eR_draw : ∀ row, Fmt.drawRound .two eR .nothing row = ⟨[], [], [], none⟩ := fun _ => rfl

/-- The `REPLY` round's fact row at position `(lab, r)`. -/
def roundRow : GeneralFormalCircuit (F P) (RoundFact.RowIn 3 eR) unit :=
  RoundFact.row 3 lab r .nothing 0 0 eR (by norm_num) (Or.inl rfl) hlab (Or.inr rfl) eR_draw
    ⟨rfl, rfl, rfl⟩ hr

theorem roundRow_guar (c : RawChannel (F P)) (h : c ∈ (roundRow lab r hlab hr).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [roundRow, RoundFact.row, RoundFact.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left, List.mem_flatten, List.mem_ofFn] at h
  aesop

/-! ## Components -/

open Air.Flat.WitnessGeneration (Cell)

/-- A cell from the prover's hints for the chunk row. -/
def hc (j : Fin 29) : Cell (F P) := .witness (.hintGet "k7chunk" 29 (.const 0) j)

def hw2 (a b : Fin 29) : Word (Cell (F P)) := ⟨hc a, hc b⟩

/-- The chunk row's cells: the public part from the pulled fact, the rest from the hints. -/
def chunkInputOf (m : Var (ChunkPub nP nO) (F P)) : In nP nO (Cell (F P)) :=
  ⟨⟨m.pub.commitment.map Slice.cell, m.pub.prompt.map Slice.cell, m.pub.output.map Slice.cell⟩,
    ⟨hc 0, hc 1, ⟨hc 2, hc 3, hc 4⟩, #v[hw2 5 6, hw2 7 8, hw2 9 10, hw2 11 12]⟩,
    #v[hw2 13 14, hw2 15 16, hw2 17 18], hw2 19 20,
    #v[hw2 21 22, hw2 23 24, hw2 25 26, hw2 27 28], .multiplicity⟩

/-! ### Padding: a valid dummy round

Padding rows run the row's constraints and pull like any other row (their emit has multiplicity 0).
So the padding input must be a valid row: entered, no reply, the zero chain value, token 0, nonce 0,
and the next chain value **computed by upstream's `queryW`** at the row's `(lab, r)`. With the zero
default the padding rows fail `ent = 1` and pull a round fact (`next = 0`) no round row can make, and
the witness generator never stops (measured on the build server, 8 Nov). -/

/-- The little-endian `u64` at word `k` of `b`. -/
def leWord (b : ByteArray) (k : ℕ) : ℕ :=
  (List.range 8).foldr (fun i acc => (b.get! (8 * k + i)).toNat + 256 * acc) 0

def wordOfNat (w : ℕ) : Word (F P) := ⟨((w % 2 ^ 32 : ℕ) : F P), ((w / 2 ^ 32 : ℕ) : F P)⟩

/-- The dummy round's next chain value: `queryW` on the zero chain value and three zero words. -/
def padNext : ByteArray :=
  match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, Fmt.zeroBytes 32, r⟩
      (Transcript.Call.wordsBA [0, 0, 0]) .nothing 0 0 0 with
  | some (c, _) => c.rho
  | none => Fmt.zeroBytes 32

def chunkPad : In nP nO (F P) :=
  ⟨⟨Vector.replicate _ 0, Vector.replicate nP 0, Vector.replicate nO 0⟩,
    ⟨1, 0, ⟨0, 0, 0⟩, Vector.replicate 4 ⟨0, 0⟩⟩, Vector.replicate 3 ⟨0, 0⟩, ⟨0, 0⟩,
    #v[wordOfNat (leWord (padNext lab r) 0), wordOfNat (leWord (padNext lab r) 1),
      wordOfNat (leWord (padNext lab r) 2), wordOfNat (leWord (padNext lab r) 3)], 0⟩

def chunkComponent : Component (F P) where
  circuit := chunkRow lab r nb V nP nO hV hbound hp hlab hr
  generation := .demand {
    trigger := .pull
    channel := chunkChannel lab r V nP nO
    input m := pure (chunkInputOf nP nO m)
    padding := chunkPad lab r nP nO
  }

/-- The round row's cells, from the pulled round message. -/
def roundInputOf (m : Var (RoundMsg 3 eR false) (F P)) : RoundFact.RowIn 3 eR (Cell (F P)) :=
  ⟨m.rho.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩, m.msg.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    ⟨Slice.cell m.nonce.lo, Slice.cell m.nonce.hi⟩, ⟨#v[], #v[], #v[], #v[]⟩, .multiplicity⟩

def roundComponent : Component (F P) where
  circuit := roundRow lab r hlab hr
  generation := .demand {
    trigger := .pull
    channel := roundChannel 3 eR false .nothing 0 0
    input m := pure (roundInputOf m)
  }

/-! ## The verifier -/

def verifier : Verifier.Program (F P) (ChunkPub nP nO) where
  main input := Verifier.pull (chunkChannel lab r V nP nO) input
  Spec input _ := ChunkSpecR R7.toR (cuts7 lab r V) sb7 (fun _ _ => True) (fun _ _ => True) 0 input
  soundness data h := by
    simp only [circuit_norm, chunkChannel] at h ⊢
    simpa [circuit_norm, explicit_provable_type] using h

/-! ## The ensemble -/

theorem verifier_guar (c : RawChannel (F P))
    (hc : c ∈ ((verifier lab r V nP nO).main (varFromOffset (ChunkPub nP nO) 0)).operations.channelsWithGuarantees) :
    c = (chunkChannel lab r V nP nO).toRaw := by
  simp [verifier, circuit_norm] at hc
  exact hc

theorem verifier_req :
    ((verifier lab r V nP nO).main (varFromOffset (ChunkPub nP nO) 0)).operations.channelsWithRequirements = [] := by
  simp [verifier, circuit_norm]

def ensemble : Ensemble (F P) (ChunkPub nP nO) where
  tables := [chunkComponent lab r nb V nP nO hV hbound hp hlab hr, roundComponent lab r hlab hr,
    fComponent, gComponent, xComponent, bytes.component, byteXor.component]
  unique_names := by
    simp [circuit_norm, chunkComponent, chunkRow, roundComponent, roundRow, RoundFact.row, fComponent,
      fRow, gComponent, Narrow.row, xComponent, xRow, bytes, byteXor, eR]
  channels := [(chunkChannel lab r V nP nO).toRaw, (roundChannel 3 eR false .nothing 0 0).toRaw,
    fChannel.toRaw, gChannel.toRaw, xChannel.toRaw, bytes.channel.toRaw, byteXor.channel.toRaw]
  unique_channel_names := by
    simp [circuit_norm, chunkChannel, roundChannel, eR, fChannel, gChannel, xChannel, bytes, byteXor]
  verifier := verifier lab r V nP nO
  tables_channels := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases chunkRow_guar lab r nb V nP nO hV hbound hp hlab hr c hc with rfl | rfl | rfl | rfl <;> simp
      · have hc' : c ∈ [(chunkChannel lab r V nP nO).toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases roundRow_guar lab r hlab hr c hc with rfl | rfl | rfl <;> simp
      · have hc' : c ∈ [(roundChannel 3 eR false .nothing 0 0).toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases NVertex.fRow_guar c hc with rfl | rfl <;> simp
      · have hc' : c ∈ [fChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases NVertex.gRow_guar c hc with rfl | rfl <;> simp
      · have hc' : c ∈ [gChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases NVertex.xRow_guar c hc with rfl | rfl <;> simp
      · have hc' : c ∈ [xChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · simp [circuit_norm]
    · simp [circuit_norm]
  verifier_channels := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [verifier_guar lab r V nP nO c hc]; simp
    · have hc' : c ∈ ((verifier lab r V nP nO).main
          (varFromOffset (ChunkPub nP nO) 0)).operations.channelsWithRequirements := hc
      rw [verifier_req] at hc'; simp at hc'

theorem R0 (h : 0 < (ensemble lab r nb V nP nO hV hbound hp hlab hr).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab r nb V nP nO hV hbound hp hlab hr).tables[0]'h) =
      [(chunkChannel lab r V nP nO).toRaw] := rfl
theorem R1 (h : 1 < (ensemble lab r nb V nP nO hV hbound hp hlab hr).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab r nb V nP nO hV hbound hp hlab hr).tables[1]'h) =
      [(roundChannel 3 eR false .nothing 0 0).toRaw] := rfl
theorem R2 (h : 2 < (ensemble lab r nb V nP nO hV hbound hp hlab hr).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab r nb V nP nO hV hbound hp hlab hr).tables[2]'h) = [fChannel.toRaw] := rfl
theorem R3 (h : 3 < (ensemble lab r nb V nP nO hV hbound hp hlab hr).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab r nb V nP nO hV hbound hp hlab hr).tables[3]'h) = [gChannel.toRaw] := rfl
theorem R4 (h : 4 < (ensemble lab r nb V nP nO hV hbound hp hlab hr).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab r nb V nP nO hV hbound hp hlab hr).tables[4]'h) = [xChannel.toRaw] := rfl

/-- **Ensemble soundness.** For any balance check: if a witness for the public chunk tuples
satisfies all table constraints and balances every channel, each public tuple
`(pub, digIn, digOut)` meets `Compose.ChunkSpecR` for the K7 part (chunk 0 of the one-chunk
family). -/
theorem ensemble_soundness (balance : Balance (F P)) :
    (ensemble lab r nb V nP nO hV hbound hp hlab hr).Soundness balance (fun _ _ => True)
      (fun input => ChunkSpecR R7.toR (cuts7 lab r V) sb7 (fun _ _ => True) (fun _ _ => True) 0 input) := by
  apply Ensemble.soundness_of_tableSoundness_and_specConsistency
  · apply Ensemble.tableSoundness_of_soundChannels
    refine ⟨[(chunkChannel lab r V nP nO).toRaw, (roundChannel 3 eR false .nothing 0 0).toRaw,
      fChannel.toRaw, gChannel.toRaw, xChannel.toRaw, bytes.channel.toRaw, byteXor.channel.toRaw],
      List.Subset.refl _, ?_, ?_, ?_⟩
    · rw [Ensemble.channelsWithGuarantees_subset_iff]
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [verifier_guar lab r V nP nO c hc]; simp
      · intro t ht
        simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro c hc
          rcases chunkRow_guar lab r nb V nP nO hV hbound hp hlab hr c hc with rfl | rfl | rfl | rfl <;> simp
        · intro c hc; rcases roundRow_guar lab r hlab hr c hc with rfl | rfl | rfl <;> simp
        · intro c hc; rcases NVertex.fRow_guar c hc with rfl | rfl <;> simp
        · intro c hc; rcases NVertex.gRow_guar c hc with rfl | rfl <;> simp
        · intro c hc; rcases NVertex.xRow_guar c hc with rfl | rfl <;> simp
        · simp [circuit_norm]
        · simp [circuit_norm]
    · intro c hc
      have noReq : c ∉ (verifier lab r V nP nO).channelsWithRequirements := fun h => by
        have h' : c ∈ ((verifier lab r V nP nO).main
            (varFromOffset (ChunkPub nP nO) 0)).operations.channelsWithRequirements := h
        rw [verifier_req] at h'; simp at h'
      refine ⟨Or.inr noReq, ?_, Or.inr ?_⟩
      · intro i hi j hj hg hr
        simp only [ensemble, List.length_cons, List.length_nil] at hi hj
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
        rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | omega
          | (simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hg
             simp [circuit_norm] at hg
             done)
          | (simp only [R0, R1, R2, R3, R4, List.mem_cons, List.not_mem_nil, or_false] at hr
             simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hg
             subst hr
             first
               | (rcases chunkRow_guar lab r nb V nP nO hV hbound hp hlab hr _ hg with h | h | h | h)
               | (rcases roundRow_guar lab r hlab hr _ hg with h | h | h)
               | (rcases NVertex.fRow_guar _ hg with h | h)
               | (rcases NVertex.gRow_guar _ hg with h | h)
               | (rcases NVertex.xRow_guar _ hg with h | h)
             all_goals
               have := congrArg RawChannel.name h
               simp [Channel.toRaw, Lookup.channel, chunkChannel, roundChannel, eR, fChannel,
                 gChannel, xChannel, bytes, byteXor] at this)
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact noReq
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · intro _ _ _ t ht input data
    simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro witness h
    have hv := h.1
    simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hv
    exact hv

/-- **The K7 part's `ChunkSoundR`**: the ledger's chunk entry for the one-chunk family (one
ensemble, the cuts before and after K7's step), with `Start`/`Finish` left open (`True`) for the
arm lemma to fix. -/
theorem chunkSoundR :
    Contract.Ledger.ChunkSoundR R7.toR (fun _ => (ensemble lab r nb V nP nO hV hbound hp hlab hr)) (cuts7 lab r V) sb7
      (fun _ _ => True) (fun _ _ => True) := by
  intro i balance
  rw [Subsingleton.elim i 0]
  exact ensemble_soundness lab r nb V nP nO hV hbound hp hlab hr balance

end FlashVerify.Pilot.K7Ensemble
