import FlashVerify.Contract.Ledger

/-!
# Step 4.4: the honest chain cutter (Ledger section G, the [4.4] part)

`CompletenessStatement` takes `chains : FormBytes → List ChainData`, the cut of a parsed proof into
its seven chains, and asks the first-try clause of each. `Ledger.ChainsAreTheReaders` fixes the
**message part**: the rounds' messages are the carriers' items spelled (`messageBytesOf`) with
their nonces, chain by chain in `Ledger.chainsOfDecoded`'s order (key 3, entry 1, proof 3).

Here: `chainsWith md`, the cutter for any per-chain metadata (`ChainMeta`: label, first chain
value, each round's kind, work bits and call count, and the declared entries), and
**`chainsAreTheReaders`**: every such cutter satisfies the ledger entry.

What is *not* done here, and why: the metadata's values at the stored files. The first chain
values are the executable's start queries (front, joining/`.f4`, seam: `Ledger.StartSpells`, 4.3)
at `Fmt.oracle`, and the kinds, work and calls are the stored plans' (`Ledger.WholeReplay.plans`,
4.3). `chainsWith` takes them as an argument so that 4.8 instantiates it with 4.3's values; the
completeness statement's first-try clause is exactly as contract.md section 1 states it, with no
change (`ChainData.FirstTry`, `FirstTryRow`).
-/

namespace FlashVerify.Witness

open FlashVerify.Contract
open FlashProve (FormBytes DecodedProof decodeD)

/-- What a chain's cut needs beside its messages and nonces. -/
structure ChainMeta where
  label : ℕ
  rho0 : ByteArray
  kind : ℕ → Fmt.Kind
  w : ℕ → ℕ
  K : ℕ → ℕ
  decl : List (Fmt.Entry × Fmt.Kind)

/-- One chain from its metadata and its rounds' items and nonces. -/
def chainOf (m : ChainMeta) (rs : List (List Fmt.ItemValue × ℕ)) : ChainData :=
  ⟨m.label, m.rho0,
    rs.mapIdx fun j r => ⟨messageBytesOf r.1, m.kind j, m.w j, r.2, m.K j⟩, m.decl⟩

/-- **The cutter at any configuration digest `c`**: decode, then the seven chains of
`chainsOfDecoded`, each with its metadata; nothing where the proof does not decode. -/
def chainsWithAt (c : ByteArray) (md : DecodedProof → ℕ → ChainMeta) (B : FormBytes) :
    List ChainData :=
  match decodeD c B with
  | some d => (Ledger.chainsOfDecoded d).mapIdx fun i rs => chainOf (md d i) rs
  | none => []

/-- At the stored files. -/
abbrev chainsWith (md : DecodedProof → ℕ → ChainMeta) : FormBytes → List ChainData :=
  chainsWithAt cStored md

/-- A map after an indexed map that forgets the index. -/
theorem map_mapIdx_eq {α β γ : Type} (l : List α) (f : ℕ → α → β) (g : β → γ) (h : α → γ)
    (hfg : ∀ i a, g (f i a) = h a) : (l.mapIdx f).map g = l.map h := by
  apply List.ext_getElem
  · simp
  · intro n _ _
    simp [List.getElem_mapIdx, hfg]

theorem chainOf_msgs (m : ChainMeta) (rs : List (List Fmt.ItemValue × ℕ)) :
    (chainOf m rs).rounds.map (fun r => (r.msg, r.nonce)) =
      rs.map fun r => (messageBytesOf r.1, r.2) := by
  exact map_mapIdx_eq _ _ _ _ fun _ _ => rfl

theorem chainsWithAt_msgs (c : ByteArray) (md : DecodedProof → ℕ → ChainMeta) {B : FormBytes}
    {d : DecodedProof} (hd : decodeD c B = some d) :
    (chainsWithAt c md B).map (fun ch => ch.rounds.map fun r => (r.msg, r.nonce)) =
      (Ledger.chainsOfDecoded d).map fun rs => rs.map fun r => (messageBytesOf r.1, r.2) := by
  unfold chainsWithAt
  rw [hd]
  exact map_mapIdx_eq _ _ _ _ fun i rs => chainOf_msgs (md _ i) rs

/-- **The honest chains are the readers'** (`Ledger.ChainsAreTheReaders`), for every metadata. -/
theorem chainsAreTheReaders (md : DecodedProof → ℕ → ChainMeta) :
    Ledger.ChainsAreTheReaders (chainsWith md) :=
  fun _ _ hd => chainsWithAt_msgs cStored md hd

/-- There are seven chains where the proof decodes. -/
theorem chainsWithAt_length (c : ByteArray) (md : DecodedProof → ℕ → ChainMeta) {B : FormBytes}
    {d : DecodedProof} (hd : decodeD c B = some d) : (chainsWithAt c md B).length = 7 := by
  unfold chainsWithAt
  rw [hd]
  simp [Ledger.chainsOfDecoded]

end FlashVerify.Witness
