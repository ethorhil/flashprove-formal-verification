import FlashVerify.Witness.LeafWriter
import FlashVerify.Contract.Ledger
import FlashVerify.Front.PublicFiles
import Johnson.PV.EntryInKey
import Johnson.Top.Fire.Code.FileInOf

/-!
# Step 4.4: the witness encoder (Ledger section B)

The circuit's witness is best read as the **raw parts** of the five parsed files (`RawProof`):
the further tokens, the key carrier and its seeds, the parsed leaf file and its seeds, the proof
carrier. Everything `decodeD` (Johnson/Goal/Tie/DescriptionOnBytes.lean:133) hands the verifier is
a pure function of them (`decodedOf`), so the circuit never has to invert a derived field (the
record `rcd`, the typed messages `pF pJ p3`, the leaf tables).

* `toBytes r`: the five files written by upstream's writers (`wrFile`, `wrSeeds`) and ours
  (`wrLeaf`).
* `RawWF r`: what the readers take (upstream `File.WF`, `okSeed`; our `LeafOk`).
* `FrontOK r`: the judged rows `decodeD` tests (entryIn 1–6, keyRec 2–3, file 1–3 for both
  carriers), as plain propositions.
* **`decodeD_toBytes`**: `c.size = 32 → RawWF r → FrontOK r → decodeD c (toBytes r) = some
  (decodedOf c r)`.
* **`encoder : Ledger.Encoder`**: the ledger's interface, with `WF d` = "d is `decodedOf cStored r`
  of a raw proof with `RawWF` and `FrontOK`"; `encode` picks that `r` (classical choice: `B` is
  existential in the theorem, and the witness generator has the bytes anyway).

The record's bit order (Ledger B, doc entry) is settled in `FlashVerify/Witness/RecIndex.lean`.
-/

namespace FlashVerify.Witness

open FlashVerify.Contract
open OnBytes.Maker (Carrier.File Carrier.magicKey Carrier.magicProof)
open OnBytes.Prover.Print (wrFile wrSeeds)
open PV.EntryInOf (LeafP Laid KeyRec)
open FlashProve (FormBytes DecodedProof decodeD)
open VerifiableInference (Token)
open OnBytes.Slice (frS)

/-- The raw parts of a parsed proof, as the five files hold them. -/
structure RawProof where
  aux : List Token
  kT : OnBytes.Maker.Carrier.File
  sdT : List (List _root_.Fmt.Ext × _root_.Fmt.Ext)
  L : LeafP
  sdL : List (List _root_.Fmt.Ext × _root_.Fmt.Ext)
  kB : OnBytes.Maker.Carrier.File

/-- **The five parsed files**, written. -/
def toBytes (r : RawProof) : FormBytes :=
  ⟨r.aux, wrFile OnBytes.Maker.Carrier.magicKey r.kT, wrSeeds r.sdT, wrLeaf r.L, wrSeeds r.sdL,
    wrFile OnBytes.Maker.Carrier.magicProof r.kB⟩

/-- Seeds the reader takes. -/
def SeedsOk (sd : List (List _root_.Fmt.Ext × _root_.Fmt.Ext)) : Prop :=
  sd.length < 2 ^ 64 ∧ ∀ s ∈ sd, OnBytes.Prover.Print.okSeed s

/-- **What the readers take.** -/
structure RawWF (r : RawProof) : Prop where
  kT : r.kT.WF OnBytes.Maker.Carrier.magicKey
  sdT : SeedsOk r.sdT
  L : LeafOk r.L
  sdL : SeedsOk r.sdL
  kB : r.kB.WF OnBytes.Maker.Carrier.magicProof

/-! ## The readers' values, as functions of the parts (upstream's record texts, verbatim) -/

/-- `keyRecOf`'s value at a read carrier and read seeds (Johnson/PV/EntryInKey.lean:42). -/
def keyRecParts (v lg s : ℕ) (k : OnBytes.Maker.Carrier.File)
    (sd : List (List _root_.Fmt.Ext × _root_.Fmt.Ext)) : KeyRec v lg s :=
  let t : OnBytes.Params.TableName := ⟨k.root, k.answers.map OnBytes.E.ofTriple⟩
  { cm := _root_.Run.bytesToDig k.root
    rcd := OnBytes.K.recOne v lg s t (sd.map fun y => (y.1.map OnBytes.E.ofTriple, OnBytes.E.ofTriple y.2))
    root := k.root, answers := k.answers
    front :=
      [("keyRec 1: the key's root in key.parsed.bin has 32 bytes", k.root.size == 32),
        ("keyRec 2: the key's table has 2^v * s answers", k.answers.length == 2 ^ v * s),
        ("keyRec 3: the seeds' file has s seeds of lg coordinates",
          sd.length == s && sd.all fun y => y.1.length == lg)] }

theorem keyRecOf_parts (v lg s : ℕ) {kb sb : ByteArray} {k : OnBytes.Maker.Carrier.File}
    {sd : List (List _root_.Fmt.Ext × _root_.Fmt.Ext)}
    (hk : OnBytes.Maker.Carrier.read OnBytes.Maker.Carrier.magicKey kb = .ok k)
    (hs : OnBytes.Maker.Carrier.readSeeds sb = .ok sd) :
    PV.EntryInOf.keyRecOf v lg s kb sb = .ok (keyRecParts v lg s k sd) := by
  unfold PV.EntryInOf.keyRecOf
  rw [hk, hs]
  rfl

/-- `laidOf`'s value at a read leaf file and read seeds (Johnson/PV/EntryInOf.lean:145). -/
def laidParts (v lg s rounds : ℕ) (c : ByteArray) (L : LeafP)
    (sd : List (List _root_.Fmt.Ext × _root_.Fmt.Ext)) : Laid v lg s :=
  let t : OnBytes.Params.TableName := ⟨L.root, L.answers.map OnBytes.E.ofTriple⟩
  { L := L, cm' := _root_.Run.bytesToDig L.root
    rcd' := OnBytes.K.recOne v lg s t (sd.map fun y => (y.1.map OnBytes.E.ofTriple, OnBytes.E.ofTriple y.2))
    cfg := c, o := PV.EntryInOf.chainOut L, tab := PV.EntryInOf.tabOwn L,
    tx := PV.EntryInOf.tabStored L
    front :=
      [("entryIn 1: five lengths: both roots, the run's value and the public digest have 32 \
          bytes; every digest of a path has",
          L.root0.size == 32 && L.root.size == 32 && L.run.size == 32 && c.size == 32 &&
            ((L.trees.flatMap (·.2)) ++ L.stored0 ++ L.stored1).all fun r => r.path.all (·.size
                == 32)),
        ("entryIn 2: the copy has 2^v * s answers, and so has the leaf file's copy of the \
            first table",
          L.answers.length == 2 ^ v * s && L.answers0.length == 2 ^ v * s),
        ("entryIn 3: the seeds' file has s seeds of lg coordinates",
          sd.length == s && sd.all fun y => y.1.length == lg),
        ("entryIn 4: as many rounds as the description has", L.rounds.length == rounds)] }

theorem laidOf_parts (v lg s rounds : ℕ) (c : ByteArray) {leaf seeds : ByteArray} {L : LeafP}
    {sd : List (List _root_.Fmt.Ext × _root_.Fmt.Ext)} (hl : PV.EntryInOf.rdLeaf leaf = some L)
    (hs : OnBytes.Maker.Carrier.readSeeds seeds = .ok sd) :
    PV.EntryInOf.laidOf v lg s rounds c leaf seeds = .ok (laidParts v lg s rounds c L sd) := by
  unfold PV.EntryInOf.laidOf
  rw [hl, hs]
  rfl

/-- The key rec at the full size, of the parts. -/
abbrev keyRecR (r : RawProof) : KeyRec frS.P.v 29 1 := keyRecParts frS.P.v 29 1 r.kT r.sdT

/-- The leaf's laid value at the full size, of the parts. -/
abbrev laidR (c : ByteArray) (r : RawProof) : Laid frS.P.v 29 1 :=
  laidParts frS.P.v 29 1 OnBytes.Flat.dsFull.length c r.L r.sdL

/-- The key carrier's made file (upstream `ofCarrier`, pure). -/
abbrev madeT (c : ByteArray) (r : RawProof) : LKF.FileInOf.MadeFile :=
  LKF.FileInOf.ofCarrier "key file" c r.kT

/-- The proof carrier's made file. -/
abbrev madeB (c : ByteArray) (r : RawProof) : LKF.FileInOf.MadeFile :=
  LKF.FileInOf.ofCarrier "proof file" c r.kB

/-- **What `decodeD` hands the verifier**, as a function of the parts. -/
def decodedOf (c : ByteArray) (r : RawProof) : DecodedProof :=
  ⟨r.aux, (keyRecR r).cm, (keyRecR r).rcd, (madeB c r).copy, (madeT c r).inD, (laidR c r).inD,
    (madeB c r).inD⟩

/-- The judged rows, as `decodeD` tests them. -/
def frontB (c : ByteArray) (r : RawProof) : Bool :=
  ((laidR c r).front ++ PV.EntryInOf.tieRows (laidR c r) (keyRecR r) ++
      (keyRecR r).front.drop 1).all (·.2) && (madeT c r).ok && (madeB c r).ok

/-- **The decoder on the written files.** -/
theorem decodeD_toBytes_eq (c : ByteArray) (r : RawProof) (hw : RawWF r) :
    decodeD c (toBytes r) = if frontB c r then some (decodedOf c r) else none := by
  have hkT := OnBytes.Prover.Print.read_wrFile _ r.kT OnBytes.Prover.Print.size_magicKey.1 hw.kT
  have hkB := OnBytes.Prover.Print.read_wrFile _ r.kB OnBytes.Prover.Print.size_magicKey.2 hw.kB
  have hsT := OnBytes.Prover.Print.readSeeds_wrSeeds r.sdT hw.sdT.1 hw.sdT.2
  have hsL := OnBytes.Prover.Print.readSeeds_wrSeeds r.sdL hw.sdL.1 hw.sdL.2
  have hL := rdLeaf_wrLeaf r.L hw.L
  have hk := keyRecOf_parts frS.P.v 29 1 hkT hsT
  have hl := laidOf_parts frS.P.v 29 1 OnBytes.Flat.dsFull.length c hL hsL
  have hall : PV.EntryInOf.entryAllD c (toBytes r).kb (toBytes r).sb (toBytes r).leaf
      (toBytes r).seeds = .ok ((keyRecR r).cm, (keyRecR r).rcd, (laidR c r).inD,
        (laidR c r).front ++ PV.EntryInOf.tieRows (laidR c r) (keyRecR r) ++
          (keyRecR r).front.drop 1) := by
    unfold PV.EntryInOf.entryAllD PV.EntryInOf.keyRecD
    simp only [toBytes]
    rw [hk, hl]
  have hmT : LKF.FileInOf.madeKeyOf c (toBytes r).kb = .ok (madeT c r) := by
    unfold LKF.FileInOf.madeKeyOf LKF.FileInOf.madeFileOf
    rw [show (toBytes r).kb = wrFile OnBytes.Maker.Carrier.magicKey r.kT from rfl, hkT]
  have hmB : LKF.FileInOf.madeProofOf c (toBytes r).pb = .ok (madeB c r) := by
    unfold LKF.FileInOf.madeProofOf LKF.FileInOf.madeFileOf
    rw [show (toBytes r).pb = wrFile OnBytes.Maker.Carrier.magicProof r.kB from rfl, hkB]
  unfold decodeD
  rw [hall, hmT, hmB]
  rfl

/-! ## The judged rows as propositions -/

/-- All digests of the leaf file's paths. -/
def leafRows (L : LeafP) : List PV.EntryInOf.RowP := (L.trees.flatMap (·.2)) ++ L.stored0 ++ L.stored1

/-- **The rows `decodeD` judges**, as plain facts on the parts (the 32-byte sizes of the carriers'
own digests are in `File.WF`; of the leaf's roots and run value in `LeafOk`). -/
structure FrontOK (r : RawProof) : Prop where
  /-- entryIn 1: every path digest of the leaf file has 32 bytes -/
  leafPaths : ∀ row ∈ leafRows r.L, ∀ d ∈ row.path, d.size = 32
  /-- entryIn 2 -/
  leafAnswers : r.L.answers.length = 2 ^ frS.P.v * 1
  leafAnswers0 : r.L.answers0.length = 2 ^ frS.P.v * 1
  /-- entryIn 3 -/
  leafSeeds : r.sdL.length = 1 ∧ ∀ y ∈ r.sdL, y.1.length = 29
  /-- entryIn 4: the leaf file's chain has the description's 41 rounds -/
  leafRounds : r.L.rounds.length = OnBytes.Flat.dsFull.length
  /-- entryIn 6: the leaf file's copy of the first table is the key file's -/
  leafRoot0 : r.L.root0 = r.kT.root
  leafAnswers0Eq : r.L.answers0 = r.kT.answers
  /-- keyRec 2, 3 -/
  keyAnswers : r.kT.answers.length = 2 ^ frS.P.v * 1
  keySeeds : r.sdT.length = 1 ∧ ∀ y ∈ r.sdT, y.1.length = 29
  /-- file 2: no run value is 32 zero bytes -/
  runsT : _root_.Fmt.runOk r.kT.run1 = true ∧ _root_.Fmt.runOk r.kT.run2 = true ∧
    _root_.Fmt.runOk r.kT.run3 = true
  runsB : _root_.Fmt.runOk r.kB.run1 = true ∧ _root_.Fmt.runOk r.kB.run2 = true ∧
    _root_.Fmt.runOk r.kB.run3 = true
  /-- file 3: no chain is without a round -/
  chainsT : r.kT.rounds1 ≠ [] ∧ r.kT.rounds2 ≠ [] ∧ r.kT.rounds3 ≠ []
  chainsB : r.kB.rounds1 ≠ [] ∧ r.kB.rounds2 ≠ [] ∧ r.kB.rounds3 ≠ []

theorem made_ok {what : String} {cfg : ByteArray} {k : OnBytes.Maker.Carrier.File} {magic : String}
    (hw : k.WF magic) (hr : _root_.Fmt.runOk k.run1 = true ∧ _root_.Fmt.runOk k.run2 = true ∧
      _root_.Fmt.runOk k.run3 = true) (hc : k.rounds1 ≠ [] ∧ k.rounds2 ≠ [] ∧ k.rounds3 ≠ []) :
    (LKF.FileInOf.ofCarrier what cfg k).ok = true := by
  simp [LKF.FileInOf.ofCarrier, LKF.FileInOf.MadeFile.ok, hw.root, hw.bindRoot, hw.run1, hw.run2,
    hw.run3, hr.1, hr.2.1, hr.2.2, hc.1, hc.2.1, hc.2.2]

theorem frontB_of (c : ByteArray) (r : RawProof) (hc : c.size = 32) (hw : RawWF r)
    (hf : FrontOK r) : frontB c r = true := by
  have hsL : (r.sdL.all fun y => y.1.length == 29) = true := by
    rw [List.all_eq_true]; intro y hy; simpa using hf.leafSeeds.2 y hy
  have hsT : (r.sdT.all fun y => y.1.length == 29) = true := by
    rw [List.all_eq_true]; intro y hy; simpa using hf.keySeeds.2 y hy
  have hT := made_ok (what := "key file") (cfg := c) hw.kT hf.runsT hf.chainsT
  have hB := made_ok (what := "proof file") (cfg := c) hw.kB hf.runsB hf.chainsB
  simp only [frontB, laidParts, keyRecParts, PV.EntryInOf.tieRows, madeT, madeB, hT, hB,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, List.all_cons,
    List.all_nil, Bool.and_true]
  simp [hw.L.root, hw.L.run, hw.kT.root, hc, hf.leafAnswers, hf.keyAnswers, hf.leafRounds,
    hf.leafSeeds.1, hf.keySeeds.1, hsL, hsT, hf.leafRoot0, hf.leafAnswers0Eq,
    _root_.Fmt.bytes_beq_self]
  exact ⟨fun a b hab x hx d hd => hf.leafPaths x (by
      simp only [leafRows, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl ⟨(a, b), hab, hx⟩)) d hd,
    fun x hx d hd => hf.leafPaths x (by
      simp only [leafRows, List.mem_append]; exact Or.inl (Or.inr hx)) d hd,
    fun x hx d hd => hf.leafPaths x (by
      simp only [leafRows, List.mem_append]; exact Or.inr hx) d hd⟩

/-- **The round trip.** -/
theorem decodeD_toBytes (c : ByteArray) (r : RawProof) (hc : c.size = 32) (hw : RawWF r)
    (hf : FrontOK r) : decodeD c (toBytes r) = some (decodedOf c r) := by
  rw [decodeD_toBytes_eq c r hw, if_pos (frontB_of c r hc hw hf)]

/-! ## The ledger's encoder -/

/-- **The well-formed decoded proofs**: those that `decodeD` makes, at the stored `c`, of raw parts
the readers take and whose judged rows all pass. -/
def WFd (d : DecodedProof) : Prop := ∃ r, RawWF r ∧ FrontOK r ∧ decodedOf cStored r = d

/-- Five empty files (never used where `WFd` holds). -/
def noBytes : FormBytes := ⟨[], .empty, .empty, .empty, .empty, .empty⟩

open Classical in
/-- **The encoder**: the written files of the raw parts behind `d`. -/
noncomputable def encode (d : DecodedProof) : FormBytes :=
  if h : WFd d then toBytes (Classical.choose h) else noBytes

/-- **`decodeD (encode d) = some d`** at the stored files. -/
theorem decode_encode (d : DecodedProof) (hd : WFd d) : decodeD cStored (encode d) = some d := by
  unfold encode
  rw [dif_pos hd]
  obtain ⟨hw, hf, he⟩ := Classical.choose_spec hd
  rw [decodeD_toBytes cStored _ FlashVerify.Front.cStoredSize hw hf, he]

/-- **The ledger's `Encoder`, inhabited** (Ledger section B). -/
noncomputable def encoder : Ledger.Encoder := ⟨encode, WFd, decode_encode⟩

/-- **`WitnessWellFormed` from the raw parts.** A circuit whose witness cells mean raw parts
(`rawOf`) that the readers take and whose rows pass means well-formed decoded proofs. What 4.7
proves of its cells is exactly the premise `h`. -/
theorem witnessWellFormed_of_raw (rawOf : ProverData (F P) → Option RawProof)
    (h : ∀ data r, rawOf data = some r → RawWF r ∧ FrontOK r) :
    Ledger.WitnessWellFormed encoder fun data => (rawOf data).map (decodedOf cStored) := by
  intro data d hd
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨r, (h data r hr).1, (h data r hr).2, rfl⟩

/-- **Some parsed proof decodes to every well-formed decoded proof** (the form `SoundSpec`'s
`∃ B` uses). -/
theorem exists_bytes {d : DecodedProof} (hd : WFd d) : ∃ B : FormBytes, decodeD cStored B = some d :=
  ⟨encode d, decode_encode d hd⟩

end FlashVerify.Witness
