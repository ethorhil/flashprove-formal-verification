import FlashVerify.Contract.Statement

/-!
# Step 4.1 contract: the model digest boundary and the top (docs/contract.md sections 4, 6)

`executableVerifier`'s run (`PV.Ride.rideOf`, Johnson/PVR/RideAll.lean:64) is: the five tie
premises, `decodeD`, then `stepsFullAllAt` with the eight parameters of `letsThe` at the public
files: twelve results (`FastSteps`). `stepsOf ℓ Z O` below is that call; `theSteps` is it at
`letsThe`, the stored public files and `Fmt.oracle`. `steps_of_ride`/`ride_of_steps` show it is
exactly what `rideThe` runs, and `accept_of_steps` is the whole lift from the twelve results to
`execVerifier … = some true`, given four public-file facts (`Ledger`).

Everything is proved for any `ℓ Z O` and instantiated at the end: a tactic that touches the stored
files' bytes (`storedPublicFiles` is a literal) would try to hash them.

**The boundary (decision 5, docs/step4-plan.md section 2).** The twelve results split into a model
part (`encOk idOk laidT laidL seed0 seedJ armT armL`: the key file, the leaf file, the commitment)
and a request part (`buildOk laidB num armB`: the prompt, the output, the proof file). In the code
the Bools are short-circuited (a failed `build` zeroes everything), so the two sides are stated as
implications that are **not circular** (`yes_of_sides`): the request side gives `buildOk`
outright; the model side gives `encOk idOk laidT laidL` given `buildOk`; the request side gives
`laidB num armB` given those; the model side gives `seed0 seedJ armT armL` given `laidB`.

What crosses: the request side reads only `(c, e.cm, e.rcd)` of the model's data (`armBE`,
VerifyVFastStepsD.lean; `c` is a public-file constant). So the boundary message is
`(commitment, e.cm, e.rcd)`: 32 + 32 bytes and one record (`RecCells`). The request fact is
`(e.cm, e.rcd, prompt, output)`. The top row pulls both on the same `(cm, rcd)` cells and the
public cells; `steps_of_boundary` and `accept_of_steps` give `SoundSpec`.
-/

namespace FlashVerify.Contract

open VerifierAndGoals (PublicFiles storedPublicFiles asDescriptionFiles InScope)
open VerifiableInference (Commitment Token)
open VerifiableInference.OnPublicFiles.SlotsBehindCutD (FastSteps FileIn EntryIn)
open OnBytes.Flat (RecFull)
open FlashProve (FormBytes DecodedProof decodeD)
open FlashVerify.E3 (Ext)

/-! ## 1. The twelve results, at any files -/

section Generic

variable (ℓ : PV.Ride.Lets) (Z : PublicFiles) (O : ByteArray → ByteArray)

/-- The configuration digest `c`: `O` at the first public string. -/
def cOf : ByteArray := PV.Head.cThru O (asDescriptionFiles Z)

/-- The seven further public digests. -/
def sevenOf : List ByteArray :=
  PV.Head.sevenThru O OnBytes.Tie.recordGround (asDescriptionFiles Z) (cOf Z O)

/-- **The twelve results**: `rideOf ℓ`'s one call of `stepsFullAllAt`
(Johnson/Goal/Tie/RunPureFull.lean:415) on a decoded proof's parts. `none` only where `c` has not
32 bytes. -/
def stepsOf (commitment : Commitment) (prompt output aux : List Token) (cm : Iop.Dig 256)
    (rcd : RecFull) (copy : ℕ) (fT : FileIn) (e : EntryIn) (fB : FileIn) : Option FastSteps :=
  PV.RunPure.Full.stepsFullAllAt {} (ℓ.G (asDescriptionFiles Z))
    (PV.MFull.spI (ℓ.it (asDescriptionFiles Z))) O (cOf Z O) (sevenOf Z O)
    (ℓ.DK (asDescriptionFiles Z)) (ℓ.DP (asDescriptionFiles Z)) (ℓ.runK (asDescriptionFiles Z))
    (ℓ.runP (asDescriptionFiles Z)) (ℓ.dec (asDescriptionFiles Z))
    commitment prompt output aux cm rcd copy fT e fB

/-- The same at a decoded proof. -/
def stepsAtOf (commitment : Commitment) (prompt output : List Token) (d : DecodedProof) :
    Option FastSteps :=
  stepsOf ℓ Z O commitment prompt output d.aux d.cm d.rcd d.copy d.fT d.e d.fB

/-- Where `c` has 32 bytes the twelve results exist. -/
theorem stepsOf_some (hc : (cOf Z O).size = 32) (commitment : Commitment)
    (prompt output aux : List Token) (cm : Iop.Dig 256) (rcd : RecFull) (copy : ℕ) (fT : FileIn)
    (e : EntryIn) (fB : FileIn) :
    ∃ s, stepsOf ℓ Z O commitment prompt output aux cm rcd copy fT e fB = some s := by
  exact ⟨_, by unfold stepsOf PV.RunPure.Full.stepsFullAllAt; exact dif_pos hc⟩

/-- **What `rideOf` ran:** where it returns the twelve results, the proof decoded and `stepsOf`
gave them. -/
theorem stepsOf_of_ride {B : FormBytes} {commitment : Commitment} {prompt output : List Token}
    {s : FastSteps} (h : PV.Ride.rideOf ℓ Z O B commitment prompt output = .ok s) :
    ∃ d : DecodedProof, decodeD (cOf Z O) B = some d ∧
      stepsAtOf ℓ Z O commitment prompt output d = some s := by
  unfold PV.Ride.rideOf at h
  split at h
  · split at h
    · cases h
    · rename_i d hd
      split at h
      · cases h
      · rename_i s' hs
        cases h
        exact ⟨d, hd, hs⟩
  · cases h

/-- **The run from its parts:** the five tie premises, the decoding, the twelve results. -/
theorem ride_of_stepsOf {B : FormBytes} {commitment : Commitment} {prompt output : List Token}
    {d : DecodedProof} {s : FastSteps}
    (hpre : FlashProve.tiePremB (ℓ.live (asDescriptionFiles Z)) Z O B = true)
    (hd : decodeD (cOf Z O) B = some d) (hs : stepsAtOf ℓ Z O commitment prompt output d = some s) :
    PV.Ride.rideOf ℓ Z O B commitment prompt output = .ok s := by
  unfold PV.Ride.rideOf
  rw [if_pos hpre]
  have hd' : decodeD (PV.Head.cThru O (asDescriptionFiles Z)) B = some d := hd
  rw [hd']
  unfold stepsAtOf stepsOf at hs
  have hs' : PV.RunPure.Full.stepsFullAllAt {} (ℓ.G (asDescriptionFiles Z))
      (PV.MFull.spI (ℓ.it (asDescriptionFiles Z))) O (PV.Head.cThru O (asDescriptionFiles Z))
      (PV.Head.sevenThru O OnBytes.Tie.recordGround (asDescriptionFiles Z)
        (PV.Head.cThru O (asDescriptionFiles Z)))
      (ℓ.DK (asDescriptionFiles Z)) (ℓ.DP (asDescriptionFiles Z)) (ℓ.runK (asDescriptionFiles Z))
      (ℓ.runP (asDescriptionFiles Z)) (ℓ.dec (asDescriptionFiles Z))
      commitment prompt output d.aux d.cm d.rcd d.copy d.fT d.e d.fB = some s := hs
  simp only [hs']

/-- **The five tie premises from four public-file facts and the decoding.** -/
theorem tiePrem_of_facts_gen (live : Bool) (h1 : InScope Z = true) (h2 : live = true)
    (h3 : (cOf Z O).size = 32) (h4 : ∀ b ∈ sevenOf Z O, b.size = 32)
    {B : FormBytes} {d : DecodedProof} (hd : decodeD (cOf Z O) B = some d) :
    FlashProve.tiePremB live Z O B = true := by
  unfold FlashProve.tiePremB FlashProve.tieRows
  have h3' : (PV.Head.cThru O (asDescriptionFiles Z)).size = 32 := h3
  have h4' : ∀ b ∈ PV.Head.sevenThru O OnBytes.Tie.recordGround (asDescriptionFiles Z)
      (PV.Head.cThru O (asDescriptionFiles Z)), b.size = 32 := h4
  have hd' : (decodeD (PV.Head.cThru O (asDescriptionFiles Z)) B).isSome = true := by
    have : decodeD (PV.Head.cThru O (asDescriptionFiles Z)) B = some d := hd
    rw [this]; rfl
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  exact ⟨h1, h2, h3', h4', hd'⟩

/-- **The lift to the verdict.** With the public files in scope and well formed, the tie premises,
the decoding and the twelve results all `true`, `verdictThe` accepts. -/
theorem accept_gen {B : FormBytes} {commitment : Commitment} {prompt output : List Token}
    {d : DecodedProof} {s : FastSteps}
    (hscope : InScope Z = true)
    (hlive : FlashProve.protocolDataWellFormed (asDescriptionFiles Z) = true)
    (hpre : FlashProve.tiePremB (ℓ.live (asDescriptionFiles Z)) Z O B = true)
    (hd : decodeD (cOf Z O) B = some d) (hs : stepsAtOf ℓ Z O commitment prompt output d = some s)
    (hyes : s.yes = true) :
    PV.Ride.verdictThe Z O B (PV.Ride.rideOf ℓ Z O B commitment prompt output) = some true := by
  unfold PV.Ride.verdictThe
  rw [ride_of_stepsOf ℓ Z O hpre hd hs]
  simp [hscope, hlive, PV.Ride.verdictFrom, hyes]

end Generic

/-! ## 2. At the stored files -/

/-- The stored public files as the description's files. -/
abbrev Zk : OnBytes.K.Pub := asDescriptionFiles storedPublicFiles

/-- The configuration digest at the stored files (32 bytes: `Ledger.CStoredSize`). -/
abbrev cStored : ByteArray := cOf storedPublicFiles _root_.Fmt.oracle

/-- The seven further digests at the stored files. -/
abbrev sevenStored : List ByteArray := sevenOf storedPublicFiles _root_.Fmt.oracle

/-- **The twelve results at the stored files**, at `letsThe` and `Fmt.oracle`: what `rideThe`
runs. -/
abbrev theSteps := stepsOf PV.Ride.letsThe storedPublicFiles _root_.Fmt.oracle

/-- The same at a decoded proof. -/
abbrev stepsAt := stepsAtOf PV.Ride.letsThe storedPublicFiles _root_.Fmt.oracle

theorem steps_of_ride {B : FormBytes} {commitment : Commitment} {prompt output : List Token}
    {s : FastSteps}
    (h : PV.Ride.rideThe storedPublicFiles _root_.Fmt.oracle B commitment prompt output = .ok s) :
    ∃ d : DecodedProof, decodeD cStored B = some d ∧ stepsAt commitment prompt output d = some s :=
  stepsOf_of_ride PV.Ride.letsThe storedPublicFiles _root_.Fmt.oracle h

theorem ride_of_steps {B : FormBytes} {commitment : Commitment} {prompt output : List Token}
    {d : DecodedProof} {s : FastSteps}
    (hpre : FlashProve.tiePremB (PV.Ride.letsThe.live Zk) storedPublicFiles _root_.Fmt.oracle B
      = true)
    (hd : decodeD cStored B = some d) (hs : stepsAt commitment prompt output d = some s) :
    PV.Ride.rideThe storedPublicFiles _root_.Fmt.oracle B commitment prompt output = .ok s :=
  ride_of_stepsOf PV.Ride.letsThe storedPublicFiles _root_.Fmt.oracle hpre hd hs

/-- **The lift to `execVerifier`.** The four public-file facts are `Ledger.ScopeStored`,
`LiveStored`, `CStoredSize`, `SevenStoredSize`. -/
theorem accept_of_steps {B : FormBytes} {commitment : Commitment} {prompt output : List Token}
    {d : DecodedProof} {s : FastSteps}
    (hscope : InScope storedPublicFiles = true)
    (hlive : FlashProve.protocolDataWellFormed Zk = true)
    (hc : cStored.size = 32) (h7 : ∀ b ∈ sevenStored, b.size = 32)
    (hd : decodeD cStored B = some d) (hs : stepsAt commitment prompt output d = some s)
    (hyes : s.yes = true) :
    execVerifier storedPublicFiles commitment prompt output B = some true :=
  accept_gen PV.Ride.letsThe storedPublicFiles _root_.Fmt.oracle hscope hlive
    (tiePrem_of_facts_gen storedPublicFiles _root_.Fmt.oracle _ hscope hlive hc h7 hd) hd hs hyes

/-! ## 3. The two sides -/

/-- **The model side** of the twelve results, for the key file `fT`, the leaf file `e`, the key's
root and record `cm rcd` and the commitment: at every request, where an instance is built, the
code hashes to the commitment, the key and the leaf file are laid, and, where the proof file is
laid too, the seeds and the two model arms pass. -/
def ModelOK (commitment : Commitment) (cm : Iop.Dig 256) (rcd : RecFull) (fT : FileIn)
    (e : EntryIn) : Prop :=
  ∀ (prompt output aux : List Token) (copy : ℕ) (fB : FileIn) (s : FastSteps),
    theSteps commitment prompt output aux cm rcd copy fT e fB = some s →
    s.buildOk = true →
      s.encOk = true ∧ s.idOk = true ∧ s.laidT = true ∧ s.laidL = true ∧
      (s.laidB = true → s.seed0 = true ∧ s.seedJ = true ∧ s.armT = true ∧ s.armL = true)

/-- **The request side**, for the leaf table's root and record `ecm ercd`, the prompt, the output,
the further tokens, the copy number and the proof file: with any model data whose leaf file has
that root and record, an instance is built, and where the model side's four gates pass, the proof
file is laid, the copy number is right and the proof arm passes. -/
def RequestOK (ecm : Iop.Dig 256) (ercd : RecFull) (prompt output aux : List Token) (copy : ℕ)
    (fB : FileIn) : Prop :=
  ∀ (commitment : Commitment) (cm : Iop.Dig 256) (rcd : RecFull) (fT : FileIn) (e : EntryIn)
    (s : FastSteps), e.cm = ecm → e.rcd = ercd →
    theSteps commitment prompt output aux cm rcd copy fT e fB = some s →
      s.buildOk = true ∧
      (s.encOk = true → s.idOk = true → s.laidT = true → s.laidL = true →
        s.laidB = true ∧ s.num = true ∧ s.armB = true)

/-- **The two sides give all twelve** (no circularity). -/
theorem yes_of_sides {commitment : Commitment} {prompt output aux : List Token} {cm : Iop.Dig 256}
    {rcd : RecFull} {copy : ℕ} {fT : FileIn} {e : EntryIn} {fB : FileIn} {s : FastSteps}
    (hs : theSteps commitment prompt output aux cm rcd copy fT e fB = some s)
    (hm : ModelOK commitment cm rcd fT e)
    (hr : RequestOK e.cm e.rcd prompt output aux copy fB) : s.yes = true := by
  obtain ⟨hb, hr'⟩ := hr commitment cm rcd fT e s rfl rfl hs
  obtain ⟨h1, h2, h3, h4, hm'⟩ := hm prompt output aux copy fB s hs hb
  obtain ⟨h5, h6, h7⟩ := hr' h1 h2 h3 h4
  obtain ⟨h8, h9, h10, h11⟩ := hm' h5
  simp [FastSteps.yes, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-! ## 4. The boundary channels -/

/-- The leaf table's record as cells: `RecFull = RecP NZ v 29 1` (OnBytes/Slice/KeyOfRec.lean:48):
29 field-extension words and one nonzero element for its one slot, and an array of `2 ^ v` elements
indexed by `v` bits. `n = 2 ^ v` is a parameter so that `ProvableStruct` derives. -/
structure RecCells (n : ℕ) (F : Type) where
  tab : Vector (Ext F) 29
  nz : Ext F
  arr : Vector (Ext F) n
deriving ProvableStruct

/-- The index of `v` bits in the record's array: bit `i` has weight `2 ^ i`. (The convention is to
be held against upstream's `keyOf`/`recordRead`: `Ledger.RecIndexConvention`.) -/
def recIndex {v : ℕ} (b : Fin v → Bool) : ℕ := ∑ i : Fin v, if b i then 2 ^ i.val else 0

/-- The cells mean the record `rcd` (`n = 2 ^ v` at the full size's `v`: `Ledger.RecordWidth`). -/
def RecMeans {n : ℕ} (c : RecCells n (F P)) (rcd : RecFull) : Prop :=
  (∀ i : Fin 29, (rcd.1 0).1 i = FlashVerify.E3.toE c.tab[i]) ∧
  (rcd.1 0).2.val = FlashVerify.E3.toE c.nz ∧
  ∀ b, rcd.2 (b, 0) = FlashVerify.E3.toE (c.arr.toList.getD (recIndex b) ⟨0, 0, 0⟩)

/-- The boundary message: the commitment, the leaf table's root, the leaf table's record. -/
structure ModelMsg (n : ℕ) (F : Type) where
  commitment : Digest32 F
  cm : Digest32 F
  rcd : RecCells n F
deriving ProvableStruct

/-- **The model digest boundary.** Guarantee: some key file, leaf file and key root/record, whose
leaf file has this root and record, satisfy the model side at this commitment. Pushed by the model
part's top row; pulled by the top row. -/
def modelChannel (n : ℕ) : Channel (F P) (ModelMsg n) where
  name := "model"
  Guarantees m _ :=
    IsDigest m.commitment ∧ IsDigest m.cm ∧
    ∃ (cm : Iop.Dig 256) (rcd : RecFull) (fT : FileIn) (e : EntryIn),
      e.cm = _root_.Run.bytesToDig (digestOf m.cm) ∧ RecMeans m.rcd e.rcd ∧
      ModelOK (_root_.Run.bytesToDig (digestOf m.commitment)) cm rcd fT e

/-- The request message: the leaf table's root and record, the prompt, the output. -/
structure RequestMsg (n nP nO : ℕ) (F : Type) where
  cm : Digest32 F
  rcd : RecCells n F
  prompt : Vector F nP
  output : Vector F nO
deriving ProvableStruct

/-- **The request boundary.** Guarantee: some further tokens, copy number and proof file satisfy
the request side at this root, record, prompt and output. Pushed by the request part's top row. -/
def requestChannel (n nP nO : ℕ) : Channel (F P) (RequestMsg n nP nO) where
  name := "request"
  Guarantees m _ :=
    IsDigest m.cm ∧
    ∃ (ercd : RecFull) (aux : List Token) (copy : ℕ) (fB : FileIn),
      RecMeans m.rcd ercd ∧
      RequestOK (_root_.Run.bytesToDig (digestOf m.cm)) ercd (tokensOf m.prompt) (tokensOf m.output)
        aux copy fB

/-- **The top.** From the two boundary facts on the same root and record cells, one decoded proof
with all twelve results, as `SoundSpec` wants it (then `Ledger.Encoder` gives `B`). `hrecInj`: the
record cells mean one record (`RecMeans` is a function of the cells: 4.4). -/
theorem steps_of_boundary {n nP nO : ℕ} (data : ProverData (F P))
    {mm : ModelMsg n (F P)} {rm : RequestMsg n nP nO (F P)}
    (cmC : Digest32 (F P)) (rcdC : RecCells n (F P))
    (hm1 : mm.cm = cmC) (hm2 : mm.rcd = rcdC) (hr1 : rm.cm = cmC) (hr2 : rm.rcd = rcdC)
    (hm : (modelChannel n).Guarantees mm data) (hr : (requestChannel n nP nO).Guarantees rm data)
    (hrecInj : ∀ (a b : RecFull), RecMeans rcdC a → RecMeans rcdC b → a = b)
    (hc : cStored.size = 32) :
    ∃ (d : DecodedProof) (s : FastSteps),
      stepsAt (_root_.Run.bytesToDig (digestOf mm.commitment)) (tokensOf rm.prompt)
        (tokensOf rm.output) d = some s ∧ s.yes = true := by
  obtain ⟨_, _, cm, rcd, fT, e, hecm, hrec, hM⟩ := hm
  obtain ⟨_, ercd, aux, copy, fB, hrec', hR⟩ := hr
  rw [hm2] at hrec
  rw [hr2] at hrec'
  have he : e.rcd = ercd := hrecInj _ _ hrec hrec'
  obtain ⟨s, hs⟩ := stepsOf_some PV.Ride.letsThe storedPublicFiles _root_.Fmt.oracle hc
    (_root_.Run.bytesToDig (digestOf mm.commitment)) (tokensOf rm.prompt) (tokensOf rm.output)
    aux cm rcd copy fT e fB
  refine ⟨⟨aux, cm, rcd, copy, fT, e, fB⟩, s, hs, yes_of_sides hs hM ?_⟩
  rw [hecm, he, hm1, ← hr1]
  exact hR

end FlashVerify.Contract
