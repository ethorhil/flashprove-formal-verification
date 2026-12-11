import FlashVerify.Lane.Prox.K12ShapeSourceQuiet
import Johnson.RunOne.KeyKeepsAt

/-! Sample provenance throughout the key first chain, including all three
K1 senders. Only actual sender rows are admitted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means OnBytes.Slice VerifiableInference.Desc

def SamplesStay (A B : Statement) : Prop := SourcePrim.PureSamples A → SourcePrim.PureSamples B

theorem groundQuiet_samples : Ground.GroundQuiet SamplesStay where
  refl := fun _ h => h
  trans := fun h k x => k (h x)
  newGroup := by
    intro L d d' c z g h hp
    unfold Ground.newGroupP at h
    split at h
    · cases h; exact hp
    · cases h
  recv := by
    intro L ft d d' sent ids h hp
    unfold Ground.recvP at h
    split at h
    · obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact SourcePrim.sent hp _
    · cases h
  join := by
    intro L d d' g o k h hp
    unfold Ground.joinP at h
    split at h
    · obtain ⟨G, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact SourcePrim.modify hp _ _ (fun _ h => h)
    · cases h
  addRow := by
    intro L d d' g row h hp
    unfold Ground.addRowP at h
    split at h
    · cases h; exact hp
    · cases h
  takeMask := by
    intro L d d' o n h hp
    unfold Ground.takeMaskP at h
    split at h
    · obtain ⟨l, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact SourcePrim.modify hp _ _ (fun _ h => h)
    · cases h
  closeLedger := by
    intro L d d' o h hp
    unfold Ground.closeLedgerP at h
    split at h
    · cases h; exact SourcePrim.close _ _ hp
    · cases h
  spendAsMask := by
    intro L d d' o h hp
    unfold Ground.spendAsMaskP at h
    split at h
    · cases h; exact SourcePrim.modify hp _ _ (fun _ h => h)
    · cases h
  adopt := by
    intro L d d' sent given ids h hp
    unfold Ground.adoptP at h
    split at h
    · obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact SourcePrim.sent hp _
    · cases h

namespace KeySamples
open Key Johnson.RunOne.KeyKeeps
open Keeps (Decides Fn andThen_decides emap_ok named_ok)
open ChainEnd (bind_ok)
variable {β Cl : Type}

private theorem tr (a b c : ChainState β)
    (h : SamplesStay a.d.st b.d.st) (k : SamplesStay b.d.st c.d.st) :
    SamplesStay a.d.st c.d.st := fun x => k (h x)

theorem seat (name : String) (P : K1.Par) :
    Decides (Ground.By SamplesStay st₁) (sendingSeat (β := β) (Cl := Cl) name P) := by
  intro s rs gs s' h hp
  obtain ⟨y, hy, he⟩ := emap_ok h
  obtain ⟨x, hx, hxy⟩ := emap_ok hy
  rw [← he, ← hxy]
  cases rs with
  | nil => cases hx
  | cons r1 rs =>
    cases rs with
    | nil => cases hx
    | cons r2 rs =>
      cases rs with
      | nil =>
        have hs := decideSend_samplesPure P s.debt (withLoc s.d (#[] : Array Nat))
          x.2 r1 r2 x.1 hx hp
        exact hs
      | cons _ _ => cases hx

theorem openRanges (one : Params.OneTime) :
    Fn (Ground.By SamplesStay (st₁ (β := β))) (openRangesGroup one) := by
  intro s s' h
  unfold openRangesGroup at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨g, hg, h⟩ := bind_ok h
  obtain ⟨d, hd, h⟩ := bind_ok h
  rw [← Except.ok.inj h]
  exact groundQuiet_samples.trans
    (groundQuiet_samples.newGroup _ _ _ _ g.1 (named_ok hg))
    (groundQuiet_samples.join _ _ _ _ _ (named_ok hd))

theorem idx (one : Params.OneTime) (N : Pieces) (groups : List (List Nat)) :
    Decides (Ground.By SamplesStay st₁) (sendIndexMasks (β := β) (Cl := Cl) one N groups) :=
  andThen_decides _ tr _ _ _ (seat _ _) (quietAt_keeps (R := SamplesStay) fun s s' h => by
    obtain ⟨_, _, h⟩ := bind_ok h
    rw [← Except.ok.inj h]
    exact fun x => x)

theorem msg (one : Params.OneTime) (N : Pieces) (groups : List (List Nat)) :
    Decides (Ground.By SamplesStay st₁) (sendOwnMessage (β := β) (Cl := Cl) one N groups) :=
  andThen_decides _ tr _ _ _ (seat _ _) (quietAt_keeps (R := SamplesStay) (openRanges one))

theorem pile (keysOf : β → List (List Lkp.Keys)) (one : Params.OneTime) :
    Fn (Ground.By SamplesStay st₁) (layPile keysOf one) := by
  intro s s' h
  unfold layPile at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  rw [← Except.ok.inj h]
  exact fun x => x

theorem batt (keysOf : β → List (List Lkp.Keys)) (one : Params.OneTime)
    (N : Pieces) (sent : Nat) :
    Decides (Ground.By SamplesStay st₁) (batchTableRows (Cl := Cl) keysOf one N sent) :=
  andThen_decides _ tr _ _ _
    (andThen_decides _ tr _ _ _
      (andThen_decides _ tr _ _ _
        (quietAt_keeps (R := SamplesStay) (pile keysOf one))
        (K13.frontB_keeps groundQuiet_samples _ st₁ lens_lensSt _))
      (K13.battB_keeps groundQuiet_samples _ st₁ lens_lensSt _))
    (K13.quietB_keeps groundQuiet_samples _ st₁ lens_lensSt _)

theorem w (one : Params.OneTime) (N : Pieces) (sent : Nat) (groups : List (List Nat)) :
    ∀ b ∈ (sendW (β := β) (Cl := Cl) one N sent groups).toList,
      Decides (Ground.By SamplesStay st₁) b := by
  intro b hb
  unfold sendW at hb
  cases hm : linMessageW one.lin with
  | none => rw [hm] at hb; cases hb
  | some msg =>
    rw [hm] at hb
    simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hb
    rw [hb]
    exact andThen_decides _ tr _ _ _
      (andThen_decides _ tr _ _ _
        (andThen_decides _ tr _ _ _
          (quietAt_keeps (R := SamplesStay) fun s s' h => by
            obtain ⟨_, _, h⟩ := bind_ok h
            rw [← Except.ok.inj h]; exact fun x => x)
          (seat _ _))
        (quietAt_keeps (R := SamplesStay) fun s s' h => by
          rw [← Except.ok.inj h]; exact fun x => x))
      (K13.rowsB_keeps groundQuiet_samples _ st₁ lens_lensSt _)

theorem caller (one : Params.OneTime) (i : Nat) (x : Lookup) :
    Decides (Ground.By SamplesStay st₁) (Key.caller one i x) :=
  quietAt_keeps (R := SamplesStay) fun s s' h => by
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨o, ho, h⟩ := bind_ok h
    obtain ⟨k, hk, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    rw [← Except.ok.inj h]
    exact groundQuiet_samples.trans
      (groundQuiet_samples.takeMasks _ _ _ _ o.1 (named_ok ho))
      (groundQuiet_samples.takeMasks _ _ _ _ k.1 (named_ok hk))

theorem layRows (one : Params.OneTime) :
    Decides (Ground.By SamplesStay st₁) (Key.layRows one) :=
  quietAt_keeps (R := SamplesStay) fun s s' h => by
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨d, hd, h⟩ := bind_ok h
    rw [← Except.ok.inj h]
    exact groundQuiet_samples.addRows _ _ _ _ (named_ok hd)

theorem link (one : Params.OneTime) (set : Params.Setting) (i : Nat) (x : Lookup) :
    Keeps.LinkKeeps (Ground.By SamplesStay st₁) (lookupLink one set i x) := by
  refine ⟨fun s s' h => ?_, fun b hb => ?_,
    fun f hf => layer_keeps one set i x f hf, fun b hb => (by cases hb), fun s s' h => ?_⟩
  · obtain ⟨_, _, h⟩ := bind_ok h
    rw [← Except.ok.inj h]; exact fun x => x
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨caller one i x, fun c hc => (by cases hc), fun c hc => (by cases hc)⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact k3_whole (fun _ x => x) set i x
      · cases hb
  · rw [← Except.ok.inj h]; exact fun x => x

theorem first (one : Params.OneTime) (D : List Fmt.DeclaredRound)
    (told : List ProofFile.Root) (set : Params.Setting) (N : H2U.PlaceNums)
    (h12 : Decides (Ground.By SamplesStay st₁)
      (rangesTest (enterRanges one) leaveRanges N : Block FirstState Key.Claim)) :
    Keeps.ChainKeeps (Ground.By SamplesStay st₁) (firstChain one D told set N) := by
  refine ⟨idx _ _ _, fun b hb => ?_, fun L hL => ?_, fun b hb => ?_, ?_⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact msg _ _ _
    · cases hb
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hL
    exact link one set x.2 x.1
  · rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact layRows one
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact h12
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact batt _ _ _ _
          · cases hb
    · exact w _ _ _ _ b hb
  · intro s rs gs s' h
    obtain ⟨_, _, he⟩ := emap_ok h
    rw [← he]; exact fun x => x

end KeySamples
end FlashVerify.Lane.Prox.K12Shape
