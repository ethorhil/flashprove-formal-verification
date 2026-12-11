import FlashVerify.Lane.Prox.K12ShapeSourcePrim
import Johnson.Desc.K1.Quiet
import Johnson.Desc.Key.Laid.SendLaid

/-! Producer-source preservation through the eight quiet ground calls and
the actual K1 sender. Admission is covered only for sender-made rows. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means OnBytes.Slice VerifiableInference.Desc

def SourceReady (S : Statement) : Prop := SourcePrim.Valid S ∧ S.codes.lengthsOk = true
def SourceStays (S S' : Statement) : Prop := SourceReady S → SourceReady S'

theorem sourceReady_of (S S' : Statement) (hc : S'.codes = S.codes)
    (hi : InOrder S → InOrder S')
    (ho : SourcePrim.OpenRows S → SourcePrim.OpenRows S')
    (hp : SourcePrim.PureSamples S → SourcePrim.PureSamples S') : SourceStays S S' := by
  rintro ⟨⟨h1, h2, h3⟩, h4⟩
  exact ⟨⟨hi h1, ho h2, (SourcePrim.pure_iff _).mp (hp ((SourcePrim.pure_iff _).mpr h3))⟩,
    by rw [hc]; exact h4⟩

theorem groundQuiet_sources : Ground.GroundQuiet SourceStays where
  refl := fun _ h => h
  trans := fun h k x => k (h x)
  newGroup := by
    intro L d d' c z g h
    apply sourceReady_of _ _ (Ground.groundKeeps_grows.newGroup _ _ _ _ _ h).1
      (newGroupP_keeps h) (SourcePrim.groundKeeps_open.newGroup _ _ _ _ _ h)
    intro hp
    unfold Ground.newGroupP at h
    split at h
    · cases h; exact hp
    · cases h
  recv := by
    intro L ft d d' sent ids h
    apply sourceReady_of _ _ (Ground.groundKeeps_grows.recv _ _ _ _ _ h).1
      (recvP_keeps h) (SourcePrim.groundKeeps_open.recv _ _ _ _ _ h)
    intro hp
    unfold Ground.recvP at h
    split at h
    · obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact SourcePrim.sent hp _
    · cases h
  join := by
    intro L d d' g o k h
    apply sourceReady_of _ _ (Ground.groundKeeps_grows.join _ _ _ _ _ h).1
      (joinP_keeps h) (SourcePrim.groundKeeps_open.join _ _ _ _ _ h)
    intro hp
    unfold Ground.joinP at h
    split at h
    · obtain ⟨G, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact SourcePrim.modify hp _ _ (fun _ h => h)
    · cases h
  addRow := by
    intro L d d' g row h
    apply sourceReady_of _ _ (Ground.groundKeeps_grows.addRow _ _ _ _ h).1
      (fun hi => (addRowP_keeps h hi).1)
      (SourcePrim.groundKeeps_open.addRow _ _ _ _ h)
    intro hp
    unfold Ground.addRowP at h
    split at h
    · cases h; exact hp
    · cases h
  takeMask := by
    intro L d d' o n h
    apply sourceReady_of _ _ (Ground.groundKeeps_grows.takeMask _ _ _ _ h).1
      (takeMaskP_keeps h) (SourcePrim.groundKeeps_open.takeMask _ _ _ _ h)
    intro hp
    unfold Ground.takeMaskP at h
    split at h
    · obtain ⟨l, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact SourcePrim.modify hp _ _ (fun _ h => h)
    · cases h
  closeLedger := by
    intro L d d' o h
    apply sourceReady_of _ _ (Ground.groundKeeps_grows.closeLedger _ _ _ h).1
      (closeLedgerP_keeps h) (SourcePrim.groundKeeps_open.closeLedger _ _ _ h)
    intro hp
    unfold Ground.closeLedgerP at h
    split at h
    · cases h; exact SourcePrim.close _ _ hp
    · cases h
  spendAsMask := by
    intro L d d' o h
    apply sourceReady_of _ _ (Ground.groundKeeps_grows.spendAsMask _ _ _ h).1
      (spendAsMaskP_keeps h) (SourcePrim.groundKeeps_open.spendAsMask _ _ _ h)
    intro hp
    unfold Ground.spendAsMaskP at h
    split at h
    · cases h; exact SourcePrim.modify hp _ _ (fun _ h => h)
    · cases h
  adopt := by
    intro L d d' sent given ids h
    apply sourceReady_of _ _ (Ground.groundKeeps_grows.adopt _ _ _ _ _ h).1
      (adoptP_keeps h) (SourcePrim.groundKeeps_open.adopt _ _ _ _ _ h)
    intro hp
    unfold Ground.adoptP at h
    split at h
    · obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact SourcePrim.sent hp _
    · cases h

theorem decideSend_samplesPure {L : Type} (P : K1.Par) (owed : Option Nat)
    (d d' : _root_.Desc.Plain.DState L) (r1 r2 : Fmt.RoundView) (ids : Array Nat)
    (h : K1.decideSend P owed d [r1, r2] = .ok (ids, d'))
    (hp : SourcePrim.PureSamples d.st) : SourcePrim.PureSamples d'.st := by
  obtain ⟨_, _, he⟩ := (K1.decideSend_iff P owed d d' r1 r2 ids).mp h
  rw [he]
  intro x hx
  change x ∈ (d.st.oracles.toList ++ K1.outs P.codes (K1.seedsOf P r1)
    d.st.oracles.size (K1.shapesOf P) (K1.answersIn r2)).toArray.toList at hx
  rw [List.toList_toArray, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hp x hx
  · have hall : ∀ (ss : List OracleShape) (o : Nat) (ys : List E),
        ∀ x ∈ K1.outs P.codes (K1.seedsOf P r1) o ss ys,
          ∀ r ∈ x.sampleRows.toList, PlainRow r := by
      intro ss
      induction ss with
      | nil => intro _ _ _ hx; cases hx
      | cons s ss ih =>
        intro o ys x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · unfold K1.wr
          split
          · intro r hr; cases hr
          · intro r hr
            unfold K1.rowsOf at hr
            rw [List.toList_toArray] at hr
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
            exact SourcePrim.sampleRow_plain _ _ _ _ _ _
        · exact ih _ _ x hx
    exact hall _ _ _ x hx

theorem decideSend_sources {L : Type} (P : K1.Par) (owed : Option Nat)
    (d d' : _root_.Desc.Plain.DState L) (r1 r2 : Fmt.RoundView) (ids : Array Nat)
    (hp : K1.planOkOwn P = true) (hf : roundsFit (K1.rounds P) [r1, r2] = true)
    (h : K1.decideSend P owed d [r1, r2] = .ok (ids, d')) : SourceStays d.st d'.st := by
  have hc : d'.st.codes = d.st.codes := by
    obtain ⟨_, _, he⟩ := (K1.decideSend_iff P owed d d' r1 r2 ids).mp h
    rw [he]; rfl
  apply sourceReady_of _ _ hc
    (Key.LaidW.send_order P owed d d' r1 r2 ids hp hf h)
    (K1.Rel.decideSend_keeps SourcePrim.groundKeeps_open P owed d [r1, r2] (ids, d') h)
    (decideSend_samplesPure P owed d d' r1 r2 ids h)

end FlashVerify.Lane.Prox.K12Shape
