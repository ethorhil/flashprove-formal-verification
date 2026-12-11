import FlashVerify.Pilot.ChipBase
import FlashVerify.Pilot.LogTable

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: adding a list of finished side tables to a sound ensemble (`addAux`)

MS-1 left the list builder for round-fact and log tables open (`addAux`, ms-1-spec 9.1). Here:
`AuxT` is a channel with the one component that pushes it, whose own guarantees are chip channels
(`bytes`, `xor64`, `blake2b_f`) and whose only requirement is its channel. `addAux E l` adds, for
each entry, the channel, the component, and marks the channel finished; the side conditions are
name freshness against `E` and among the entries. `addAux_finished`, `addAux_channels`,
`addAux_tables`: what the result holds.
-/

namespace FlashVerify.Lane.Layers.K5G

open Air.Flat
open FlashVerify.Narrow
open FlashVerify.Draw (P)

/-- A side table: its channel and the component pushing it. -/
structure AuxT where
  ch : RawChannel (F P)
  cons : ch.Consistent
  comp : Component (F P)
  hreq : comp.circuit.channelsWithRequirements = [ch]
  hguar : ∀ c ∈ comp.circuit.channelsWithGuarantees,
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw

variable {PIO : TypeMap} [ProvableType PIO] {balance : Balance (F P)}

/-- The chip channels are finished. -/
def ChipsFin (E : SoundEnsemble (F P) PIO balance) : Prop :=
  bytes.channel.toRaw ∈ E.finished ∧ xChannel.toRaw ∈ E.finished ∧ fChannel.toRaw ∈ E.finished

/-- **Add the side tables**, each channel finished after its table. -/
def addAux : (E : SoundEnsemble (F P) PIO balance) → ChipsFin E → (l : List AuxT) →
    (∀ a ∈ l, a.ch.name ∉ E.channels.map (·.name)) → (l.map (·.ch.name)).Nodup →
    (∀ a ∈ l, a.comp.circuit.name ∉ E.tables.map (·.circuit.name)) →
    (l.map (·.comp.circuit.name)).Nodup → SoundEnsemble (F P) PIO balance
  | E, _, [], _, _, _, _ => E
  | E, hc, a :: l, h1, h2, h3, h4 =>
    have f1 : a.ch.name ∉ E.channels.map (·.name) := h1 a (List.mem_cons_self ..)
    let E1 := E.addChannel a.ch f1
    have g2 : a.comp.circuit.channelsWithGuarantees ⊆ E1.finished := fun c hc' => by
      rcases a.hguar c hc' with rfl | rfl | rfl
      · exact hc.1
      · exact hc.2.1
      · exact hc.2.2
    have r2 : ∀ c ∈ a.comp.circuit.channelsWithRequirements, c ∈ E1.channels ∧ c ∉ E1.finished := by
      intro c hc'
      rw [a.hreq] at hc'
      obtain rfl := List.mem_singleton.mp hc'
      refine ⟨List.mem_cons_self .., fun hf => f1 ?_⟩
      exact List.mem_map.mpr ⟨_, E.finished_subset hf, rfl⟩
    let E2 := E1.addTable a.comp g2 r2 (h3 a (List.mem_cons_self ..))
    let E3 := @SoundEnsemble.markFinished _ _ _ _ _ E2 a.ch a.cons (List.mem_cons_self ..)
    addAux E3 ⟨List.mem_cons_of_mem _ hc.1, List.mem_cons_of_mem _ hc.2.1, List.mem_cons_of_mem _ hc.2.2⟩
      l
      (fun b hb hn => by
        have hn' : b.ch.name ∈ (a.ch :: E.channels).map (·.name) := hn
        rw [List.map_cons, List.mem_cons] at hn'
        rcases hn' with he | he
        · exact (List.nodup_cons.mp h2).1 (by simp only [List.mem_map]; exact ⟨b, hb, he⟩)
        · exact h1 b (List.mem_cons_of_mem _ hb) he)
      (List.nodup_cons.mp h2).2
      (fun b hb hn => by
        have hn' : b.comp.circuit.name ∈ (a.comp :: E.tables).map (·.circuit.name) := hn
        rw [List.map_cons, List.mem_cons] at hn'
        rcases hn' with he | he
        · exact (List.nodup_cons.mp h4).1 (by simp only [List.mem_map]; exact ⟨b, hb, he⟩)
        · exact h3 b (List.mem_cons_of_mem _ hb) he)
      (List.nodup_cons.mp h4).2

set_option maxHeartbeats 4000000 in
theorem addAux_finished : ∀ (E : SoundEnsemble (F P) PIO balance) (hc : ChipsFin E) (l : List AuxT)
    (h1 : ∀ a ∈ l, a.ch.name ∉ E.channels.map (·.name)) (h2 : (l.map (·.ch.name)).Nodup)
    (h3 : ∀ a ∈ l, a.comp.circuit.name ∉ E.tables.map (·.circuit.name))
    (h4 : (l.map (·.comp.circuit.name)).Nodup) (c : RawChannel (F P)),
    c ∈ (addAux E hc l h1 h2 h3 h4).finished ↔ c ∈ E.finished ∨ ∃ a ∈ l, c = a.ch
  | E, hc, [], h1, h2, h3, h4, c => by simp [addAux]
  | E, hc, a :: l, h1, h2, h3, h4, c => by
    rw [addAux, addAux_finished]
    show c ∈ a.ch :: E.finished ∨ _ ↔ _
    simp only [List.mem_cons]
    aesop

set_option maxHeartbeats 4000000 in
theorem addAux_channels : ∀ (E : SoundEnsemble (F P) PIO balance) (hc : ChipsFin E) (l : List AuxT)
    (h1 : ∀ a ∈ l, a.ch.name ∉ E.channels.map (·.name)) (h2 : (l.map (·.ch.name)).Nodup)
    (h3 : ∀ a ∈ l, a.comp.circuit.name ∉ E.tables.map (·.circuit.name))
    (h4 : (l.map (·.comp.circuit.name)).Nodup) (c : RawChannel (F P)),
    c ∈ (addAux E hc l h1 h2 h3 h4).channels ↔ c ∈ E.channels ∨ ∃ a ∈ l, c = a.ch
  | E, hc, [], h1, h2, h3, h4, c => by simp [addAux]
  | E, hc, a :: l, h1, h2, h3, h4, c => by
    rw [addAux, addAux_channels]
    show c ∈ a.ch :: E.channels ∨ _ ↔ _
    simp only [List.mem_cons]
    aesop

set_option maxHeartbeats 4000000 in
theorem addAux_tables : ∀ (E : SoundEnsemble (F P) PIO balance) (hc : ChipsFin E) (l : List AuxT)
    (h1 : ∀ a ∈ l, a.ch.name ∉ E.channels.map (·.name)) (h2 : (l.map (·.ch.name)).Nodup)
    (h3 : ∀ a ∈ l, a.comp.circuit.name ∉ E.tables.map (·.circuit.name))
    (h4 : (l.map (·.comp.circuit.name)).Nodup) (t : Component (F P)),
    t ∈ (addAux E hc l h1 h2 h3 h4).tables ↔ t ∈ E.tables ∨ ∃ a ∈ l, t = a.comp
  | E, hc, [], h1, h2, h3, h4, t => by simp [addAux]
  | E, hc, a :: l, h1, h2, h3, h4, t => by
    rw [addAux, addAux_tables]
    show t ∈ a.comp :: E.tables ∨ _ ↔ _
    simp only [List.mem_cons]
    aesop

set_option maxHeartbeats 4000000 in
theorem addAux_tables_eq : ∀ (E : SoundEnsemble (F P) PIO balance) (hc : ChipsFin E) (l : List AuxT)
    (h1 : ∀ a ∈ l, a.ch.name ∉ E.channels.map (·.name)) (h2 : (l.map (·.ch.name)).Nodup)
    (h3 : ∀ a ∈ l, a.comp.circuit.name ∉ E.tables.map (·.circuit.name))
    (h4 : (l.map (·.comp.circuit.name)).Nodup),
    (addAux E hc l h1 h2 h3 h4).tables = (l.map (·.comp)).reverse ++ E.tables
  | E, hc, [], h1, h2, h3, h4 => rfl
  | E, hc, a :: l, h1, h2, h3, h4 => by
    rw [addAux, addAux_tables_eq]
    show _ ++ (a.comp :: E.tables) = _
    simp

end FlashVerify.Lane.Layers.K5G
