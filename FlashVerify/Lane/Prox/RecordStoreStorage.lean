import FlashVerify.Lane.Prox.RecordProducerStorage
import Johnson.Desc.Means.Keeps

/-! Propagation of a per-row predicate through the ground's store mutations.
Upstream's `GroundKeeps` cannot carry storage: its addRow arm sees only the
rowL verdict, which does not bound buffers (`rowL_does_not_bound_storage`).
Here every addRow step instead takes the new row's predicate from its actual
producer. All lemmas are generic in the predicate `Q`. -/
namespace FlashVerify.Lane.Prox.PartState
open OnBytes VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Every open row of every group satisfies `Q`. -/
def RowsHold (Q : Row → Prop) (S : Statement) : Prop :=
  ∀ (g : Nat) (G : Group), S.groups[g]? = some G → ∀ r ∈ G.rows.toList, Q r

theorem rowsHold_none {Q : Row → Prop} {S : Statement} (h : S.groups = #[]) : RowsHold Q S := by
  intro g G hG
  rw [h] at hG
  simp at hG

theorem rowsHold_same {Q : Row → Prop} {A B : Statement} (h : B.groups = A.groups)
    (hA : RowsHold Q A) : RowsHold Q B := by
  intro g G hG
  rw [h] at hG
  exact hA g G hG

theorem rowsHold_modify {Q : Row → Prop} {A B : Statement} (g : Nat) (f : Group → Group)
    (h : B.groups = A.groups.modify g f)
    (hf : ∀ G, A.groups[g]? = some G → (∀ r ∈ G.rows.toList, Q r) →
      ∀ r ∈ (f G).rows.toList, Q r) (hA : RowsHold Q A) : RowsHold Q B := by
  intro g' G' hG'
  rw [h, Array.getElem?_modify] at hG'
  by_cases c : g = g'
  · rw [if_pos c] at hG'
    obtain ⟨G, h1, rfl⟩ := Option.map_eq_some_iff.1 hG'
    subst c
    exact hf G h1 (hA g G h1)
  · rw [if_neg c] at hG'
    exact hA g' G' hG'

theorem rowsHold_mono {Q R : Row → Prop} {S : Statement} (h : ∀ r, Q r → R r)
    (hS : RowsHold Q S) : RowsHold R S :=
  fun g G hG r hr => h r (hS g G hG r hr)

theorem rowsHold_and {Q R : Row → Prop} {S : Statement} (hQ : RowsHold Q S)
    (hR : RowsHold R S) : RowsHold (fun r => Q r ∧ R r) S :=
  fun g G hG r hr => ⟨hQ g G hG r hr, hR g G hG r hr⟩

/-! ### The ground's mutations -/

section
variable {L : Type} {Q : Row → Prop}

/-- The only step that adds an open row needs the row's own predicate. -/
theorem rowsHold_addRowP {d d' : _root_.Desc.Plain.DState L} {g : Nat} {row : Row}
    (hq : Q row) (h : Ground.addRowP d g row = some d') (hA : RowsHold Q d.st) :
    RowsHold Q d'.st := by
  unfold Ground.addRowP at h
  split at h
  · obtain rfl := Option.some.inj h
    refine rowsHold_modify g (fun G => { G with rows := G.rows.push row }) rfl
      (fun G _ hr r hm => ?_) hA
    have hm' : r ∈ (G.rows.push row).toList := hm
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm'
    rcases hm' with hm' | rfl
    · exact hr r hm'
    · exact hq
  · cases h

theorem rowsHold_addRowsFrom {g : Nat} :
    ∀ (rows : List Row) (d d' : _root_.Desc.Plain.DState L), (∀ r ∈ rows, Q r) →
      Ground.addRowsFrom g rows d = some d' → RowsHold Q d.st → RowsHold Q d'.st := by
  intro rows
  induction rows with
  | nil => intro d d' _ h hA; cases h; exact hA
  | cons row rows ih =>
    intro d d' hq h hA
    simp only [Ground.addRowsFrom] at h
    obtain ⟨d1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ih d1 d' (fun r hr => hq r (List.mem_cons_of_mem _ hr)) h2
      (rowsHold_addRowP (hq row List.mem_cons_self) h1 hA)

theorem rowsHold_addRowsP {d d' : _root_.Desc.Plain.DState L} {g : Nat} {rows : List Row}
    (hq : ∀ r ∈ rows, Q r) (h : Ground.addRowsP d g rows = some d') (hA : RowsHold Q d.st) :
    RowsHold Q d'.st := by
  unfold Ground.addRowsP at h
  split at h
  · exact rowsHold_addRowsFrom rows d d' hq h hA
  · cases h

theorem rowsHold_newGroupP {d d' : _root_.Desc.Plain.DState L} {code maskCode n : Nat}
    (h : Ground.newGroupP d code maskCode = some (n, d')) (hA : RowsHold Q d.st) :
    RowsHold Q d'.st := by
  unfold Ground.newGroupP at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro g G hG
    have hG' : (d.st.groups.push { code := code, maskCode := maskCode })[g]? = some G := hG
    rw [Array.getElem?_push] at hG'
    split at hG'
    · obtain rfl := Option.some.inj hG'
      intro r hr
      cases hr
    · exact hA g G hG'
  · cases h

theorem rowsHold_recvP {ft : Nat} {d d' : _root_.Desc.Plain.DState L}
    {sent : Array OracleNotice} {ids : Array Nat}
    (h : Ground.recvP ft d sent = some (ids, d')) (hA : RowsHold Q d.st) :
    RowsHold Q d'.st := by
  unfold Ground.recvP at h
  split at h
  · obtain ⟨lay, -, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact rowsHold_same rfl hA
  · cases h

theorem rowsHold_admitP {d d' : _root_.Desc.Plain.DState L} {o : Nat} {rows : Array Row}
    (h : Ground.admitP d o rows = some d') (hA : RowsHold Q d.st) : RowsHold Q d'.st := by
  unfold Ground.admitP at h
  split at h
  · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨pl, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    exact rowsHold_same rfl hA
  · cases h

theorem rowsHold_joinP {d d' : _root_.Desc.Plain.DState L} {g o : Nat} {kept : Bool}
    (h : Ground.joinP d g o kept = some d') (hA : RowsHold Q d.st) : RowsHold Q d'.st := by
  unfold Ground.joinP at h
  split at h
  · obtain ⟨G, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact rowsHold_modify g (fun G' => { G' with
      members := G'.members.insertIdxIfInBounds (G.members.filter (· < o)).size o
      kept := G'.kept.insertIdxIfInBounds (G.members.filter (· < o)).size kept }) rfl
      (fun _ _ hr => hr) hA
  · cases h

theorem rowsHold_takeMaskP {d d' : _root_.Desc.Plain.DState L} {o n : Nat}
    (h : Ground.takeMaskP d o = some (n, d')) (hA : RowsHold Q d.st) : RowsHold Q d'.st := by
  unfold Ground.takeMaskP at h
  split at h
  · obtain ⟨l, -, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact rowsHold_same rfl hA
  · cases h

theorem rowsHold_closeLedgerP {d d' : _root_.Desc.Plain.DState L} {o : Nat}
    (h : Ground.closeLedgerP d o = some d') (hA : RowsHold Q d.st) : RowsHold Q d'.st := by
  unfold Ground.closeLedgerP at h
  split at h
  · obtain rfl := Option.some.inj h
    exact rowsHold_same rfl hA
  · cases h

theorem rowsHold_spendAsMaskP {d d' : _root_.Desc.Plain.DState L} {o : Nat}
    (h : Ground.spendAsMaskP d o = some d') (hA : RowsHold Q d.st) : RowsHold Q d'.st := by
  unfold Ground.spendAsMaskP at h
  split at h
  · obtain rfl := Option.some.inj h
    exact rowsHold_same rfl hA
  · cases h

theorem rowsHold_beginRunP {d d' : _root_.Desc.Plain.DState L} {g : Nat} {input : RunInput}
    (h : Ground.beginRunP d g = some (input, d')) (hA : RowsHold Q d.st) : RowsHold Q d'.st := by
  unfold Ground.beginRunP at h
  split at h
  · obtain ⟨G, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine rowsHold_modify g (fun G' => { G' with inRun := true, rows := #[] }) ?_
      (fun _ _ _ r hr => by cases hr) hA
    show (OnBytes.Slice.begun d.st g G).groups = _
    simp only [OnBytes.Slice.begun, OnBytes.Means.closeLedgers_groups]
  · cases h

end

/-! ### The K14 folded-index producer, attached to the store -/

/-- The store after the checked LAYS call keeps the storage invariant: its
rows are exactly the guarded producer's outputs. -/
theorem laysRec_rowsStorage (p : _root_.Desc.Plain.Par) (d out : _root_.Desc.K14.St)
    (rs : List Fmt.RoundView) (w : RowSize)
    (hw : ∀ r, RowStorage (recGammaStorageSize p.S.fold.index d.loc.oU.lay) r → RowStorage w r)
    (h : _root_.Desc.K14.laysRec p d rs = some out)
    (hA : RowsHold (RowStorage w) d.st) : RowsHold (RowStorage w) out.st := by
  obtain ⟨joined, rows, hj, -, hb, ha⟩ := laysRec_produced_storage p d out rs h
  exact rowsHold_addRowsP (fun r hr => hw r (hb r hr)) ha (rowsHold_joinP hj hA)

end FlashVerify.Lane.Prox.PartState
