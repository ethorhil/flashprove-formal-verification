import Johnson.Desc.First.Batch.Law.DoorTests
import Johnson.Desc.Means.Walk
import Johnson.Desc.K1.Keeps
import OnBytes.Slice.BlkPlain

/-! Small source predicates. Their unfoldings are the existing OpenOrd,
SamplesPlain and SourceValid predicates, without the full first-chain imports. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape.SourcePrim
open OnBytes OnBytes.Means OnBytes.Slice VerifiableInference.Desc

def RowOrd (r : Row) : Prop :=
  (∀ t ∈ r.terms.toList, t.v.ok = true) ∧ ∀ f ∈ r.forms.toList, ∀ v ∈ f.c.tensors, v.ok = true
def OpenRows (S : Statement) : Prop :=
  ∀ (g : Nat) (G : Group), S.groups[g]? = some G → ∀ r ∈ G.rows.toList, RowOrd r
def Samples (S : Statement) : Prop :=
  ∀ (o : Nat) (x : OnBytes.Oracle), S.oracles[o]? = some x →
    ∀ r ∈ x.sampleRows.toList, PlainRow r
def PureSamples (S : Statement) : Prop :=
  ∀ x ∈ S.oracles.toList, ∀ r ∈ x.sampleRows.toList, PlainRow r
def Valid (S : Statement) : Prop := InOrder S ∧ OpenRows S ∧ Samples S

theorem pure_iff (S : Statement) : PureSamples S ↔ Samples S := by
  constructor
  · intro h o x hx
    exact h x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx))
  · intro h x hx
    obtain ⟨o, ho⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hx)
    exact h o x ho

theorem modify {S : Statement} (h : PureSamples S) (o : Nat)
    (f : OnBytes.Oracle → OnBytes.Oracle)
    (hf : ∀ x, (∀ r ∈ x.sampleRows.toList, PlainRow r) →
      ∀ r ∈ (f x).sampleRows.toList, PlainRow r) :
    PureSamples { S with oracles := S.oracles.modify o f } := by
  intro x hx
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hx)
  rw [Array.getElem?_modify] at hj
  split at hj
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact hf y (h y (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hy)))
  · exact h x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj))

theorem sent {S : Statement} (h : PureSamples S) (ns : Array OracleNotice) :
    PureSamples (stSent S ns) := by
  intro x hx
  change x ∈ (S.oracles ++ ns.map _).toList at hx
  rw [Array.toList_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h x hx
  · rw [Array.toList_map] at hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    intro r hr; cases hr

theorem close (os : List Nat) (S : Statement) (h : PureSamples S) :
    PureSamples (closeLedgers S os) := by
  induction os generalizing S with
  | nil => exact h
  | cons o os ih => exact ih _ (modify h o _ (fun _ hr => hr))

theorem open_same {S S' : Statement} (h : S'.groups = S.groups) : OpenRows S → OpenRows S' := by
  intro hs g G hG
  rw [h] at hG
  exact hs g G hG

theorem open_modify {S S' : Statement} (g : Nat) (f : Group → Group)
    (h : S'.groups = S.groups.modify g f)
    (hf : ∀ G, S.groups[g]? = some G → (∀ r ∈ G.rows.toList, RowOrd r) →
      ∀ r ∈ (f G).rows.toList, RowOrd r) : OpenRows S → OpenRows S' := by
  intro hs j G hj
  rw [h, Array.getElem?_modify] at hj
  by_cases he : g = j
  · rw [if_pos he] at hj
    obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hj
    subst j
    exact hf A hA (hs g A hA)
  · rw [if_neg he] at hj
    exact hs j G hj

theorem rowOrd_guard {S : Statement} {g : Nat} {r : Row}
    (h : Ground.ok (Ground.rowL S g r) = true) : RowOrd r := by
  obtain ⟨G, _, C⟩ := K9L.rowL_clauses S g r h
  refine ⟨fun t ht => (C.terms t (Array.mem_toList_iff.mp ht)).1, fun f hf v hv => ?_⟩
  have h2 := (C.forms f (Array.mem_toList_iff.mp hf)).2
  unfold Form.fits at h2
  rw [Bool.and_eq_true, List.all_eq_true] at h2
  have hv' := h2.1 v hv
  rw [Bool.and_eq_true] at hv'
  exact hv'.2

theorem groundKeeps_open : Ground.GroundKeeps (fun A B => OpenRows A → OpenRows B) where
  refl := fun _ h => h
  trans := fun h k x => k (h x)
  newGroup := by
    intro L d d' c z n h
    unfold Ground.newGroupP at h
    split at h
    · cases h
      intro hs g G hG
      change (d.st.groups.push { code := c, maskCode := z })[g]? = some G at hG
      rw [Array.getElem?_push] at hG
      split at hG
      · cases hG
        intro r hr; cases hr
      · exact hs g G hG
    · cases h
  recv := by
    intro L ft d d' ns ids h
    unfold Ground.recvP at h
    split at h
    · obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact open_same rfl
    · cases h
  admit := by
    intro L d d' o rows h
    unfold Ground.admitP at h
    split at h
    · obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨pl, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact open_same rfl
    · cases h
  join := by
    intro L d d' g o k h
    unfold Ground.joinP at h
    split at h
    · obtain ⟨G, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact open_modify g (fun G' => { G' with
        members := G'.members.insertIdxIfInBounds (G.members.filter (· < o)).size o
        kept := G'.kept.insertIdxIfInBounds (G.members.filter (· < o)).size k }) rfl
        (fun _ _ hr => hr)
    · cases h
  addRow := by
    intro L d d' g row h
    unfold Ground.addRowP at h
    split at h
    · rename_i hok
      cases h
      refine open_modify g (fun G => { G with rows := G.rows.push row }) rfl ?_
      intro G _ hr r hm
      change r ∈ (G.rows.push row).toList at hm
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hr r hm
      · exact rowOrd_guard hok
    · cases h
  takeMask := by
    intro L d d' o n h
    unfold Ground.takeMaskP at h
    split at h
    · obtain ⟨l, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact open_same rfl
    · cases h
  closeLedger := by
    intro L d d' o h
    unfold Ground.closeLedgerP at h
    split at h
    · cases h; exact open_same rfl
    · cases h
  spendAsMask := by
    intro L d d' o h
    unfold Ground.spendAsMaskP at h
    split at h
    · cases h; exact open_same rfl
    · cases h
  adopt := by
    intro L d d' ns gs ids h
    unfold Ground.adoptP at h
    split at h
    · obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h; exact open_same rfl
    · cases h
  elsewhere := by
    intro L d d' mine other theirs h
    unfold Ground.elsewhereP at h
    split at h
    · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact open_same rfl
    · cases h

theorem add_plain (r : Row) (o : Nat) (p : Part) (v : Tensor)
    (hv : v.denseVars = []) (hr : PlainRow r) : PlainRow (r.add o p v) := by
  refine ⟨fun t ht => ?_, hr.2⟩
  change t ∈ (r.terms.push ⟨o, p, v⟩).toList at ht
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact hr.1 t ht
  · exact hv

theorem sampleRow_plain (m : K1.Msg) (o : Nat) (z : List E) (beta : E) (i : Nat) (y : E) :
    PlainRow (K1.sampleRow m o z beta i y) := by
  have foldPlain : ∀ {A : Type} (xs : List A) (f : Row → A → Row) (r : Row),
      (∀ r x, PlainRow r → PlainRow (f r x)) → PlainRow r → PlainRow (xs.foldl f r) := by
    intro A xs
    induction xs with
    | nil => intro f r _ hr; exact hr
    | cons x xs ih => intro f r hf hr; exact ih f (f r x) hf (hf r x hr)
  have key : ∀ (r : Row) (a b : Prop) [Decidable a] [Decidable b] (v w : Tensor),
      PlainRow r → v.denseVars = [] → w.denseVars = [] →
      PlainRow { (if b then (if a then r.add o .main v else r).add o .mask w
        else (if a then r.add o .main v else r)) with target := y } := by
    intro r a b _ _ v w hr hv hw
    have h1 : PlainRow (if a then r.add o .main v else r) := by
      split
      · exact add_plain _ _ _ _ hv hr
      · exact hr
    have h2 : PlainRow (if b then (if a then r.add o .main v else r).add o .mask w
        else (if a then r.add o .main v else r)) := by
      split
      · exact add_plain _ _ _ _ hw h1
      · exact h1
    exact ⟨h2.1, h2.2⟩
  unfold K1.sampleRow
  apply key _ _ _ _ _ ?_ rfl rfl
  refine foldPlain _ _ _ ?_ ?_
  · intro r _ hr
    exact ⟨hr.1, hr.2⟩
  · exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

end FlashVerify.Lane.Prox.K12Shape.SourcePrim
