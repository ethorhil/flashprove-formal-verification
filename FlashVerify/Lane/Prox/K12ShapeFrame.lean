import FlashVerify.Lane.Prox.K12ShapeReach
import FlashVerify.Lane.Prox.K12ShapeOkBatch
import Johnson.Desc.Means.Page
import Johnson.Desc.K12.Law.RowsForOn

/-! Validity of groups and OPEN rows along the actual first chain. Sample
rows are deliberately separate: arbitrary admission cannot establish RowOn.
The ground's original row guards are used here, not a closing's output guard.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means OnBytes.Slice VerifiableInference.Desc
open Ground (GroundKeeps)
open K13.Law (StKeeps)

structure FrameValid (S : Statement) : Prop where
  groups : ∀ (g : Nat) (G : Group), S.groups[g]? = some G → GroupOk S G
  rows : ∀ (g : Nat) (G : Group), S.groups[g]? = some G → ∀ r ∈ G.rows.toList, RowIn S G r

theorem frameValid_empty {S : Statement} (hg : S.groups = #[]) : FrameValid S := by
  constructor <;> intro g G hG <;> rw [hg] at hG <;> simp at hG

theorem FrameValid.same {S S' : Statement} (h : FrameValid S)
    (hE : Extends S S') (hg : S'.groups = S.groups) : FrameValid S' := by
  refine ⟨fun g G hG => (h.groups g G (hg ▸ hG)).extends hE rfl rfl rfl rfl, ?_⟩
  intro g G hG r hr
  exact (h.rows g G (hg ▸ hG) r hr).extends hE (fun _ x => x)

theorem FrameValid.oneGroup {S S' : Statement} (h : FrameValid S)
    (hE : Extends S S') (g : Nat) (f : Group → Group)
    (hg : S'.groups = S.groups.modify g f)
    (hf : ∀ G, S.groups[g]? = some G →
      GroupOk S' (f G) ∧ ∀ r ∈ (f G).rows.toList, RowIn S' (f G) r) :
    FrameValid S' := by
  have key : ∀ (g' : Nat) (G' : Group), S'.groups[g']? = some G' →
      (∃ G, S.groups[g]? = some G ∧ f G = G') ∨ S.groups[g']? = some G' := by
    intro g' G' hG
    rw [hg, Array.getElem?_modify] at hG
    by_cases he : g = g'
    · rw [if_pos he] at hG
      obtain ⟨G, h1, h2⟩ := Option.map_eq_some_iff.mp hG
      exact Or.inl ⟨G, by rw [he]; exact h1, h2⟩
    · rw [if_neg he] at hG
      exact Or.inr hG
  constructor
  · intro g' G' hG
    rcases key g' G' hG with ⟨G, h1, rfl⟩ | h1
    · exact (hf G h1).1
    · exact (h.groups g' G' h1).extends hE rfl rfl rfl rfl
  · intro g' G' hG r hr
    rcases key g' G' hG with ⟨G, h1, rfl⟩ | h1
    · exact (hf G h1).2 r hr
    · exact (h.rows g' G' h1 r hr).extends hE (fun _ x => x)

theorem FrameValid.withGroup {S : Statement} (h : FrameValid S) (c z : Nat) :
    FrameValid (Ground.withGroup S c z) := by
  have hE := extends_withGroup S c z
  have key : ∀ (g : Nat) (G : Group), (Ground.withGroup S c z).groups[g]? = some G →
      S.groups[g]? = some G ∨ G = { code := c, maskCode := z } := by
    intro g G hG
    change (S.groups.push _)[g]? = some G at hG
    rw [Array.getElem?_push] at hG
    split at hG
    · exact Or.inr (Option.some.inj hG).symm
    · exact Or.inl hG
  constructor
  · intro g G hG
    rcases key g G hG with hG | rfl
    · exact (h.groups g G hG).extends hE rfl rfl rfl rfl
    · constructor
      · exact List.nodup_nil
      · intro _ hm; cases hm
      · rfl
      · intro _ hm; cases hm
      · intro _ hm; cases hm
  · intro g G hG r hr
    rcases key g G hG with hG | rfl
    · exact (h.rows g G hG r hr).extends hE (fun _ x => x)
    · cases hr

theorem FrameValid.withRow {S : Statement} (h : FrameValid S) (g : Nat)
    (G : Group) (r : Row) (hG : S.groups[g]? = some G) (hr : RowIn S G r) :
    FrameValid (withRow S g r) := by
  have hE := extends_withRow S g r
  refine h.oneGroup hE g (fun G' => { G' with rows := G'.rows.push r }) rfl ?_
  intro G' hG'
  rw [hG] at hG'
  cases hG'
  refine ⟨(h.groups g G hG).extends hE rfl rfl rfl rfl, ?_⟩
  intro x hx
  change x ∈ (G.rows.push r).toList at hx
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact RowIn.extends (G := G) hE (fun _ x => x) (h.rows g G hG x hx)
  · exact RowIn.extends (G := G) hE (fun _ x => x) hr

theorem FrameValid.joined {S : Statement} (h : FrameValid S) (g o : Nat)
    (k : Bool) (G : Group) (x : OnBytes.Oracle)
    (hG : S.groups[g]? = some G) (hx : S.oracles[o]? = some x)
    (hn : o ∉ G.members.toList)
    (hc : x.shape.mainRows = 0 ∨ x.shape.code = G.code)
    (hz : x.shape.maskRows = 0 ∨ x.shape.maskCode = G.maskCode) :
    FrameValid (withMessageInGroup S g o k G) := by
  have hE := extends_withMessageInGroup S g o k G
  refine h.oneGroup hE g (fun G' => { G' with
    members := G'.members.insertIdxIfInBounds (G.members.filter (· < o)).size o
    kept := G'.kept.insertIdxIfInBounds (G.members.filter (· < o)).size k }) rfl ?_
  intro G' hG'
  rw [hG] at hG'
  cases hG'
  have hp : (G.members.filter (· < o)).size ≤ G.members.size := Array.size_filter_le
  refine ⟨((h.groups g G hG).insert k _ hp hx hn hc hz).extends hE rfl rfl rfl rfl, ?_⟩
  intro r hr
  refine (h.rows g G hG r hr).extends hE ?_
  intro o' ho'
  rw [toList_insertIdxIfInBounds]
  exact (List.mem_insertIdx (by rw [Array.length_toList]; exact hp)).mpr (Or.inr ho')

theorem FrameValid.begun {S : Statement} (h : FrameValid S) (g : Nat) (G : Group) :
    FrameValid (OnBytes.Slice.begun S g G) := by
  have hE := extends_begun S g G
  refine h.oneGroup hE g (fun G' => { G' with inRun := true, rows := #[] }) ?_ ?_
  · have he : (OnBytes.Slice.begun S g G).groups = (closeLedgers S G.members.toList).groups.modify g
        (fun G' => { G' with inRun := true, rows := #[] }) := rfl
    rw [he, closeLedgers_groups]
  · intro G' hG'
    exact ⟨(h.groups g G' hG').extends hE rfl rfl rfl rfl, fun _ hr => nomatch hr⟩

def FrameStays (S S' : Statement) : Prop := FrameValid S → FrameValid S'

theorem groundKeeps_frame : GroundKeeps FrameStays where
  refl := fun _ h => h
  trans := fun h k x => k (h x)
  newGroup := by
    intro L d d' c z g h ho
    unfold Ground.newGroupP at h
    split at h
    · cases h
      exact ho.withGroup c z
    · cases h
  recv := by
    intro L ft d d' sent ids h ho
    unfold Ground.recvP at h
    split at h
    · obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ho.same (extends_stSent _ _) rfl
    · cases h
  admit := by
    intro L d d' o rows h ho
    unfold Ground.admitP at h
    split at h
    · obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨pl, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ho.same (extends_admitted _ _ _ _ _) rfl
    · cases h
  join := by
    intro L d d' g o k h ho
    unfold Ground.joinP at h
    split at h
    · rename_i hok
      obtain ⟨G, hG, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      simp only [Ground.ok, Ground.joinL, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hok
      obtain ⟨_, hx, _, _, hc, hz, hn, _⟩ := hok
      cases hx' : d.st.oracles[o]? with
      | none => rw [hx'] at hx; cases hx
      | some x =>
        rw [hG, hx'] at hc hz
        rw [hG] at hn
        simp only [Ground.has, Option.map_some, Option.getD_some,
          Bool.or_eq_true, beq_iff_eq] at hc hz
        have hnew : o ∉ G.members.toList := by
          intro hm
          have hm' : G.members.contains o = true := by simpa using hm
          simp only [Ground.has, Option.map_some, Option.getD_some, hm'] at hn
          cases hn
        exact ho.joined g o k G x hG hx' hnew hc hz
    · cases h
  addRow := by
    intro L d d' g r h ho
    unfold Ground.addRowP at h
    split at h
    · rename_i hok
      cases h
      obtain ⟨G, hG, hr⟩ := rowIn_of_rowL hok
      exact ho.withRow g G r hG hr
    · cases h
  takeMask := by
    intro L d d' o n h ho
    unfold Ground.takeMaskP at h
    split at h
    · obtain ⟨l, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ho.same (Extends.of_shapes rfl (fun o' => map_modify _ _ _ _ _ (fun _ => rfl))) rfl
    · cases h
  closeLedger := by
    intro L d d' o h ho
    unfold Ground.closeLedgerP at h
    split at h
    · cases h
      exact ho.same (extends_closeLedgers _ _) (closeLedgers_groups _ _)
    · cases h
  spendAsMask := by
    intro L d d' o h ho
    unfold Ground.spendAsMaskP at h
    split at h
    · cases h
      exact ho.same (Extends.of_shapes rfl (fun o' => map_modify _ _ _ _ _ (fun _ => rfl))) rfl
    · cases h
  adopt := by
    intro L d d' sent given ids h ho
    unfold Ground.adoptP at h
    split at h
    · obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ho.same (extends_stSent _ _) rfl
    · cases h
  elsewhere := by
    intro L d d' mine other theirs h ho
    unfold Ground.elsewhereP at h
    split at h
    · obtain ⟨y, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ho.same (Extends.of_shapes rfl (fun o' => map_modify _ _ _ _ _ (fun _ => rfl))) rfl
    · cases h

theorem stKeeps_frame : StKeeps FrameStays where
  ground := groundKeeps_frame
  begun := fun _ g G h => h.begun g G
  row := by
    intro lay im o n lin S r os h ho
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
      (First.Pend.pendingRowO_iff lay im o n lin S.oracles os r).mp h
    exact ho.same
      (Extends.of_shapes rfl (fun o' => map_modify _ _ _ _ _ (fun _ => rfl))) rfl

theorem first_chain_frameValid
    {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
    {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {k : Nat} {pub : ProofFile.InstPub} {s : First.S}
    (hr : Johnson.Desc.First.Walk.Tied.Reach 0 cF.blocksInOrder
      (ProofFile.startS Zp) k (pub, s)) : FrameValid s.st := by
  obtain ⟨_, _, O⟩ := h.laid.opened
  obtain ⟨_, rs, cols, hf⟩ := hr.fold
  apply Meaning.K2.open_fold_all (Meaning.K2.seatKeeps_by stKeeps_frame)
    (Meaning.K2.seatBack_by stKeeps_frame) O trivial (fun _ _ _ => trivial)
    (Johnson.AtFull.Shape.plans_at h) k hf
  apply frameValid_empty
  unfold ProofFile.startS
  dsimp only
  split
  · rw [Meaning.K2.s0_first O.pub]
    rfl
  · rfl

def OracleValid (S : Statement) : Prop :=
  ∀ o ∈ S.oracles.toList, Blk.shapeOk S.codes o.shape = true

theorem oracleValid_same {S S' : Statement} (h : OracleValid S)
    (hc : S'.codes = S.codes)
    (hs : ∀ o : Nat, (S'.oracles[o]?).map (·.shape) = (S.oracles[o]?).map (·.shape)) :
    OracleValid S' := by
  intro x hx
  obtain ⟨o, ho⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hx)
  have he := hs o
  rw [ho, Option.map_some] at he
  obtain ⟨y, hy, heq⟩ := Option.map_eq_some_iff.mp he.symm
  rw [hc, ← heq]
  exact h y (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hy))

theorem oracleValid_sent {S : Statement} (h : OracleValid S) (sent : Array OracleNotice)
    (hn : sent.all (fun n => Own.sentShapeFits S.codes n.shape) = true) :
    OracleValid (stSent S sent) := by
  intro x hx
  change x ∈ (S.oracles ++ sent.map _).toList at hx
  rw [Array.toList_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h x hx
  · rw [Array.toList_map] at hx
    obtain ⟨n, hn', rfl⟩ := List.mem_map.mp hx
    exact Array.all_eq_true_iff_forall_mem.mp hn n (Array.mem_toList_iff.mp hn')

def OracleStays (S S' : Statement) : Prop := OracleValid S → OracleValid S'

theorem groundKeeps_oracle : GroundKeeps OracleStays where
  refl := fun _ h => h
  trans := fun h k x => k (h x)
  newGroup := by
    intro L d d' c z g h ho
    unfold Ground.newGroupP at h
    split at h
    · cases h; exact ho
    · cases h
  recv := by
    intro L ft d d' sent ids h ho
    unfold Ground.recvP at h
    split at h
    · rename_i hok
      obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      apply oracleValid_sent ho
      simp only [Ground.ok, Ground.recvL, Ground.sentL, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hok
      exact hok.1.1
    · cases h
  admit := by
    intro L d d' o rows h ho
    unfold Ground.admitP at h
    split at h
    · obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨pl, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact oracleValid_same ho rfl (fun o' => map_modify _ _ _ _ _ (fun _ => rfl))
    · cases h
  join := by
    intro L d d' g o k h ho
    unfold Ground.joinP at h
    split at h
    · obtain ⟨G, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact oracleValid_same ho rfl (fun o' => map_modify _ _ _ _ _ (fun _ => rfl))
    · cases h
  addRow := by
    intro L d d' g r h ho
    unfold Ground.addRowP at h
    split at h
    · cases h; exact ho
    · cases h
  takeMask := by
    intro L d d' o n h ho
    unfold Ground.takeMaskP at h
    split at h
    · obtain ⟨l, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact oracleValid_same ho rfl (fun o' => map_modify _ _ _ _ _ (fun _ => rfl))
    · cases h
  closeLedger := by
    intro L d d' o h ho
    unfold Ground.closeLedgerP at h
    split at h
    · cases h
      exact oracleValid_same ho (closeLedgers_codes _ _) (closeLedgers_shape _ _)
    · cases h
  spendAsMask := by
    intro L d d' o h ho
    unfold Ground.spendAsMaskP at h
    split at h
    · cases h
      exact oracleValid_same ho rfl (fun o' => map_modify _ _ _ _ _ (fun _ => rfl))
    · cases h
  adopt := by
    intro L d d' sent given ids h ho
    unfold Ground.adoptP at h
    split at h
    · rename_i hok
      obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      apply oracleValid_sent ho
      simp only [Ground.ok, Ground.adoptL, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true] at hok
      exact hok.1
    · cases h
  elsewhere := by
    intro L d d' mine other theirs h ho
    unfold Ground.elsewhereP at h
    split at h
    · obtain ⟨y, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact oracleValid_same ho rfl (fun o' => map_modify _ _ _ _ _ (fun _ => rfl))
    · cases h

theorem stKeeps_oracle : StKeeps OracleStays where
  ground := groundKeeps_oracle
  begun := fun S g G h => oracleValid_same h
    (closeLedgers_codes _ _) (closeLedgers_shape G.members.toList S)
  row := by
    intro lay im o n lin S r os h ho
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
      (First.Pend.pendingRowO_iff lay im o n lin S.oracles os r).mp h
    exact oracleValid_same ho rfl (fun o' => map_modify _ _ _ _ _ (fun _ => rfl))

theorem first_chain_oracleValid
    {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
    {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {k : Nat} {pub : ProofFile.InstPub} {s : First.S}
    (hr : Johnson.Desc.First.Walk.Tied.Reach 0 cF.blocksInOrder
      (ProofFile.startS Zp) k (pub, s)) : OracleValid s.st := by
  obtain ⟨_, _, O⟩ := h.laid.opened
  obtain ⟨_, rs, cols, hf⟩ := hr.fold
  apply Meaning.K2.open_fold_all (Meaning.K2.seatKeeps_by stKeeps_oracle)
    (Meaning.K2.seatBack_by stKeeps_oracle) O trivial (fun _ _ _ => trivial)
    (Johnson.AtFull.Shape.plans_at h) k hf
  have hempty : (ProofFile.startS Zp pub).st.oracles = #[] := by
    unfold ProofFile.startS
    dsimp only
    split
    · rw [Meaning.K2.s0_first O.pub]; rfl
    · rfl
  intro o ho
  rw [hempty] at ho
  cases ho

/-- Actual SEND provenance suffices for sample RowOn. No equality with an
externally supplied row recipe, and no quietness of its coefficients, is asked. -/
theorem samplesOn_of_good {S : Statement} (hv : OracleValid S)
    (hl : S.codes.lengthsOk = true) (hs : First.K2.SampleGoodS S) :
    ∀ (o : Nat) (x : OnBytes.Oracle), S.oracles[o]? = some x →
      ∀ r ∈ x.sampleRows.toList, RowOn S o r := by
  intro o x hx r hr
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hr)
  have hsz : x.sampleRows.size ≠ 0 := by
    have := (Array.getElem?_eq_some_iff.mp hj).1
    omega
  obtain ⟨seeds, hrows, hlong⟩ := hs o x hx hsz
  have hj' : j < x.shape.answers := by
    have := (Array.getElem?_eq_some_iff.mp hj).1
    rw [hrows.1] at this
    exact this
  obtain ⟨sd, row, y, hsd, hform, hrow⟩ := hrows.2 j hj'
  have hpad : ∃ pl, Send.pad S.codes x.shape = some pl := by
    unfold Send.form at hform
    obtain ⟨pl, hpl, _⟩ := Option.bind_eq_some_iff.mp hform
    exact ⟨pl, hpl⟩
  obtain ⟨pl, hpl⟩ := hpad
  have hfit := H2K.Out.sampleFit_of S x seeds pl hl
    (hv x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx)))
    (fun sd hsd => (hlong sd hsd).1) hpl
  have he := K1.formLaw S.codes x.shape o sd.z sd.beta j y
    hfit.lengths hfit.shape hfit.pad
  rw [hform, Option.map_some] at he
  have hrow' : ({ row with target := y } : Row) = r :=
    Option.some.inj (hrow.symm.trans hj)
  rw [← hrow', Option.some.inj he]
  exact K1.rowIn_sample S _ o x hx (by simp) sd.z sd.beta j y
    hfit.table hfit.pad (hfit.long sd (List.mem_of_getElem? hsd))

theorem FrameValid.inOrder {S : Statement} (h : FrameValid S)
    (hs : ∀ (o : Nat) (x : OnBytes.Oracle), S.oracles[o]? = some x →
      ∀ r ∈ x.sampleRows.toList, RowOn S o r) : InOrder S :=
  ⟨h.groups, h.rows, hs⟩

theorem first_chain_inOrder
    {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
    {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {k : Nat} (hk : k ≤ 354) {pub : ProofFile.InstPub} {s : First.S}
    (hr : Johnson.Desc.First.Walk.Tied.Reach 0 (cF.blocksInOrder.map Sound.below)
      (ProofFile.startS Zp) k (pub, s)) (hl : s.st.codes.lengthsOk = true) :
    InOrder s.st := by
  have hr' := Johnson.Desc.First.Walk.Tied.reach_raw hr
  apply (first_chain_frameValid h hr').inOrder
  apply samplesOn_of_good (first_chain_oracleValid h hr') hl
  by_cases he : k = 354
  · subst k
    exact Johnson.AtFull.Shape.goodS_at_354 h hr
  · obtain ⟨_, _, O⟩ := h.laid.opened
    exact (P1K2.both_at_open O h.laid.value h.laid.planOk
      (by rw [Meaning.K2.front_len h.scope h.reads O]; omega) hr).1

end FlashVerify.Lane.Prox.K12Shape
