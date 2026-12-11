import FlashVerify.Lane.Prox.K12BatchView

/-! The public metadata read by the BAT guards, including the mask-receive
branch. This branch must be covered even when no mask has yet been received. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes VerifiableInference.Desc

noncomputable section

def dmeta (d : _root_.Desc.Plain.DState Unit) := { d with st := frontStatement d.st }

theorem stSent_frontStatement (S : Statement) (sent : Array OracleNotice) :
    frontStatement (OnBytes.Slice.stSent S sent) =
      OnBytes.Slice.stSent (frontStatement S) sent := by
  simp only [frontStatement, OnBytes.Slice.stSent, Array.map_append, Array.map_map,
    Function.comp_def, Array.map_empty]

theorem recvL_frontStatement (S : Statement) (B : TreeBook) (sent : Array OracleNotice) :
    Ground.recvL (frontStatement S) B sent = Ground.recvL S B sent := by
  simp only [Ground.recvL, frontStatement, Array.size_map]

/-- The receive effect, including tree-book updates, is determined by metadata. -/
theorem recvP_meta {d d' : _root_.Desc.Plain.DState Unit} (h : dmeta d = dmeta d')
    (firstTree : Nat) (sent : Array OracleNotice) :
    (Ground.recvP firstTree d sent).map (fun x => (x.1, dmeta x.2)) =
      (Ground.recvP firstTree d' sent).map (fun x => (x.1, dmeta x.2)) := by
  have hs := congrArg (_root_.Desc.Plain.DState.st) h
  change frontStatement d.st = frontStatement d'.st at hs
  have hc := congrArg Statement.codes hs
  have hn := congrArg (fun s => s.oracles.size) hs
  have hb := congrArg (_root_.Desc.Plain.DState.book) h
  have hr := congrArg (_root_.Desc.Plain.DState.roots) h
  have ho := congrArg (_root_.Desc.Plain.DState.opened) h
  have hl := congrArg (_root_.Desc.Plain.DState.loc) h
  dsimp only [dmeta, frontStatement, Array.size_map] at hc hn hb hr ho hl
  simp only [Array.size_map] at hn
  have hguard : Ground.recvL d.st d.book sent = Ground.recvL d'.st d'.book sent := by
    rw [← recvL_frontStatement d.st, hs, recvL_frontStatement, hb]
  unfold Ground.recvP
  rw [hguard, hc]
  split
  · cases hx : Own.treesMade d'.st.codes sent with
    | none => rfl
    | some lay =>
      simp only [Option.map_some]
      apply congrArg some
      apply Prod.ext
      · simp only [hn]
      · simp only [dmeta, stSent_frontStatement, hs, hn, hb, hr, ho, hl]
  · rfl

theorem entered_view {t t' : K12.T12} (h : SEquiv t t')
    (p : K12.P12) (c : Params.IoppStage) (L : GroupLayout) :
    (H2K.First.entered p t c L).map (fun x => (x.1, frontStatement x.2.1, x.2.2)) =
      (H2K.First.entered p t' c L).map (fun x => (x.1, frontStatement x.2.1, x.2.2)) := by
  have hs := frontStatement_congr h.2.1
  have hb := congrArg K12.T12.book h.1
  have hr := congrArg K12.T12.roots h.1
  have hm := congrArg K12.T12.mask h.1
  dsimp only at hb hr hm
  unfold H2K.First.entered
  rw [hm]
  cases t'.mask with
  | some m => exact congrArg some (Prod.ext rfl (Prod.ext hs hb))
  | none =>
    dsimp only
    let d : _root_.Desc.Plain.DState Unit := ⟨t.st, t.book, t.roots, [], ()⟩
    let d' : _root_.Desc.Plain.DState Unit := ⟨t'.st, t'.book, t'.roots, [], ()⟩
    have hh : dmeta d = dmeta d' := by simp only [dmeta, d, d', hs, hb, hr]
    have he := recvP_meta hh p.nums.firstTree #[foldMaskNotice (ioppFoldShape c L)]
    apply option_bind_view
      (fun x : Array Nat × _root_.Desc.Plain.DState Unit => (x.1, dmeta x.2))
      (fun x : Array Nat × _root_.Desc.Plain.DState Unit => (x.1, dmeta x.2))
      (fun x : Nat × Statement × TreeBook => (x.1, frontStatement x.2.1, x.2.2))
      (fun x : Nat × Statement × TreeBook => (x.1, frontStatement x.2.1, x.2.2)) he
      (fun x => x.1[0]?.map fun id => (id, x.2.st, x.2.book))
      (fun x => x.1[0]?.map fun id => (id, x.2.st, x.2.book))
    intro x y hxy
    have hi := congrArg Prod.fst hxy
    change x.1 = y.1 at hi
    have hd := congrArg Prod.snd hxy
    have hst := congrArg (_root_.Desc.Plain.DState.st) hd
    have hbook := congrArg (_root_.Desc.Plain.DState.book) hd
    dsimp only [dmeta] at hst hbook
    simp only [hi]
    cases y.1[0]? with
    | none => rfl
    | some id => exact congrArg some (Prod.ext rfl (Prod.ext hst hbook))

theorem seatOf_frontStatement (S : Statement) (B : TreeBook) (id : Nat) :
    H2K.First.seatOf (frontStatement S) B id = H2K.First.seatOf S B id := by
  unfold H2K.First.seatOf
  simp only [frontStatement, Array.getElem?_map]
  cases S.oracles[id]? <;> rfl

def plainMeta (D : H2K.First.Plain) := { D with st := frontStatement D.st }

theorem gpOf_view {t t' : K12.T12} (h : SEquiv t t') (p : K12.P12)
    (a : Fmt.M1.Stage) (L : GroupLayout) :
    (H2K.First.gpOf p t a L).map plainMeta =
      (H2K.First.gpOf p t' a L).map plainMeta := by
  unfold H2K.First.gpOf
  cases K12.stageAt p 0 a with
  | none => rfl
  | some c =>
    dsimp only [Option.bind_some]
    apply option_bind_view
      (fun x => (x.1, frontStatement x.2.1, x.2.2))
      (fun x => (x.1, frontStatement x.2.1, x.2.2)) plainMeta plainMeta
      (entered_view h p c L)
    intro x y he
    have hid := congrArg Prod.fst he
    have hs := congrArg (fun x => x.2.1) he
    have hb := congrArg (fun x => x.2.2) he
    dsimp only at hid hs hb
    have seat (i : Nat) : H2K.First.seatOf x.2.1 x.2.2 i =
        H2K.First.seatOf y.2.1 y.2.2 i := by
      rw [← seatOf_frontStatement x.2.1, hs, hb, seatOf_frontStatement]
    have seatfun : H2K.First.seatOf x.2.1 x.2.2 = H2K.First.seatOf y.2.1 y.2.2 :=
      funext seat
    rw [seatfun, hid]
    cases L.members.toList.mapM (H2K.First.seatOf y.2.1 y.2.2) with
    | none => rfl
    | some ms =>
      dsimp only [Option.bind_some]
      cases H2K.First.seatOf y.2.1 y.2.2 y.1 with
      | none => rfl
      | some fresh => simp only [Option.map_some, plainMeta, hs, hb]

theorem kept_empty_view {r r' : GroupRow} (h : claimObs r = claimObs r') :
    r.kept.isEmpty = r'.kept.isEmpty := by
  have hh := congrArg List.length ((claimObs_iff.mp h).2.2.2.2)
  simp only [List.length_map, Array.length_toList] at hh
  simp only [Array.isEmpty, hh]

theorem gpL_view (p : K12.P12) (a : Fmt.M1.Stage) {r r' : GroupRow}
    (hr : claimObs r = claimObs r') {D D' : H2K.First.Plain}
    (hD : plainMeta D = plainMeta D') :
    H2K.First.gpL p a r D = H2K.First.gpL p a r' D' := by
  have hc := congrArg (fun D => D.st.codes) hD
  have hmem := congrArg H2K.First.Plain.mems hD
  have hL := congrArg H2K.First.Plain.L hD
  have hf := congrArg H2K.First.Plain.fresh hD
  have hopen := congrArg H2K.First.Plain.opens hD
  have hts := congrArg H2K.First.Plain.ts hD
  have hbook := congrArg H2K.First.Plain.book hD
  dsimp only [plainMeta, frontStatement] at hc hmem hL hf hopen hts hbook
  simp only [H2K.First.gpL, hc, hmem, hL, hf, hopen, hts, hbook, kept_empty_view hr]

theorem gpOk_labels_view {t t' : K12.T12} (h : SEquiv t t') (p : K12.P12) :
    H2K.First.gpOk p t = H2K.First.gpOk p t' ∧
      H2K.First.labelsOk p t = H2K.First.labelsOk p t' := by
  have hp := h.2.2
  cases hx : t.pass <;> cases hy : t'.pass <;>
    simp only [hx, hy, passObs] at hp
  all_goals try (cases hp; done)
  case nothing.nothing =>
    cases p.nums.stages <;> simp [H2K.First.gpOk, H2K.First.gpAll, H2K.First.labelsOk, H2K.First.labelsL, hx, hy]
  case single.single =>
    cases p.nums.stages <;> simp [H2K.First.gpOk, H2K.First.gpAll, H2K.First.labelsOk, H2K.First.labelsL, hx, hy]
  case switched.switched =>
    cases p.nums.stages <;> simp [H2K.First.gpOk, H2K.First.gpAll, H2K.First.labelsOk, H2K.First.labelsL, hx, hy]
  case claim.claim r L r' L' =>
    obtain ⟨hr, rfl⟩ := PassObs.claim.inj hp
    cases hs : p.nums.stages with
    | nil =>
      simp [H2K.First.gpOk, H2K.First.gpAll, H2K.First.labelsOk, H2K.First.labelsL, hs, hx, hy]
    | cons a rest =>
      have he := gpOf_view h p a L
      cases hd : H2K.First.gpOf p t a L <;> cases hd' : H2K.First.gpOf p t' a L <;>
        simp only [hd, hd', Option.map_none, Option.map_some, Option.some.injEq] at he
      · simp [H2K.First.gpOk, H2K.First.gpAll, H2K.First.labelsOk, H2K.First.labelsL,
          hs, hx, hy, hd, hd']
      · cases he
      · cases he
      · rename_i D D'
        have hopen := congrArg H2K.First.Plain.opens he
        have hts := congrArg H2K.First.Plain.ts he
        have hb := congrArg H2K.First.Plain.book he
        dsimp only [plainMeta] at hopen hts hb
        simp only [H2K.First.gpOk, H2K.First.gpAll, H2K.First.labelsOk, H2K.First.labelsL,
          hs, hx, hy, hd, hd', gpL_view p a hr he, hopen, hts, hb]
        exact ⟨trivial, trivial⟩

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
