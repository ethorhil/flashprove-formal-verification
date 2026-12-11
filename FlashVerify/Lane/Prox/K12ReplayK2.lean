import FlashVerify.Lane.Prox.K12ReplayProducers
import Johnson.Top.H0.Tw.K2C.Kind

/-! The first chain's actual K2 switch (distinct from the internal K12/L9 switch). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ReplayK2

open OnBytes VerifiableInference.Desc K12ReplayFull K12ReplayStore K12ReplayPath
open K12ReplayProducers

theorem bind_ok_eq {A B : Type} (a : A) (k : A → Except String B) :
    ((.ok a : Except String A) >>= k) = k a := rfl

/-- Reconstruct the first-chain switch's generated rows from its old closing and SEND store. -/
theorem k2_switchBehind_bindings {env : Env} {gs ss : Store}
    (i : Tw.K2.SwIn) (out : Tw.K2.SwOut)
    (hb : StoreBindings env i.st gs ss) (hs : Seeded ss)
    (h : History) (b : BatchFrame) (f : ClosingFrame) (hc : ReplayAt env h b f i.old)
    (hr : Tw.K2.switchBehind i = .ok out) :
    ∃ (recipe : SwitchRecipe),
      recipe.positions = out.out.positions ∧
      StoreBindings env out.st
        (put gs i.grp (.append (gs i.grp) (.switch h b f recipe))) ss := by
  unfold Tw.K2.switchBehind at hr
  cases hcode : i.st.codes.base[i.old.code]? with
  | none => simp only [hcode] at hr; cases hr
  | some code =>
    simp only [hcode, pure, Except.pure, bind_ok_eq] at hr
    obtain ⟨pos, hpos, hr⟩ := bind_ok hr
    obtain ⟨opened, hread, hr⟩ := bind_ok hr
    rcases opened with ⟨book, left, symbols⟩
    dsimp only at hr
    split at hr
    · obtain ⟨S1, hclose, hr⟩ := bind_ok hr
      have hb1 := bindings_closeLedgerG hb _ hclose
      obtain ⟨S2, hjoin, hr⟩ := bind_ok hr
      have hb2 := bindings_joinG hb1 _ _ false hjoin
      obtain ⟨S3, hkept, hr⟩ := bind_ok hr
      rw [← Array.foldlM_toList] at hkept
      have hb3 := bindings_keptJoinsG hb2 _ _ hkept
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · rename_i hrows hcan
          have hcan : Tw.K2.rowsCan S3 i.old i.T
              (i.ids.extract 1 (1 + i.T.kept.size)) pos symbols = true := by
            simpa only [Bool.not_eq_true, Bool.not_eq_false'] using hcan
          obtain ⟨rows, hsw⟩ := Option.isSome_iff_exists.mp
            (Tw.K2.rowsCan_someOwn (g := i.ids.getD 0 noId) hcan)
          rw [hsw] at hr
          simp only [Option.getD_some] at hr
          obtain ⟨S4, hadd, he⟩ := bind_ok hr
          cases he
          obtain ⟨recipe, _, hp, hr⟩ := switch_from_store hb3 hs h b f i.old hc i.T
            (i.ids.getD 0 noId) (i.ids.extract 1 (1 + i.T.kept.size)) pos symbols rows hsw
          exact ⟨recipe, hp, bindings_addRowsG hb3 i.grp rows _ hr hadd⟩
    · obtain ⟨S2, hjoin, hr⟩ := bind_ok hr
      have hb2 := bindings_joinG hb _ _ false hjoin
      obtain ⟨S3, hkept, hr⟩ := bind_ok hr
      rw [← Array.foldlM_toList] at hkept
      have hb3 := bindings_keptJoinsG hb2 _ _ hkept
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · rename_i hrows hcan
          have hcan : Tw.K2.rowsCan S3 i.old i.T
              (i.ids.extract 1 (1 + i.T.kept.size)) pos symbols = true := by
            simpa only [Bool.not_eq_true, Bool.not_eq_false'] using hcan
          obtain ⟨rows, hsw⟩ := Option.isSome_iff_exists.mp
            (Tw.K2.rowsCan_someOwn (g := i.ids.getD 0 noId) hcan)
          rw [hsw] at hr
          simp only [Option.getD_some] at hr
          obtain ⟨S4, hadd, he⟩ := bind_ok hr
          cases he
          obtain ⟨recipe, _, hp, hr⟩ := switch_from_store hb3 hs h b f i.old hc i.T
            (i.ids.getD 0 noId) (i.ids.extract 1 (1 + i.T.kept.size)) pos symbols rows hsw
          exact ⟨recipe, hp, bindings_addRowsG hb3 i.grp rows _ hr hadd⟩

/-- The actual SEND adapter used by K2 carries seed provenance through sendOpen/sendP. -/
theorem sendByL8_bindings {env : Env} {gs ss : Store}
    (P : Tw.K2.Par9) (S : Statement) (book : TreeBook) (roots : Nat) (settled : Bool)
    (notices : Array OracleNotice) (r1 r2 : Fmt.RoundView) (sent : Tw.K2.Sent)
    (hb : StoreBindings env S gs ss) (hs : Seeded ss)
    (hr : Tw.K2.sendByL8 P S book roots settled notices r1 r2 = .ok sent) :
    ∃ ss', StoreBindings env sent.st gs ss' ∧ Seeded ss' := by
  unfold Tw.K2.sendByL8 at hr
  split at hr
  · rename_i ids took d hsend
    cases hr
    unfold First.Send.sendOpen at hsend
    by_cases hfit : (First.Send.planOk1 (if settled then none else some 1) notices P.eSeed &&
        _root_.Desc.Plain.fits P.eSeed r1) = true
    · rw [if_pos hfit] at hsend
      obtain ⟨result, hp, he⟩ := Option.map_eq_some_iff.mp hsend
      cases he
      exact seeded_sendP _ false _ notices r1 r2 result hp hb hs
    · rw [if_neg hfit] at hsend; cases hsend
  · cases hr

/-- K2's complete sending-plus-switch call; no live sample-row equality is a premise. -/
theorem k2_switchE_bindings {env : Env} {gs ss : Store}
    (P : Tw.K2.Par9) (s : Tw.K2.S9) (x : Tw.K2.Front)
    (r1 r2 : Fmt.RoundView) (cols : List Tw.K2.Col) (out : Tw.K2.SwOut) (roots : Nat)
    (hb : StoreBindings env x.st gs ss) (hs : Seeded ss)
    (h : History) (b : BatchFrame) (f : ClosingFrame) (hc : ReplayAt env h b f x.f.rows)
    (hr : Tw.K2.switchE Tw.K2.switchBehind P Tw.K2.sendByL8 s x r1 r2 cols = .ok (out, roots)) :
    ∃ gs' ss', StoreBindings env out.st gs' ss' ∧ Seeded ss' := by
  unfold Tw.K2.switchE at hr
  dsimp only at hr
  split at hr <;> (try simp only [pure, Except.pure, bind_ok_eq] at hr) <;> try contradiction
  split at hr <;> try contradiction
  split at hr <;> try contradiction
  obtain ⟨sent, hsend, hr⟩ := bind_ok hr
  obtain ⟨ss', hb', hs'⟩ := sendByL8_bindings P x.st s.book s.roots s.settled _ r1 r2 sent hb hs hsend
  split at hr <;> try contradiction
  split at hr <;> try contradiction
  obtain ⟨sw, hsw, he⟩ := bind_ok hr
  cases he
  obtain ⟨recipe, _, hstore⟩ := k2_switchBehind_bindings _ _ hb' hs' h b f hc hsw
  exact ⟨_, ss', hstore, hs'⟩

end FlashVerify.Lane.Prox.K12ReplayK2
