import FlashVerify.Lane.Prox.K12ShapeCalls
import Johnson.Desc.Third.Law.Laid
import Johnson.Desc.ProofFile.Honest.K12.AtFile.DenseAtOwn
import Johnson.Desc.ProofFile.Honest.K12.AtFile.WFrontAsks
import Johnson.Desc.ProofFile.Honest.K12.AtFile.WFrontEnd

/-! The own-test producer: imported Omega samples retain their actual SEND
provenance after renaming, and the new dot row passes the ground insertion.
The two incoming chain statements are explicit; no exact row or exact-shape
assumption is used. The outer chain-start attachments remain separate.+-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means OnBytes.Slice VerifiableInference.Desc
open Third Third.Law

theorem own_second_sourceValid {Cl : Type} (p : P₁₄) (s s' : S₃)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (h : (batchLinearConstraintsSecondPart (Cl := Cl) p).decide s rs gs = .ok s')
    (hi : SourceValid s.st)
    (hs : ∀ b, s.loc.border = some b → InOrder b.shared.st ∧
      Johnson.AtFull.Shape.SamplesPlain b.shared.st) : SourceValid s'.st := by
  obtain ⟨b, y, G, dot, hl⟩ := laid_k14Second p s s' rs gs h
  have hb := hs b hl.border
  refine ⟨hl.order hi.1 hb.1,
    ProofFile.Honest.K12.AtFile.ord_second p s s' rs gs h hi.2.1, ?_⟩
  intro o x hx r hr
  obtain ⟨ho, _⟩ := Array.getElem?_eq_some_iff.mp hx
  rw [hl.size] at ho
  by_cases he : o < s.st.oracles.size
  · rw [hl.old o he] at hx
    exact hi.2.2 o x hx r hr
  · have heq : o = s.st.oracles.size := by omega
    subst o
    rw [hl.copy] at hx
    cases hx
    change r ∈ (y.sampleRows.map (·.renamed s.st.oracles.size)).toList at hr
    rw [Array.toList_map] at hr
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hr
    exact ProofFile.Honest.K12.AtFile.plainRow_renamed
      (hb.2 b.shared.omega y hl.there old hold) _

/-- Actual own entry, for either proof-file or key-file parameters. -/
theorem own_entry_sourceValid {Cl : Type} (p : P₁₄) (s s' : S₃)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (h : (batchLinearConstraintsSecondPart (Cl := Cl) p).decide s rs gs = .ok s')
    (hi : SourceValid s.st)
    (hs : ∀ b, s.loc.border = some b → InOrder b.shared.st ∧
      Johnson.AtFull.Shape.SamplesPlain b.shared.st)
    (t : K12.T12) (he : K12.Seat.enterOwn s' = .ok t) : SourceValid t.st := by
  cases he
  exact own_second_sourceValid p s s' rs gs h hi hs

theorem guarded_sourceTrace_at_own {Cl : Type} (p : P₁₄) (s s' : S₃)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (h : (batchLinearConstraintsSecondPart (Cl := Cl) p).decide s rs gs = .ok s')
    (hi : SourceValid s.st)
    (hs : ∀ b, s.loc.border = some b → InOrder b.shared.st ∧
      Johnson.AtFull.Shape.SamplesPlain b.shared.st)
    (t : K12.T12) (he : K12.Seat.enterOwn s' = .ok t)
    (q : K12.P12) (t' : K12.T12) (tr : List Fmt.RoundView)
    (tg : List (List (Nat × List UInt64)))
    (ht : (K12.proximityTestKind K12.guardedProximityTestParts q : Block K12.T12 Unit).decide
      t tr tg = .ok t') (hl : t.st.codes.lengthsOk = true) :
    SourceTrace q.nums.firstTree (H2K.Out.dT t []) (H2K.Out.dT t' []) :=
  guarded_sourceTrace q t t' tr tg ht hl (own_entry_sourceValid p s s' rs gs h hi hs t he)

theorem first_chain_end_sourceValid
    {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
    {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {pub : ProofFile.InstPub} {s : First.S}
    {rs rest : List Fmt.RoundView} {cols left : List OpenedColumn}
    (hv : ∀ y ∈ rs, First.K2.OkDrawn y)
    (hf : foldBlocks 0 cF.blocksInOrder (ProofFile.startS Zp pub) rs cols = .ok (s, rest, left)) :
    SourceValid s.st := by
  have ht := ProofFile.Honest.K12.AtFile.tidy_of_fold h hf
  have hall : foldBlocks 0 (cF.blocksInOrder.take 358) (ProofFile.startS Zp pub)
      rs cols = .ok (s, rest, left) := by
    rw [← Johnson.AtFull.Shape.flat_len h, List.take_length]
    exact hf
  exact ⟨ht.inOrder,
    Johnson.AtFull.Shape.openOrd_reached h 358 0 pub rs cols _ hall,
    ProofFile.Honest.K12.AtFile.samplesPlain_of_good
      (ProofFile.Honest.K12.AtFile.sampleGood_of_fold h hv hf)⟩

/-- General own-entry assembly from the actual third-chain start and
second-part producer. Omega needs only its source-row validity and SEND
plainness; no invariant on irrelevant shared groups is required. -/
theorem own_entry_from_start₃ {Cl : Type} (p : P₁₄)
    (st : Statement) (book : TreeBook) (roots w own : Nat) (mask : Option Nat)
    (pile : List TensorRow) (o : SharedOut) (s₀ s : S₃)
    (h₀ : start₃E p.codes p.S st book roots w own mask pile o = .ok s₀)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (h₁ : (batchLinearConstraintsSecondPart (Cl := Cl) p).decide s₀ rs gs = .ok s)
    (t : K12.T12) (he : K12.Seat.enterOwn s = .ok t)
    (hi : SourceValid st) (hO : InOrder o.st)
    (hS : Johnson.AtFull.Shape.SamplesPlain o.st) : SourceValid t.st := by
  apply own_entry_sourceValid p s₀ s rs gs h₁ _ _ t he
  · rw [start₃E_st _ _ _ _ _ _ _ _ _ _ _ h₀]
    exact hi
  · obtain ⟨g, hb⟩ := start₃E_border _ _ _ _ _ _ _ _ _ _ _ h₀
    intro b hborder
    rw [hb] at hborder
    cases hborder
    exact ⟨hO, hS⟩

/-- Proof-file own entry at the actual ends of its two earlier chains.
All source invariants are discharged from their full successful folds. -/
theorem proof_own_entry_sources {Cl : Type}
    {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
    {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    (pub : ProofFile.InstPub) {e₁ : First.S} {d : _root_.Desc.K14.St}
    {r₁ rest₁ r₂ rest₂ : List Fmt.RoundView}
    {c₁ left₁ c₂ left₂ : List OpenedColumn}
    (hv : ∀ y ∈ r₁, First.K2.OkDrawn y)
    (hf₁ : foldBlocks 0 cF.blocksInOrder (ProofFile.startS Zp pub) r₁ c₁ =
      .ok (e₁, rest₁, left₁))
    (hf₂ : foldBlocks 0 (P5J.F0T OnBytes.secondHashFunction Zp Np cF).shared.blocksInOrder
      ((P5J.F0T OnBytes.secondHashFunction Zp Np cF).start₂ pub) r₂ c₂ = .ok (d, rest₂, left₂))
    {s₀ s : S₃} {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (hs : (P5J.F0T OnBytes.secondHashFunction Zp Np cF).start₃ pub e₁ d = .ok s₀)
    (h₁ : (batchLinearConstraintsSecondPart (Cl := Cl) (H2K.JointK.p₁₄N Zp)).decide
      s₀ rs gs = .ok s)
    {t : K12.T12} (he : K12.Seat.enterOwn s = .ok t) : SourceValid t.st := by
  have hi := first_chain_end_sourceValid h hv hf₁
  have hg := ProofFile.Honest.K12.AtFile.sharedGood_at_end h pub.key hf₂
  have hs' : (if !e₁.fin then (.error "the first chain does not stand at its end" : Except String S₃)
      else match _root_.Desc.K14.ended d with
        | none => .error "the shared chain has not ended"
        | some e => startAtEnds (H2K.JointK.p₁₄N Zp) pub e₁ e) = .ok s₀ := hs
  split at hs'
  · cases hs'
  · split at hs'
    · cases hs'
    · rename_i e₂ hended
      have hstart : (match firstOfS e₁ with
          | none => Except.error "the first chain's end names no W"
          | some f => start₃E (H2K.JointK.p₁₄N Zp).codes (H2K.JointK.p₁₄N Zp).S
              f.st f.book f.roots f.w f.own f.mask f.pending (sharedOfEnd e₂)) = .ok s₀ := hs'
      split at hstart
      · cases hstart
      · rename_i f hf
        have hst : f.st = e₁.st := by
          unfold firstOfS at hf
          cases hend : e₁.firstEnd? with
          | none => rw [hend] at hf; cases hf
          | some e => rw [hend] at hf; rw [← Option.some.inj hf]
        apply own_entry_from_start₃ (H2K.JointK.p₁₄N Zp) _ _ _ _ _ _ _ _ s₀ s
          hstart rs gs h₁ t he
        · rw [hst]; exact hi
        · change InOrder e₂.st
          rw [_root_.Desc.K14.ended_st hended]
          exact hg.2.1.inOrder
        · change Johnson.AtFull.Shape.SamplesPlain e₂.st
          rw [_root_.Desc.K14.ended_st hended]
          exact ProofFile.Honest.K12.AtFile.samplesPlain_of_good hg.2.2

end FlashVerify.Lane.Prox.K12Shape
