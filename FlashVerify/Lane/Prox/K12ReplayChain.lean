import FlashVerify.Lane.Prox.K12ReplayEntry
import Johnson.Desc.RunLaws
import Johnson.Desc.ProofFile.Frames1

/-!
History extraction from the real `foldBlocks`, including its round/column cuts and guards.
`LinkProducers` is a static coverage obligation for the seated bodies and clear steps. This
file proves the induction given that obligation; it does NOT assert that the stored first
chain has been shown to satisfy it. No closing asks for ExactRows or a carried-form equality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ReplayChain

open OnBytes VerifiableInference.Desc
open K12ReplayFull K12ReplayStore K12ReplayPath K12ReplayEntry

def Boundary (env : Env) (s : First.S) : Prop :=
  Stores env s.st ∧ (s.check.frame.link = 0 ∨
    ∃ cut : Cut, ReplayAt env cut.1 cut.2.1 cut.2.2 s.check.frame.rows)

theorem firstRecord_boundary (env : Env) (codes : Codes) (shape : Params.ReqShape)
    (layout : Params.ReqLayout) : Boundary env (First.S.firstRecord codes shape layout) :=
  ⟨firstRecord_stores env codes shape layout, Or.inl rfl⟩

theorem startReqP_boundary (env : Env) (P : First.Par) (codes : Codes)
    (shape : Params.ReqShape) (layout : Params.ReqLayout) (T V : Nat)
    (req : Array UInt32) (s : First.S)
    (hr : First.S.startReqP P codes shape layout T V req = some s) : Boundary env s := by
  obtain ⟨s0, hstart, hr⟩ := Option.bind_eq_some_iff.mp hr
  unfold First.S.startP at hstart
  split at hstart
  · cases hstart
    split at hr
    · cases hr
      exact ⟨firstRecord_stores env codes shape layout, Or.inl rfl⟩
    · cases hr
  · cases hstart

theorem guarded_decide_result {Cl : Type} (b : Block First.S Cl)
    (same : First.S → First.S → Bool) (but : Place → Bool)
    (s s' : First.S) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hr : (b.guarded same but).decide s rs cols = .ok s') : b.decide s rs cols = .ok s' := by
  change (if but b.place then b.decide s rs cols else
    (b.decide s rs cols).bind (seatSame same s)) = .ok s' at hr
  split at hr
  · exact hr
  · obtain ⟨mid, hm, ht⟩ := bind_ok hr
    unfold seatSame at ht
    split at ht
    · cases ht; exact hm
    · cases ht

theorem guardMark_decide_result (b : Block First.S ProofFile.Cl)
    (s s' : First.S) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hr : (ProofFile.guardMark b).decide s rs cols = .ok s') : b.decide s rs cols = .ok s' := by
  obtain ⟨mid, hm, ht⟩ := bind_ok hr
  cases hf : mid.failed with
  | none => rw [hf] at ht; cases ht; exact hm
  | some e => rw [hf] at ht; cases ht

def closingBlock (P : First.Close.Par) : Block First.S ProofFile.Cl :=
  (ProofFile.guardMark (K9.closing P)).guarded ProofFile.sameReply First.hearsReply

theorem closingBlock_replay {env : Env} (P : First.Close.Par)
    (ft : Nat) (s s' : First.S) (rs : List Fmt.RoundView) (cols : List OpenedColumn) (took : Nat)
    (hb : Stores env s.st)
    (hr : (closingBlock P).step ft s rs cols = .ok (s', took)) :
    Stores env s'.st ∧ ∃ cut : Cut,
      ReplayAt env cut.1 cut.2.1 cut.2.2 s'.live.frame.rows := by
  obtain ⟨_, _, hd, _⟩ := Block.step_ok.mp hr
  have hd := guarded_decide_result _ _ _ s s' _ _ hd
  have hd := guardMark_decide_result _ s s' _ _ hd
  exact closing_stores_replay P s s' _ _ hb hd

/-- Each entry has exactly one real K10 closing; before/after are the seated blocks,
not a replacement execution semantics. `before` includes the door producer. -/
structure LinkPlan where
  before : List (Block First.S ProofFile.Cl)
  close : First.Close.Par
  after : List (Block First.S ProofFile.Cl)

def LinkPlan.blocks (p : LinkPlan) : List (Block First.S ProofFile.Cl) :=
  p.before ++ closingBlock p.close :: p.after

/-- Prox's remaining static seating obligation. The prefix must propagate actual
producer stores using the previous closing's witness (or link-zero entry). The suffix
must transport the actual closing's rows to the walk's check frame. Neither clause
assumes equality of a newly closed c, a next RunInput, or any ExactRows premise. -/
structure LinkProducers (env : Env) (ft : Nat) (p : LinkPlan) : Prop where
  before : ∀ (s s' : First.S) (rs rs' : List Fmt.RoundView) (cols cols' : List OpenedColumn),
    Boundary env s → foldBlocks ft p.before s rs cols = .ok (s', rs', cols') → Stores env s'.st
  after : ∀ (s s' : First.S) (rs rs' : List Fmt.RoundView) (cols cols' : List OpenedColumn),
    Stores env s.st → foldBlocks ft p.after s rs cols = .ok (s', rs', cols') →
      Stores env s'.st ∧ s'.check.frame.rows = s.live.frame.rows

/-- Extract a closing from the real guarded block fold, then move its witness across clear. -/
theorem link_replay {env : Env} (ft : Nat) (p : LinkPlan)
    (hp : LinkProducers env ft p) (s s' : First.S)
    (rs rs' : List Fmt.RoundView) (cols cols' : List OpenedColumn) (hb : Boundary env s)
    (hr : foldBlocks ft p.blocks s rs cols = .ok (s', rs', cols')) :
    Stores env s'.st ∧ ∃ cut : Cut,
      ReplayAt env cut.1 cut.2.1 cut.2.2 s'.check.frame.rows := by
  obtain ⟨s1, rs1, cols1, hpre, hclose⟩ :=
    (foldBlocks_append_ok _ p.before s rs cols _).mp hr
  have hb1 := hp.before s s1 rs rs1 cols cols1 hb hpre
  obtain ⟨_, s2, took, hstep, hpost⟩ := foldBlocks_cons_ok.mp hclose
  obtain ⟨hb2, cut, hc⟩ := closingBlock_replay p.close ft s1 s2 _ _ took hb1 hstep
  obtain ⟨hb3, hrows⟩ := hp.after s2 s' _ rs' _ cols' hb2 hpost
  exact ⟨hb3, cut, by rw [hrows]; exact hc⟩

/-- Induction over any number of first-chain links. Histories are in execution order.
The recursive History nodes inside each cut retain all earlier switch draws and SEND seeds. -/
theorem links_replay {env : Env} (ft : Nat) (ps : List LinkPlan)
    (hp : ∀ p ∈ ps, LinkProducers env ft p) (s s' : First.S)
    (rs rs' : List Fmt.RoundView) (cols cols' : List OpenedColumn) (hb : Boundary env s)
    (hr : foldBlocks ft (ps.flatMap LinkPlan.blocks) s rs cols = .ok (s', rs', cols')) :
    ∃ (cuts : List Cut) (outs : List SingleRows), cuts.length = ps.length ∧
      FullReplay env cuts outs ∧ Boundary env s' ∧
      (ps ≠ [] → outs.getLast? = some s'.check.frame.rows) := by
  induction ps generalizing s rs cols with
  | nil =>
    cases hr
    exact ⟨[], [], rfl, .nil, hb, fun h => False.elim (h rfl)⟩
  | cons p ps ih =>
    obtain ⟨s1, rs1, cols1, hfirst, hrest⟩ :=
      (foldBlocks_append_ok _ p.blocks s rs cols _).mp hr
    obtain ⟨hs1, cut, hc⟩ := link_replay ft p (hp p List.mem_cons_self) s s1
      rs rs1 cols cols1 hb hfirst
    obtain ⟨cuts, outs, hlen, hlog, hb', hlast⟩ := ih
      (fun q hq => hp q (List.mem_cons_of_mem p hq)) s1 rs1 cols1 ⟨hs1, Or.inr ⟨cut, hc⟩⟩ hrest
    refine ⟨cut :: cuts, s1.check.frame.rows :: outs, congrArg Nat.succ hlen,
      .cons hc hlog, hb', ?_⟩
    intro _
    cases ps with
    | nil =>
      have he : cuts = [] := List.eq_nil_of_length_eq_zero hlen
      subst cuts
      cases hlog
      cases hrest
      rfl
    | cons p' ps =>
      have ho : outs ≠ [] := by
        intro he
        cases he
        cases hlog
        cases hlen
      cases outs with
      | nil => exact False.elim (ho rfl)
      | cons old outs => simpa only [List.getLast?_cons_cons] using hlast (by simp)

theorem FullReplay.last {env : Env} {cuts : List Cut} {outs : List SingleRows}
    (h : FullReplay env cuts outs) (old : SingleRows) (hl : outs.getLast? = some old) :
    ∃ cut : Cut, ReplayAt env cut.1 cut.2.1 cut.2.2 old := by
  induction h with
  | nil => cases hl
  | @cons cut out cuts outs hc h ih =>
    cases outs with
    | nil =>
      have he : out = old := Option.some.inj hl
      exact ⟨cut, he ▸ hc⟩
    | cons next outs => exact ih (by simpa only [List.getLast?_cons_cons] using hl)

/-- The 25-link specialization, conditional on the explicitly named seating coverage.
This is not a claim that coverage for the stored file has already been proved. -/
theorem twentyFive_replay {env : Env} (ft : Nat) (ps : List LinkPlan)
    (h25 : ps.length = 25) (hp : ∀ p ∈ ps, LinkProducers env ft p) (s s' : First.S)
    (rs rs' : List Fmt.RoundView) (cols cols' : List OpenedColumn) (hb : Boundary env s)
    (hr : foldBlocks ft (ps.flatMap LinkPlan.blocks) s rs cols = .ok (s', rs', cols')) :
    ∃ (cuts : List Cut) (outs : List SingleRows) (last : Cut),
      cuts.length = 25 ∧ FullReplay env cuts outs ∧ Stores env s'.st ∧
      ReplayAt env last.1 last.2.1 last.2.2 s'.check.frame.rows := by
  obtain ⟨cuts, outs, hn, hr, hb', hl⟩ := links_replay ft ps hp s s' rs rs' cols cols' hb hr
  have hne : ps ≠ [] := by intro he; subst ps; cases h25
  obtain ⟨last, hc⟩ := FullReplay.last hr _ (hl hne)
  exact ⟨cuts, outs, last, hn.trans h25, hr, hb'.1, hc⟩

end FlashVerify.Lane.Prox.K12ReplayChain
