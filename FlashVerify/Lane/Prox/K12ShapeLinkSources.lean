import FlashVerify.Lane.Prox.K12ShapeSourceQuiet
import Johnson.Desc.K15.FoldInv
import Johnson.Desc.Link.LinkDesc
import Johnson.Desc.StepKeeps

/-! Source provenance at the seated link protocol's actual K12 entry. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means VerifiableInference.Desc
open _root_.Desc.K15 _root_.Desc.Plain

theorem link_why_ok {l : Ground.Clauses} {x : Option St} {d : St}
    (h : why l x = .ok d) : x = some d := by
  cases x with
  | none => cases h
  | some y => cases h; rfl

theorem link_behind_st (p : Par15) (d d' : St) (ids : Array Nat)
    (h : behind p d ids = some d') : d'.st = d.st := by
  cases h0 : ids[0]? <;> cases h1 : ids[1]? <;> cases h2 : ids[2]? <;>
    cases ha : p.S.masksAhead <;> simp [behind, h0, h1, h2, ha] at h
  all_goals cases h; rfl

theorem link_point_sources (p : Par15) (d d' : St) (rs : List Fmt.RoundView)
    (h : point p d rs = some d') : SourceStays d.st d'.st := by
  cases rs with
  | nil => cases h
  | cons r rs =>
    cases rs with
    | cons _ _ => cases h
    | nil =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have hs := groundQuiet_sources.newGroup d x.2 p.S.code p.S.maskCode x.1 hx
      exact hs

theorem link_laysOne_sources (p : Par15) (d d' : St) (key : TableKey) (o : FoldedRow)
    (h : laysOne p d key o = some d') : SourceStays d.st d'.st := by
  unfold laysOne at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rows, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact groundQuiet_sources.trans (groundQuiet_sources.join _ _ _ _ _ ha)
    (groundQuiet_sources.addRows _ _ _ _ h)

theorem link_laysRec_sources (p : Par15) (d d' : St) (rs : List Fmt.RoundView)
    (h : laysRec p d rs = some d') : SourceStays d.st d'.st := by
  unfold laysRec at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  exact groundQuiet_sources.trans (link_laysOne_sources _ _ _ _ _ ha)
    (link_laysOne_sources _ _ _ _ _ h)

theorem link_locOne_sources (p : Par15) (d d' : St) (further : Bool)
    (draws : List Nat) (cols : List (Nat × List UInt64)) (o : FoldedRow)
    (h : locOne p d further draws cols o = some d') : SourceStays d.st d'.st := by
  unfold locOne at h
  obtain ⟨rows, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact groundQuiet_sources.addRows _ _ _ _ h

theorem link_locations_sources (p : Par15) (d d' : St) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64)))
    (h : link p d rs gs = some d') : SourceStays d.st d'.st := by
  cases rs with
  | nil => cases h
  | cons r rs =>
    cases rs with
    | cons _ _ => cases h
    | nil =>
      cases gs with
      | nil => cases h
      | cons c0 gs =>
        cases gs with
        | nil => cases h
        | cons c1 gs =>
          cases gs with
          | cons _ _ => cases h
          | nil =>
            obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
            exact groundQuiet_sources.trans (link_locOne_sources _ _ _ _ _ _ _ ha)
              (link_locOne_sources _ _ _ _ _ _ _ h)

theorem link_phi_sources (p : Par15) (d d' : St) (rs : List Fmt.RoundView)
    (h : phi p d rs = some d') : SourceStays d.st d'.st := by
  cases rs with
  | nil => cases h
  | cons r rs =>
    cases rs with
    | cons _ _ => cases h
    | nil =>
      obtain ⟨row, _, h⟩ := Option.bind_eq_some_iff.mp h
      exact groundQuiet_sources.addRow _ _ _ _ h

theorem link_send_sources (P : P15) :
    Keeps.Steps (Ground.By SourceStays (fun d : St => d.st)) (sendK1 P) := by
  intro hp ft d rs cols d' n h
  obtain ⟨hfit, gs, hd⟩ := Keeps.step_fit ft _ d d' rs cols n h
  have hp' : K1.planOkOwn (parK1 P) = true := by
    simpa only [sendK1, Block.inside, K1.sendOwn, List.isEmpty_nil,
      Bool.and_true] using hp
  have hf' : roundsFit (K1.rounds (parK1 P)) rs = true := hfit
  obtain ⟨r1, r2, rfl⟩ := K1.fit_two _ _ rs hf'
  let d0 : DState (Array Nat) :=
    { st := d.st, book := d.book, roots := d.roots, opened := d.opened, loc := #[] }
  change (((K1.sendOwn (parK1 P) : Block (K1.Owing (DState (Array Nat))) Unit).decide
    { owed := none, held := d0 } ([r1, r2].map noDigest) gs).bind fun u =>
      named "the sending's numbers are not those that the kind notes"
        (behind P.par { d with st := u.held.st, book := u.held.book, roots := u.held.roots, opened := u.held.opened } u.held.loc)) = .ok d' at hd
  obtain ⟨u, hu, hl⟩ := Keeps.ebind_ok hd
  obtain ⟨x, hx, heq⟩ := Keeps.emap_ok hu
  rw [← heq] at hl
  have hst := link_behind_st P.par _ d' _ (Keeps.named_ok hl)
  change d'.st = x.2.st at hst
  change SourceStays d.st d'.st
  rw [hst]
  have hsrc := decideSend_sources (parK1 P) none d0 x.2 (noDigest r1) (noDigest r2)
    x.1 hp' hf' hx
  exact hsrc

theorem link_prefix_steps (P : P15) (bs : List (Block St Unit))
    (hb : linkBlocksBeforeTest P = some bs) :
    ∀ b ∈ bs, Keeps.Steps (Ground.By SourceStays (fun d : St => d.st)) b := by
  unfold linkBlocksBeforeTest at hb
  obtain ⟨es, _, hb⟩ := Option.bind_eq_some_iff.mp hb
  cases hb
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · apply Keeps.steps_of_decides
    intro d rs gs d' h
    exact link_point_sources _ _ _ _ (link_why_ok h)
  · exact link_send_sources P
  · apply Keeps.steps_of_decides
    intro d rs gs d' h
    exact link_laysRec_sources _ _ _ _ (link_why_ok h)
  · apply Keeps.steps_of_decides
    intro d rs gs d' h
    exact link_locations_sources _ _ _ _ _ (link_why_ok h)
  · apply Keeps.steps_of_decides
    intro d rs gs d' h
    exact link_phi_sources _ _ _ _ (link_why_ok h)

/-- Full actual five-producer prefix, from the link's empty start. -/
theorem link_prefix_sourceReady (P : P15) (bs : List (Block St Unit))
    (hb : linkBlocksBeforeTest P = some bs) (hp : ∀ b ∈ bs, b.planOk = true)
    (hl : P.codes.lengthsOk = true) (ft : Nat) (key : TableKey × TableKey)
    (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks ft bs (first P.codes key) rs cols = .ok out) : SourceReady out.1.st := by
  apply Keeps.foldBlocks_steps (Ground.By SourceStays (fun d : St => d.st))
    (fun _ h => h) (fun _ _ _ h k x => k (h x)) ft bs
    (link_prefix_steps P bs hb) hp _ rs cols out hf
  refine ⟨⟨InOrder.start _, ?_, ?_⟩, hl⟩
  · intro g G hG; cases hG
  · intro o x hx; cases hx

end FlashVerify.Lane.Prox.K12Shape
