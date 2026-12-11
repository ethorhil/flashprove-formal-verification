import FlashVerify.Lane.Prox.K12ShapeCalls
import Johnson.Desc.K14.BlocksKeep
import Johnson.Desc.Tidy.Chains
import Johnson.Desc.ProofFile.Honest.K12.PlainAtEight
import Johnson.Desc.K12.Law.SitsChains

/-! Source invariants from the actual shared-chain producers, including
recGamma's partial cuts. No tensor count, seed-dependent shape recipe, or
per-row invariant is a hypothesis. The remaining planOk premise is a public
check on the eight blocks. This does not yet identify all nine outer seats.+-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means OnBytes.Slice VerifiableInference.Desc
open VerifiableInference.Desc.Ground

theorem samplesPlain_of_plain {S : Statement}
    (hp : Ground.Sh.stPlainB S = true) :
    Johnson.AtFull.Shape.SamplesPlain S := by
  intro o x hx r hr
  exact Ground.Sh.plain_samples hp hx r hr

/-- Both shared-chain entry groups have producer invariants after the
actual eight-block prelude, starting at its actual empty statement. -/
theorem shared_eight_sourceValid (Q : _root_.Desc.K14.P14)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs)
    (hp : ∀ b ∈ bs, b.planOk = true) (ft : Nat) (key : TableKey)
    (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks ft bs (_root_.Desc.K14.first Q.codes key) rs cols = .ok out) :
    SourceValid out.1.st := by
  have ht : Tidy out.1.st :=
    Keeps.fold_tidy (fun d : _root_.Desc.K14.St => d.st) ft bs
      (_root_.Desc.K14.blocks_steps groundQuiet_tidy admitOn_tidy Q bs hb)
      hp _ rs cols out hf (Tidy.start Q.codes)
  have ho : Johnson.AtFull.Shape.OpenOrd out.1.st :=
    Keeps.foldBlocks_keeps (By Johnson.AtFull.Shape.OrdStays _root_.Desc.K14.stOf) (fun _ h => h)
      (fun _ _ _ h h' hi => h' (h hi)) ft bs
      (_root_.Desc.K14.blocks_keep Johnson.AtFull.Shape.groundKeeps_ord Q bs hb)
      _ rs cols out hf (Johnson.AtFull.Shape.openOrd_none
        (show (_root_.Desc.K14.first Q.codes key).st.groups = #[] from rfl))
  have hs := ProofFile.Honest.K12.Light.plain_behind_eight Q bs hb ft key rs cols out hf
  exact ⟨ht.inOrder, ho, samplesPlain_of_plain hs⟩

/-- The first shared K12 now takes its source invariant from actual
producers rather than an assumed entry invariant. The entry equality names
the outer record projection, not its forms or seeds. -/
theorem guarded_sourceTrace_after_eight (Q : _root_.Desc.K14.P14)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs)
    (hp : ∀ b ∈ bs, b.planOk = true) (ft : Nat) (key : TableKey)
    (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks ft bs (_root_.Desc.K14.first Q.codes key) rs cols = .ok out)
    (p : K12.P12) (t t' : K12.T12) (he : t.st = out.1.st)
    (tr : List Fmt.RoundView) (tg : List (List (Nat × List UInt64)))
    (ht : (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit).decide
      t tr tg = .ok t') (hl : t.st.codes.lengthsOk = true) :
    SourceTrace p.nums.firstTree (H2K.Out.dT t []) (H2K.Out.dT t' []) := by
  apply guarded_sourceTrace p t t' tr tg ht hl
  rw [he]
  exact shared_eight_sourceValid Q bs hb hp ft key rs cols out hf

/-- A following proximity test inherits the source invariant from the
first real test; it needs no assumption about the first test's output rows. -/
theorem guarded_sourceTrace_following (p q : K12.P12) (a b c c' : K12.T12)
    (r s : List Fmt.RoundView) (g h : List (List (Nat × List UInt64)))
    (hp : (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit).decide
      a r g = .ok b)
    (hq : (K12.proximityTestKind K12.guardedProximityTestParts q : Block K12.T12 Unit).decide
      c s h = .ok c')
    (he : c.st = b.st) (hl : a.st.codes.lengthsOk = true)
    (hl' : c.st.codes.lengthsOk = true) (hs : SourceValid a.st) :
    SourceTrace q.nums.firstTree (H2K.Out.dT c []) (H2K.Out.dT c' []) := by
  apply guarded_sourceTrace q c c' s h hq hl'
  rw [he]
  exact guarded_sourceValid p a b r g hp hl hs

/-- Extract the actual seated test and all of its source checkpoints.
Only the outer statement invariant is passed in; enter/leave do not require
any extra row facts. -/
theorem shared_seat_sourceTrace {Cl : Type} {B : Block _root_.Desc.K14.St Cl}
    {p : K12.P12} {g : _root_.Desc.K14.Lin → Nat} {mask : _root_.Desc.K14.Lin → Option Nat}
    (hseat : H2K.JointK.Sits B
      (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit)
      (K12.Seat.enter g mask) K12.Seat.leave)
    (ft : Nat) (a b : _root_.Desc.K14.St) (rs : List Fmt.RoundView)
    (cols : List OpenedColumn) (n : Nat) (hb : B.step ft a rs cols = .ok (b, n))
    (hs : SourceValid a.st) (hl : a.st.codes.lengthsOk = true) :
    SourceValid b.st ∧ ∃ t t', t.st = a.st ∧ t'.st = b.st ∧
      SourceTrace p.nums.firstTree (H2K.Out.dT t []) (H2K.Out.dT t' []) := by
  obtain ⟨t, t', he, ht, hf⟩ := hseat.step ft a b rs cols n hb
  have heq : t.st = a.st := by cases he; rfl
  have hfq : t'.st = b.st := by cases hf; rfl
  have hd := ((step_iff ft _ t t' rs cols n).mp ht).2.1
  have hi : SourceValid t.st := heq ▸ hs
  have hlen : t.st.codes.lengthsOk = true := heq ▸ hl
  refine ⟨?_, t, t', heq, hfq, guarded_sourceTrace p t t' _ _ hd hlen hi⟩
  rw [← hfq]
  exact guarded_sourceValid p t t' _ _ hd hlen hi

/-- Both consecutive shared tests, with the incoming source invariant
discharged by their actual eight-block prelude. This is uniform in the
proof-file and key-file shared plans and allows recGamma omissions. -/
theorem shared_pair_sourceTraces (Q : _root_.Desc.K14.P14)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs) (hp : ∀ b ∈ bs, b.planOk = true)
    (ft : Nat) (key : TableKey) (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks ft bs (_root_.Desc.K14.first Q.codes key) rs cols = .ok out)
    (N : H2U.Places4) (nO : H2U.PlaceNums) (a b : _root_.Desc.K14.St)
    (rU rO : List Fmt.RoundView) (cU cO : List OpenedColumn) (kU kO : Nat)
    (hU : (H2K.JointK.guEntry Unit N).step ft out.1 rU cU = .ok (a, kU))
    (hO : (H2K.JointK.omegaEntry Unit nO).step ft a rO cO = .ok (b, kO))
    (hl : out.1.st.codes.lengthsOk = true) (hl' : a.st.codes.lengthsOk = true) :
    SourceValid b.st ∧
      (∃ t t', t.st = out.1.st ∧ t'.st = a.st ∧
        SourceTrace (H2K.JointK.pGu N).nums.firstTree (H2K.Out.dT t []) (H2K.Out.dT t' [])) ∧
      (∃ t t', t.st = a.st ∧ t'.st = b.st ∧
        SourceTrace (H2K.JointK.pGomega nO).nums.firstTree
          (H2K.Out.dT t []) (H2K.Out.dT t' [])) := by
  obtain ⟨ha, htraceU⟩ := shared_seat_sourceTrace (H2K.JointK.guEntry_sits Unit N)
    ft out.1 a rU cU kU hU (shared_eight_sourceValid Q bs hb hp ft key rs cols out hf) hl
  obtain ⟨hb', htraceO⟩ := shared_seat_sourceTrace (H2K.JointK.omegaEntry_sits Unit nO)
    ft a b rO cO kO hO ha hl'
  exact ⟨hb', htraceU, htraceO⟩

end FlashVerify.Lane.Prox.K12Shape
