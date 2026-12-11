import FlashVerify.Lane.Prox.K12ChunkFold
import FlashVerify.Lane.Prox.K12ChunkRefine
import FlashVerify.Lane.Prox.K12Adapters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option Elab.async false

/-! The pending fold retains the last committed part state while the physical
reader advances. The transcript witness and views below are proof witnesses,
not function-valued circuit cells. Each extension comes from a reader-wired
small row. At commit the complete prefix is consumed by the actual foldD,
foldE, guarded fold part, and readPart executables. -/
namespace FlashVerify.Lane.Prox.K12ChunkPending

open FlashVerify.Contract
open FlashVerify.Compose (BWit)
open FlashVerify.E3 (Ext toE)
open FlashVerify.Round (tw)
open FlashVerify.Lane.Head.RoundChannel
open VerifiableInference.Desc VerifiableInference.Desc.K12
open VerifiableInference.Desc.First

local instance : Nonempty OnBytes.E := ⟨OnBytes.zeroE⟩
local instance : Nonempty ByteArray := ⟨ByteArray.empty⟩

/-- Only the plan controls parser layout; the two coefficients are always
read from the authenticated message words at offsets zero and three. -/
theorem vector_six {α : Type} (n : Nat) (hn : n = 6) (v : Vector α n) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5]] := by
  apply List.ext_getElem
  · simp [hn]
  · intro j hj hj'
    have hj6 : j < 6 := by simpa [hn] using hj
    interval_cases j <;> rfl

theorem vector_one {α : Type} (n : Nat) (hn : n = 1) (v : Vector α n) :
    v.toList = [v[0]] := by
  apply List.ext_getElem
  · simp [hn]
  · intro j hj hj'
    have hj1 : j < 1 := by simpa [hn] using hj
    have : j = 0 := by omega
    subst j
    rfl

theorem round_heard (d : Fmt.DeclaredRound)
    (he : K12FoldRound.EntryFits d.entry) (hd : 0 < d.entry.drawE)
    (hi : d.items = [.e, .e])
    (hn : msgWords d = 6) (lab : Nat)
    (a : RIn (msgWords d) d.entry (sealedOf d) (F P)) :
    Close.heard "FOLD round" 2 d.entry (viewOf (rvals d a) (rmsg lab d a)) =
      .ok ([K12ChunkFold.coefficient (K12ChunkFold.msgE a.msg 0 (by omega)),
        K12ChunkFold.coefficient (K12ChunkFold.msgE a.msg 3 (by omega))],
        K12FoldRound.word a.drawn.elems[0]) := by
  have hdraw : d.entry.drawE = 1 := he.2.2.2.2.2.1
  have hp : d.entry.poss = 0 := he.2.2.2.2.2.2.2.1
  have ht : d.entry.trits = 0 := he.2.2.2.2.2.2.2.2
  have hmsg : a.msg.toList = [a.msg[0], a.msg[1], a.msg[2], a.msg[3], a.msg[4], a.msg[5]] := by
    exact vector_six _ hn a.msg
  have hvals : (viewOf (rvals d a) (rmsg lab d a)).vals =
      [.e (wordOf a.msg[0], wordOf a.msg[1], wordOf a.msg[2]),
       .e (wordOf a.msg[3], wordOf a.msg[4], wordOf a.msg[5])] := by
    simp [viewOf, roundViewOf, rvals, hi, hmsg, decodeItems, decodeItem, itemW,
      List.getD]
  have hdrawn : a.drawn.elems.toList = [a.drawn.elems[0]] := by
    exact vector_one _ hdraw a.drawn.elems
  have hp' : a.drawn.poss.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hp])
  have ht' : a.drawn.trits.toList = [] := List.eq_nil_of_length_eq_zero (by simp [ht])
  exact K12FoldRound.heard_of_shape d.entry _ _ _ _ he hvals
    (by simp [viewOf, roundViewOf, rmsg, drawnOf, hdrawn, extWordsOf,
      u64OfF, OnBytes.Slice.ofE, OnBytes.Slice.ofF, toE])
    (by simp [viewOf, roundViewOf, rmsg, drawnOf, hp'])
    (by simp [viewOf, roundViewOf, rmsg, drawnOf, ht'])

theorem decode_root_prefix (n : Nat) (ws : List UInt64) :
    (decodeItems (List.replicate n .root ++ [.e]) ws).filter
      (fun v => match v with | .root _ => false | _ => true) =
      [.e ((ws.drop (4 * n)).getD 0 0, (ws.drop (4 * n)).getD 1 0,
        (ws.drop (4 * n)).getD 2 0)] := by
  induction n generalizing ws with
  | zero => simp [decodeItems, decodeItem, itemW]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, decodeItems, decodeItem, itemW,
      List.filter_cons_of_neg, Bool.false_eq_true, not_false_eq_true]
    rw [ih]
    simp only [List.drop_drop, Nat.mul_succ, Nat.add_comm]

theorem epsilon_heard (d : Fmt.DeclaredRound)
    (he : K12Fold.EpsilonEntryFits d.entry.roots d.entry) (hd : 0 < d.entry.drawE)
    (hi : d.items = List.replicate d.entry.roots .root ++ [.e])
    (hn : msgWords d = 4 * d.entry.roots + 3) (lab : Nat)
    (a : RIn (msgWords d) d.entry (sealedOf d) (F P)) :
    Close.heard "FOLD epsilon" 1 d.entry (viewOf (rvals d a) (rmsg lab d a)) d.entry.roots =
      .ok ([K12ChunkFold.coefficient
        (K12ChunkFold.msgE a.msg (4 * d.entry.roots) (by omega))],
        K12FoldRound.word a.drawn.elems[0]) := by
  have hdraw : d.entry.drawE = 1 := he.2.2.2.2.2.1
  have hp : d.entry.poss = 0 := he.2.2.2.2.2.2.2.1
  have ht : d.entry.trits = 0 := he.2.2.2.2.2.2.2.2
  have hdrawn : a.drawn.elems.toList = [a.drawn.elems[0]] := vector_one _ hdraw _
  have hp' : a.drawn.poss.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hp])
  have ht' : a.drawn.trits.toList = [] := List.eq_nil_of_length_eq_zero (by simp [ht])
  have hvals : (viewOf (rvals d a) (rmsg lab d a)).vals =
      [.e (wordOf a.msg[4 * d.entry.roots], wordOf a.msg[4 * d.entry.roots + 1],
        wordOf a.msg[4 * d.entry.roots + 2])] := by
    change (decodeItems d.items (a.msg.toList.map wordOf)).filter
      (fun v => match v with | .root _ => false | _ => true) = _
    rw [hi, decode_root_prefix]
    simp [List.getD_eq_getElem?_getD, hn]
  exact K12Fold.epsilon_heard_of_shape d.entry.roots d.entry _ _ _ he hvals
    (by simp [viewOf, roundViewOf, rmsg, drawnOf, hdrawn, extWordsOf,
      u64OfF, OnBytes.Slice.ofE, OnBytes.Slice.ofF, toE])
    (by simp [viewOf, roundViewOf, rmsg, drawnOf, hp'])
    (by simp [viewOf, roundViewOf, rmsg, drawnOf, ht'])

theorem readChain_append (lab : Nat) :
    ∀ (ds : List Fmt.DeclaredRound) (ws : List (List Fmt.ItemValue × Nat))
      (rs : List Fmt.RoundView) (x y z : CarryC (F P))
      (es : List Fmt.DeclaredRound) (us : List (List Fmt.ItemValue × Nat))
      (vs : List Fmt.RoundView),
      ReadChain lab x ds ws rs y → ReadChain lab y es us vs z →
      ReadChain lab x (ds ++ es) (ws ++ us) (rs ++ vs) z := by
  intro ds
  induction ds with
  | nil =>
    intro ws rs x y z es us vs h h'
    cases ws <;> cases rs <;> simp only [ReadChain] at h
    subst y
    exact h'
  | cons d ds ih =>
    intro ws rs x y z es us vs h h'
    cases ws with
    | nil => exact False.elim h
    | cons w ws =>
      cases rs with
      | nil => exact False.elim h
      | cons r rs =>
        obtain ⟨k, m, mid, hs, hn, hv, ht⟩ := h
        exact ⟨k, m, mid, hs, hn, hv, ih ws rs mid y z es us vs ht h'⟩

theorem rounds_append (es fs : List Fmt.Entry) (rs ss : List Fmt.RoundView)
    (claim mid out : OnBytes.E) (gs hs : List OnBytes.E)
    (h : Close.rounds es rs claim = .ok (gs, mid))
    (h' : Close.rounds fs ss mid = .ok (hs, out)) :
    Close.rounds (es ++ fs) (rs ++ ss) claim = .ok (gs ++ hs, out) := by
  induction es generalizing rs claim gs with
  | nil =>
    cases rs with
    | nil =>
      have he : ([], claim) = (gs, mid) := Except.ok.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact h'
    | cons r rs => simp [Close.rounds] at h
  | cons e es ih =>
    cases rs with
    | nil => simp [Close.rounds] at h
    | cons r rs =>
      cases hh : Close.heard "FOLD round" 2 e r with
      | error err => simp [Close.rounds, hh, bind, Except.bind] at h
      | ok v =>
        rcases v with ⟨cs, g⟩
        cases cs with
        | nil => simp [Close.rounds, hh, bind, Except.bind] at h
        | cons c0 cs =>
          cases cs with
          | nil => simp [Close.rounds, hh, bind, Except.bind] at h
          | cons c2 cs =>
            cases cs with
            | cons _ _ => simp [Close.rounds, hh, bind, Except.bind] at h
            | nil =>
              cases ht : Close.rounds es rs (OnBytes.foldClaimRound claim c0 c2 g) with
              | error err => simp [Close.rounds, hh, ht, bind, Except.bind] at h
              | ok v =>
                rcases v with ⟨tail, result⟩
                have he : (g :: tail, result) = (gs, mid) := by
                  simpa [Close.rounds, hh, ht, bind, Except.bind, pure, Except.pure] using h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
                have ht' := ih rs _ tail ht
                simp [Close.rounds, hh, ht', bind, Except.bind, pure, Except.pure]

/-- The invariant is about the actual carried claim and reader, not an
assumed future fold result. `saved` remains the last committed whole part. -/
structure Prefix (lab : Nat) (C : TypeMap) (saved : C (F P))
    (begin : CarryC (F P)) (initial : OnBytes.E)
    (ds : List Fmt.DeclaredRound) (ws : List (List Fmt.ItemValue × Nat))
    (rs : List Fmt.RoundView) (es : List Fmt.Entry) (vs : List Fmt.RoundView)
    (gammas : List OnBytes.E) (x : K12ChunkFold.Cells C (F P)) : Prop where
  saved_eq : x.saved = saved
  authenticated : ReadChain lab begin ds ws rs x.reader
  nonempty : ds ≠ [] ∧ rs ≠ []
  entries : es = ds.tail.map (·.entry)
  views : vs = rs.tail.map noDigest
  epsilon : ∃ (e : Fmt.Entry) (r : Fmt.RoundView) (sum eps : OnBytes.E),
    ds.head?.map (·.entry) = some e ∧ rs.head? = some r ∧
    Close.heard "FOLD epsilon" 1 e r e.roots = .ok ([sum], eps)
  arithmetic : ∃ claim, Close.rounds es vs initial = .ok (gammas, claim) ∧
    toE x.claim = tw claim

/-- Epsilon starts a pending fold from the saved target. Its coefficient
offset skips the root prefix fixed by the declared plan, including zero roots. -/
theorem prefix_start (lab : Nat) (C : TypeMap) [ProvableType C]
    (d : Fmt.DeclaredRound) (k : Fmt.Kind) (hd : 0 < d.entry.drawE)
    (he : K12Fold.EpsilonEntryFits d.entry.roots d.entry)
    (hi : d.items = List.replicate d.entry.roots .root ++ [.e])
    (hn : msgWords d = 4 * d.entry.roots + 3)
    (hk : KindOf d k) (hlab : lab < P) (hw : itemWords d.items = msgWords d)
    (a : K12ChunkFold.Input C d (F P)) (o : K12ChunkFold.Cells C (F P))
    (data : ProverData (F P)) (target : OnBytes.E) (ht : toE a.x.claim = tw target)
    (hs : (K12ChunkFold.start C lab d k hd (4 * d.entry.roots) (by omega)).Spec a o data) :
    Prefix lab C a.x.saved a.x.reader
      (OnBytes.maddE
        (K12ChunkFold.coefficient (K12ChunkFold.msgE a.hint.msg (4 * d.entry.roots) (by omega)))
        (K12FoldRound.word a.hint.drawn.elems[0]) target)
      [d] [(rvals d (K12ChunkRead.roundInput (K12ChunkFold.readInput a)),
        (wordOf a.hint.nonce).toNat)]
      [viewOf (rvals d (K12ChunkRead.roundInput (K12ChunkFold.readInput a)))
        (rmsg lab d (K12ChunkRead.roundInput (K12ChunkFold.readInput a)))] [] [] [] o := by
  obtain ⟨hsave, hc⟩ := K12ChunkFold.start_claim C lab d k hd (4 * d.entry.roots)
    (by omega) a o data hs
  refine ⟨hsave, ?_, by simp, rfl, rfl, ?_, _, rfl, ?_⟩
  · exact chain_cons lab
      (K12ChunkFold.start_read C lab d k hd (4 * d.entry.roots) (by omega)
        hk hlab hw a o data hs) rfl
  · exact ⟨d.entry, _, _, _, rfl, rfl,
      epsilon_heard d he hd hi hn lab (K12ChunkRead.roundInput (K12ChunkFold.readInput a))⟩
  · simpa only [K12Fold.tw_maddE, K12FoldRound.tw_word, ht] using hc

theorem prefix_round (lab : Nat) (C : TypeMap) [ProvableType C]
    (saved : C (F P)) (begin : CarryC (F P)) (initial : OnBytes.E)
    (ds : List Fmt.DeclaredRound) (ws : List (List Fmt.ItemValue × Nat))
    (rs : List Fmt.RoundView) (es : List Fmt.Entry) (vs : List Fmt.RoundView)
    (gammas : List OnBytes.E) (d : Fmt.DeclaredRound) (k : Fmt.Kind)
    (hd : 0 < d.entry.drawE)
    (he : K12FoldRound.EntryFits d.entry) (hi : d.items = [.e, .e])
    (hn : msgWords d = 6)
    (hk : KindOf d k) (hlab : lab < P) (hw : itemWords d.items = msgWords d)
    (a : K12ChunkFold.Input C d (F P)) (o : K12ChunkFold.Cells C (F P))
    (data : ProverData (F P))
    (hp : Prefix lab C saved begin initial ds ws rs es vs gammas a.x)
    (hs : (K12ChunkFold.round C lab d k hd 0 3 (by omega) (by omega)).Spec a o data) :
    Prefix lab C saved begin initial (ds ++ [d])
      (ws ++ [(rvals d (K12ChunkRead.roundInput (K12ChunkFold.readInput a)),
        (wordOf a.hint.nonce).toNat)])
      (rs ++ [viewOf (rvals d (K12ChunkRead.roundInput (K12ChunkFold.readInput a)))
        (rmsg lab d (K12ChunkRead.roundInput (K12ChunkFold.readInput a)))])
      (es ++ [d.entry])
      (vs ++ [noDigest (viewOf (rvals d (K12ChunkRead.roundInput (K12ChunkFold.readInput a)))
        (rmsg lab d (K12ChunkRead.roundInput (K12ChunkFold.readInput a))))])
      (gammas ++ [K12FoldRound.word a.hint.drawn.elems[0]]) o := by
  obtain ⟨hsave, hc⟩ := K12ChunkFold.round_claim C lab d k hd 0 3 (by omega) (by omega) a o data hs
  obtain ⟨claim, hr, hclaim⟩ := hp.arithmetic
  refine ⟨hsave.trans hp.saved_eq, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · apply readChain_append lab ds ws rs begin a.x.reader o.reader [d] _ _ hp.authenticated
    exact chain_cons lab
      (K12ChunkFold.round_read C lab d k hd 0 3 (by omega) (by omega) hk hlab hw a o data hs) rfl
  · rw [hp.entries]
    cases ds with
    | nil => exact False.elim (hp.nonempty.1 rfl)
    | cons _ _ => simp
  · rw [hp.views]
    cases rs with
    | nil => exact False.elim (hp.nonempty.2 rfl)
    | cons _ _ => simp
  · obtain ⟨e, r, sum, eps, hentry, hview, hheard⟩ := hp.epsilon
    refine ⟨e, r, sum, eps, ?_, ?_, hheard⟩
    · cases ds with
      | nil => exact False.elim (hp.nonempty.1 rfl)
      | cons _ _ => exact hentry
    · cases rs with
      | nil => exact False.elim (hp.nonempty.2 rfl)
      | cons _ _ => exact hview
  · let c0 := K12ChunkFold.coefficient (K12ChunkFold.msgE a.hint.msg 0 (by omega))
    let c2 := K12ChunkFold.coefficient (K12ChunkFold.msgE a.hint.msg 3 (by omega))
    let g := K12FoldRound.word a.hint.drawn.elems[0]
    have heard := round_heard d he hd hi hn lab
      (K12ChunkRead.roundInput (K12ChunkFold.readInput a))
    refine ⟨OnBytes.foldClaimRound claim c0 c2 g, ?_, ?_⟩
    · exact rounds_append es [d.entry] vs [_] initial claim _ gammas [_] hr
        (K12FoldRound.rounds_one _ _ claim c0 c2 g heard)
    · simpa only [c0, c2, g, K12FoldRound.tw_foldClaimRound,
        K12FoldRound.tw_word, hclaim] using hc

/-- The live roots are precisely those authenticated by the accumulated
reader prefix, including a root received with epsilon. -/
theorem prefix_exec (lab : Nat) (C : TypeMap) (saved : C (F P))
    (begin : CarryC (F P)) (initial : OnBytes.E)
    (ds : List Fmt.DeclaredRound) (ws : List (List Fmt.ItemValue × Nat))
    (rs : List Fmt.RoundView) (es : List Fmt.Entry) (vs : List Fmt.RoundView)
    (gammas : List OnBytes.E) (x : K12ChunkFold.Cells C (F P))
    (hp : Prefix lab C saved begin initial ds ws rs es vs gammas x)
    (c : ChainCarry) (hc : begin.Holds c) :
    ∃ c', readRounds lab c ds ws = some (rs, c') ∧ x.reader.Holds c' ∧
      c'.roots = c.roots ++ ws.flatMap (fun w => rootsOf w.1) ∧ c'.work = c.work :=
  readsOfChain lab ds begin x.reader ws rs c hp.authenticated hc

theorem groups_empty (ft : Nat) (ds : List Fmt.DeclaredRound) (draws : List Fmt.Drawn)
    (hn : ∀ d ∈ ds, d.stored = [] ∧ d.opens = []) :
    groupsOf ft ds draws = [] := by
  induction ds generalizing draws with
  | nil => simp [groupsOf]
  | cons d ds ih =>
    cases draws with
    | nil => simp [groupsOf]
    | cons draw draws =>
      rw [groupsCons]
      obtain ⟨hst, hop⟩ := hn d (by simp)
      simp [roundGroups, hst, hop, ih draws (fun e he => hn e (by simp [he]))]

/-- Readiness for a fold is derived from its actual small-reader chain. The
remaining premises are plan facts: counted draws and no declared openings. -/
theorem reader_ready (lab ft : Nat) (ds : List Fmt.DeclaredRound)
    (x y : CarryC (F P)) (ws : List (List Fmt.ItemValue × Nat)) (rs : List Fmt.RoundView)
    (c : ChainCarry) (hc : x.Holds c) (hr : ReadChain lab x ds ws rs y)
    (counts : ∀ d ∈ ds, DrawsCounted d)
    (noOpen : ∀ d ∈ ds, d.stored = [] ∧ d.opens = []) :
    StepReady ft ds (rs, []) := by
  refine ⟨fitsOfChain lab ds x y ws rs c hr hc counts, ?_⟩
  simp only [ColsMatch, wantCols, groups_empty ft ds _ noOpen,
    List.map_nil, List.flatMap_nil]

/-- Consume the completed arithmetic prefix without inventing a second
whole-fold trace. Both mask-arrival branches use the existing PX-R guards. -/
theorem foldD_of_rounds (firstTree : Nat) (d : _root_.Desc.Plain.DState Unit)
    (shape : OnBytes.FoldShape) (row : OnBytes.GroupRow) (mask : Option Nat) (id : Nat)
    (d1 d2 : _root_.Desc.Plain.DState Unit)
    (recordOk : K12Fold.Guards firstTree d shape row mask id d1 d2)
    (eE : Fmt.Entry) (eR : List Fmt.Entry) (rE : Fmt.RoundView) (rR : List Fmt.RoundView)
    (he : eR.length = shape.layout.k) (hr : rR.length = shape.layout.k)
    (hnorows : (eE :: eR).all (·.rows == 0) = true)
    (sum eps claim : OnBytes.E) (gammas : List OnBytes.E)
    (heard : Close.heard "FOLD epsilon" 1 eE rE (d1.roots - d.roots) = .ok ([sum], eps))
    (folded : Close.rounds eR rR (OnBytes.maddE sum eps row.target) = .ok (gammas, claim)) :
    Close.foldD firstTree d shape row mask (eE :: eR) (rE :: rR) =
      .ok (OnBytes.foldOutput d2.st shape row id eps gammas claim, d2) := by
  obtain ⟨hshape, harrival, hmask, hspendClauses, hspend, hrow⟩ := recordOk
  cases mask with
  | some n =>
    rcases harrival with ⟨rfl, rfl⟩
    simp only [Close.foldD, he, hr, beq_self_eq_true, Bool.and_true,
      hnorows, hshape, Close.need, ite_true, bind, Except.bind,
      hmask, hspendClauses, hspend, Close.got, heard, hrow, folded, pure, Except.pure]
  | none =>
    obtain ⟨hrecvClauses, ids, hrecv, hid⟩ := harrival
    simp only [Close.foldD, he, hr, beq_self_eq_true, Bool.and_true,
      hnorows, hshape, Close.need, ite_true, bind, Except.bind,
      hrecvClauses, hrecv, hid, hmask, hspendClauses, hspend, Close.got,
      heard, hrow, folded, pure, Except.pure]

/-- Final fold commit: the small rows' prefix and the actual group-allocation
circuit spec give the guarded fold's blockStep, with its complete SingleRows
recipe. No fold/part/row soundness premise replaces either computation. -/
theorem commit_step (C : TypeMap) (lab ft : Nat)
    (saved : C (F P)) (begin : CarryC (F P))
    (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (l : Laid)
    (t : T12) (w : BWit) (ws : List (List Fmt.ItemValue × Nat))
    (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout) (stage : OnBytes.Params.IoppStage)
    (next : Nat × Nat) (a : K12Adapters.Fold.Data)
    (recordCells : RecordFoldChecks.Witness p ((l.take (1 + cur.k)).map (·.1))
      t (w.1.map noDigest)
      (groupedCols ft ((l.take (1 + cur.k)).map (·.1)) w.1 w.2) row L stage a)
    (planFacts : RecordFoldPlan.Facts p j cur ((l.take (1 + cur.k)).map (·.1)) stage next
      a.eE a.eR)
    (spendClauses : First.Close.named (Ground.spendAsMaskL a.d1.st a.id) = .ok ())
    (spend : Ground.spendAsMaskP a.d1 a.id = some a.d2)
    (newRecord : K12Group.New.RecordOk
      (K12Fold.afterFold (lay p ((l.take (1 + cur.k)).map (·.1)) none t (w.1.map noDigest)
        (groupedCols ft ((l.take (1 + cur.k)).map (·.1)) w.1 w.2)) a.d2 (1 + stage.k))
      next.1 next.2)
    (x : K12ChunkFold.Cells C (F P)) (gammas : List OnBytes.E)
    (hp : Prefix lab C saved begin (OnBytes.maddE a.sum a.eps row.target)
      ((l.take (1 + cur.k)).map (·.1)) ws w.1 a.eR a.rR gammas x)
    (he : a.eR.length = stage.k) (hr : a.rR.length = stage.k)
    (ready : StepReady ft ((l.take (1 + cur.k)).map (·.1)) w)
    (newInput : K12Group.NewInputs (F P))
    (newBindings : K12Group.NewBindings
      (K12Fold.afterFold (lay p ((l.take (1 + cur.k)).map (·.1)) none t (w.1.map noDigest)
        (groupedCols ft ((l.take (1 + cur.k)).map (·.1)) w.1 w.2)) a.d2 (1 + stage.k)) newInput)
    (newSpec : K12Group.newCircuit.Spec newInput) :
    ∃ claim, blockStep ft (foldAt guardedProximityTestParts p j cur l : Block T12 Unit) t w =
      some (K12Fold.afterJoin t { a.d2 with st := Ground.withGroup a.d2.st next.1 next.2 }
        (OnBytes.foldOutput a.d2.st (OnBytes.ioppFoldShape stage L) row a.id a.eps gammas claim)
        a.d2.st.groups.size) ∧ toE x.claim = tw claim := by
  let cut := (l.take (1 + cur.k)).map (·.1)
  let rs := w.1.map noDigest
  let gs := groupedCols ft cut w.1 w.2
  let s := lay p cut none t rs gs
  have recordOk := RecordFoldChecks.facts p cut t rs gs row L stage a recordCells
  let ctx := K12Adapters.Fold.context p j cur cut t rs gs row L stage next a recordOk planFacts
    spendClauses spend
  obtain ⟨claim, hrounds, hclaim⟩ := hp.arithmetic
  have hd := foldD_of_rounds s.p.firstTree s.d (OnBytes.ioppFoldShape stage L)
    row t.mask a.id a.d1 a.d2 ctx.guards a.eE a.eR a.rE a.rR he hr planFacts.noRows
    a.sum a.eps claim gammas recordOk.heard hrounds
  have hentryEq : s.entries.take (1 + stage.k) = a.eE :: a.eR := planFacts.entries
  have hviewEq : s.rounds.take (1 + stage.k) = a.rE :: a.rR := recordOk.rounds
  have hentries : 1 + stage.k ≤ s.entries.length := by
    have hh := congrArg List.length hentryEq
    simp only [List.length_take, List.length_cons, he] at hh
    omega
  have hviews : 1 + stage.k ≤ s.rounds.length := by
    have hh := congrArg List.length hviewEq
    simp only [List.length_take, List.length_cons, hr] at hh
    omega
  have hdt : Close.foldD s.p.firstTree s.d (OnBytes.ioppFoldShape stage L) row t.mask
      (s.entries.take (1 + stage.k)) (s.rounds.take (1 + stage.k)) =
      .ok (OnBytes.foldOutput a.d2.st (OnBytes.ioppFoldShape stage L) row a.id a.eps gammas claim,
        a.d2) := by
    rw [hentryEq, hviewEq]
    exact hd
  have hfold := K12Fold.foldE_of_foldD (OnBytes.ioppFoldShape stage L) row t.mask s _ a.d2
    rfl hentries hviews hdt
  obtain ⟨hnewE, _, _⟩ := K12Group.newGroupE_of_spec _ next.1 next.2
    newRecord newInput newBindings newSpec
  have hnew := K12Adapters.newGroupP_of_newGroupE _ _ _ _ _ hnewE
  have hRange : inRange cut rs = true := by
    have hh := K12Stages.inRange_of_roundsFit cut w.1 ready.1
    simpa only [rs, K12Adapters.inRange_noDigest] using hh
  have hguard := (K12Fold.guarded_fold_of_foldE p j cur cut t rs gs row L stage next
    recordOk.pass planFacts.stageAt planFacts.nextIdx _ _ hfold _ _ hnew
    planFacts.entriesDone recordOk.roundsDone recordOk.opened planFacts.noStored planFacts.logN hRange).2
  refine ⟨claim, ?_, hclaim⟩
  apply stepOfReady ft
  · exact ready
  · exact hguard

/-- Commit also advances the executable transcript from the saved chain to
the live reader. Roots are appended from the same authenticated raw items;
neither a new transcript witness nor a claimed whole-part result is assumed. -/
theorem commit_read (C : TypeMap) (lab ft : Nat)
    (saved : C (F P)) (begin : CarryC (F P))
    (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (l : Laid)
    (t : T12) (c : ChainCarry) (hc : begin.Holds c)
    (w : BWit) (ws : List (List Fmt.ItemValue × Nat))
    (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout) (stage : OnBytes.Params.IoppStage)
    (next : Nat × Nat) (a : K12Adapters.Fold.Data)
    (recordCells : RecordFoldChecks.Witness p ((l.take (1 + cur.k)).map (·.1))
      t (w.1.map noDigest)
      (groupedCols ft ((l.take (1 + cur.k)).map (·.1)) w.1 w.2) row L stage a)
    (planFacts : RecordFoldPlan.Facts p j cur ((l.take (1 + cur.k)).map (·.1)) stage next
      a.eE a.eR)
    (spendClauses : First.Close.named (Ground.spendAsMaskL a.d1.st a.id) = .ok ())
    (spend : Ground.spendAsMaskP a.d1 a.id = some a.d2)
    (newRecord : K12Group.New.RecordOk
      (K12Fold.afterFold (lay p ((l.take (1 + cur.k)).map (·.1)) none t (w.1.map noDigest)
        (groupedCols ft ((l.take (1 + cur.k)).map (·.1)) w.1 w.2)) a.d2 (1 + stage.k))
      next.1 next.2)
    (x : K12ChunkFold.Cells C (F P)) (gammas : List OnBytes.E)
    (hp : Prefix lab C saved begin (OnBytes.maddE a.sum a.eps row.target)
      ((l.take (1 + cur.k)).map (·.1)) ws w.1 a.eR a.rR gammas x)
    (he : a.eR.length = stage.k) (hr : a.rR.length = stage.k)
    (counts : ∀ d ∈ (l.take (1 + cur.k)).map (·.1), DrawsCounted d)
    (noOpen : ∀ d ∈ (l.take (1 + cur.k)).map (·.1), d.stored = [] ∧ d.opens = [])
    (noCols : w.2 = [])
    (newInput : K12Group.NewInputs (F P))
    (newBindings : K12Group.NewBindings
      (K12Fold.afterFold (lay p ((l.take (1 + cur.k)).map (·.1)) none t (w.1.map noDigest)
        (groupedCols ft ((l.take (1 + cur.k)).map (·.1)) w.1 w.2)) a.d2 (1 + stage.k)) newInput)
    (newSpec : K12Group.newCircuit.Spec newInput) :
    ∃ claim c',
      K12ChunkSeq.readPart lab ft (foldAt guardedProximityTestParts p j cur l)
        ⟨t, c⟩ ⟨ws, w.2⟩ =
      some (⟨K12Fold.afterJoin t { a.d2 with st := Ground.withGroup a.d2.st next.1 next.2 }
        (OnBytes.foldOutput a.d2.st (OnBytes.ioppFoldShape stage L) row a.id a.eps gammas claim)
        a.d2.st.groups.size, c'⟩, w) ∧
      toE x.claim = tw claim ∧ x.reader.Holds c' ∧
      c'.roots = c.roots ++ ws.flatMap (fun r => rootsOf r.1) ∧ c'.work = c.work := by
  have ready : StepReady ft ((l.take (1 + cur.k)).map (·.1)) w := by
    have h := reader_ready lab ft _ begin x.reader ws w.1 c hc hp.authenticated counts noOpen
    rcases w with ⟨views, cols⟩
    change cols = [] at noCols
    subst cols
    exact h
  obtain ⟨claim, hs, hclaim⟩ := commit_step C lab ft saved begin p j cur l t w ws
    row L stage next a recordCells planFacts spendClauses spend newRecord x gammas hp he hr ready newInput newBindings newSpec
  obtain ⟨c', hpart, hx, hroots, hwork⟩ := K12ChunkSeq.readPart_of_chain lab ft
    (foldAt guardedProximityTestParts p j cur l) ⟨t, c⟩ _ begin x.reader ⟨ws, w.2⟩
    w.1 hp.authenticated hc hs
  exact ⟨claim, c', hpart, hclaim, hx, hroots, hwork⟩

end FlashVerify.Lane.Prox.K12ChunkPending
