import FlashVerify.Lane.Layers.K5GroupStored
import FlashVerify.Front.Live
import Johnson.IMR.K5Seat
import Johnson.Goal.Files.FilesReadProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5 at the block the verifier runs: D8 closed at the stored files and wired (ruling 145)

Premise table row **D8** (`docs/lane-notes/layers-hypotheses.md`): which block the verifier runs for K5
at group `g`, i.e. that link `2g+1`'s `hear[2]` block of the stored description's first chain is the
seated K5 lot block `k5AtN W (2g+1) g before`. Ruled an **instantiation obligation** (ruling 90): the
letters `(g, l = 2g+1, before)` are functions of the public files alone.

* **`K5.seat_stored`** (the closer): at the stored public files, with the description `F` that
  `onlineDescription` returns there (`Front.proofPlanOk`), its first chain `c` (`first := c` in
  `fileDescBy`) and the public value `W`, for every `g < 12` link `2g+1`'s `hear[2]` block `b` is
  `seatedAs sameReply (k5Dress Z nm b')` with `k5AtN W (2g+1) g (beforeOf Z g) = some b'`. From upstream
  `IM.seat_open` + `IM.k5_of` (Johnson/IMR/K5Seat.lean:72), whose premises are stored-files facts
  (`filesRead.full`, `proofPlanOk`), not honest-thread facts (shape-3 check, ruling 98).
* **`K5G.seated_decide`**, **`K5G.blockStep_seated`**: a seated K5 block decides (steps) exactly as K5's
  record `K5.parAt W l before a` does, plus upstream's two seat guards (no mark, same reply). Generic in
  the letters (lemmas, not tops).
* **`K5G.seated_stored`** (the wired top): the D7 tops (`decide_iff_hrun`, `group_decide`,
  `blockStep_of_hrun`) restated at the block the verifier RUNS, citing `seat_stored`: no `(g, l,
  before)`, no `hW`, no `hA` and no block equation is bound. What stays bound: the seat, ledger and
  log premises (D6, F4, F6; class (b) carries) and the run.
-/

namespace FlashVerify.Lane.Layers.K5

open OnBytes OnBytes.Model
open VerifierAndGoals (storedPublicFiles)

/-- K5's `before` at group `g`, as upstream's lot computes it (`H2K5.k5Before?`, a function of the
public part `Z`). -/
abbrev beforeOf (Z : ProofFile.Pub) (g : ℕ) : List (ℕ × ℕ) :=
  (H2K5.k5Before? Z ("A" ++ toString g)).getD []

/-- **D8 at the stored files: K5's block is the seated lot block, at every group.** At the stored public
files, `onlineDescription` returns `F`, whose first chain is `c` (`F = fileDescBy … c`, and `fileDescBy`
sets `first := c`), and `publicOfO` returns `W`. For every group `g < 12`, link `2g+1` of `c` has a
`hear[2]` block `b`, and `b` is `seatedAs sameReply (k5Dress Z nm b')` (`LaidAlone`) for the lot block
`b' = k5AtN W (2g+1) g (beforeOf Z g)` of the stored plan `a = W.A[g]`.

**What it rules out (non-vacuity, test 2).** If it were false, for some `g < 12` the block the verifier
runs at link `2g+1`, `hear[2]` of the stored description would not be K5's lot block for the stored plan
of group `g` at `(2g+1, beforeOf Z g)`: it could be another block, another group's plan, another
`before`, or K5 could be missing. Then every theorem about K5's record `K5.parAt W (2g+1) before a`
(the D7 tops) would be about a block the verifier never runs. The statement is at the stored files only
(`F` and `W` are pinned by the two returns at `storedPublicFiles`; all letters are functions of the
three files, `IM.Open.unique`), it is about every `g < 12`, and `c.links[2g+1]?` is `some` for each, so
the universal is not vacuous. -/
theorem seat_stored :
    ∃ (F : VerifiableInference.Desc.FileDescription ProofFile.Inst) (Z : ProofFile.Pub)
      (W : OnBytes.Model.Verify.Public)
      (c : VerifiableInference.Desc.Chain VerifiableInference.Desc.First.S ProofFile.Cl)
      (A : ProofFile.SharedSeat) (B : ProofFile.SecondSeat),
      ProofFile.onlineDescription OnBytes.secondHashFunction storedPublicFiles.pol
          storedPublicFiles.lay storedPublicFiles.KL = .ok F ∧
      F = ProofFile.fileDescBy OnBytes.secondHashFunction ProofFile.pureRoad.links Z A B
          (fun s => s) (ProofFile.startS Z) c ∧
      VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction storedPublicFiles.pol
          storedPublicFiles.KL (some storedPublicFiles.lay) = .ok W ∧
      ∀ g < 12, ∃ (Lk : VerifiableInference.Desc.Link VerifiableInference.Desc.First.S ProofFile.Cl)
        (b b' : VerifiableInference.Desc.Block VerifiableInference.Desc.First.S ProofFile.Cl)
        (a : Attention.Plan),
        c.links[2 * g + 1]? = some Lk ∧ Lk.hear[2]? = some b ∧
        VerifiableInference.Desc.First.Att.P.k5AtN W (2 * g + 1) g (beforeOf Z g) = some b' ∧
        IM.LaidAlone ProofFile.sameReply b (IM.k5Dress Z ("A" ++ toString g) b') b.name
          (IM.k5Place g) ∧
        W.A[g]? = some a := by
  obtain ⟨hS, pp, hR, -⟩ := VerifierAndGoals.filesRead.full
  obtain ⟨F, hF, -⟩ := FlashVerify.Front.proofPlanOk
  obtain ⟨Z, Bs, base, c, A, B, O⟩ := IM.seat_open hF
  refine ⟨F, Z, Bs.G₀.W, c, A, B, hF, O.desc, O.publicO, fun g hg => ?_⟩
  obtain ⟨Lk, b, b', a, e1, e2, hat, hla, ea, -⟩ := IM.k5_of hS hR O g hg
  exact ⟨Lk, b, b', a, e1, e2, hat, hla, ea⟩

end FlashVerify.Lane.Layers.K5

namespace FlashVerify.Lane.Layers.K5G

open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (writesOf)
open FlashVerify.Pilot.K3Tie (applyW)
open VerifiableInference.Desc (Block roundsFit groupsOf noDigest need regroup)
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S AttOwn)
open FlashVerify.Lane.Layers.HA (chalsOf)
open FlashVerify.Lane.Layers.K5 (SeatOk laid)
open VerifierAndGoals (storedPublicFiles)

attribute [local irreducible] planG

/-- **A block step, opened**: `blockStep` returns `t` exactly when the rounds fit, the columns match
the groups, every column is used, and `decide` returns `t`. Any block. -/
theorem blockStep_some_iff {S' Cl : Type} (ft : ℕ) (b : Block S' Cl) (s t : S')
    (rs : List Fmt.RoundView) (cols : List VerifiableInference.Desc.OpenedColumn) :
    FlashVerify.Contract.blockStep ft b s (rs, cols) = some t ↔
      roundsFit b.rounds rs = true ∧
      ((cols.take ((groupsOf ft b.rounds (rs.map (·.drawn))).flatMap id).length).map
          (fun c => (c.1, c.2.1, c.2.2.length)) ==
        (groupsOf ft b.rounds (rs.map (·.drawn))).flatMap id) = true ∧
      ((groupsOf ft b.rounds (rs.map (·.drawn))).flatMap id).length = cols.length ∧
      b.decide s (rs.map noDigest)
        (regroup ((groupsOf ft b.rounds (rs.map (·.drawn))).map (·.length))
          (cols.take ((groupsOf ft b.rounds (rs.map (·.drawn))).flatMap id).length)) = .ok t := by
  unfold FlashVerify.Contract.blockStep Block.step
  generalize groupsOf ft b.rounds (rs.map (·.drawn)) = G
  cases hf : roundsFit b.rounds rs with
  | false => simp [need, bind, Except.bind]
  | true =>
    cases hc : ((cols.take (G.flatMap id).length).map (fun c => (c.1, c.2.1, c.2.2.length)) ==
        G.flatMap id) with
    | false => simp_all [need, bind, Except.bind]
    | true =>
      cases hd : b.decide s (rs.map noDigest)
          (regroup (G.map (·.length)) (cols.take (G.flatMap id).length)) with
      | error e => simp_all [need, bind, Except.bind]
      | ok u =>
        simp only [need, bind, Except.bind, pure, Except.pure, hc, hd, if_true, true_and,
          Except.ok.injEq]
        simp

/-- **Two blocks with the same rounds whose yeses differ by a side condition `Q` step alike, up to
`Q`.** -/
theorem blockStep_congr {S' Cl : Type} {b b' : Block S' Cl} (hr : b.rounds = b'.rounds)
    (Q : S' → S' → Prop)
    (hd : ∀ s rs gs t, b.decide s rs gs = .ok t ↔ b'.decide s rs gs = .ok t ∧ Q s t)
    (ft : ℕ) (s t : S') (rs : List Fmt.RoundView)
    (cols : List VerifiableInference.Desc.OpenedColumn) :
    FlashVerify.Contract.blockStep ft b s (rs, cols) = some t ↔
      FlashVerify.Contract.blockStep ft b' s (rs, cols) = some t ∧ Q s t := by
  rw [blockStep_some_iff, blockStep_some_iff, hr, hd]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2, h3, h4⟩, h5⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩

/-- **The lot block decides as K5's record.** The block `k5AtN W l g before` of the plan `a = W.A[g]`
decides as `decide seatSO (K5.parAt W l before a)`. -/
theorem k5AtN_decide {W : OnBytes.Model.Verify.Public} {l g : ℕ} {before : List (ℕ × ℕ)}
    {b' : Block S ProofFile.Cl} {a : OnBytes.Attention.Plan} (hb : k5AtN W l g before = some b')
    (ha : W.A[g]? = some a) (s : S) (rs : List Fmt.RoundView)
    (gs : List (List (ℕ × List UInt64))) :
    b'.decide s rs gs = decide seatSO (K5.parAt W l before a) s rs := by
  unfold k5AtN at hb
  obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
  rfl

/-- **The lot block has K5's rounds.** -/
theorem k5AtN_rounds {W : OnBytes.Model.Verify.Public} {l g : ℕ} {before : List (ℕ × ℕ)}
    {b' : Block S ProofFile.Cl} {a : OnBytes.Attention.Plan} (hb : k5AtN W l g before = some b')
    (ha : W.A[g]? = some a) : b'.rounds = rounds (K5.parAt W l before a) := by
  unfold k5AtN at hb
  obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
  rfl

/-- **A seated K5 block decides as K5's record, with the seat's two guards.** If `b` is the lot block
`b' = k5AtN W l g before`, dressed and seated alone at K5's place (`LaidAlone`), then `b` says yes with
`t` exactly when `decide seatSO (K5.parAt W l before a)` does, `t` carries no mark and the reply is
unchanged (upstream `IM.k5_yes`). -/
theorem seated_decide {Z : ProofFile.Pub} {W : OnBytes.Model.Verify.Public} {l g : ℕ}
    {before : List (ℕ × ℕ)} {b b' : Block S ProofFile.Cl} {a : OnBytes.Attention.Plan}
    (hla : IM.LaidAlone ProofFile.sameReply b (IM.k5Dress Z ("A" ++ toString g) b') b.name
      (IM.k5Place g))
    (hb : k5AtN W l g before = some b') (ha : W.A[g]? = some a) (s t : S)
    (rs : List Fmt.RoundView) (gs : List (List (ℕ × List UInt64))) :
    b.decide s rs gs = .ok t ↔
      decide seatSO (K5.parAt W l before a) s rs = .ok t ∧ t.failed = none ∧
        ProofFile.sameReply s t = true := by
  rw [IM.k5_yes hla s t rs gs]
  show b'.decide s rs gs = .ok t ∧ _ ↔ _
  rw [k5AtN_decide hb ha s rs gs]

/-- **A seated K5 block steps as K5's record, with the seat's two guards.** -/
theorem blockStep_seated {Z : ProofFile.Pub} {W : OnBytes.Model.Verify.Public} {l g : ℕ}
    {before : List (ℕ × ℕ)} {b b' : Block S ProofFile.Cl} {a : OnBytes.Attention.Plan}
    (hla : IM.LaidAlone ProofFile.sameReply b (IM.k5Dress Z ("A" ++ toString g) b') b.name
      (IM.k5Place g))
    (hb : k5AtN W l g before = some b') (ha : W.A[g]? = some a) (ft : ℕ)
    (claims : List (String × (ℕ → S → Except String (List ProofFile.Cl × S)))) (s t : S)
    (rs : List Fmt.RoundView) (cols : List VerifiableInference.Desc.OpenedColumn) :
    FlashVerify.Contract.blockStep ft b s (rs, cols) = some t ↔
      FlashVerify.Contract.blockStep ft (attentionKind seatSO claims (K5.parAt W l before a)) s
          (rs, cols) = some t ∧
        (t.failed = none ∧ ProofFile.sameReply s t = true) := by
  have hr : b.rounds = (attentionKind seatSO claims (K5.parAt W l before a)).rounds := by
    rw [IM.alone_rounds hla]
    exact (k5AtN_rounds hb ha : b'.rounds = rounds (K5.parAt W l before a))
  exact blockStep_congr hr (fun s t => t.failed = none ∧ ProofFile.sameReply s t = true)
    (fun s rs gs t => seated_decide hla hb ha s t rs gs) ft s t rs cols

/-- `laid` keeps the mark and the reply. -/
theorem laid_guards {s : S} {a : AttOwn} (hs : SeatOk s a) {h G} : (laid s a h G).failed = none ∧ ProofFile.sameReply s (laid s a h G) = true :=
  ⟨hs.noMark, by simp [ProofFile.sameReply, laid]⟩

/-- **D8 wired: K5's decision and step at the block the verifier runs, at the stored files.** At the
stored public files (`K5.seat_stored`: `F`, its first chain `c`, the public value `W`), for every group
`g < 12`, link `2g+1` of `c` has a `hear[2]` block `b`, and at the live seat with room and an empty log:
(1) `b` says yes on `rs` exactly when `hrun` returns on them, laying the record and ledger read off the
log (the D7 top `decide_iff_hrun`, now at `b`); (2) a 162-round run of `Q5G` gives `b`'s yes on the views
of its chain run (`group_decide` at `b`); (3) `b`'s block step on `(rs, [])` lays that state exactly when
the rounds fit (`blockStep_of_hrun` at `b`). Nothing about which block K5 is (D8), `W` (D7's `hW`) or
the stored plan (`hA`) is bound: it is all cited from `seat_stored` and `own_stored`.

**What it rules out (test 2).** If it were false, the verifier's own K5 block at some group of the
stored description would decide or step differently from the K5 group chunk's run (`hrun` / `Q5G`),
so a chunk accepted by the circuit would not give the verifier's yes at that block. It is about the
blocks `c.links[2g+1].hear[2]` of the stored description, every `g < 12`. -/
theorem seated_stored :
    ∃ (F : VerifiableInference.Desc.FileDescription ProofFile.Inst) (Z : ProofFile.Pub)
      (W : OnBytes.Model.Verify.Public)
      (c : VerifiableInference.Desc.Chain S ProofFile.Cl)
      (A : ProofFile.SharedSeat) (B : ProofFile.SecondSeat),
      ProofFile.onlineDescription OnBytes.secondHashFunction storedPublicFiles.pol
          storedPublicFiles.lay storedPublicFiles.KL = .ok F ∧
      F = ProofFile.fileDescBy OnBytes.secondHashFunction ProofFile.pureRoad.links Z A B
          (fun s => s) (ProofFile.startS Z) c ∧
      VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction storedPublicFiles.pol
          storedPublicFiles.KL (some storedPublicFiles.lay) = .ok W ∧
      ∀ g < 12, ∃ (Lk : VerifiableInference.Desc.Link S ProofFile.Cl) (b : Block S ProofFile.Cl),
        c.links[2 * g + 1]? = some Lk ∧ Lk.hear[2]? = some b ∧
        ∀ {s : S} {aw : AttOwn}, SeatOk s aw → ∀ (n0 : ℕ), aw.F.next = n0 →
          MaskedSum.FreeIn aw.F n0 (n0 + 1072) → aw.F.vp.size = aw.F.ns → aw.F.mf.size = aw.F.ns →
          (∀ (h0 : HS), h0.ev = [] → ∀ (rs : List Fmt.RoundView)
              (gs : List (List (ℕ × List UInt64))) (s' : S),
            b.decide s rs gs = .ok s' ↔ ∃ h', hrun (planG n0) h0 rs = some h' ∧
              s' = laid s aw (heardOf5 n0 (chalsOf h'.ev))
                (applyW { aw.F with next := n0 + 1072 } (writesOf h'.ev ++ skelG n0))) ∧
          (∀ (lab r0 wk : ℕ) (ws : ∀ j, (Q5G lab r0 wk n0).ω j) (σ σ' : GS), σ.h.ev = [] →
            (Q5G lab r0 wk n0).runFrom ws 0 162 σ = some σ' →
            ∀ (gs : List (List (ℕ × List UInt64))),
            ∃ rs, crun lab r0 wk n0 ws 0 162 σ.rho = some (σ'.rho, rs) ∧
              b.decide s rs gs = .ok (laid s aw (heardOf5 n0 (chalsOf σ'.h.ev))
                (applyW { aw.F with next := n0 + 1072 } (writesOf σ'.h.ev ++ skelG n0)))) ∧
          (∀ (ft : ℕ) (h0 h' : HS), h0.ev = [] → ∀ (rs : List Fmt.RoundView),
            hrun (planG n0) h0 rs = some h' →
            (FlashVerify.Contract.blockStep ft b s (rs, []) =
                some (laid s aw (heardOf5 n0 (chalsOf h'.ev))
                  (applyW { aw.F with next := n0 + 1072 } (writesOf h'.ev ++ skelG n0))) ↔
              roundsFit b.rounds rs = true)) := by
  obtain ⟨F, Z, W, c, A, B, hF, hc, hW, hseat⟩ := K5.seat_stored
  refine ⟨F, Z, W, c, A, B, hF, hc, hW, fun g hg => ?_⟩
  obtain ⟨Lk, b, b', a, e1, e2, hat, hla, ea⟩ := hseat g hg
  refine ⟨Lk, b, e1, e2, fun {s aw} hs n0 hn0 hfree hv hm => ⟨?_, ?_, ?_⟩⟩
  · intro h0 hev rs gs s'
    rw [seated_decide hla hat ea s s' rs gs,
      decide_iff_hrun hW ea (2 * g + 1) (K5.beforeOf Z g) hs n0 hn0 hfree hv hm h0 hev rs s']
    constructor
    · exact fun h => h.1
    · rintro ⟨h', hr, rfl⟩
      exact ⟨⟨h', hr, rfl⟩, laid_guards hs⟩
  · intro lab r0 wk ws σ σ' hev H gs
    obtain ⟨rs, hcr, hd⟩ := group_decide lab r0 wk n0 ws σ σ' hev H hW ea (2 * g + 1)
      (K5.beforeOf Z g) hs hn0 hfree hv hm
    exact ⟨rs, hcr, (seated_decide hla hat ea s _ rs gs).2 ⟨hd, laid_guards hs⟩⟩
  · intro ft h0 h' hev rs H
    rw [blockStep_seated hla hat ea ft [] s _ rs [],
      blockStep_of_hrun (Cl := ProofFile.Cl) ft [] hW ea (2 * g + 1) (K5.beforeOf Z g) hs n0 hn0 hfree hv hm h0 h' hev
        rs H, IM.alone_rounds hla, show (IM.k5Dress Z ("A" ++ toString g) b').rounds = b'.rounds
        from rfl, k5AtN_rounds hat ea]
    exact ⟨fun h => h.1, fun h => ⟨h, laid_guards hs⟩⟩

end FlashVerify.Lane.Layers.K5G
