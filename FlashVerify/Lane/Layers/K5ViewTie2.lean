import FlashVerify.Lane.Layers.K5ViewTie

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5 `ViewTie`, part 2: `crun` is `readRounds` at K5's declared rounds (P3 follow-up)

**Layer: the chain layer, over all data (no run).** `ViewTie lab r0 wk n0 b` (`K5GroupStep`) says:
from ANY carry `cr` at round `r0` and ANY witness family `ws`, if K5's chain run `crun` gives
`(rho', rs)`, then Head's `readRounds` reads `b.rounds` with some witness to the same views and the
carry `carryAfter r0 cr rho'`, the views fit, and `opensOK` holds. This file proves it for every
block whose rounds are K5's declared rounds `rounds p` at the stored own rounds (`p.own = ownW`) and
the work `wk = p.work` (`viewTie_rounds`), and at the stored files (`viewTie_stored`).

* **R1** `round_tie`: round `k` of `rounds p` agrees with `planG n0`'s code `s` at `k` on everything
  `readRound` and `chainD` read: the kind (`Fmt.kindOf` of the name), the item cut (`sent` copies of
  `.e`), the verifier blocks (`callsOf = KbC s`), the work (`workC p.work s`) and the draw fields
  (`drawKey`). One `decide +kernel` over the 162 (entry, code) pairs (`tableOk_true`); `planG n0`'s
  codes are `codesG` for every `n0` (`planG_codes`).
* **R2** `itemsOf_map`, `messageBytesOf_itemsOf`, `roundViewOf_itemsOf`, `rootsOf_itemsOf`.
* **R3** `readRound_tie`: one round of `readRound` at carry round `r0 + k` is `chainD`'s round.
* **R4** `readRounds_tie`: the induction; the witness is explicit, `(itemsOf (ws j).1, (ws j).2)`.
* **R5** `viewTie_rounds`, `viewTie_stored`, `wholeStepG_rounds`.

**`wk`.** `viewTie_rounds` needs `p.work = wk`: `readRound` uses the declared entry's work and `crun`
uses `workC wk s`, so at a drawing round they agree only at `wk = p.work`. At the stored files
`p.work = (Params.settingOf W.P.frame).workOf .field .request` (`K5.parAt`, configuration R4.9), so
`viewTie_stored` takes `wk` equal to that value as a NAMED hypothesis (an instantiation obligation:
whoever fixes `wk` must set it to the stored work value). **`n0` and `lab`, `r0` are free**: `planG n0`'s
codes do not depend on `n0`, and `crun` reads only the codes.

**What it rules out (non-vacuity).** If `viewTie_rounds` were false, some chain run of K5's group
sequence would produce views (or a final chain value) that the verifier's round reader does not
produce on K5's declared rounds from the same carry, so the sequence `Q5G` would not be checking the
rounds the verifier reads. It is an equation between two computations on arbitrary data; no prover's
run is a premise.
-/

namespace FlashVerify.Lane.Layers.K5G

open FlashVerify.Pilot
open VerifiableInference.Desc (Block Chain Link roundsFit)
open VerifiableInference.Desc.Part
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S AttOwn)
open VerifierAndGoals (storedPublicFiles)
open FlashVerify.Contract
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Lane.Head.RoundChannel (readRound readRounds callsOf rootsOf)

/-! ## R1: the per-round table -/

/-- The entry fields the draws (`Fmt.drawRound`) and `Fmt.wordsAtMost` read. -/
def drawKey (e : Fmt.Entry) : ℕ × ℕ × ℕ × ℕ × ℕ := (e.drawE, e.drawNZ, e.poss, e.logN, e.trits)

theorem drawRound_key {e e' : Fmt.Entry} (h : drawKey e = drawKey e') (f : Fmt.Fld) (k : Fmt.Kind)
    (row : Fmt.Row) : Fmt.drawRound f e k row = Fmt.drawRound f e' k row := by
  cases e
  cases e'
  simp only [drawKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem wordsAtMost_key {e e' : Fmt.Entry} (h : drawKey e = drawKey e') (k : Fmt.Kind) :
    Fmt.wordsAtMost e k = Fmt.wordsAtMost e' k := by
  cases e
  cases e'
  simp only [drawKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ := h
  rfl

/-- One (entry, code) pair agrees on what the round reader and the chain run read. -/
def rowOk (e : Fmt.Entry) (s : Fin NC) : Bool :=
  decide (Fmt.kindOf e.name = some (kindC s)) &&
  decide (e.cut = List.replicate (opC s).sent Fmt.Item.e) &&
  decide (drawKey e = drawKey (entC s)) && decide (e.work = 0) &&
  decide ((Fmt.wordsAtMost e (kindC s) + 3) / 4 = KbC s)

/-- The table: the 162 stored entries against `codesG`. -/
def tableOk : Bool :=
  decide ((entriesOf 0 (script K5.ownW)).length = 162) &&
  ((entriesOf 0 (script K5.ownW)).zip codesG).all fun x =>
    if h : x.2 < NC then rowOk x.1 ⟨x.2, h⟩ else false

theorem tableOk_true : tableOk = true := by decide +kernel

theorem entries_length : (entriesOf 0 (script K5.ownW)).length = 162 := by
  have h := tableOk_true
  simp only [tableOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem rowOk_at {k : ℕ} {e : Fmt.Entry} {j : ℕ} (he : (entriesOf 0 (script K5.ownW))[k]? = some e)
    (hj : codesG[k]? = some j) (hlt : j < NC) : rowOk e ⟨j, hlt⟩ = true := by
  have h := tableOk_true
  simp only [tableOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hm : (e, j) ∈ (entriesOf 0 (script K5.ownW)).zip codesG := by
    apply List.mem_iff_getElem?.2
    exact ⟨k, List.getElem?_zip_eq_some.2 ⟨he, hj⟩⟩
  have := h.2 _ hm
  simpa [hlt] using this

/-- **`planG n0`'s codes are `codesG`, for every `n0`.** -/
theorem planG_codes (n0 : ℕ) : (planG n0).map (fun e => e.1.val) = codesG :=
  planFrom_codes codesG n0 0 0 codesG_lt  -- `K5GroupIff.planFrom_codes`

theorem codes_at {n0 k : ℕ} {s : Fin NC} {a : Vector ℕ 2} (hk : (planG n0)[k]? = some (s, a)) :
    codesG[k]? = some s.val := by
  simpa [hk] using (congrArg (·[k]?) (planG_codes n0)).symm

/-- **R1: round `k` of K5's declared rounds agrees with the plan's code at `k`** (any `n0`). -/
theorem round_tie (p : Par) (hp : p.own = K5.ownW) {n0 k : ℕ} {s : Fin NC} {a : Vector ℕ 2}
    (hk : (planG n0)[k]? = some (s, a)) :
    ∃ d, (rounds p)[k]? = some d ∧ Fmt.kindOf d.entry.name = some (kindC s) ∧
      d.items = List.replicate (opC s).sent Fmt.Item.e ∧ callsOf d (kindC s) = KbC s ∧
      d.entry.work = workC p.work s ∧ drawKey d.entry = drawKey (entC s) := by
  have hc := codes_at hk
  have hlt : k < 162 := by
    obtain ⟨this, -⟩ := List.getElem?_eq_some_iff.1 hc
    rwa [codesG_length] at this
  obtain ⟨e, he⟩ : ∃ e, (entriesOf 0 (script K5.ownW))[k]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by rw [entries_length]; exact hlt)⟩
  have hr := rowOk_at he hc s.isLt
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, Fin.eta] at hr
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hr
  have hd : (rounds p)[k]? = some
      { entry := if e.drawE == 0 then e else { e with work := p.work } } := by
    unfold rounds
    rw [hp, List.getElem?_map, he] <;> rfl
  refine ⟨_, hd, ?_⟩
  have hdE : e.drawE = (opC s).drawn := by
    simp only [drawKey, entC, Prod.mk.injEq] at h3
    exact h3.1
  by_cases hz : e.drawE = 0
  · have hz' : (e.drawE == 0) = true := by simp [hz]
    rw [if_pos hz']
    refine ⟨h1, h2, ?_, ?_, h3⟩
    · unfold callsOf
      exact h5
    · have hz0 : (opC s).drawn = 0 := by rw [← hdE]; exact hz
      show e.work = workC p.work s
      rw [h4]
      unfold workC
      rw [if_pos hz0]
  · have hz' : ¬ (e.drawE == 0) = true := by simp [hz]
    rw [if_neg hz']
    refine ⟨h1, h2, ?_, ?_, h3⟩
    · unfold callsOf
      exact (congrArg (fun x => (x + 3) / 4)
        (wordsAtMost_key (e := { e with work := p.work }) (e' := e) rfl (kindC s))).trans h5
    · have hz0 : ¬ (opC s).drawn = 0 := by rw [← hdE]; exact hz
      show p.work = workC p.work s
      unfold workC
      rw [if_neg hz0]

/-! ## R2: the encoding of a word message as items -/

theorem itemsOf_map : ∀ ws : List UInt64,
    (itemsOf ws).map VerifiableInference.Desc.itemOf = List.replicate (ws.length / 3) Fmt.Item.e
  | [] => rfl
  | [_] => by first | rfl | simp [itemsOf]
  | [_, _] => by first | rfl | simp [itemsOf]
  | a :: b :: c :: l => by
    rw [itemsOf, List.map_cons, itemsOf_map l]
    have : (a :: b :: c :: l).length / 3 = l.length / 3 + 1 := by
      simp only [List.length_cons]; omega
    rw [this, List.replicate_succ] <;> rfl

theorem messageBytesOf_itemsOf : ∀ ws : List UInt64, ws.length % 3 = 0 →
    messageBytesOf (itemsOf ws) = wordsBA ws
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | a :: b :: c :: l, h => by
    have h' : l.length % 3 = 0 := by simp only [List.length_cons] at h; omega
    have ih := messageBytesOf_itemsOf l h'
    unfold messageBytesOf at ih ⊢
    rw [itemsOf, List.map_cons, Fmt.cat_cons, ih]
    simp only [Fmt.spellGot, Fmt.ext, wordsBA, ByteArray.append_assoc]

theorem itemsOf_noRoot : ∀ (ws : List UInt64), ∀ v ∈ itemsOf ws, ∃ x, v = .e x
  | [], v, hv => by cases hv
  | [_], v, hv => by cases hv
  | [_, _], v, hv => by cases hv
  | a :: b :: c :: l, v, hv => by
    rw [itemsOf, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨_, rfl⟩
    · exact itemsOf_noRoot l v hv

theorem roundViewOf_itemsOf (ws : List UInt64) (d : Fmt.Drawn) :
    roundViewOf (itemsOf ws) d = viewOf ws d := by
  unfold roundViewOf viewOf
  congr 1
  apply List.filter_eq_self.2
  intro v hv
  obtain ⟨x, rfl⟩ := itemsOf_noRoot ws v hv
  rfl

theorem rootsOf_itemsOf (ws : List UInt64) : rootsOf (itemsOf ws) = [] := by
  unfold rootsOf
  apply List.filterMap_eq_nil_iff.2
  intro v hv
  obtain ⟨x, rfl⟩ := itemsOf_noRoot ws v hv
  rfl

/-! ## R3: one round -/

theorem queryW_round {c : Fmt.Chain} {msg : ByteArray} {k : Fmt.Kind} {work nonce K : ℕ}
    {ch : Fmt.Chain} {blocks : Array ByteArray}
    (hq : Fmt.Chain.queryW (m := Id) Fmt.formatHash c msg k work nonce K = some (ch, blocks)) :
    ch.round = c.round + 1 := by
  unfold Fmt.Chain.queryW at hq
  split at hq
  · change (if Fmt.passesA _ _ then some (_, _) else none) = some (ch, blocks) at hq
    split at hq
    · simp only [Option.some.injEq, Prod.mk.injEq] at hq
      rw [← hq.1]
    · simp at hq
  · simp at hq

/-- **R3: one round of the round reader is `chainD`'s round**, at carry round `r0 + k`, with the
witness `(itemsOf w.1, w.2)`. -/
theorem readRound_tie (p : Par) (hp : p.own = K5.ownW) (lab r0 : ℕ) {n0 k : ℕ} {s : Fin NC}
    {a : Vector ℕ 2} (hk : (planG n0)[k]? = some (s, a)) {d : Fmt.DeclaredRound}
    (hd : (rounds p)[k]? = some d) (c : ChainCarry) (hc : c.round = r0 + k)
    (w : List UInt64 × ℕ) (hw : w.1.length = nWC s) {rho' : ByteArray} {dr : Fmt.Drawn}
    (h : chainD lab r0 p.work s k c.rho w = some (rho', dr)) :
    readRound lab c d (itemsOf w.1, w.2) =
      some (viewOf w.1 dr, { c with rho := rho', round := c.round + 1 }) := by
  obtain ⟨d', hd', h1, h2, h3, h4, h5⟩ := round_tie p hp hk
  have hdd : d' = d := Option.some.inj (hd'.symm.trans hd)
  rw [hdd] at h1 h2 h3 h4 h5
  have hw3 : w.1.length % 3 = 0 := by rw [hw]; unfold nWC; omega
  have hitems : (itemsOf w.1).map VerifiableInference.Desc.itemOf = d.items := by
    rw [itemsOf_map, h2, hw]
    unfold nWC
    rw [show 3 * (opC s).sent / 3 = (opC s).sent by omega]
  unfold readRound
  rw [h1]
  dsimp only
  rw [if_pos hitems, messageBytesOf_itemsOf w.1 hw3, h3, h4, hc]
  unfold chainD at h
  revert h
  cases hq : Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, c.rho, r0 + k⟩ (wordsBA w.1) (kindC s)
      (workC p.work s) w.2 (KbC s) with
  | none => intro h; simp at h
  | some x =>
    obtain ⟨ch, bs⟩ := x
    intro h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hr : ch.round = r0 + k + 1 := queryW_round hq
    dsimp only
    rw [roundViewOf_itemsOf, drawRound_key h5, rootsOf_itemsOf, List.append_nil, hr]

/-! ## R4: the 162 rounds -/

/-- **R4: K5's chain run is the round reader on K5's declared rounds**, from round `k` on, with the
explicit witness. -/
theorem readRounds_tie (p : Par) (hp : p.own = K5.ownW) (lab r0 n0 : ℕ)
    (ws : ∀ j, (Q5G lab r0 p.work n0).ω j) :
    ∀ (m k : ℕ) (c : ChainCarry) (rho' : ByteArray) (rs : List Fmt.RoundView), k + m = 162 →
      c.round = r0 + k → crun lab r0 p.work n0 ws k m c.rho = some (rho', rs) →
      readRounds lab c ((rounds p).drop k)
          ((List.range' k m).map fun j => (itemsOf (ws j).1, (ws j).2)) =
        some (rs, { c with rho := rho', round := c.round + m }) := by
  intro m
  induction m with
  | zero =>
    intro k c rho' rs hkm hc h
    simp only [crun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlen : (rounds p).length = 162 := K5.rounds_ownC_length p hp
    have hdrop : (rounds p).drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop] <;> first | rfl | simp [readRounds]
  | succ m ihm =>
    intro k c rho' rs hkm hc h
    simp only [crun] at h
    split at h
    · simp at h
    · rename_i s a hk
      split at h
      · rename_i hw
        revert h
        cases hq : chainD lab r0 p.work s k c.rho (ws k) with
        | none => intro h; simp at h
        | some x =>
          obtain ⟨rho1, dr⟩ := x
          intro h
          simp only at h
          obtain ⟨⟨rho2, rs'⟩, hc', he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he
          rw [← he.1, ← he.2]
          obtain ⟨d, hd, -⟩ := round_tie p hp hk
          obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hd
          have hdrop : (rounds p).drop k = d :: (rounds p).drop (k + 1) := by
            rw [List.drop_eq_getElem_cons hlt, hget]
          have h1 := readRound_tie p hp lab r0 hk hd c hc (ws k) hw hq
          have ih : readRounds lab { c with rho := rho1, round := c.round + 1 }
              ((rounds p).drop (k + 1))
              ((List.range' (k + 1) m).map fun j => (itemsOf (ws j).1, (ws j).2)) =
                some (rs', { c with rho := rho2, round := c.round + 1 + m }) :=
            ihm (k + 1) { c with rho := rho1, round := c.round + 1 } rho2 rs' (by omega)
              (by show c.round + 1 = r0 + (k + 1); omega) hc'
          rw [hdrop, List.range'_succ, List.map_cons]
          simp only [readRounds, h1, Option.bind_some, ih, Option.map_some]
          rw [show c.round + 1 + m = c.round + (m + 1) by omega]
      · simp at h

/-! ## R5: `ViewTie` -/

/-- **`ViewTie` at K5's declared rounds** (chain layer, all data): for every block whose rounds are
`rounds p` at the stored own rounds and work `wk = p.work`, for every `lab`, `r0`, `n0`. -/
theorem viewTie_rounds {Cl : Type} (lab r0 wk n0 : ℕ) (b : Block S Cl) (p : Par)
    (hp : p.own = K5.ownW) (hwk : p.work = wk) (hb : b.rounds = rounds p) :
    ViewTie lab r0 wk n0 b := by
  subst hwk
  unfold ViewTie
  intro cr ws rho' rs hcr h
  have hr := readRounds_tie p hp lab r0 n0 ws 162 0 cr rho' rs (by omega) (by omega) h
  simp only [List.drop_zero] at hr
  have hr' : readRounds lab cr b.rounds
      ((List.range' 0 162).map fun j => (itemsOf (ws j).1, (ws j).2)) =
        some (rs, carryAfter r0 cr rho') := by
    rw [hb, hr, hcr] <;> rfl
  refine ⟨?_, _, hr', fun X => ?_⟩
  · rw [hb] at hr' ⊢
    exact roundsFit_of_read p hp hr'
  · rw [hb]
    exact opensOK_rounds X cr.roots p _ _

/-- **`ViewTie` at the stored files**: the stored K5 blocks (as `rounds_stored`) satisfy the seat's
step and `ViewTie` for every `lab`, `r0`, `n0`, at the stored work value `wk` (named hypothesis:
the instantiation obligation, configuration R4.9). -/
theorem viewTie_stored :
    ∃ (F : VerifiableInference.Desc.FileDescription ProofFile.Inst) (Z : ProofFile.Pub)
      (W : OnBytes.Model.Verify.Public)
      (c : Chain S ProofFile.Cl)
      (A : ProofFile.SharedSeat) (B : ProofFile.SecondSeat),
      ProofFile.onlineDescription OnBytes.secondHashFunction storedPublicFiles.pol
          storedPublicFiles.lay storedPublicFiles.KL = .ok F ∧
      F = ProofFile.fileDescBy OnBytes.secondHashFunction ProofFile.pureRoad.links Z A B
          (fun s => s) (ProofFile.startS Z) c ∧
      VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction storedPublicFiles.pol
          storedPublicFiles.KL (some storedPublicFiles.lay) = .ok W ∧
      ∀ g < 12, ∃ (Lk : Link S ProofFile.Cl) (b : Block S ProofFile.Cl),
        c.links[2 * g + 1]? = some Lk ∧ Lk.hear[2]? = some b ∧ (∀ n0, SeatStep n0 b) ∧
        ∀ lab r0 wk n0 : ℕ, wk = (OnBytes.Params.settingOf W.P.frame).workOf .field .request →
          ViewTie lab r0 wk n0 b := by
  obtain ⟨F, Z, W, c, A, B, hF, hc, hW, hall⟩ := rounds_stored
  refine ⟨F, Z, W, c, A, B, hF, hc, hW, fun g hg => ?_⟩
  obtain ⟨Lk, b, a, e1, e2, hS, -, hown, hb⟩ := hall g hg
  exact ⟨Lk, b, e1, e2, hS, fun lab r0 wk n0 hwk =>
    viewTie_rounds lab r0 wk n0 b (K5.parAt W (2 * g + 1) (K5.beforeOf Z g) a) hown hwk.symm hb⟩


/-! ## The whole-step lemma with `ViewTie` discharged -/

section Q

open FlashVerify.Contract.ChainSeq (BlocksDecomp linkOff chainPre)
open FlashVerify.Front.RunSt
open FlashVerify.Front.RunSt.QBlock
open Air.Flat

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)}
  (J : ChainsJunk) {ClT ClL : Type} (Pc : ChainsPub ClT ClL ProofFile.Cl)
  (bnd : (k : ℕ) → RunSt → BW k → Option RunSt)

/-- **`wholeStepG` with `ViewTie` discharged** (block-duty layer): `hV` is replaced by the block's
rounds being K5's declared rounds `rounds p` at the stored own rounds with `p.work = wk`
(`viewTie_rounds`). At the stored files these hold for the K5 blocks of `viewTie_stored`/
`rounds_stored`, with `wk` the stored work value. -/
theorem wholeStepG_rounds (D : QFrameData nP nO y BW inhB (StG J Pc bnd))
    (A : Digest32 (F P) → CS → Prop) (rhoC : CS → ByteArray) (hc : CS → HS)
    (lab r0 wk n0 : ℕ) (hlab : Pc.labB .one = lab) {c : Chain S ProofFile.Cl}
    (hbs : Pc.bsB₁ = c.blocksInOrder) {n : ℕ} {linkOf : ℕ → Link S ProofFile.Cl}
    (hD : BlocksDecomp c n linkOf) {g : ℕ} (hj : 2 * g + 1 < n) {Lk : Link S ProofFile.Cl}
    {b : Block S ProofFile.Cl} (hLk : c.links[2 * g + 1]? = some Lk) (hb : Lk.hear[2]? = some b)
    (hS : SeatStep n0 b) (p : Par) (hp : p.own = K5.ownW) (hwk : p.work = wk)
    (hrd : b.rounds = rounds p) {k : ℕ}
    (hlo : (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).lo ≤ k)
    (hhi : k < (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).hi)
    (hpos : (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).lpos k =
      (chainPre c).length + linkOff linkOf (2 * g + 1) + 3) :
    (mfG D A rhoC hc lab r0 wk n0).WholeStepW k (fun s t _ s' =>
      (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).Ph s ∧
      ∃ u, DoneG lab r0 wk n0 rhoC hc
        ((lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).get s) t u ∧
        s' = (lensProof (y := y) (inhB := inhB) (St := StG J Pc bnd) .one).put s u) :=
  wholeStepG J Pc bnd D A rhoC hc lab r0 wk n0 hlab hbs hD hj hLk hb hS
    (viewTie_rounds lab r0 wk n0 b p hp hwk hrd) hlo hhi hpos

end Q

end FlashVerify.Lane.Layers.K5G
