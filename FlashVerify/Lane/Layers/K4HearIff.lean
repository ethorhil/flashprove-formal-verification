import FlashVerify.Lane.Layers.K4LayerSeq
import Johnson.Desc.First.K4.Returns.AtChainPays

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K4's HEAR as an iff on Bools (removes the dead ends `HearPub` and the merged-point premise)

`K4Hear.hearFl_some_runs` goes through upstream's `Rt.hear_returns`, whose premise `HearPub` (a
bundle of "this pure function returns at the lookup's drawn values") is shown nowhere along a
dishonest run, and whose `vM` is the verifier's own value test "internal-g-merged-point". So it
must not be used in a soundness proof (layers-hypotheses.md, DEAD END items).

Here HEAR is stated with **Bool premises only**, each of a known class (STANDING SOUNDNESS RULE):

* **(c) the plan** `PlanB P hp g`: upstream's `k4PlanB` (`covers`, `planNumsB`, `hearPB`: the six
  pure functions' plan test with the points' test, `joinB`: the join's plan test) and the host's
  count of the padding keys `laidLayers P = some P.y.fo.pub`. Pure functions of the public plan:
  `decide` at the stored plan. With `hearPB`/`joinB`, upstream's `hear_returns_of_PB` and
  `join_pay` replace `HearPub` by these Bools plus facts on the lookup's record's **shape**.
* **(b) from K3** (the lookup chunk, K3-C), on its record `fo` and the ledger `F` it leaves:
  - `FromK3Look P fo F` := upstream's `lookB P (heardAll fo) (ledSh F)`: `shapeFits`, the
    points' sizes (`la ≤ |zx|`, `lt ≤ |zx|`, each call point `≥ la`, `zkFits`), the calls'/
    weights'/padding counts, `planeCols`, and every slot of `fo.cEnd` below `F.next` and filled.
    It gives `shapeFits`, `K3Hands`, `zkFits`, `planeCols` and (with `PlanB`) `JoinPub`.
  - `FromK3Merged P fo` := `mergedB P fo` (upstream's Bool for "internal-g-merged-point"): every
    call's point ends in the same `la` coordinates as the lookup's own point.
* **(b) the carried ledger** `Room F (k4Takes P hp g + k)` (Batch / 4.7), and the seat
  (`S.here = .lay a`, `a.fo = some fo`, `S.noneWaits`).
* **(b) the request** `tokensFit P g` (first group: `T` tokens, each below the vocabulary; reads
  the carried tokens `S.tokv`; Head's check).
* **(a) this chunk's circuit**: the tape's shape (`TapeOf (rounds P hp g) t`, from `fitsAll` and
  the strict reading) and **`coinB`** ("coin-zero").

Results:
* **`hear_iff`**: under these premises and a tape of the table's shape,
  `(∃ o G, hearFl P hp g fo F t = some (o, G, [])) ↔ coinB P g t = true`. Backward: upstream's
  `hear_returns_of_PB`; forward: upstream's `hear_coin` ("coin-zero" is not idle).
* **`decide_iff_checks`**: at the seat, `(∃ S', (blockAtC p).decide S rs cols = .ok S') ↔`
  `noneWaits ∧ fitsAll ∧ plainStretch ∧ coinB` (the Bools the layer step checks, plus the seat's
  `noneWaits`).
* **`decide_of_run`** (replaces the HearPub version): a run of the layer step `lq` makes K4's
  `decide` say yes, with `HearRuns`, under (a)/(b)/(c) premises only.

Which tests K4's own cells can carry: every prover value HEAR tests that this chunk holds is
already a check of the layer step (round shapes via the plan table and `lview`; the coin via
`Draws.NonZero`, `K4LayerStep.coinStep`). The merged point and the shape facts read K3's record,
which K4's cut cells (the chain value) do not hold.
-/

namespace FlashVerify.Lane.Layers.K4

open OnBytes (E isZeroE)
open OnBytes.K.Kc (Tape FlatRound paired)
open OnBytes.Model (Fork)
open OnBytes.Model.Layer (Pub HPlan2 Own)
open OnBytes.Desc.First.K4 (hearFl rounds covers)
open OnBytes.Desc.First.K4.Rt (TapeOf rowsNorms rowsTerms coinB planNumsB k4Takes lookB joinB
  look_of_B join_pay planNums_of_B coin_of_B hear_coin tape_append tape_cons tape_length rounds_eq
  slotsNorms len_one)
open OnBytes.Desc.First.K4.RtPub (hearPB tokensFit tablesAt hear_returns_of_PB)
open VerifiableInference.Desc.First.Shape (heardAll ledSh)

/-! ## 1. The premises, as Bools with their classes -/

/-- **(c) The plan's test**: upstream's `k4PlanB` (`covers`, `planNumsB`, `hearPB`, `joinB` at the
plan's array of reads and tables) and the host's count of the padding keys. Reads the public plan
alone (not the request's tokens, `planB_tokv`). -/
def PlanB (P : Pub) (hp : HPlan2) (g : ℕ) : Bool :=
  covers P && planNumsB P hp g && hearPB P hp g &&
    ((hp.tl.ix.U.getD 2 none).any fun iU3 => (tablesAt P g).any fun r => joinB P hp g iU3 r.1) &&
    (VerifiableInference.Desc.First.Look.laidLayers P == some P.y.fo.pub)

theorem planB_tokv (P : Pub) (t : Array ℕ) (hp : HPlan2) (g : ℕ) :
    PlanB { P with tokv := t } hp g = PlanB P hp g := rfl

/-- `PlanB` from upstream's two plan tests. -/
theorem planB_of (p : OnBytes.Desc.First.K4.Par) (h1 : OnBytes.Desc.First.K4.Rt.k4PlanB p = true)
    (h2 : VerifiableInference.Desc.First.Look.laidLayers p.P = some p.P.y.fo.pub) :
    PlanB p.P p.hp p.g = true := by
  unfold PlanB
  unfold OnBytes.Desc.First.K4.Rt.k4PlanB at h1
  rw [h1, h2]
  simp

/-- The test "internal-g-merged-point" as a Bool on the lookup's record (as upstream's
`AtFull.Shape.mergedB`): where both readings return, every call's point ends as the lookup's own. -/
def mergedB (P : Pub) (fo : OnBytes.Model.Forest.Heard) : Bool :=
  match (OnBytes.Model.lastOf fo.zx P.y.h.la).toOption,
      fo.zk.mapM fun zk => (OnBytes.Model.lastOf zk P.y.h.la).toOption with
  | some Z, some ends => ends.all (· == Z)
  | _, _ => true

/-- **(b) FromK3Look: what K3-C must guarantee of its record `fo` and the ledger `F` it hands on**
(upstream's `lookB`, on shapes and sizes only): `shapeFits` (seven numbers of `fo.shape` are the
layout's), `la ≤ fo.shape.dT`, `la ≤ |fo.zx|`, `lt ≤ |fo.zx|`, every call point has `≥ la`
coordinates, `zkFits` (`|fo.zk| = NC`, call `q`'s point has `zkSize P q` coordinates),
`|fo.shape.calls| = |fo.e| = |P.y.calls|`, `noPub fo.shape = noPub P.y.fo`,
`fo.shape.pub = P.y.fo.pub`, `planeCols fo.shape lmb` returns, and every slot of `fo.cEnd` lies
below `F.next` and is filled in `F`. -/
def FromK3Look (P : Pub) (fo : OnBytes.Model.Forest.Heard) (F : Fork) : Prop :=
  lookB P (heardAll fo) (ledSh F) = true

/-- **(b) FromK3Merged: what K3-C must guarantee of its record's points** ("internal-g-merged-point",
upstream `Hear.lean`, `hearNorms`): with `Z = lastOf fo.zx la` and `ends = fo.zk.map (lastOf · la)`,
`ends.all (· == Z)`, i.e. every call's point ends in the lookup's own last `la` coordinates. -/
def FromK3Merged (P : Pub) (fo : OnBytes.Model.Forest.Heard) : Prop := mergedB P fo = true

theorem merged_all {P : Pub} {fo : OnBytes.Model.Forest.Heard} (hM : FromK3Merged P fo) {Z : Array E}
    {ends : Array (Array E)} (hZ : (OnBytes.Model.lastOf fo.zx P.y.h.la).toOption = some Z)
    (hE : (fo.zk.mapM fun zk => (OnBytes.Model.lastOf zk P.y.h.la).toOption) = some ends) :
    ends.all (· == Z) = true := by
  unfold FromK3Merged mergedB at hM
  rw [hZ, hE] at hM
  exact hM

theorem planB_parts {P : Pub} {hp : HPlan2} {g : ℕ} (h : PlanB P hp g = true) :
    covers P = true ∧ planNumsB P hp g = true ∧ hearPB P hp g = true ∧
      ((hp.tl.ix.U.getD 2 none).any fun iU3 => (tablesAt P g).any fun r => joinB P hp g iU3 r.1) =
        true ∧
      VerifiableInference.Desc.First.Look.laidLayers P = some P.y.fo.pub := by
  unfold PlanB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := h
  exact ⟨p1, p2, p3, p4, p5⟩

/-! ## 2. HEAR returns: the backward direction -/

/-- **HEAR returns, from Bools of known class**: the plan (c), K3's hand-over (b), the ledger's room
and the request's tokens (b), a tape of the table's shape and the coin (a). -/
theorem hear_returns_checked (P : Pub) (hp : HPlan2) (g : ℕ) (fo : OnBytes.Model.Forest.Heard)
    {F : Fork} {k : ℕ} {t : Tape} (hP : PlanB P hp g = true)
    (hR : D6.Ret.Room F (k4Takes P hp g + k)) (hK : FromK3Look P fo F) (hM : FromK3Merged P fo)
    (hTk : tokensFit P g = true) (hT : TapeOf (rounds P hp g) t) (hC : coinB P g t = true) :
    ∃ o G, hearFl P hp g fo F t = some (o, G, []) ∧ D6.Ret.Room G k := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := planB_parts hP
  have hL := look_of_B hK
  obtain ⟨Z, ztF, ends, hH⟩ := hL.hands
  obtain ⟨iU3, tab, laid, n, hu, ht, hret⟩ := hear_returns_of_PB p3 hTk
  rw [hu, ht] at p4
  have hJ : joinB P hp g iU3 tab = true := p4
  obtain ⟨o, G, e, a1, -⟩ := hret fo (F := F) (k := k) (t := t) (Z := Z) (ztF := ztF)
    (ends := ends) p1 hL.fits hR hT (planNums_of_B p2) hH hL.zk hL.planes
    (join_pay p5 hJ hL.calls hL.e hL.noPub hL.pub) (merged_all hM hH.z hH.ends) (coin_of_B hC)
  exact ⟨o, G, e, a1⟩

/-! ## 3. The forward direction: "coin-zero" is not idle -/

/-- K4's table behind HEAR's norms part starts with the terms sumcheck's first round. -/
theorem rowsTerms_cons (P : Pub) (X : List OnBytes.Desc.First.K4.Rd) :
    rowsTerms P ++ X = { name := .pscEpsilon, sent := 2 } :: ((rowsTerms P).tail ++ X) := rfl

theorem slotsNorms_le (P : Pub) (hp : HPlan2) (g : ℕ) : slotsNorms P ≤ k4Takes P hp g := by
  unfold k4Takes
  omega

/-- **Where HEAR returns, "coin-zero" passed** (upstream's `hear_coin`), on a tape of the table's
shape, under the premises that carry HEAR through its norms part. -/
theorem coinB_of_hear (P : Pub) (hp : HPlan2) (g : ℕ) (fo : OnBytes.Model.Forest.Heard)
    {F : Fork} {k : ℕ} {t : Tape} (hP : PlanB P hp g = true)
    (hR : D6.Ret.Room F (k4Takes P hp g + k)) (hK : FromK3Look P fo F) (hM : FromK3Merged P fo)
    (hT : TapeOf (rounds P hp g) t) {o : Own} {G : Fork} {u : Tape}
    (h : hearFl P hp g fo F t = some (o, G, u)) : coinB P g t = true := by
  obtain ⟨-, p2, -, -, -⟩ := planB_parts hP
  have hL := look_of_B hK
  obtain ⟨Z, ztF, ends, hH⟩ := hL.hands
  rw [rounds_eq] at hT
  obtain ⟨t1, r, rfl, h1, h2⟩ := tape_append hT
  rw [rowsTerms_cons] at h2
  obtain ⟨s, dr, t', rfl, hs, hd, -⟩ := tape_cons h2
  obtain ⟨eps, rfl⟩ := len_one hd
  obtain ⟨cl, mu, rfl⟩ : ∃ cl mu, s = [cl, mu] := by
    match s, hs with
    | [cl, mu], _ => exact ⟨cl, mu, rfl⟩
  have hc : coinB P g (t1 ++ ⟨some OnBytes.Model.RoundName.pscEpsilon.name, 0, 0, [cl, mu], [eps]⟩ :: t') =
      !isZeroE eps := by
    unfold coinB
    rw [← tape_length h1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    simp
  rw [hc]
  cases hz : isZeroE eps with
  | false => rfl
  | true =>
    exfalso
    have hR' : D6.Ret.Room F (slotsNorms P + (k4Takes P hp g - slotsNorms P + k)) :=
      hR.mono (by have := slotsNorms_le P hp g; omega)
    have hn := hear_coin P hp g fo (t₂ := t') (cl := cl) (mu := mu) hR' h1 (planNums_of_B p2) hH
      (merged_all hM hH.z hH.ends) hz
    rw [show (⟨some OnBytes.Model.RoundName.pscEpsilon.name, 0, 0, [cl, mu], [eps]⟩ : FlatRound) =
      ⟨some ({ name := .pscEpsilon, sent := 2 } : OnBytes.Desc.First.K4.Rd).name.name,
        ({ name := .pscEpsilon, sent := 2 } : OnBytes.Desc.First.K4.Rd).notZero,
        ({ name := .pscEpsilon, sent := 2 } : OnBytes.Desc.First.K4.Rd).rows, [cl, mu], [eps]⟩
      from rfl] at hn
    rw [hn] at h
    cases h

/-! ## 4. The iff -/

/-- **K4's HEAR, as an iff on Bools.** Under the plan's test (c), K3's two guarantees on its record
(b: `FromK3Look`, `FromK3Merged`), the ledger's room and the request's tokens (b), on a tape of K4's
table's shape (a): HEAR returns with the tape used up **just where "coin-zero" passes**. -/
theorem hear_iff (P : Pub) (hp : HPlan2) (g : ℕ) (fo : OnBytes.Model.Forest.Heard) {F : Fork}
    {k : ℕ} {t : Tape} (hP : PlanB P hp g = true) (hR : D6.Ret.Room F (k4Takes P hp g + k))
    (hK : FromK3Look P fo F) (hM : FromK3Merged P fo) (hTk : tokensFit P g = true)
    (hT : TapeOf (rounds P hp g) t) :
    (∃ o G, hearFl P hp g fo F t = some (o, G, [])) ↔ coinB P g t = true := by
  constructor
  · rintro ⟨o, G, h⟩
    exact coinB_of_hear P hp g fo hP hR hK hM hT h
  · intro hC
    obtain ⟨o, G, e, -⟩ := hear_returns_checked P hp g fo hP hR hK hM hTk hT hC
    exact ⟨o, G, e⟩

/-! ## 5. At the seat: K4's decision -/

/-- **K4's decision at the first chain's seat, as an iff on the Bools the layer step checks.** At a
seat in a layers' link `a` whose lookup returned `fo` (b), under `PlanB` (c), the ledger's room,
`FromK3Look`, `FromK3Merged` and the request's tokens (b): `decide` says yes just where nothing
waits (b: the carried state), the rounds fit K4's table and pass the strict reading, and
"coin-zero" passes (a). -/
theorem decide_iff_checks (p : OnBytes.Desc.First.K4.Par) (S : VerifiableInference.Desc.First.S)
    (rs : List Fmt.RoundView) (cols : List (List (ℕ × List UInt64)))
    {a : VerifiableInference.Desc.First.LayOwn} {fo : OnBytes.Model.Forest.Heard} {k : ℕ}
    (ha : S.here = .lay a) (hfo : a.fo = some fo) (hP : PlanB p.P p.hp p.g = true)
    (hR : D6.Ret.Room a.F (k4Takes p.P p.hp p.g + k)) (hK : FromK3Look p.P fo a.F)
    (hM : FromK3Merged p.P fo) (hTk : tokensFit { p.P with tokv := S.tokv } p.g = true) :
    (∃ S', (OnBytes.Desc.First.K4.blockAtC p).decide S rs cols = .ok S') ↔
      S.noneWaits = true ∧
      OnBytes.Desc.First.K4.fitsAll (rounds p.P p.hp p.g) (OnBytes.Desc.First.K4.entries p.P p.hp p.g)
        rs = true ∧
      OnBytes.Desc.First.Kit.plainStretchWith OnBytes.Desc.First.K4.rowsTabled
        (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true ∧
      coinB p.P p.g (paired rs (OnBytes.Desc.First.K4.entries p.P p.hp p.g)) = true := by
  have hT : ∀ (h1 : OnBytes.Desc.First.K4.fitsAll (rounds p.P p.hp p.g)
      (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true)
      (h2 : OnBytes.Desc.First.Kit.plainStretchWith OnBytes.Desc.First.K4.rowsTabled
        (OnBytes.Desc.First.K4.entries p.P p.hp p.g) rs = true),
      TapeOf (rounds { p.P with tokv := S.tokv } p.hp p.g)
        (paired rs (OnBytes.Desc.First.K4.entries p.P p.hp p.g)) :=
    fun h1 h2 => OnBytes.Desc.First.K4.Rt.tape_of_fits (rounds p.P p.hp p.g) rs h1 h2
  have hP' : PlanB { p.P with tokv := S.tokv } p.hp p.g = true := by rw [planB_tokv]; exact hP
  constructor
  · rintro ⟨S', h⟩
    obtain ⟨hw, h1, h2, a', fo', o, G, ha', hfo', hh, -⟩ := (decideC_iff p S S' rs cols).1 h
    rw [ha] at ha'
    obtain rfl : a = a' := by injection ha'
    rw [hfo] at hfo'
    obtain rfl : fo = fo' := Option.some.inj hfo'
    refine ⟨hw, h1, h2, ?_⟩
    exact coinB_of_hear { p.P with tokv := S.tokv } p.hp p.g fo hP' hR hK hM (hT h1 h2) hh
  · rintro ⟨hw, h1, h2, hC⟩
    obtain ⟨o, G, e, -⟩ := hear_returns_checked { p.P with tokv := S.tokv } p.hp p.g fo hP' hR hK
      hM hTk (hT h1 h2) hC
    exact ⟨laidS S a o G, (decideC_iff p S _ rs cols).2 ⟨hw, h1, h2, a, fo, o, G, ha, hfo, e, rfl⟩⟩

end FlashVerify.Lane.Layers.K4

namespace FlashVerify.Lane.Layers.K4L

open OnBytes (E)
open OnBytes.K.Kc (Tape paired)
open OnBytes.Model (Fork)
open OnBytes.Desc.First.K4 (Rd rounds entryOf Par blockAtC)
open FlashVerify.Lane.Layers.K4 (laidS HearRuns decideC_iff hearFl_runs PlanB FromK3Look
  FromK3Merged hear_returns_checked planB_tokv)

/-! ## 6. The layer step's run makes `decide` say yes, with (a)/(b)/(c) premises only -/

/-- **"coin-zero" as upstream's Bool on the run's tape**: the view at `kc` passed `coinOk`. -/
theorem coinB_views (P : OnBytes.Model.Layer.Pub) (g : ℕ) (ds : List Rd) (vs : List Fmt.RoundView)
    (v : Fmt.RoundView) (hv : vs[kcOf P g]? = some v) (hc : coinOk (kcOf P g) (kcOf P g) v.drawn = true) :
    OnBytes.Desc.First.K4.Rt.coinB P g (paired vs (ds.map entryOf)) = true := by
  unfold OnBytes.Desc.First.K4.Rt.coinB
  rw [paired_get vs _ _ v hv]
  simp only [coinOk, bne_self_eq_false, Bool.false_or] at hc
  simpa [OnBytes.K.Kc.flatOf, List.all_map, Function.comp_def] using hc

/-- **The layer step's run makes K4's decision say yes** (replaces the `HearPub` version). A run of
`lq` over K4's table (coin at `kcOf`) from chain value `rho0` to `rho'`. Premises, by class:
(b) the seat (`hw`, `ha`, `hfo`: nothing waits, a layers' link whose lookup returned `fo`), the
carried ledger's room `hR`, K3's guarantees `hK : FromK3Look`, `hM : FromK3Merged`, the request's
tokens `hTk`; (c) the plan's test `hP : PlanB`; (a) the run itself. Then the run's views `vs`
make `decide` at `blockAtC p` say yes, laying `laidS S a o G` with HEAR's own output; HEAR's seven
sumchecks hold of `o`, and room is left. -/
theorem decide_of_run (p : Par) (S : VerifiableInference.Desc.First.S)
    (cols : List (List (ℕ × List UInt64))) {lab r0 kc : ℕ} (hkc : kc = kcOf p.P p.g)
    {rho0 rho' : ByteArray} (W : ∀ j, (lq lab r0 kc (rounds p.P p.hp p.g)).ω j)
    (hrun : (lq lab r0 kc (rounds p.P p.hp p.g)).runFrom W 0
      (rounds p.P p.hp p.g).length rho0 = some rho')
    {a : VerifiableInference.Desc.First.LayOwn} {fo : OnBytes.Model.Forest.Heard} {k : ℕ}
    (hw : S.noneWaits = true) (ha : S.here = .lay a) (hfo : a.fo = some fo)
    (hP : PlanB p.P p.hp p.g = true)
    (hR : D6.Ret.Room a.F (OnBytes.Desc.First.K4.Rt.k4Takes p.P p.hp p.g + k))
    (hK : FromK3Look p.P fo a.F) (hM : FromK3Merged p.P fo)
    (hTk : OnBytes.Desc.First.K4.RtPub.tokensFit { p.P with tokv := S.tokv } p.g = true) :
    ∃ vs o G, vrun lab r0 kc (rounds p.P p.hp p.g) W 0 (rounds p.P p.hp p.g).length rho0 =
        some (rho', vs) ∧
      (blockAtC p).decide S vs cols = .ok (laidS S a o G) ∧
      HearRuns { p.P with tokv := S.tokv } p.hp p.g o ∧ D6.Ret.Room G k := by
  subst hkc
  rw [run_vrun] at hrun
  obtain ⟨⟨r1, vs⟩, hv, hr1⟩ := Option.map_eq_some_iff.mp hrun
  obtain rfl : r1 = rho' := hr1
  obtain ⟨e2, e3⟩ := vrun_views lab r0 _ _ W _ 0 _ _ vs hv
  have hall : AllGood (rounds p.P p.hp p.g) vs := by
    refine ⟨e2, fun i hi => ?_⟩
    obtain ⟨d, v, h1, h2, h3⟩ := e3 i hi
    exact ⟨d, v, by simpa using h1, h2, h3.1⟩
  have hT := tapeOf_views _ _ hall
  have hlt : kcOf p.P p.g < (rounds p.P p.hp p.g).length := by
    show (OnBytes.Desc.First.K4.Rt.rowsNorms p.P p.g).length < _
    rw [OnBytes.Desc.First.K4.Rt.rounds_eq, List.length_append,
      FlashVerify.Lane.Layers.K4.rowsTerms_cons, List.length_cons]
    omega
  obtain ⟨d, v, -, h2, h3⟩ := e3 (kcOf p.P p.g) hlt
  have hC := coinB_views p.P p.g (rounds p.P p.hp p.g) vs v (by simpa using h2) (by simpa using h3.2)
  obtain ⟨o, G, hh, hRm⟩ := hear_returns_checked { p.P with tokv := S.tokv } p.hp p.g fo
    (by rw [planB_tokv]; exact hP) hR hK hM hTk (by rw [rounds_tokv]; exact hT) hC
  exact ⟨vs, o, G, hv, (decideC_iff p S _ vs cols).2 ⟨hw, fitsAll_views _ _ hall,
    plain_views _ _ hall, a, fo, o, G, ha, hfo, hh, rfl⟩, (hearFl_runs hh).2, hRm⟩

end FlashVerify.Lane.Layers.K4L
