import FlashVerify.Lane.Lookup.K3Place
import Johnson.Desc.First.K4.Returns.AtChainPays
import Johnson.Desc.Part.MaskedSumKeeps
import Johnson.Desc.First.ProdV.LevelSound
import Johnson.Desc.First.ProdV.Facts

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- As in K3Place: `Cb.instNonemptyPGD` loops on `Nonempty` goals; nothing here needs it. -/
attribute [-instance] Cb.instNonemptyPGD

/-!
# Lane Lookup, K3-C → K4: what K3's exit guarantees for K4's HEAR

K4's HEAR (`Lane/Layers/K4HearIff.lean`, lane/layers febdbf3) takes two class-(b) premises on the
lookup's record `fo` and the ledger `F` at K4's seat: `FromK3Look P fo F` (upstream's guard
`lookB` on the record's shape and the ledger) and `FromK3Merged P fo` (the test
"internal-g-merged-point"). Here they are proved from **our** lane lemmas on K3's hearing
(`K3Place.hearVia_iff`/`Course`, `K3Bridge.mkHeard`, `K3Keys`) and upstream's general (not honest-run)
laws on the ledger (`MaskedSum.hear_keeps`/`row_keeps`/`whole_keeps`, `ProdV.level_facts`,
`ProdV.onFilled_stepDown`, `PscRun.Later`). No `P5J.AtMgA`, no `Honest/K4/Law/*`.

* `mergedB`, `FromK3Look`, `FromK3Merged`: Layers' definitions (K4HearIff.lean, febdbf3), bodies
  copied; the integrator replaces them by Layers' names with `rfl`.
* **`merged_mkHeard`**, **`merged_hearVia`**: every record `toHeard` lays (`mkHeard`) passes
  `mergedB`, at any `P`: each call point is `… ++ zx`, so its last `la` coordinates are `zx`'s.
* **`look_mkHeard`**: on a record `mkHeard h g point form` with `point.size = h.v`,
  `lookB P (heardAll ·) L = (lookSh P h && cEndB (affSh form) L)`: the shape part is `lookSh P h`,
  a Bool on the plan `P` and the place's shape `h` alone (class c); the ledger part is the end
  form's slots, below `L.next` and filled.
* **`course_cEnd`**: on K3's course (`Course (faceOf h)`, with `0 < h.v`), the key's point has
  `h.v` coordinates and the key's end form names only slots that are filled and below `next` in
  the ledger the course leaves.
* **`look_hearVia`**, **`forK4_hearVia`**: at a `hearVia` return `(fo, G)` of a place with shape `h`,
  `0 < h.v` and `lookSh P h`: `FromK3Look P fo G ∧ FromK3Merged P fo`.
* **`look_later`**: `FromK3Look` passes to any later ledger (`PscRun.Later`), so it holds at K4's
  seat if the blocks between keep the ledger later (upstream's `LedgerKeeps` law).
* **`K3Exit`**, **`forK4_of_exit`**: the exit relation K3-C must hand on (the seat's record is a
  `hearVia` return, its ledger later than that return's), and K4's two premises from it.
* Census: **`vPos_8`** (`decide`, as `K3Place.placeOk_8`), **`forK4_census`**: at each of the 50
  proof-file K3 places, `FromK3Merged` always and `FromK3Look` under `lookSh P h`.
* **`decideVia_ok`**: the K3 block's decide (`decideVia`) lays exactly a `hearVia` return.

Open (class c): `lookSh P h₀ = true` at the stored plan `P` and K4's place's shape `h₀`
(see docs/lane-notes/K3-C.md, "For K4").
-/

namespace FlashVerify.Lane.Lookup.K3ForK4

open OnBytes (E zeroE oneE)
open OnBytes.Model (Aff Fork lastOf cutLast)
open OnBytes.Model.Layer (Pub)
open OnBytes.Model.Forest (Shape Heard)
open OnBytes.PscRun (Later Filled)
open OnBytes.Desc.First.K4.Rt (lookB shapeB zkB)
open VerifiableInference.Desc.First.Shape (HeardAll heardAll ledSh LedSh affSh AffSh)
open VerifiableInference.Desc.K3 (Hr HeardV Face faceOf toHeardG keysV drawsV openV sumV)
open VerifiableInference.Desc.K3.Law (hearVia)
open VerifiableInference.Desc.First.ProdV (level turn run stepDown LevelOut Carried OnFilled)

/-! ## 1. Layers' two premises, restated (bodies copied from lane/layers febdbf3) -/

/-- Layers' `K4.mergedB` (FlashVerify/Lane/Layers/K4HearIff.lean, febdbf3), body copied: the test
"internal-g-merged-point" as a Bool on the lookup's record. -/
def mergedB (P : Pub) (fo : OnBytes.Model.Forest.Heard) : Bool :=
  match (OnBytes.Model.lastOf fo.zx P.y.h.la).toOption,
      fo.zk.mapM fun zk => (OnBytes.Model.lastOf zk P.y.h.la).toOption with
  | some Z, some ends => ends.all (· == Z)
  | _, _ => true

/-- Layers' `K4.FromK3Look` (K4HearIff.lean, febdbf3), body copied: upstream's `lookB` at the
record and the ledger. -/
def FromK3Look (P : Pub) (fo : OnBytes.Model.Forest.Heard) (F : Fork) : Prop :=
  lookB P (heardAll fo) (ledSh F) = true

/-- Layers' `K4.FromK3Merged` (K4HearIff.lean, febdbf3), body copied. -/
def FromK3Merged (P : Pub) (fo : OnBytes.Model.Forest.Heard) : Prop := mergedB P fo = true

/-! ## 2. The merged point: every record `toHeard` lays passes -/

theorem lastOf_error (z : Array E) (k : ℕ) (hk : z.size < k) : (lastOf z k).toOption = none := by
  unfold lastOf cutLast
  rw [if_pos hk]
  rfl

theorem lastOf_ok (z : Array E) (k : ℕ) (hk : k ≤ z.size) :
    (lastOf z k).toOption = some (z.extract (z.size - k) z.size) := by
  unfold lastOf cutLast
  rw [if_neg (by omega)]
  rfl

theorem extract_append_last (A z : Array E) (k : ℕ) (hk : k ≤ z.size) :
    (A ++ z).extract ((A ++ z).size - k) (A ++ z).size = z.extract (z.size - k) z.size := by
  apply Array.ext'
  rw [Array.toList_extract, Array.toList_extract, Array.toList_append, Array.size_append,
    List.extract_eq_take_drop, List.extract_eq_take_drop]
  have hA : A.toList.length = A.size := Array.length_toList
  have e : A.size + z.size - k = A.toList.length + (z.size - k) := by omega
  rw [e, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left]
  congr 1
  omega

theorem lastOf_append (A z : Array E) (k : ℕ) (hk : k ≤ z.size) :
    (lastOf (A ++ z) k).toOption = (lastOf z k).toOption := by
  rw [lastOf_ok _ _ (by rw [Array.size_append]; omega), lastOf_ok _ _ hk,
    extract_append_last A z k hk]

theorem mapM_const {α β : Type} (f : α → Option β) (b : β) :
    ∀ (l : List α), (∀ x ∈ l, f x = some b) → l.mapM f = some (l.map fun _ => b)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x List.mem_cons_self,
      mapM_const f b l fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- **The merged point, from the laying**: where `zx` has `la` coordinates, every call point
`… ++ zx` ends in `zx`'s last `la`; otherwise `mergedB` does not test. At any `P`. -/
theorem merged_of_append (P : Pub) (fo : Heard)
    (hzk : ∀ zk ∈ fo.zk.toList, ∃ A, zk = A ++ fo.zx) : FromK3Merged P fo := by
  unfold FromK3Merged mergedB
  by_cases hk : P.y.h.la ≤ fo.zx.size
  · have hZ := lastOf_ok fo.zx P.y.h.la hk
    have hE : (fo.zk.mapM fun zk => (lastOf zk P.y.h.la).toOption) =
        some ((fo.zk.toList.map fun _ => fo.zx.extract (fo.zx.size - P.y.h.la) fo.zx.size).toArray) := by
      rw [Array.mapM_eq_mapM_toList,
        mapM_const _ (fo.zx.extract (fo.zx.size - P.y.h.la) fo.zx.size) fo.zk.toList (fun zk hzk' => by
          obtain ⟨A, rfl⟩ := hzk zk hzk'
          rw [lastOf_append A fo.zx _ hk, hZ])]
      rfl
    rw [hZ, hE]
    dsimp only
    rw [Array.all_eq_true]
    intro i hi
    simp
  · rw [lastOf_error fo.zx P.y.h.la (by omega)]

/-- **Every record `toHeard` lays passes `mergedB`**, at any plan `P`. -/
theorem merged_mkHeard (P : Pub) (h : Shape) (g : VerifiableInference.Desc.K3.HeardG)
    (point : Array E) (form : Aff) : FromK3Merged P (K3Bridge.mkHeard h g point form) := by
  apply merged_of_append
  intro zk hzk
  have hzk' : zk ∈ ((Array.range h.NC).map fun c =>
      (point.extract h.dT point.size).extract (h.rK - h.iota.getD c 0)
        (point.extract h.dT point.size).size ++ point.extract 0 h.dT).toList := hzk
  rw [Array.toList_map] at hzk'
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hzk'
  exact ⟨_, rfl⟩

/-- **At every `hearVia` return** (a proof-file K3 place), the record passes `mergedB`. -/
theorem merged_hearVia (P : Pub) {p : VerifiableInference.Desc.First.Look.P} {F G : Fork}
    {rs : List Fmt.RoundView} {H : Heard} (hv : hearVia p F rs = some (H, G)) :
    FromK3Merged P H := by
  obtain ⟨h, -, -, -, g, -, point, form, -, -, rfl⟩ := (K3Place.hearVia_iff p F rs H G).1 hv
  exact merged_mkHeard P h _ point form

/-! ## 3. The guard `lookB` at a laid record: a shape part and a ledger part -/

/-- The sizes of the call points of a record of shape `h` whose key point has `h.v` coordinates. -/
def zkSizes (h : Shape) : List ℕ :=
  (List.range h.NC).map fun c => (h.rK - (h.rK - h.iota.getD c 0)) + h.dT

/-- **The shape part of `lookB`** at a record laid at shape `h` (class c: the plan and the place's
shape alone): `lookB`'s first eleven tests with the record's sizes put in (`|zx| = dT`,
`|zk[c]| = zkSizes h`, `|e| = NC`). -/
def lookSh (P : Pub) (h : Shape) : Bool :=
  shapeB P h && decide (P.y.h.la ≤ h.dT) && decide (P.y.h.la ≤ h.dT) &&
    decide (P.y.h.lt ≤ h.dT) && (zkSizes h).all (fun n => decide (P.y.h.la ≤ n)) &&
    zkB P (zkSizes h) &&
    h.calls.size == P.y.calls.size && h.NC == P.y.calls.size &&
    OnBytes.Model.Forest.noPub h == OnBytes.Model.Forest.noPub P.y.fo && h.pub == P.y.fo.pub &&
    (OnBytes.Model.Forest.planeCols h P.y.h.lmb).toBool

/-- **The ledger part of `lookB`**: every slot of the end form lies below the next slot and is
filled. -/
def cEndB (c : AffSh) (L : LedSh) : Bool :=
  c.slots.all fun j => decide (j < L.next) && L.got.getD j false

/-- `lookB`'s first eleven tests, at any record. -/
def lookPart (P : Pub) (x : HeardAll) : Bool :=
  shapeB P x.shape && decide (P.y.h.la ≤ x.shape.dT) && decide (P.y.h.la ≤ x.zx) &&
    decide (P.y.h.lt ≤ x.zx) && x.zk.all (fun n => decide (P.y.h.la ≤ n)) && zkB P x.zk &&
    x.shape.calls.size == P.y.calls.size && x.e == P.y.calls.size &&
    OnBytes.Model.Forest.noPub x.shape == OnBytes.Model.Forest.noPub P.y.fo &&
    x.shape.pub == P.y.fo.pub && (OnBytes.Model.Forest.planeCols x.shape P.y.h.lmb).toBool

theorem lookB_split (P : Pub) (x : HeardAll) (L : LedSh) :
    lookB P x L = (lookPart P x && cEndB x.cEnd L) := rfl

theorem lookPart_eq (P : Pub) (x : HeardAll) (h : Shape) (h1 : x.shape = h) (h2 : x.zx = h.dT)
    (h3 : x.zk = zkSizes h) (h4 : x.e = h.NC) : lookPart P x = lookSh P h := by
  unfold lookPart lookSh
  rw [h1, h2, h3, h4]

/-- **`lookB` at a laid record** whose key point has `h.v` coordinates: the shape part and the
ledger part. -/
theorem look_mkHeard (P : Pub) (h : Shape) (g : VerifiableInference.Desc.K3.HeardG)
    (point : Array E) (form : Aff) (hp : point.size = h.v) (L : LedSh) :
    lookB P (heardAll (K3Bridge.mkHeard h g point form)) L = (lookSh P h && cEndB (affSh form) L) := by
  have hzx : (heardAll (K3Bridge.mkHeard h g point form)).zx = h.dT := by
    show (point.extract 0 h.dT).size = h.dT
    rw [Array.size_extract, hp]
    unfold OnBytes.Model.Forest.Shape.v
    omega
  have hzk : (heardAll (K3Bridge.mkHeard h g point form)).zk = zkSizes h := by
    show (((Array.range h.NC).map fun c =>
        (point.extract h.dT point.size).extract (h.rK - h.iota.getD c 0)
          (point.extract h.dT point.size).size ++ point.extract 0 h.dT).toList.map (·.size)) =
      zkSizes h
    unfold zkSizes
    rw [Array.toList_map, Array.toList_range, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp, Array.size_append, Array.size_extract, hp]
    unfold OnBytes.Model.Forest.Shape.v
    omega
  have he : (heardAll (K3Bridge.mkHeard h g point form)).e = h.NC := by
    show ((Array.range h.NC).map _).size = h.NC
    simp
  have e : lookPart P (heardAll (K3Bridge.mkHeard h g point form)) = lookSh P h :=
    lookPart_eq P _ h rfl hzx hzk he
  rw [lookB_split]
  exact congrArg (· && cEndB (affSh form) L) e

/-! ## 4. The ledger: the key's end form is shown in the ledger K3's course leaves -/

theorem hide_next {F G : Fork} {j : ℕ} {y f : E} (h : F.hide j y f = some G) : G.next = F.next := by
  unfold OnBytes.Model.Fork.hide at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · simp at h

theorem hideSteps_next (factor : E) : ∀ (l : List E) (first : ℕ) (F : Fork) (x : ℕ × Fork),
    l.foldlM (OnBytes.Model.Fork.hideStep factor) (first, F) = some x → x.2.next = F.next
  | [], first, F, x, h => by
    have hx : (first, F) = x := by simpa using h
    subst hx
    rfl
  | y :: l, first, F, x, h => by
    rw [List.foldlM_cons] at h
    cases hq : OnBytes.Model.Fork.hideStep factor (first, F) y with
    | none => simp [hq] at h
    | some s =>
      rw [hq] at h
      have h2 : l.foldlM (OnBytes.Model.Fork.hideStep factor) s = some x := by simpa using h
      simp only [OnBytes.Model.Fork.hideStep] at hq
      cases hh : F.hide first y factor with
      | none => simp [hh] at hq
      | some H =>
        rw [hh] at hq
        obtain rfl : (first + 1, H) = s := by simpa using hq
        rw [hideSteps_next factor l _ _ _ h2]
        exact hide_next hh

theorem hideRun_next {F G : Fork} {first : ℕ} {v : Array E} {factor : E}
    (h : F.hideRun first v factor = some G) : G.next = F.next := by
  unfold OnBytes.Model.Fork.hideRun at h
  split at h
  · rename_i x hx
    obtain rfl := Option.some.inj h
    rw [← Array.foldlM_toList] at hx
    exact hideSteps_next factor _ _ _ _ hx
  · simp at h

theorem filled_of_shown {F : Fork} {j : ℕ} {a : E} (h : F.shown j = some a) : Filled F j := by
  unfold OnBytes.Model.Fork.shown at h
  split at h
  · rename_i hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  · simp at h

/-- **A level's two end slots are filled and below `next`** in the ledger behind it (no premise on
the ledger's sizes). -/
theorem level_shown {m : ℕ} {z : Array E} {order : List ℕ} {C : Aff} {F G : Fork}
    {rs rest : List Fmt.RoundView} {o : LevelOut} (h : level m z order C F rs = some (o, G, rest)) :
    (Filled G o.sL ∧ o.sL < G.next) ∧ (Filled G o.sR ∧ o.sR < G.next) := by
  obtain ⟨hd, G1, a, b, line, s, hh, ha, hb, hrow, -, -, -, hsL, hsR⟩ :=
    VerifiableInference.Desc.First.ProdV.level_facts h
  obtain ⟨-, T, R, -, hR, hrec, hfill⟩ := VerifiableInference.Desc.Part.MaskedSum.hear_spec hh
  obtain ⟨_, _, _, _, _, _, _, _, hsv⟩ := VerifiableInference.Desc.Part.MaskedSum.readAll_spec
    (lead := 0) (vs := VerifiableInference.Desc.First.ProdV.levelVars m z order)
    (e := VerifiableInference.Desc.First.ProdV.levelEnds) hR
  have hvals : R.values.length = 2 := hsv.2.1
  have e2 : hd.sEnd = F.next + VerifiableInference.Desc.Part.MaskedSum.ownSlots
      (VerifiableInference.Desc.First.ProdV.levelCall m z order).all := by rw [hrec]
  have hn1 : G1.next = hd.sEnd + 2 := by
    rw [hideRun_next hfill, e2, ← hvals]
  have hl := VerifiableInference.Desc.Part.MaskedSum.row_keeps hrow
  have hn := hl.next
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hsL]; exact (hl.keep _ (filled_of_shown ha)).1
  · rw [hsL]; omega
  · rw [hsR]; exact (hl.keep _ (filled_of_shown hb)).1
  · rw [hsR]; omega

theorem level_keeps {m : ℕ} {z : Array E} {order : List ℕ} {C : Aff} {F G : Fork}
    {rs rest : List Fmt.RoundView} {o : LevelOut} (h : level m z order C F rs = some (o, G, rest)) :
    Later F G := by
  obtain ⟨hd, G1, a, b, line, s, hh, -, -, hrow, -⟩ :=
    VerifiableInference.Desc.First.ProdV.level_facts h
  exact (VerifiableInference.Desc.Part.MaskedSum.hear_keeps hh).trans
    (VerifiableInference.Desc.Part.MaskedSum.row_keeps hrow)

theorem run_keeps (m0 : ℕ) (orders : ℕ → List ℕ) : ∀ (n : ℕ) (s s' : Carried) (F G : Fork)
    (rs rest : List Fmt.RoundView), run m0 n orders s F rs = some (s', G, rest) → Later F G
  | 0, s, s', F, G, rs, rest, h => by
    rw [VerifiableInference.Desc.First.ProdV.run_zero] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]
    exact Later.refl F
  | n + 1, s, s', F, G, rs, rest, h => by
    obtain ⟨s1, F1, r1, h1, h2⟩ := VerifiableInference.Desc.First.ProdV.run_succ_spec h
    obtain ⟨o, hl, -⟩ := VerifiableInference.Desc.First.ProdV.turn_spec h2
    exact (run_keeps m0 orders n s s1 F F1 rs r1 h1).trans (level_keeps hl)

/-- **A run of at least one level ends at a form on two filled slots below `next`.** -/
theorem run_form {m0 n : ℕ} {orders : ℕ → List ℕ} {s s' : Carried} {F G : Fork}
    {rs rest : List Fmt.RoundView} (h : run m0 (n + 1) orders s F rs = some (s', G, rest)) :
    OnFilled G s'.form := by
  obtain ⟨s1, F1, r1, -, h2⟩ := VerifiableInference.Desc.First.ProdV.run_succ_spec h
  obtain ⟨o, hl, rfl⟩ := VerifiableInference.Desc.First.ProdV.turn_spec h2
  obtain ⟨hL, hR⟩ := level_shown hl
  exact VerifiableInference.Desc.First.ProdV.onFilled_stepDown hL hR

theorem openV_keeps {C : Aff} {vs : List VerifiableInference.Desc.Part.MaskedSum.Var} {F G : Fork}
    {rs rest : List Fmt.RoundView} {x : VerifiableInference.Desc.Part.MaskedSum.Heard}
    (h : openV C vs F rs = some (x, G, rest)) : Later F G := by
  unfold openV at h
  split at h
  · simp at h
  · obtain ⟨⟨h1, G1⟩, hy, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    rw [← he.2.1]
    exact VerifiableInference.Desc.Part.MaskedSum.hear_keeps hy

theorem sumV_keeps {C : Aff} {k : VerifiableInference.Desc.Part.MaskedSum.Call}
    {endTerm : List E → List E → E} {F G : Fork} {rs rest : List Fmt.RoundView}
    {x : VerifiableInference.Desc.Part.MaskedSum.Heard × Aff}
    (h : sumV C k endTerm F rs = some (x, G, rest)) : Later F G := by
  unfold sumV at h
  split at h
  · simp at h
  · split at h
    · rename_i hd row G' hw
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2.1]
        exact VerifiableInference.Desc.Part.MaskedSum.whole_keeps hw
    · simp at h

theorem onFilled_later {F G : Fork} {a : Aff} (h : Later F G) (ha : OnFilled F a) : OnFilled G a :=
  VerifiableInference.Desc.First.ProdV.OnFilled.later h ha

/-- **K3's course: the key point has `h.v` coordinates, and the key's end form is shown in the
ledger the course leaves** (its two slots filled and below `next`). -/
theorem course_cEnd {h : Shape} (hv0 : 0 < h.v) {F G : Fork} {rs : List Fmt.RoundView} {g : HeardV}
    (hc : K3Place.Course (faceOf h) F rs g G []) {point : Array E} {form : Aff}
    (hk : g.keys = [(point, form)]) : point.size = h.v ∧ OnFilled G form := by
  obtain ⟨theta, F4, rs4, -, alpha, F5, rs5, -, tie, F6, rs6, -, pr, F7, rs7, -, rho, F8, rs8, -,
    ks, F9, rs9, hks, -, table, F10, rs10, htab, -, leaves, F11, rs11, hop, r5, F12, rs12, hdr,
    bits, F13, rs13, hsum, -, -, hg, hG, -⟩ := hc
  have hz : (faceOf h).parts.zipIdx = [(h.v, 0)] := rfl
  rw [hz] at hks
  have hkeys : g.keys = ks.2 := by rw [← hg]
  have hK := (K3Keys.keysV_iff (faceOf h) [(h.v, 0)] pr.2 pr.1 F8 rs8 ks F9 rs9).1 hks
  generalize pr.2 = Cs0 at hK
  generalize pr.1 = rows0 at hK
  cases hK with
  | nilR _ _ _ _ _ =>
    rw [hkeys] at hk
    simp at hk
  | cons x xs C Cs rows F' rs' k G' rs'' y H' rest hrun hK2 =>
    cases hK2 with
    | nilL _ _ _ _ =>
      rw [hkeys] at hk
      have hk2 := Prod.mk.inj (List.cons.inj hk).1
      obtain ⟨rfl, rfl⟩ := hk2
      obtain ⟨v', hv'⟩ : ∃ v', h.v = v' + 1 := ⟨h.v - 1, by omega⟩
      rw [hv'] at hrun
      have hrf := run_form hrun
      refine ⟨?_, ?_⟩
      · rw [hv']
        exact K3Keys.keys_point_size (faceOf h) v' 0 _ _ _ _ _ hrun
      have l1 := run_keeps _ _ _ _ _ _ _ _ _ htab
      have l2 := openV_keeps hop
      have e3 := ((K3Parts.drawsV_eq _ _ _ _ _ _).1 hdr)
      obtain ⟨_, _, _, -, -, -, -, hF12⟩ := e3
      have l4 := sumV_keeps hsum
      rw [← hG]
      refine onFilled_later l4 ?_
      rw [hF12]
      exact onFilled_later l2 (onFilled_later l1 hrf)

/-! ## 5. K4's two premises at a `hearVia` return -/

theorem filled_got {F : Fork} {j : ℕ} (h : Filled F j) : (ledSh F).got.getD j false = true := by
  show F.gotF.toList.getD j false = true
  rw [← VerifiableInference.Desc.First.ProdV.getD_toList]
  exact h

theorem got_filled {F : Fork} {j : ℕ} (h : (ledSh F).got.getD j false = true) : Filled F j := by
  show F.gotF.getD j false = true
  rw [VerifiableInference.Desc.First.ProdV.getD_toList]
  exact h

theorem cEndB_of_onFilled {F : Fork} {a : Aff} (h : OnFilled F a) : cEndB (affSh a) (ledSh F) = true := by
  unfold cEndB
  rw [List.all_eq_true]
  intro j hj
  have hj' : j ∈ a.slots.toList.map (·.1) := hj
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj'
  obtain ⟨hf, hlt⟩ := h x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hlt, filled_got hf⟩

theorem cEndB_later {F G : Fork} {c : AffSh} (hl : Later F G) (h : cEndB c (ledSh F) = true) :
    cEndB c (ledSh G) = true := by
  unfold cEndB at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro j hj
  have := h j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  have e1 : (ledSh F).next = F.next := rfl
  have e2 : (ledSh G).next = G.next := rfl
  rw [e1] at this
  rw [e2]
  exact ⟨Nat.lt_of_lt_of_le this.1 hl.next, filled_got (hl.keep j (got_filled this.2)).1⟩

/-- **`FromK3Look` at a `hearVia` return**: the place's shape `h` has `0 < h.v`, and the plan
passes `lookSh P h`. The ledger is the one `hearVia` hands back. -/
theorem look_hearVia (P : Pub) {p : VerifiableInference.Desc.First.Look.P} {h : Shape}
    (hs : p.shape = some h) (hv0 : 0 < h.v) (hP : lookSh P h = true) {F G : Fork}
    {rs : List Fmt.RoundView} {H : Heard} (hv : hearVia p F rs = some (H, G)) :
    FromK3Look P H G := by
  obtain ⟨h', hs', -, -, g, hc, point, form, hk, -, rfl⟩ := (K3Place.hearVia_iff p F rs H G).1 hv
  have hh : h' = h := Option.some.inj (hs'.symm.trans hs)
  subst hh
  obtain ⟨hp, hO⟩ := course_cEnd hv0 hc hk
  unfold FromK3Look
  simp only [look_mkHeard P _ _ point form hp, hP, cEndB_of_onFilled hO, Bool.and_self]

/-- **K4's two premises at a `hearVia` return.** -/
theorem forK4_hearVia (P : Pub) {p : VerifiableInference.Desc.First.Look.P} {h : Shape}
    (hs : p.shape = some h) (hv0 : 0 < h.v) (hP : lookSh P h = true) {F G : Fork}
    {rs : List Fmt.RoundView} {H : Heard} (hv : hearVia p F rs = some (H, G)) :
    FromK3Look P H G ∧ FromK3Merged P H :=
  ⟨look_hearVia P hs hv0 hP hv, merged_hearVia P hv⟩

/-- **`FromK3Look` passes to any later ledger.** -/
theorem look_later {P : Pub} {fo : Heard} {F G : Fork} (hl : Later F G) (h : FromK3Look P fo F) :
    FromK3Look P fo G := by
  unfold FromK3Look at h ⊢
  rw [lookB_split] at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, cEndB_later hl h.2⟩

/-! ## 6. The exit relation K3-C hands to K4 -/

/-- **What K3-C must hand on** (spec level): the record `fo` at the seat is what `hearVia` laid at
the place `p` from some ledger and rounds, and the seat's ledger `F` is later than the one
`hearVia` handed back. -/
def K3Exit (p : VerifiableInference.Desc.First.Look.P) (fo : Heard) (F : Fork) : Prop :=
  ∃ (F0 G : Fork) (rs : List Fmt.RoundView), hearVia p F0 rs = some (fo, G) ∧ Later G F

/-- **K4's entry premises from K3-C's exit relation.** -/
theorem forK4_of_exit (P : Pub) {p : VerifiableInference.Desc.First.Look.P} {h : Shape}
    (hs : p.shape = some h) (hv0 : 0 < h.v) (hP : lookSh P h = true) {fo : Heard} {F : Fork}
    (hx : K3Exit p fo F) : FromK3Look P fo F ∧ FromK3Merged P fo := by
  obtain ⟨F0, G, rs, hv, hl⟩ := hx
  obtain ⟨h1, h2⟩ := forK4_hearVia P hs hv0 hP hv
  exact ⟨look_later hl h1, h2⟩

/-! ## 7. The 50 census places -/

open Johnson.AtFull.Lots.K3 (coreW sortOf)

/-- The census test this file adds: the key point has at least one coordinate. -/
def vPos (s : ℕ) (d : Bool) : Bool :=
  match (coreW s d).shape with
  | some h => decide (0 < h.v)
  | none => false

theorem vPos_8 : ∀ s, s < 4 → ∀ d, vPos s d = true := by decide +kernel

/-- **At each of the 50 census K3 places**: the shape exists; at every `hearVia` return the record
passes `mergedB` (any `P`), and passes `lookB` with `hearVia`'s ledger (and any later one) where
the plan passes `lookSh P h`. -/
theorem forK4_census (i : ℕ) (d : Bool) (P : Pub) :
    ∃ h, (coreW (sortOf i) d).shape = some h ∧ 0 < h.v ∧
      ∀ {fo : Heard} {F : Fork}, K3Exit (coreW (sortOf i) d) fo F →
        FromK3Merged P fo ∧ (lookSh P h = true → FromK3Look P fo F) := by
  have hk := vPos_8 (sortOf i) (K3Place.sortOf_lt i) d
  unfold vPos at hk
  split at hk
  · rename_i h hs
    have hv0 : 0 < h.v := of_decide_eq_true hk
    refine ⟨h, hs, hv0, fun {fo F} hx => ⟨?_, fun hP => (forK4_of_exit P hs hv0 hP hx).1⟩⟩
    obtain ⟨F0, G, rs, hv, -⟩ := hx
    exact merged_hearVia P hv
  · cases hk

/-! ## 8. The K3 block's decide lays a `hearVia` return -/

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem named_ok {α : Type} {n : String} {o : Option α} {a : α}
    (h : VerifiableInference.Desc.named n o = .ok a) : o = some a := by
  cases o with
  | none => simp [VerifiableInference.Desc.named] at h
  | some y =>
    simp only [VerifiableInference.Desc.named, Except.ok.injEq] at h
    rw [h]

/-- **`decideVia` (the K3 block's decide at a proof-file link) lays exactly a `hearVia` return**,
from the seat's ledger. -/
theorem decideVia_ok {S Cl : Type} (seat : VerifiableInference.Desc.K3.Seat S Cl)
    (p : VerifiableInference.Desc.First.Look.P) (s s' : S) (rs : List Fmt.RoundView)
    (h : VerifiableInference.Desc.K3.Law.decideVia seat p s rs = .ok s') :
    ∃ (F G : Fork) (fo : Heard), seat.fork s = some F ∧ hearVia p F rs = some (fo, G) ∧
      s' = seat.put s fo G := by
  unfold VerifiableInference.Desc.K3.Law.decideVia at h
  obtain ⟨F, hF, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨x, hx, h⟩ := bind_ok h
  exact ⟨F, x.2, x.1, named_ok hF, named_ok hx, (Except.ok.inj h).symm⟩

end FlashVerify.Lane.Lookup.K3ForK4
