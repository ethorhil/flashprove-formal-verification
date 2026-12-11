import FlashVerify.Compose.Laws
import FlashVerify.Lane.Lookup.K8Claims
import FlashVerify.Lane.Lookup.K9LinkTests
import Johnson.Desc.First.K4.RunsAtS
import Johnson.Desc.First.K4.AtC
import Johnson.Desc.First.K8.Whole
import Johnson.Desc.First.TailClaims.K8SitsMeet

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `Link.runBehind` at a layers or an attention link (links 0..23), composed from the proved pieces

`Link.runBehind L s = match L.tests s with | .ok _ => afterIn L.hear L.orderAfter s | …`.
`FlashVerify.Compose.runBehind_of` splits that into the tests and the runs behind the batching.

* The tests are `K9LinkTests.tests_ok_layers` / `tests_ok_attention` (hypotheses of this file; see the
  docstrings of the two theorems below for how they are taken).
* The runs behind the batching are upstream's constant `orderAfterOf`:
  layers `[(4,"K8.lsTail"), (2,"free-slot"), (4,"K8.tests")]`, attention `[(4,"K8.lsTail"), (4,"K8.tests")]`.
  `K8Claims.lsTail_run` / `tests_run` give the two K8 runs at the part; `First.K8.whole`'s `after` lifts them
  to the record (`k8PartP.set`); `afterIn` is folded step by step.

VALUE LEVEL ON RECORD FIELDS: nothing here mentions a cell layout.

**What the middle step really is.** `K4.freeSlot` is `pure s` at K4's part, but the block in the chain
is `blockAtS`, i.e. `liftPart part? setPart`, and `setPart` writes `rowsOwed := x.2.1` where
`part?` read `if s.noneWaits then none else s.rowsOwed`. So at the record the step is the identity
EXCEPT that `rowsOwed = some 0` comes back as `none` (upstream `K4.Wrote`, `freeSlotAtS`). The theorem
does not assume identity: it composes the step as it is (`freeStep`).
-/

namespace FlashVerify.Lane.Lookup.K9RunBehind

open VerifiableInference.Desc
open VerifiableInference.Desc.First (S LayOwn)
open VerifiableInference.Desc.First.TailClaims
open FlashVerify.Compose
open FlashVerify.Lane.Lookup.K8Claims (layTail)
open OnBytes OnBytes.Model
open OnBytes.Slice (readV)

/-- The record after K4's `free-slot` step: as it was, with the debt of rows read once through the
lens (`some 0` comes back as `none`). -/
def freeStep (s : S) : S :=
  { s with rowsOwed := if s.noneWaits then none else s.rowsOwed }

/-- One run behind the batching, as `afterIn` writes it: a named run found in the block that does it. -/
theorem afterF_step {bs : List (Block S Claim)} {x y : S} {b : ℕ} {nm : String}
    {run : S → Except String S}
    (hb : ((bs[b]?).bind fun blk => blk.after.lookup nm) = some run) (hr : run x = .ok y) :
    afterF bs (.ok x) (b, nm) = .ok y := by
  unfold afterF
  simp only [Except.bind, named, hb, hr]

/-- The record after the K8 `K8.lsTail` run at a record whose K8 part is `p`. -/
theorem lsTail_at {pw : First.K8.ParW} {run : S → Except String S}
    (h : ("K8.lsTail", run) ∈ (First.K8.whole pw).after) {s : S} {p : K8Part}
    (hp : k8PartP.get? s = some p) : run s = .ok (k8PartP.set s (layTail p)) := by
  rw [Law.sits_lsTail pw run h]
  exact ⟨p, hp, rfl⟩

/-- A name found in a list of named runs is a member of it. -/
theorem mem_of_lookup {α : Type} : ∀ (l : List (String × α)) (k : String) (v : α),
    l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: t, k, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk
      have ak : a = k := by
        have h' := hk
        simp only [beq_iff_eq] at h'
        first | exact h' | exact h'.symm
      subst ak
      have hv := Option.some.inj h
      subst hv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup t k v h)

/-- The record after the K8 `K8.tests` run at a record whose K8 part is `q` and whose tests succeed. -/
theorem tests_at {pw : First.K8.ParW} {run : S → Except String S}
    (h : ("K8.tests", run) ∈ (First.K8.whole pw).after) {s : S} {q : K8Part} {G : Fork}
    (hq : k8PartP.get? s = some q) (hG : testsP pw.nU q.tl q.F = .ok G) :
    run s = .ok (k8PartP.set s { q with F := G }) := by
  rw [Law.sits_tests pw run h]
  exact ⟨q, G, hq, hG, rfl⟩

/-- K4's `free-slot` at a record in a layers' link whose own rounds are there, with the test passing:
the record, with the debt of rows read through the lens. -/
theorem freeSlot_at {p4 : OnBytes.Desc.First.K4.Par} {run : S → Except String S}
    (hr : (OnBytes.Desc.First.K4.blockAtC p4).after.lookup "free-slot" = some run) {s : S}
    {a : LayOwn} {o : OnBytes.Model.Layer.Own} (ha : s.here = .lay a) (ho : a.own = some o)
    (ht : OnBytes.Desc.First.K4.freeSlotOk p4.hp.used o.wo.sFv a.F = true) :
    run s = .ok (freeStep s) := by
  have e := OnBytes.Desc.First.K4.liftPart_after OnBytes.Desc.First.K4.part?
    OnBytes.Desc.First.K4.setPart (OnBytes.Desc.First.K4.block OnBytes.Desc.First.K4.seatOwn p4)
    "free-slot"
  have eb : (OnBytes.Desc.First.K4.block OnBytes.Desc.First.K4.seatOwn p4).after.lookup
      "free-slot" = some (OnBytes.Desc.First.K4.freeSlot OnBytes.Desc.First.K4.seatOwn p4.hp) := by
    simp [OnBytes.Desc.First.K4.block]
  rw [eb] at e
  obtain rfl := Option.some.inj (e.symm.trans (show (OnBytes.Desc.First.K4.blockAtS p4).after.lookup
    "free-slot" = some run from hr))
  have hq : OnBytes.Desc.First.K4.part? s =
      some (a, (if s.noneWaits then none else s.rowsOwed), s.tokv) := by
    simp [OnBytes.Desc.First.K4.part?, ha]
  show ((named "the part is not there" (OnBytes.Desc.First.K4.part? s)).bind fun q =>
      (OnBytes.Desc.First.K4.freeSlot OnBytes.Desc.First.K4.seatOwn p4.hp q).map
        (OnBytes.Desc.First.K4.setPart s)) = _
  rw [hq]
  simp [named, Except.bind, OnBytes.Desc.First.K4.freeSlot, OnBytes.Desc.First.K4.seatOwn, ho, ht,
    OnBytes.Desc.First.K4.setPart, freeStep, OnBytes.Desc.First.K4.test, need, Except.map, pure, Except.pure,
    bind, ha]

/-- The K4 block's `free-slot` is there, at the chain's block `blockAtC`. -/
theorem free_lookup (p4 : OnBytes.Desc.First.K4.Par) :
    ∃ run, (OnBytes.Desc.First.K4.blockAtC p4).after.lookup "free-slot" = some run := by
  have e := OnBytes.Desc.First.K4.liftPart_after OnBytes.Desc.First.K4.part?
    OnBytes.Desc.First.K4.setPart (OnBytes.Desc.First.K4.block OnBytes.Desc.First.K4.seatOwn p4)
    "free-slot"
  have eb : (OnBytes.Desc.First.K4.block OnBytes.Desc.First.K4.seatOwn p4).after.lookup
      "free-slot" = some (OnBytes.Desc.First.K4.freeSlot OnBytes.Desc.First.K4.seatOwn p4.hp) := by
    simp [OnBytes.Desc.First.K4.block]
  rw [eb] at e
  exact ⟨_, e⟩

/-- The K8 block's two runs are there, under their names. -/
theorem k8_lookups (pw : First.K8.ParW) :
    (∃ run, (First.K8.whole pw).after.lookup "K8.lsTail" = some run) ∧
    (∃ run, (First.K8.whole pw).after.lookup "K8.tests" = some run) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Lifting the K8 part through a laying of the debt of rows. -/
theorem part_freeStep (s : S) : k8PartP.get? (freeStep s) = k8PartP.get? s := rfl

open FlashVerify.Lane.Lookup.K9LinkTests in
/-- **Layers link (links 0..23 where `l` is a multiple of the step): `L.runBehind s = .ok s'`.**

`s'` is what the three runs behind the batching leave: `k8PartP.set s (layTail pk)` (`K8.lsTail`),
then `freeStep` (K4's `free-slot`), then the fork replaced by `testsP`'s `Gk` (`K8.tests`).

Hypotheses, none restated or weakened from `tests_ok_layers`: `hG … hfree` are exactly its; the link's
`tests` field is the proof file's `k9Tests` (`hLT`: a chain-construction fact, as upstream's
`hLT : Lk.tests = T`).

Chain-construction facts, taken as hypotheses (not proved here): `hord` the constant `orderAfterOf .layers`;
`hK8`/`hK4` the hear blocks at 4 and 2 are `First.K8.whole` and K4's `blockAtC`; `hpk` the K8 part of `s`.

* `hGk` : the `testsP` of the K8 tests succeeds at the record `K8.lsTail` leaves (a K8-tests fact: Lookup's
  own, from `K8Claims.tests_iff`).
* **`hfree4` : LAYERS' (K4's) OBLIGATION, to be routed to Layers.** At the record `K8.lsTail` leaves, the
  chain is in a layers' link `a`, its own rounds `o` are there, and K4's `K4.free-slot` test
  (`freeSlotOk used sFv a.F`) passes. Not proved here. -/
theorem runBehind_layers (Z : ProofFile.Pub) {l : ℕ} {hp : _}
    (hG : Z.p.X.G[l / (if Z.p.X.p4 then 2 else 1)]? = some hp)
    (hnh : (l == (if Z.p.X.p4 then 2 else 1) * Z.p.X.NGr) = false)
    (hmod : (l % (if Z.p.X.p4 then 2 else 1) == 0) = true)
    {s : S} {a : _} (ha : s.here = .lay a) {o : _} (ho : a.own = some o)
    (hnc : a.F.nClaim = hp.nLin) (hheld : a.tl.funsHeld o.funs = true)
    (hok : ∀ j < hp.used, okE (a.F.LS.getD j zeroE) = true)
    (hfree : ∀ j < hp.used, (readV a.F.LS j = 0 ↔ a.own.map (·.wo.sFv) = some j))
    {L : Link S Claim}
    (hLT : ∀ f, ProofFile.k9Tests Z l = some f → L.tests = f)
    (hord : L.orderAfter = [(4, "K8.lsTail"), (2, "free-slot"), (4, "K8.tests")])
    {pw : First.K8.ParW} (hK8 : L.hear[4]? = some (First.K8.whole pw))
    {p4 : OnBytes.Desc.First.K4.Par} (hK4 : L.hear[2]? = some (OnBytes.Desc.First.K4.blockAtC p4))
    {pk : K8Part} (hpk : k8PartP.get? s = some pk)
    {Gk : Fork} (hGk : testsP pw.nU (layTail pk).tl (layTail pk).F = .ok Gk)
    (hfree4 : ∃ a' o', (k8PartP.set s (layTail pk)).here = .lay a' ∧ a'.own = some o' ∧
      OnBytes.Desc.First.K4.freeSlotOk p4.hp.used o'.wo.sFv a'.F = true) :
    L.runBehind s =
      .ok (k8PartP.set (freeStep (k8PartP.set s (layTail pk))) { layTail pk with F := Gk }) := by
  obtain ⟨f, hf, hfs⟩ := tests_ok_layers Z hG hnh hmod ha ho hnc hheld hok hfree
  have ht : L.tests s = .ok () := by rw [hLT f hf]; exact hfs
  obtain ⟨⟨r1, hl1⟩, ⟨r3, hl3⟩⟩ := k8_lookups pw
  obtain ⟨r2, hl2⟩ := free_lookup p4
  have b1 : ((L.hear[4]?).bind fun blk => blk.after.lookup "K8.lsTail") = some r1 := by
    rw [hK8]; exact hl1
  have b3 : ((L.hear[4]?).bind fun blk => blk.after.lookup "K8.tests") = some r3 := by
    rw [hK8]; exact hl3
  have b2 : ((L.hear[2]?).bind fun blk => blk.after.lookup "free-slot") = some r2 := by
    rw [hK4]; exact hl2
  have e1 : r1 s = .ok (k8PartP.set s (layTail pk)) :=
    lsTail_at (mem_of_lookup _ _ _ hl1) hpk
  obtain ⟨a', o', h1, h2, h3⟩ := hfree4
  have e2 : r2 (k8PartP.set s (layTail pk)) = .ok (freeStep (k8PartP.set s (layTail pk))) :=
    freeSlot_at hl2 h1 h2 h3
  have hpart : k8PartP.get? (freeStep (k8PartP.set s (layTail pk))) = some (layTail pk) := by
    rw [part_freeStep]; exact Law.part_set hpk (layTail pk)
  have e3 := tests_at (mem_of_lookup _ _ _ hl3) hpart hGk
  unfold Link.runBehind
  rw [ht]
  show afterIn L.hear L.orderAfter s = _
  rw [afterIn_eq, hord]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [afterF_step b1 e1, afterF_step b2 e2, afterF_step b3 e3]

open FlashVerify.Lane.Lookup.K9LinkTests in
/-- **Attention link: `L.runBehind s = .ok s'`.** The two K8 runs only; no `free-slot` step.
`s'` is `k8PartP.set (k8PartP.set s (layTail pk)) {layTail pk with F := Gk}`. Hypotheses as for
`runBehind_layers`; `hord` is the attention constant, `hK8` the hear block at 4. No Layers premise. -/
theorem runBehind_attention (Z : ProofFile.Pub) {l : ℕ} {ap : _}
    (hA : Z.p.X.A[l / (if Z.p.X.p4 then 2 else 1)]? = some ap)
    (hnh : (l == (if Z.p.X.p4 then 2 else 1) * Z.p.X.NGr) = false)
    (hmod : (l % (if Z.p.X.p4 then 2 else 1) == 0) = false)
    {s : S} {a : _} (ha : s.here = .att a) {t : _} (ht : a.t = some t)
    (hnc : a.F.nClaim = ap.nLin) (hheld : a.tl.funsHeld t.funs = true)
    (hok : ∀ j < ap.nMsg, okE (a.F.LS.getD j zeroE) = true)
    (hfree : ∀ j < ap.nMsg, readV a.F.LS j ≠ 0)
    {L : Link S Claim}
    (hLT : ∀ f, ProofFile.k9Tests Z l = some f → L.tests = f)
    (hord : L.orderAfter = [(4, "K8.lsTail"), (4, "K8.tests")])
    {pw : First.K8.ParW} (hK8 : L.hear[4]? = some (First.K8.whole pw))
    {pk : K8Part} (hpk : k8PartP.get? s = some pk)
    {Gk : Fork} (hGk : testsP pw.nU (layTail pk).tl (layTail pk).F = .ok Gk) :
    L.runBehind s = .ok (k8PartP.set (k8PartP.set s (layTail pk)) { layTail pk with F := Gk }) := by
  obtain ⟨f, hf, hfs⟩ := tests_ok_attention Z hA hnh hmod ha ht hnc hheld hok hfree
  have hT : L.tests s = .ok () := by rw [hLT f hf]; exact hfs
  obtain ⟨⟨r1, hl1⟩, ⟨r3, hl3⟩⟩ := k8_lookups pw
  have b1 : ((L.hear[4]?).bind fun blk => blk.after.lookup "K8.lsTail") = some r1 := by
    rw [hK8]; exact hl1
  have b3 : ((L.hear[4]?).bind fun blk => blk.after.lookup "K8.tests") = some r3 := by
    rw [hK8]; exact hl3
  have e1 : r1 s = .ok (k8PartP.set s (layTail pk)) :=
    lsTail_at (mem_of_lookup _ _ _ hl1) hpk
  have hpart : k8PartP.get? (k8PartP.set s (layTail pk)) = some (layTail pk) :=
    Law.part_set hpk (layTail pk)
  have e3 := tests_at (mem_of_lookup _ _ _ hl3) hpart hGk
  unfold Link.runBehind
  rw [hT]
  show afterIn L.hear L.orderAfter s = _
  rw [afterIn_eq, hord]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [afterF_step b1 e1, afterF_step b3 e3]

end FlashVerify.Lane.Lookup.K9RunBehind
