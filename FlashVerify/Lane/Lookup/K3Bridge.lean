import FlashVerify.Lane.Lookup.K3Table
import Johnson.Top.H.K3Via.BridgeEntries
import Johnson.Desc.First.Look.K3Key
import OnBytes.Slice.BlkTableRead

/-!
# Lane Lookup, card K3-7b: the key-file bridge and the `toHeard` record

Spec: upstream's own text.

* `key_hear`: the key file's hearing `hearG` (K3LookupGeneral.lean) is `hearV` (Via/Rounds.lean)
  at a place whose planner's entries pass `entriesFit` and `staticT`
  (upstream `hearV_hearG`, Top/H/K3Via/BridgeEntries.lean:194). So one spec of `messagesV`
  (K3-2..K3-7) serves both files. `key_hear_planOk` takes the entries from `PG.planOk`.
* `toHeard_iff`: the proof file's record (`toHeard`, K3LookupGeneral.lean:299) is made iff just
  one part was heard and the two public counts on the calls hold; then it is `mkHeard`.
* `toHeard_leavesA`: the record's `leavesA` is the face's leaf value at the leaves' point, so
  `K3Table.leaf_of_place` reads it off a `placeChannel` message (`toHeard_leavesA_place`).
* `keyLeaf_eq`, `keyLeaf_read`: the key file's leaf (`faceOfLkp`) is `Lkp.leavesFactor` on the
  reversed point; at a well-formed lookup it reads `α - 1 - bitsVal` (upstream
  `read_leavesFactor`). It is a range table, not a joined table: `leaf_of_place` does not apply.
-/

namespace FlashVerify.Lane.Lookup.K3Bridge

open OnBytes (E zeroE oneE subE)
open OnBytes.Model (Aff Fork)
open OnBytes.Model.Forest (Shape Heard tableAt joinedTableAt callWeight)
open VerifiableInference.Desc.K3
open FlashVerify.Tables.Join (PIn CallDesc Matches)

/-! ## The key-file bridge -/

/-- **The key file's hearing is `hearV`'s** at entries that fit the face and pass the entry-alone
tests. -/
theorem key_hear {p : PG} {es : List Fmt.Entry} {F G : Fork} {rs : List Fmt.RoundView} {g : HeardV}
    (hes : p.entries = some es) (hfit : entriesFit p.face es = true)
    (hst : es.all staticT = true) (h : hearV p.face F rs = some (g, G)) :
    hearG p F rs = some (toHeardG g, G) :=
  hearV_hearG hes hfit hst h

/-- The same, with the entries from the plan test `PG.planOk` (which says they exist). -/
theorem key_hear_planOk {S Cl : Type} {p : PG} {before : List (ℕ × ℕ)} {bits : ℕ}
    {guests : List (VerifiableInference.Desc.First.Look.Guest S Cl)}
    (hok : p.planOk before bits guests = true) {F G : Fork} {rs : List Fmt.RoundView} {g : HeardV}
    (hfit : ∀ es, p.entries = some es → entriesFit p.face es = true ∧
      es.all staticT = true)
    (h : hearV p.face F rs = some (g, G)) :
    hearG p F rs = some (toHeardG g, G) := by
  have hs : p.entries.isSome = true := by
    unfold PG.planOk at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1.1.2
  obtain ⟨es, hes⟩ := Option.isSome_iff_exists.mp hs
  exact hearV_hearG hes (hfit es hes).1 (hfit es hes).2 h

/-! ## The `toHeard` record -/

/-- The two counts on the calls that `toHeard` tests, at the key point. -/
def callsOk (h : Shape) (point : Array E) : Bool :=
  let zy := point.extract h.dT point.size
  let zx := point.extract 0 h.dT
  let zk := (Array.range h.NC).map fun c => zy.extract (h.rK - h.iota.getD c 0) zy.size ++ zx
  (h.iota.all fun i => decide (i ≤ h.rK)) && ((List.range h.NC).all fun c =>
    (zk.getD c #[]).size == ((h.calls[c]?).map (·.n)).getD 0)

/-- The record `toHeard` makes from one part's key point and form. -/
def mkHeard (h : Shape) (g : HeardG) (point : Array E) (form : Aff) : Heard :=
  let zx := point.extract 0 h.dT
  let zy := point.extract h.dT point.size
  let zk := (Array.range h.NC).map fun c => zy.extract (h.rK - h.iota.getD c 0) zy.size ++ zx
  let tT := h.calls.map fun k => tableAt k (g.zb0.extract (h.kT - k.k) h.kT)
  let row := joinedTableAt h g.theta tT (g.zb0.extract h.kT (h.kT + h.cK))
  { shape := h, theta := g.theta, alpha := g.alpha, a := g.a, rows := g.rows
    leaves := g.leaves, leavesA := subE (subE g.alpha oneE) row, sBit := g.sBit, zx := zx
    zy := zy, e := (Array.range h.NC).map (callWeight h zy), cEnd := form, zb0 := g.zb0
    zb1 := g.zb1, tT := tT, zk := zk, owedObjects := g.owedObjects
    owedPlanes := g.owedPlanes, owedJoin := g.owedJoin }

/-- **`toHeard` is made iff one part was heard and the calls' counts hold**; then it is `mkHeard`. -/
theorem toHeard_iff (h : Shape) (g : HeardG) (H : Heard) :
    toHeard h g = some H ↔ ∃ point form, g.keys = [(point, form)] ∧ callsOk h point = true ∧
      H = mkHeard h g point form := by
  unfold toHeard
  split
  · rename_i point form hk
    unfold callsOk mkHeard
    dsimp only
    constructor
    · intro e
      split at e
      · rename_i hc
        exact ⟨point, form, hk, hc, (Option.some.inj e).symm⟩
      · cases e
    · rintro ⟨p', f', hk', hc, rfl⟩
      rw [hk] at hk'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj hk').1
      rw [if_pos hc]
  · rename_i hk
    constructor
    · intro e; cases e
    · rintro ⟨p', f', hk', -, -⟩
      exact absurd hk' (hk p' f')

/-- The record's `leavesA` is the face's leaf value at the leaves' point. -/
theorem toHeard_leavesA {h : Shape} {g : HeardG} {H : Heard} (e : toHeard h g = some H) :
    H.leavesA = (faceOf h).leaf g.theta g.alpha g.zb0 := by
  obtain ⟨_, _, _, _, rfl⟩ := (toHeard_iff h g H).mp e
  rfl

/-- The record carries the heard values unchanged, and the form of the one part's key. -/
theorem toHeard_carries {h : Shape} {g : HeardG} {H : Heard} (e : toHeard h g = some H) :
    ∃ point, g.keys = [(point, H.cEnd)] ∧ H.shape = h ∧ H.theta = g.theta ∧ H.alpha = g.alpha ∧
      H.a = g.a ∧ H.rows = g.rows ∧ H.leaves = g.leaves ∧ H.sBit = g.sBit ∧ H.zb0 = g.zb0 ∧
      H.zb1 = g.zb1 ∧ H.owedObjects = g.owedObjects ∧ H.owedPlanes = g.owedPlanes ∧
      H.owedJoin = g.owedJoin := by
  obtain ⟨point, form, hk, _, rfl⟩ := (toHeard_iff h g H).mp e
  exact ⟨point, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The record's `leavesA` from a `placeChannel` message**: `α - 1 - J`, with `J` the value
the message carries (K3-6 `leaf_of_place`). -/
theorem toHeard_leavesA_place (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT)
    (hNC : NC < 2 ^ 64) (hk64 : kT ≤ 64) (h : Shape) (hcK : h.cK = cK)
    (hN : h.NC = NC) (hkT : h.kT = kT) (hcs : h.calls.size = NC)
    (hdesc : ∀ q : Fin NC, Matches (h.calls[q.val]'(by rw [hcs]; exact q.isLt)) (desc q))
    (i : PIn kT cK (F FlashVerify.E3.P)) (o : FlashVerify.E3.Ext (F FlashVerify.E3.P))
    (hg : ∃ pd, (FlashVerify.Contract.placeChannel kT cK NC desc).Guarantees (i, o) pd)
    (g : HeardG) (H : Heard) (e : toHeard h g = some H) (hzb : h.kT + h.cK ≤ g.zb0.size)
    (hu : ∀ j (hj : j < kT), FlashVerify.E3.toE i.u[j] = OnBytes.Slice.readL g.zb0.toList j)
    (hz : ∀ j (hj : j < cK), FlashVerify.E3.toE i.zc[j] =
      OnBytes.Slice.readL (g.zb0.extract h.kT (h.kT + h.cK)).toList j)
    (hth : FlashVerify.E3.toE i.theta = OnBytes.Slice.readE g.theta) :
    let J := joinedTableAt h g.theta
      (h.calls.map fun k => tableAt k (g.zb0.extract (h.kT - k.k) h.kT))
      (g.zb0.extract h.kT (h.kT + h.cK))
    FlashVerify.E3.toE o = OnBytes.Slice.readE J ∧ H.leavesA = subE (subE g.alpha oneE) J := by
  obtain ⟨h1, h2⟩ := K3Table.leaf_of_place kT cK NC desc hNC hk64 h hcK hN hkT hcs hdesc i o hg
    g.zb0 hzb hu hz g.theta g.alpha hth
  exact ⟨h1, (toHeard_leavesA e).trans h2⟩

/-! ## The key file's leaf -/

/-- **The key file's leaf is `Lkp.leavesFactor`** on the point, highest variable last. -/
theorem keyLeaf_eq (S : OnBytes.Lkp.Public) (theta alpha : E) (zb0 : Array E) :
    (faceOfLkp S).leaf theta alpha zb0 = OnBytes.Lkp.leavesFactor S theta alpha zb0.toList.reverse :=
  rfl

/-- At a well-formed lookup (`Wf.lookupOf`, one range table) the key file's leaf reads
`α - 1 - bitsVal` of the table's coordinates (upstream `read_leavesFactor`). -/
theorem keyLeaf_read (id : ℕ) (m : OnBytes.Wf.Matrix) (l : OnBytes.Params.WfLookup) (theta alpha : E)
    (zb0 : Array E) (hd : l.d ≤ 64) :
    OnBytes.Slice.readE ((faceOfLkp (OnBytes.Wf.lookupOf id m l)).leaf theta alpha zb0) =
      OnBytes.Slice.readE alpha - 1 -
        OnBytes.Slice.Planes.bitsVal
          (((zb0.toList.reverse.map OnBytes.Slice.readE).drop l.mu).take l.d) :=
  OnBytes.Slice.Planes.read_leavesFactor id m l theta alpha _ hd

end FlashVerify.Lane.Lookup.K3Bridge
