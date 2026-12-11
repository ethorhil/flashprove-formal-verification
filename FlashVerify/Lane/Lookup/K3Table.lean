import FlashVerify.Lane.Lookup.K3Prod
import FlashVerify.Contract.Channels

/-!
# Lane Lookup, card K3-6: the table side (`ProdV.run mu d`), the leaves' variables, the leaf value

Spec: upstream's own text, `K3.messagesV` (Johnson/Desc/First/Look/Via/Rounds.lean:245-259) and
`faceOf` (K3LookupGeneral.lean:286).

* `tableRun_iff`: the table's run `run mu d orderDefault` is K3-5's chain `Runs` of `d` levels
  (`K3Prod.run_iff` with m0 = mu, n = d).
* `table_point_size`: for `d ≥ 1` the last point has `mu + d` coordinates, so upstream's guard
  `table.point.size == mu + d` (R:257) holds on every run.
* `cT_succ`: the start form `cT` (R:247), a fold over `2^mu` numbers, one number at a time.
* `eqTab_size`: the weights table on `rhoT` has `2 ^ rhoT.size` entries.
* `leafVars_length`, `leafVars_get`: the leaves' `mu + d` variables: variable `j` sums with
  equality weights at coordinate `j` of the point, degree 3 for `j < d`, else 2.
* `leaf_of_place`: the leaf value `(faceOf h).leaf θ α zb0` is `α - 1 - J`, and a message on
  `placeChannel` (whose guarantee is `Tables.Join.PlaceAt`'s spec) with the matching inputs carries
  exactly `J` (via `Tables.Join.placeAt_of_spec`). This is the only place where the table rows
  enter the hearing (`planesV`, R:286).
-/

namespace FlashVerify.Lane.Lookup.K3Table

open OnBytes (E zeroE oneE subE)
open OnBytes.Model (Aff Fork eqTab orderDefault)
open VerifiableInference.Desc.First.ProdV (Carried run)
open VerifiableInference.Desc.K3 (Face leafVars faceOf)
open FlashVerify.Lane.Lookup.K3Prod (Runs run_iff run_point_size)

/-! ## The table's run -/

/-- **The table's run is its chain of `d` levels**, from the `mu` drawn coordinates. -/
theorem tableRun_iff (f : Face) (rows : Array Aff) (rhoT : Array E) (cT : Aff) (F : Fork)
    (rs : List Fmt.RoundView) (y : Carried × Fork × List Fmt.RoundView) :
    run f.mu f.d orderDefault { rows := rows, point := rhoT, form := cT } F rs = some y ↔
      Runs f.mu orderDefault f.d ({ rows := rows, point := rhoT, form := cT }, F, rs) y :=
  run_iff f.mu orderDefault f.d _ F rs y

/-- **The table's last point has `mu + d` coordinates** (`d ≥ 1`): the guard at R:257 holds. -/
theorem table_point_size (f : Face) (hd : 1 ≤ f.d) (rows : Array Aff) (rhoT : Array E) (cT : Aff)
    (F : Fork) (rs : List Fmt.RoundView) (y : Carried × Fork × List Fmt.RoundView)
    (h : run f.mu f.d orderDefault { rows := rows, point := rhoT, form := cT } F rs = some y) :
    y.1.point.size = f.mu + f.d := by
  obtain ⟨n, hn⟩ : ∃ n, f.d = n + 1 := ⟨f.d - 1, by omega⟩
  have hr := (tableRun_iff f rows rhoT cT F rs y).mp h
  rw [hn] at hr ⊢
  exact run_point_size f.mu orderDefault _ y n hr

/-! ## The start form `cT` -/

/-- One number of the start form's fold (R:247). -/
def cTStep (planes : ℕ) (sG : Array ℕ) (ej : Array E) (c : Aff) (j : ℕ) : Aff :=
  if j < planes then Aff.addMul c (Aff.slot (sG.getD j 0)) (ej.getD j zeroE)
  else c + Aff.ofConst (ej.getD j zeroE)

/-- The start form over the first `n` numbers. -/
def cTUpTo (planes : ℕ) (sG : Array ℕ) (ej : Array E) (n : ℕ) : Aff :=
  (List.range n).foldl (cTStep planes sG ej) (Aff.ofConst zeroE)

theorem cT_zero (planes : ℕ) (sG : Array ℕ) (ej : Array E) :
    cTUpTo planes sG ej 0 = Aff.ofConst zeroE := rfl

/-- **One number more.** -/
theorem cT_succ (planes : ℕ) (sG : Array ℕ) (ej : Array E) (n : ℕ) :
    cTUpTo planes sG ej (n + 1) = cTStep planes sG ej (cTUpTo planes sG ej n) n := by
  unfold cTUpTo; rw [List.range_succ, List.foldl_append]; rfl

theorem eqTabStep_size (t : Array E) (zv : E) :
    (OnBytes.Model.eqTabStep t zv).size = 2 * t.size := by
  unfold OnBytes.Model.eqTabStep
  have : ∀ (l : List E) (n : Array E), (l.foldl (fun n a =>
      let hi := OnBytes.mulE a zv
      (n.push (subE a hi)).push hi) n).size = n.size + 2 * l.length := by
    intro l; induction l with
    | nil => intro n; simp
    | cons a l ih => intro n; rw [List.foldl_cons, ih]; simp; omega
  rw [← Array.foldl_toList, this]
  simp

theorem eqTab_fold_size : ∀ (zs : List E) (t : Array E),
    (zs.foldl OnBytes.Model.eqTabStep t).size = 2 ^ zs.length * t.size
  | [], t => by simp
  | z :: zs, t => by
    rw [List.foldl_cons, eqTab_fold_size zs, eqTabStep_size, List.length_cons, pow_succ]
    ring

/-- **The weights table** has `2 ^ (size of the point)` entries. -/
theorem eqTab_size (z : Array E) : (eqTab z).size = 2 ^ z.size := by
  unfold eqTab
  rw [← Array.foldl_toList, eqTab_fold_size]
  simp

/-! ## The leaves' variables -/

theorem leafVars_length (f : Face) (z : Array E) : (leafVars f z).length = f.mu + f.d := by
  simp [leafVars]

/-- **Variable `j` of the leaves**: equality weights at coordinate `j`, degree 3 for `j < d`. -/
theorem leafVars_get (f : Face) (z : Array E) (j : ℕ) (hj : j < f.mu + f.d) :
    (leafVars f z)[j]? =
      some (VerifiableInference.Desc.Part.MaskedSum.Var.point (z.getD j zeroE)
        (if j < f.d then 3 else 2)) := by
  simp [leafVars, List.getElem?_map, List.getElem?_range hj]

/-! ## The leaf value and `placeChannel` -/

open FlashVerify.Tables.Join (PIn CallDesc Matches PlaceAt placeAt_of_spec)

/-- **The leaf value is α − 1 − the joined table, which `placeChannel` carries.** A message `(i, o)`
whose guarantee holds (`placeChannel`'s `Guarantees` is `PlaceAt`'s spec), at the leaves' point
`zb0` (row coordinates first `kT`, call coordinates the next `cK`) and the shift θ: `o` reads as the
joined table value `J`, and the proof file's leaf factor is `α − 1 − J`. -/
theorem leaf_of_place (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT)
    (hNC : NC < 2 ^ 64) (hk64 : kT ≤ 64) (h : OnBytes.Model.Forest.Shape) (hcK : h.cK = cK)
    (hN : h.NC = NC) (hkT : h.kT = kT) (hcs : h.calls.size = NC)
    (hdesc : ∀ q : Fin NC, Matches (h.calls[q.val]'(by rw [hcs]; exact q.isLt)) (desc q))
    (i : PIn kT cK (F FlashVerify.E3.P)) (o : FlashVerify.E3.Ext (F FlashVerify.E3.P))
    (hg : ∃ pd, (FlashVerify.Contract.placeChannel kT cK NC desc).Guarantees (i, o) pd)
    (zb0 : Array E) (hzb : h.kT + h.cK ≤ zb0.size)
    (hu : ∀ j (hj : j < kT), FlashVerify.E3.toE i.u[j] = OnBytes.Slice.readL zb0.toList j)
    (hz : ∀ j (hj : j < cK), FlashVerify.E3.toE i.zc[j] =
      OnBytes.Slice.readL (zb0.extract h.kT (h.kT + h.cK)).toList j)
    (theta alpha : E) (hth : FlashVerify.E3.toE i.theta = OnBytes.Slice.readE theta) :
    let J := OnBytes.Model.Forest.joinedTableAt h theta
      (h.calls.map fun k => OnBytes.Model.Forest.tableAt k (zb0.extract (h.kT - k.k) h.kT))
      (zb0.extract h.kT (h.kT + h.cK))
    FlashVerify.E3.toE o = OnBytes.Slice.readE J ∧
      (faceOf h).leaf theta alpha zb0 = subE (subE alpha oneE) J := by
  refine ⟨placeAt_of_spec kT cK NC desc hNC hk64 h hcK hN hkT hcs hdesc i o hg.choose_spec zb0 (by omega) hu
    _ (by simp; omega) hz theta hth, rfl⟩

end FlashVerify.Lane.Lookup.K3Table
