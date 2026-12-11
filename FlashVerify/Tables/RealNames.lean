import FlashVerify.Tables.TokenClaim
import FlashVerify.Tables.DenseClaim
import OnBytes.Model.LayerPanels
import OnBytes.Model.HeadForms
import OnBytes.Model.HeadLayout
import FlashVerify.Tables.TableAtHead

/-!
# The token-read circuits against FlashProve's own definitions

`TokenRead` and `HeadAlign` state their lemmas on written-out bodies. Here they are unfolded to the
real names: `claimE`'s psi (`OnBytes/Model/LayerPanels.lean:494`), `wsDot` and `WsFac.onColumns`
(`OnBytes/Model/Weights.lean:51,366`), `ewOf` (`OnBytes/Model/HeadForms.lean:56`) and `zjOf`
(`OnBytes/Model/HeadHeard.lean:115`).
-/

namespace FlashVerify.Tables.Real
open OnBytes OnBytes.Model

/-- `dotBody` is `wsDot`. -/
theorem dotBody_eq (n : ℕ) (a b : Array E) : TokenRead.dotBody n a b = wsDot n a b := rfl

theorem obind {α β : Type} {x : Option α} {f : α → Option β} {b : β} (h : (x >>= f) = some b) :
    ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- If a `mapM` in `Option` returns, each output entry is the function at the input entry. -/
theorem mapM_opt {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ (q : ℕ) (a : α), l[q]? = some a →
      ∃ b, r[q]? = some b ∧ f a = some b
  | [], r, h, q, a, ha => by simp at ha
  | x :: l, r, h, q, a, ha => by
    rw [List.mapM_cons] at h
    obtain ⟨b0, h0, h⟩ := obind h
    obtain ⟨r1, h1, h⟩ := obind h
    cases h
    match q, ha with
    | 0, ha =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨b0, rfl, h0⟩
    | q + 1, ha =>
      simp only [List.getElem?_cons_succ] at ha
      obtain ⟨b, hb, hf⟩ := mapM_opt f l r1 h1 q a ha
      exact ⟨b, by simpa using hb, hf⟩

/-- The token group's factor, with psi written out. -/
def psiFac (V T : ℕ) (tokv : Array ℕ) (et : Array E) : WsFac := { AV := TokenRead.psiBody V T tokv et }

open Layer in
/-- **What `claimE` gives the token group**: when it returns a claim, the tokens are T words below V,
and the factor of every group named "v" is `{ AV := psi }` with psi the written-out
`TokenRead.psiBody` at `et = eqTab tok`, tok the last lt coordinates of ZE. -/
theorem claimE_psi {c : ClaimEnv} {ZE tkh : Array E} {V : ℕ} {tokv : Array ℕ} {cl : WsClaim}
    (h : c.claimE ZE tkh V tokv = some cl) :
    ∃ u, c.wsLay.U[cl.ui]? = some u ∧ c.v.y.h.lt ≤ ZE.size ∧ tokv.size = c.v.y.T ∧
      (∀ t, t < tokv.size → tokv.getD t 0 < V) ∧
      ∀ (q : ℕ) (G : WsGrp), u.g[q]? = some G → G.name = "v" →
        cl.f[q]? = some (psiFac V c.v.y.T tokv (eqTab (ZE.extract (ZE.size - c.v.y.h.lt) ZE.size))) := by
  unfold ClaimEnv.claimE at h
  dsimp only at h
  split at h
  · cases h
  · rename_i h1
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Array.any_eq_true, not_or, not_not] at h1
    obtain ⟨hT, hV⟩ := h1
    obtain ⟨_, -, h⟩ := obind h
    obtain ⟨ui, -, h⟩ := obind h
    obtain ⟨u, hu, h⟩ := obind h
    obtain ⟨⟨low, tok⟩, hcut, h⟩ := obind h
    obtain ⟨f, hf, h⟩ := obind h
    cases h
    unfold cutLast at hcut
    split at hcut
    · cases hcut
    · rename_i hk
      simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at hcut
      obtain ⟨-, rfl⟩ := hcut
      refine ⟨u, hu, by omega, hT, fun t ht => ?_, fun q G hG hn => ?_⟩
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
        by_contra hc
        exact hV ⟨t, ht, by simp; omega⟩
      · obtain ⟨b, hb, hfb⟩ := mapM_opt _ _ _ hf q G hG
        rw [hb]
        simp only [hn, beq_self_eq_true, if_true, Option.some.injEq] at hfb
        rw [← hfb]
        rfl

/-- A taken class-'A' factor on the columns is `wsDot` with the eq table of its column bits. -/
theorem onColumns_taken (x : WsFac) (G : WsGrp) (X : ℕ → E) (hA : G.aTaken = true) :
    x.onColumns G X =
      wsDot G.R x.AV (eqTab (Array.ofFn (n := G.t) fun s => X (G.cb0 + G.t - 1 - s))) := by
  have hc : (G.cls == 'E') = false := by
    simp only [WsGrp.aTaken, Bool.and_eq_true, beq_iff_eq] at hA
    rw [hA.1]; rfl
  unfold WsFac.onColumns
  rw [if_neg (by rw [hc]; decide), if_pos hA]

/-- The column point of a taken group, reversed, read in E: coordinate b is X (cb0 + b). -/
theorem readL_cols (X : ℕ → E) (cb0 nb b : ℕ) (hb : b < nb) :
    Slice.readL (Array.ofFn (n := nb) fun s => X (cb0 + nb - 1 - s)).toList.reverse b =
      Slice.readE (X (cb0 + b)) := by
  unfold Slice.readL
  rw [List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_reverse]
  simp only [Array.toList_ofFn, List.getElem_ofFn, List.length_ofFn]
  congr 2
  omega

theorem size_extract_last (ZE : Array E) (lt : ℕ) (h : lt ≤ ZE.size) :
    (ZE.extract (ZE.size - lt) ZE.size).size = lt := by
  simp [Array.size_extract]; omega

open Layer in
/-- **The token circuit computes `claimE`'s token factor on the columns.** For a claim that
`claimE` returns, its token group G (named "v", taken, with R = V and t = nb column bits from cb0),
the circuit `TokenClaim lt nb V` with the position point read as the last lt coordinates of ZE
reversed, the column point as X (cb0 + b), and the token words as `tokv`: the output reads as the
group's factor on the columns, `WsFac.onColumns` (`Weights.lean:366`), the value that `wsEpsT`
multiplies into the claim's scalar. -/
theorem tokenClaim_eq_claimE {c : ClaimEnv} {ZE tkh : Array E} {V : ℕ} {tokv : Array ℕ}
    {cl : WsClaim} (h : c.claimE ZE tkh V tokv = some cl) {u : WsUnit}
    (hu : c.wsLay.U[cl.ui]? = some u) {q : ℕ} {G : WsGrp} (hG : u.g[q]? = some G)
    (hn : G.name = "v") (hA : G.aTaken = true) (hR : G.R = V) (lt nb : ℕ)
    (hlt : c.v.y.h.lt = lt) (hT : c.v.y.T = 2 ^ lt) (hnb : G.t = nb) (hV : V ≤ 2 ^ nb)
    (X : ℕ → E) (i : Tok.ClaimIn lt nb (2 ^ lt) (F E3.P)) (o : E3.Ext (F E3.P))
    (hs : Tok.claimSpec lt nb V i o)
    (hpos : ∀ j (hj : j < lt), E3.toE i.pos[j] =
      Slice.readL (ZE.extract (ZE.size - lt) ZE.size).toList.reverse j)
    (hX : ∀ b (hb : b < nb), E3.toE i.X[b] = Slice.readE (X (G.cb0 + b)))
    (htv : ∀ t (ht : t < 2 ^ lt), tokv.getD t 0 = i.tok[t].val) :
    ∃ fac, cl.f[q]? = some fac ∧ E3.toE o = Slice.readE (fac.onColumns G X) := by
  obtain ⟨u', hu', hle, -, -, hf⟩ := claimE_psi h
  rw [hu] at hu'
  cases hu'
  refine ⟨_, hf q G hG hn, ?_⟩
  rw [onColumns_taken _ G X hA, hR, hnb, ← dotBody_eq]
  have := (Tok.tokenClaim_eq_psi lt nb V i o hs (ZE.extract (ZE.size - lt) ZE.size)
    (Array.ofFn (n := nb) fun s => X (G.cb0 + nb - 1 - s))
    (size_extract_last ZE lt (by omega)) (by simp) hpos
    (fun b hb => by rw [hX b hb, readL_cols X G.cb0 nb b hb]) tokv htv hV).2
  rw [this, psiFac, hT, hlt]

/-! ## The head's public weights -/

theorem ewOf_body {R : Head.Run} {sn : String} {F F' : Fork} {c c' : Ctx} {ew : Array E}
    (h : Head.ewOf R sn F c = .ok ((ew, F'), c')) :
    ∃ q, ∃ g ∈ (R.L.calls.getD q default).segs,
      ew = g.pos.map fun p => (eqTab (Head.zjOf R.L R.x.g1 q)).getD p zeroE := by
  unfold Head.ewOf Head.segOf Head.getAs at h
  rcases hq : Head.callNo R.L sn with _ | q
  · simp [hq, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, refuse,
      Blk.fail, Except.bind] at h
  rcases hg : (R.L.calls[q]?.getD default).seg? sn with _ | g
  · simp [hq, hg, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, refuse,
      Blk.fail, Except.bind, pure, StateT.pure, Except.pure] at h
  · have hg' : (R.L.calls.getD q default).seg? sn = some g := by
      rw [Array.getD_eq_getD_getElem?]; exact hg
    refine ⟨q, g, List.mem_of_find?_eq_some hg', ?_⟩
    simp [hq, hg, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift,
      Except.bind, pure, StateT.pure, Except.pure] at h
    rw [← h.1.1]
    simp [Array.getD_eq_getD_getElem?]

/-! ## The head's calls are placed -/

theorem callsFrom_placed (sd : List (String × String × ℕ)) (fl : ℕ) :
    ∀ (lines : List (List String)) (names seen : List String) (r : List CallD × List String),
      Head.callsFrom sd fl lines names seen = some r →
      ∀ c ∈ r.1, ∃ name kind asks, c = place name kind asks fl
  | [], names, seen, r, h => by
    simp only [Head.callsFrom, Option.some.injEq] at h
    subst h; simp
  | [] :: rest, names, seen, r, h => by simp [Head.callsFrom] at h
  | [_] :: rest, names, seen, r, h => by simp [Head.callsFrom] at h
  | [_, _] :: rest, names, seen, r, h => by simp [Head.callsFrom] at h
  | (name :: kind :: s :: ss) :: rest, names, seen, r, h => by
    simp only [Head.callsFrom] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i asks seen' _
        obtain ⟨r1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨name, kind, asks, rfl⟩
        · exact callsFrom_placed sd fl rest _ _ r1 h1 c hc

theorem callsOf_placed {h : Head.Shape} {L : Head.HL} {calls : List CallD}
    (hc : Head.callsOf h L = .ok calls) :
    ∀ c ∈ calls, ∃ name kind asks fl, c = place name kind asks fl := by
  unfold Head.callsOf at hc
  obtain ⟨-, -, hc⟩ := Tables.Head.ok_of_bind hc
  dsimp only at hc
  split at hc
  · cases hc
  · rename_i calls' seen hcf
    obtain ⟨-, -, hc⟩ := Tables.Head.ok_of_bind hc
    cases hc
    intro c hcm
    obtain ⟨name, kind, asks, rfl⟩ := callsFrom_placed _ _ _ _ _ _ hcf c hcm
    exact ⟨name, kind, asks, _, rfl⟩

/-- **Every call of a head layout is laid by `place`.** -/
theorem layoutH_placed {h : Head.Shape} {tauFC : Array UInt64} {L : Head.HL}
    (hy : Head.layout h tauFC = .ok L) :
    ∀ c ∈ L.calls, ∃ name kind asks fl, c = place name kind asks fl := by
  unfold Head.layout at hy
  obtain ⟨-, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨L0, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨calls, hcalls, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨fs, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨kb, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨pub, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Tables.Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Tables.Head.ok_of_bind hy
  cases hy
  intro c hc
  exact callsOf_placed hcalls c (by simpa using hc)

/-- `ewOf` at the call and segment it finds. -/
theorem ewOf_eq {R : Head.Run} {sn : String} {q : ℕ} {g : Seg} (hq : Head.callNo R.L sn = some q)
    (hg : (R.L.calls.getD q default).seg? sn = some g) {F F' : Fork} {c c' : Ctx} {ew : Array E}
    (h : Head.ewOf R sn F c = .ok ((ew, F'), c')) :
    ew = g.pos.map fun p => (eqTab (Head.zjOf R.L R.x.g1 q)).getD p zeroE := by
  unfold Head.ewOf Head.segOf Head.getAs at h
  rw [Array.getD_eq_getD_getElem?] at hg
  simp [hq, hg, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift,
    Except.bind, pure, StateT.pure, Except.pure] at h
  rw [← h.1.1]
  simp [Array.getD_eq_getD_getElem?]

theorem default_segs : (default : CallD).segs = [] := rfl

/-- **The circuit computes the dense sum of `ewOf`.** For a head layout `R.L` that the verifier's
`Head.layout` returns, the segment sn that `ewOf` finds (call q, segment g, length below 2^41),
public V ≤ its length with V < 2^L, and the circuit's point reading as `zjOf R.L R.x.g1 q`
reversed (the call's column point, lJ coordinates): the output of `DenseCirc` is
Σ_{v<V} ew[v] · eqW mx X v with `ew` what `ewOf R sn` returns. -/
theorem dense_head_ewOf {h : Head.Shape} {tauFC : Array UInt64} {R : Head.Run}
    (hy : Head.layout h tauFC = .ok R.L) {sn : String} {q : ℕ} {cd : CallD} {g : Seg}
    (hcd : R.L.calls.getD q default = cd) (hq : Head.callNo R.L sn = some q)
    (hg : cd.seg? sn = some g) {Fk Fk' : Fork} {c c' : Ctx} {ew : Array E}
    (hew : Head.ewOf R sn Fk c = .ok ((ew, Fk'), c'))
    (hn : g.n < 2 ^ (topBit + 1)) (L mx V : ℕ) (hV : V ≤ g.n)
    (i : DenseC.DIn cd.lJ mx (F E3.P)) (o : E3.Ext (F E3.P))
    (hs : DenseC.denseSpec L cd.lJ mx (fun v => g.pos.getD v 0) V i o)
    (hz : (Head.zjOf R.L R.x.g1 q).size = cd.lJ)
    (hzc : ∀ j, j < cd.lJ →
      DenseC.entE i.z j = Slice.readL (Head.zjOf R.L R.x.g1 q).toList.reverse j)
    (hL : L ≤ cd.lJ) (hLx : L ≤ mx) :
    E3.toE o = ∑ v ∈ Finset.range V, Slice.readV ew v * Slice.eqW mx (DenseC.entE i.X) v := by
  have hew' := ewOf_eq hq (by rw [hcd]; exact hg) hew
  subst hew'
  have hgm : g ∈ cd.segs := List.mem_of_find?_eq_some hg
  have hqs : q < R.L.calls.size := by
    by_contra hc
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none] at hcd
    rw [← hcd, default_segs] at hgm
    simp at hgm
  have hmem : cd ∈ R.L.calls := by
    rw [← hcd, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hqs, Option.getD_some]
    exact Array.getElem_mem hqs
  obtain ⟨name, kind, asks, fl, rfl⟩ := layoutH_placed hy cd hmem
  exact DenseC.dense_head hgm hn L mx V hV _ hz i o hs hzc hL hLx

end FlashVerify.Tables.Real
