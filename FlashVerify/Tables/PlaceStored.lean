import FlashVerify.Tables.HeadStored
import FlashVerify.Tables.JoinedAt
import OnBytes.Model.Tail

/-!
# The K3 places at the stored full-size files

`Forest.pad calls pub lid` (`OnBytes/Model/Look.lean:369`; the executable verifier's twin is
`Johnson/Desc/First/Look/K3Lookup.lean:196–197`) takes the shape `h0` of `Forest.shape calls lid`,
puts `pub` in it (h = { h0 with pub }), and computes the row `padRow h theta zb0`:
`joinedTableAt h theta (h.calls.map (tableAt · (zb0.extract (h.kT − k) h.kT))) (zb0.extract h.kT
(h.kT + h.cK))` (Look.lean:414–415). The K3 places of the cut (`Johnson/Desc/Ok/PlanWritten/CutLit.lean`)
are, per link: the layer group's lookup `G:2` (`Forest.pad y.cl y.fo.pub y.h.lidb`,
`OnBytes/Model/Layer.lean:126`), the attention group's `A:2` (`Forest.pad (P.S.calls.map (·.call))
P.fs.pub P.lid`, `OnBytes/Model/Attention.lean:186`), the head's `H:3` (`Forest.pad L.cl L.fs.pub
h.LIDB`, `OnBytes/Model/HeadHeard.lean:206`), and in each link a second one (`G:7`, `A:7`, `H:8`):
the tail's smallness lookup (`Forest.pad #[tl.z1.call, tl.z2.call] tl.f9.pub tl.lidb`,
`OnBytes/Model/Tail.lean:724`), two range calls R10z and R8d.

* `place_of_shape`: the generic step. If the calls handed to `Forest.shape` each match the place's
  description, `PlaceAt kT cK NC desc` computes `padRow`.
* `layer_place`: at the stored files the layer lookup has 8 calls (R16, R16, R16, R8, FC, FS, FL,
  R16), cK = 3, kT = 16; with the explicit words `tauFCw`, `tauFSw`, `tauFLw`.
* `head_place`: the head lookup has 6 calls (R16, R16, R8, FE, FE, FC), cK = 3, kT = 16; words
  `tauFEOf 24 8 4` and `tauFCw`; for every head layout that the verifier returns.
* `att_place`: the attention configuration returns with twelve plans; each plan's lookup has 4
  calls (KR, KFD, R16, WH), cK = 2, kT = 16; words `rowKR 8`, `rowKFD refL (shdOf 2307 smaxW 8) 8`,
  `rowWH`.
* `tail_place`: the tail's two calls that `piecesF` lays (R10z, R8d) are range tables of 10 and 8
  bits; cK = 1, kT = 10. Not tied here: that the tail record at Tail.lean:724 is one that `piecesF`
  returned (it is laid by `shapeF`, Tail.lean:470, and `drawMatrixF` keeps z1, z2).
-/

set_option maxRecDepth 100000

namespace FlashVerify.Tables.PlaceS
open OnBytes OnBytes.Model OnBytes.Slice FlashVerify.Tables.Join
open OnBytes.Road.K4.Trial

/-! ## The generic step -/

/-- What `Forest.shape` returns: the calls, their number, cK and kT. -/
theorem shape_nums {calls : Array Call} {lid : ℕ} {fo : Forest.Shape}
    (h : Forest.shape calls lid = .ok fo) :
    fo.calls = calls ∧ fo.NC = calls.size ∧ fo.cK = Params.clog2 calls.size ∧
      fo.kT = calls.foldl (fun m c => max m c.k) 0 := by
  unfold Forest.shape at h
  obtain ⟨-, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨-, h⟩ := Tables.ok_of_jp h
  obtain ⟨-, h⟩ := Tables.ok_of_jp h
  obtain ⟨-, h⟩ := Tables.ok_of_jp h
  obtain ⟨-, h⟩ := Tables.ok_of_jp h
  obtain ⟨-, h⟩ := Tables.ok_of_jp h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨callOf, first, free⟩ := r
  obtain ⟨-, h⟩ := Tables.ok_of_jp h
  have e := (Except.ok.inj h).symm
  subst e
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem getElem_of_eq {a b : Array Call} (e : a = b) (i : ℕ) (hi : i < a.size) :
    b[i]? = some (a[i]'hi) := by
  subst e; exact Array.getElem?_eq_getElem hi

/-- The row of `Forest.pad` (Look.lean:414–415): the joined table at the leaves' point zb0. -/
def padRow (h : Forest.Shape) (theta : E) (zb0 : Array E) : E :=
  Forest.joinedTableAt h theta (h.calls.map fun k => Forest.tableAt k (zb0.extract (h.kT - k.k) h.kT))
    (zb0.extract h.kT (h.kT + h.cK))

/-- **The place circuit computes `Forest.pad`'s row** for any calls whose shape returns, when each
call matches its description. The circuit's row point u reads zb0's first kT coordinates and its
call point zc the next cK. -/
theorem place_of_shape (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT) (hk64 : kT ≤ 64)
    {calls : Array Call} {lid : ℕ} {h0 : Forest.Shape} (hs0 : Forest.shape calls lid = .ok h0)
    (hsz : calls.size = NC) (hcK : Params.clog2 NC = cK)
    (hkT : calls.foldl (fun m c => max m c.k) 0 = kT)
    (hdesc : ∀ (q : Fin NC) (c : Call), calls[q.val]? = some c → Matches c (desc q))
    (pub : Array Nat) (i : PIn kT cK (F E3.P)) (o : E3.Ext (F E3.P)) (hs : (PlaceAt kT cK NC desc).Spec i o)
    (zb0 : Array E) (hzb : kT + cK ≤ zb0.size)
    (hu : ∀ j (hj : j < kT), E3.toE i.u[j] = readL zb0.toList j)
    (hz : ∀ j (hj : j < cK), E3.toE i.zc[j] = readL zb0.toList (kT + j))
    (theta : E) (hth : E3.toE i.theta = readE theta) :
    E3.toE o = readE (padRow { h0 with pub := pub } theta zb0) := by
  obtain ⟨hc, hN, hK, hT⟩ := shape_nums hs0
  have eK : h0.cK = cK := by rw [hK, hsz, hcK]
  have eT : h0.kT = kT := by rw [hT, hkT]
  have hNC : NC ≤ 16 := by
    unfold Forest.shape at hs0
    obtain ⟨-, -, h⟩ := Tables.ok_of_bind hs0
    obtain ⟨hn, -⟩ := Tables.ok_of_jp h
    rw [hsz] at hn
    simp at hn
    omega
  have e1 : zb0.extract h0.kT (h0.kT + h0.cK) = zb0.extract kT (kT + cK) := by rw [eK, eT]
  unfold padRow
  dsimp only
  rw [e1]
  refine placeAt_of_spec kT cK NC desc (by omega) hk64 { h0 with pub := pub } eK
    (by show h0.NC = NC; rw [hN, hsz]) eT (by show h0.calls.size = NC; rw [hc, hsz])
    (fun q => hdesc q _ (getElem_of_eq hc _ _)) i o hs zb0 (by omega) hu
    _ (by simp; omega) (fun j hj => ?_) theta hth
  rw [hz j hj, readL_extract _ _ _ _ (by omega) (by omega)]

/-! ## Calls, kinds and kT -/

/-- The entry of a mapped list. -/
theorem kind_of_map {α : Type} (f : α → String) (l : List α) (ks : List String)
    (h : l.map f = ks) (q : ℕ) (x : α) (hx : l[q]? = some x) : f x = ks.getD q "" := by
  subst h
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, hx]

/-- The tables' sizes of a list of calls, from the kinds of the call lines. -/
theorem map_k_eq (cl : Array Call) (cs : Array CallD) (kOf : String → ℕ) (hsz : cl.size = cs.size)
    (hk : ∀ (q : ℕ) (c : Call), cl[q]? = some c → ∃ cd : CallD, cs[q]? = some cd ∧ c.k = kOf cd.kind) :
    cl.toList.map (fun c : Call => c.k) = (cs.toList.map (fun cd : CallD => cd.kind)).map kOf := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, Array.getElem?_toList]
  cases h : cl[i]? with
  | none =>
    have : cs[i]? = none := by
      rw [Array.getElem?_eq_none_iff] at h ⊢
      omega
    simp [this]
  | some c =>
    obtain ⟨cd, hcd, hk'⟩ := hk i c h
    simp [hcd, hk']

theorem foldl_k (calls : Array Call) (ks : List ℕ) (h : calls.toList.map (fun c : Call => c.k) = ks) :
    calls.foldl (fun m c => max m c.k) 0 = ks.foldl max 0 := by
  rw [← Array.foldl_toList, ← h, List.foldl_map]

/-- A table's size from its kind: 2^8 rows for R8, 2^16 otherwise (`Lay.callRecord`,
`Head.lookups`). -/
def kOf (kind : String) : ℕ := if kind == "R8" then 8 else 16

/-- The words of an explicit table of 2^16 rows. -/
def wordsOf (rows : Array UInt64) : Fin (2 ^ 16) → F E3.P := fun t => toF (rows.getD t.val 0)

/-! ## The layer group's place `G:2` -/

/-- The kinds of the layer lookup's calls at the stored files. -/
def layerKinds : List String := ["R16", "R16", "R16", "R8", "FC", "FS", "FL", "R16"]

/-- The place description of a layer call by its kind. -/
def layerDescOf (kind : String) : CallDesc 16 :=
  if kind = "FC" then .tab (wordsOf tauFCw)
  else if kind = "FL" then .tab (wordsOf tauFLw)
  else if kind = "FS" then .tab (wordsOf tauFSw)
  else if kind = "R8" then .range 8 (by norm_num)
  else .range 16 (le_refl _)

/-- **The layer place's description at the stored files.** -/
def layerDesc : Fin 8 → CallDesc 16 := fun q => layerDescOf (layerKinds.getD q.val "")

theorem layer_kindsB :
    Values.withY (fun y => y.calls.toList.map (·.kind) == layerKinds) = true := by decide +kernel

/-- The kinds of the layer layout's calls at the stored files (kernel evaluation). -/
theorem layer_kinds : Values.yFull.calls.toList.map (·.kind) = layerKinds :=
  eq_of_beq ((Values.withY_eq _).symm.trans layer_kindsB)

/-- The explicit words of the layer layout at the stored files. -/
theorem taus_stored : Values.yFull.tauFC = tauFCw ∧ Values.yFull.tauFL = tauFLw ∧
    Values.yFull.tauFS = tauFSw := by
  have hy := Closed.layout_stored
  obtain ⟨-, -, -, hL, hS, hC⟩ := tables_of_layout hy
  obtain ⟨hp, hg, hsilu, hfs⟩ := Stored.tables_stored hy
  refine ⟨hC, ?_, ?_⟩
  · rw [hL, hsilu]; rfl
  · rw [hS, hp, if_pos rfl, hg, hfs]; rfl

theorem callRecord_k (y : Layer.Lay) (q : ℕ) (cd : CallD) :
    (y.callRecord q cd).k = kOf cd.kind := by
  unfold Layer.Lay.callRecord kOf; rfl

/-- A layer call matches the description of its kind. -/
theorem layer_matches (y : Layer.Lay) (hC : y.tauFC = tauFCw) (hL : y.tauFL = tauFLw)
    (hS : y.tauFS = tauFSw) (q : ℕ) (cd : CallD) :
    Matches (y.callRecord q cd) (layerDescOf cd.kind) := by
  unfold layerDescOf
  by_cases h1 : cd.kind = "FC"
  · rw [if_pos h1]
    exact ⟨tauFCw, by rw [callRecord_tau_FC y q cd h1, hC], by rw [callRecord_k, h1]; rfl, rfl⟩
  rw [if_neg h1]
  by_cases h2 : cd.kind = "FL"
  · rw [if_pos h2]
    exact ⟨tauFLw, by rw [callRecord_tau_FL y q cd h2, hL], by rw [callRecord_k, h2]; rfl, rfl⟩
  rw [if_neg h2]
  by_cases h3 : cd.kind = "FS"
  · rw [if_pos h3]
    exact ⟨tauFSw, by rw [callRecord_tau_FS y q cd h3, hS], by rw [callRecord_k, h3]; rfl, rfl⟩
  rw [if_neg h3]
  have hτ := callRecord_tau_range y q cd h1 h2 h3
  by_cases h4 : cd.kind = "R8"
  · rw [if_pos h4]
    exact ⟨hτ, by rw [callRecord_k, h4]; rfl⟩
  · rw [if_neg h4]
    refine ⟨hτ, ?_⟩
    rw [callRecord_k]
    unfold kOf
    simp [h4]

theorem layer_size : Values.yFull.cl.size = 8 := by
  have e := congrArg List.length layer_kinds
  simp only [List.length_map, Array.length_toList] at e
  rw [cl_of_layout Closed.layout_stored, Array.size_mapIdx, e]
  rfl

theorem layer_kT : Values.yFull.cl.foldl (fun m c => max m c.k) 0 = 16 := by
  have hm : Values.yFull.cl.toList.map (·.k) = layerKinds.map kOf := by
    rw [← layer_kinds]
    refine map_k_eq _ _ kOf (by rw [cl_of_layout Closed.layout_stored, Array.size_mapIdx])
      fun q c hc => ?_
    rw [cl_getElem? Closed.layout_stored] at hc
    obtain ⟨cd, hcd, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨cd, hcd, callRecord_k _ _ _⟩
  rw [foldl_k _ _ hm]
  decide

/-- **The layer group's place at the stored files** (`G:2`, `Forest.pad y.cl y.fo.pub y.h.lidb` at
y = yFull): the place circuit with 8 calls, cK = 3, kT = 16 and the description `layerDesc`
computes the row of `Forest.pad`, for the shape that `Forest.shape` returns and any pub. -/
theorem layer_place {h0 : Forest.Shape}
    (hs0 : Forest.shape Values.yFull.cl Values.yFull.h.lidb = .ok h0) (pub : Array Nat)
    (i : PIn 16 3 (F E3.P)) (o : E3.Ext (F E3.P)) (hs : (PlaceAt 16 3 8 layerDesc).Spec i o)
    (zb0 : Array E) (hzb : 16 + 3 ≤ zb0.size)
    (hu : ∀ j (hj : j < 16), E3.toE i.u[j] = readL zb0.toList j)
    (hz : ∀ j (hj : j < 3), E3.toE i.zc[j] = readL zb0.toList (16 + j))
    (theta : E) (hth : E3.toE i.theta = readE theta) :
    E3.toE o = readE (padRow { h0 with pub := pub } theta zb0) := by
  obtain ⟨hC, hL, hS⟩ := taus_stored
  refine place_of_shape 16 3 8 layerDesc (by norm_num) hs0 layer_size (by decide) layer_kT
    (fun q c hc => ?_) pub i o hs zb0 hzb hu hz theta hth
  rw [cl_getElem? Closed.layout_stored] at hc
  obtain ⟨cd, hcd, rfl⟩ := Option.map_eq_some_iff.mp hc
  have hk : cd.kind = layerKinds.getD q.val "" :=
    kind_of_map (·.kind) _ _ layer_kinds q.val cd (by rw [Array.getElem?_toList]; exact hcd)
  show Matches _ (layerDescOf (layerKinds.getD q.val ""))
  rw [← hk]
  exact layer_matches _ hC hL hS q.val cd

/-! ## The head's place `H:3` -/

/-- The kinds of the head lookup's calls at the stored files. -/
def headKinds : List String := ["R16", "R16", "R8", "FE", "FE", "FC"]

/-- The place description of a head call by its kind. -/
def headDescOf (kind : String) : CallDesc 16 :=
  if kind = "FC" then .tab (wordsOf tauFCw)
  else if kind = "FE" then .tab (wordsOf Head.tauFEw)
  else if kind = "R8" then .range 8 (by norm_num)
  else .range 16 (le_refl _)

/-- **The head place's description at the stored files.** -/
def headDesc : Fin 6 → CallDesc 16 := fun q => headDescOf (headKinds.getD q.val "")

/-- A test at the head's numbers and calls at the stored shape. -/
def withH (f : OnBytes.Model.Head.HL → List CallD → Bool) : Bool :=
  match OnBytes.Model.Head.numbers HeadStored.hSW with
  | .ok L => (match OnBytes.Model.Head.callsOf HeadStored.hSW L with
    | .ok calls => f L calls
    | .error _ => false)
  | .error _ => false

theorem withH_true {f : OnBytes.Model.Head.HL → List CallD → Bool} (h : withH f = true) :
    ∃ L calls, OnBytes.Model.Head.numbers HeadStored.hSW = .ok L ∧
      OnBytes.Model.Head.callsOf HeadStored.hSW L = .ok calls ∧ f L calls = true := by
  unfold withH at h
  split at h
  · rename_i L hL
    split at h
    · rename_i calls hc
      exact ⟨L, calls, hL, hc, h⟩
    · cases h
  · cases h

theorem head_kindsB : withH (fun _ calls => calls.map (·.kind) == headKinds) = true := by
  decide +kernel

/-- The calls of a head layout that returns are `callsOf` at its numbers. -/
theorem calls_of_layoutH {h : OnBytes.Model.Head.Shape} {tauFC : Array UInt64}
    {L : OnBytes.Model.Head.HL} (hy : OnBytes.Model.Head.layout h tauFC = .ok L) :
    ∃ L0, OnBytes.Model.Head.numbers h = .ok L0 ∧
      OnBytes.Model.Head.callsOf h L0 = .ok L.calls.toList := by
  unfold OnBytes.Model.Head.layout at hy
  obtain ⟨-, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨L0, h0, hy⟩ := Head.ok_of_bind hy
  obtain ⟨calls, hc, hy⟩ := Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨fs, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨kb, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨pub, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Head.ok_of_bind hy
  obtain ⟨-, -, hy⟩ := Head.ok_of_bind hy
  cases hy
  exact ⟨L0, h0, hc⟩

/-- **The kinds of the verifier's head calls at the stored files** (kernel evaluation). -/
theorem head_kinds {L : OnBytes.Model.Head.HL}
    (hy : OnBytes.Model.Head.layout HeadStored.hSW tauFCw = .ok L) :
    L.calls.toList.map (·.kind) = headKinds := by
  obtain ⟨L0, h0, hc⟩ := calls_of_layoutH hy
  obtain ⟨L1, calls, h1, hc1, hf⟩ := withH_true head_kindsB
  rw [h0] at h1
  cases h1
  rw [hc] at hc1
  cases hc1
  exact eq_of_beq hf

/-- What a head call's record is, from its line. -/
theorem head_call {h : OnBytes.Model.Head.Shape} {tauFC : Array UInt64} {L : OnBytes.Model.Head.HL}
    (hy : OnBytes.Model.Head.layout h tauFC = .ok L) {q : ℕ} {c : Call} (hc : L.cl[q]? = some c) :
    ∃ cd, L.calls[q]? = some cd ∧ c.k = kOf cd.kind ∧
      (cd.kind ≠ "FC" → cd.kind ≠ "FE" → c.tau = none) := by
  obtain ⟨cd, hcd, i, rfl⟩ := Head.cl_getElem? hy hc
  refine ⟨cd, hcd, ?_, fun h1 h2 => ?_⟩
  · unfold kOf
    by_cases h1 : cd.kind = "FC"
    · simp [OnBytes.Model.Head.lookups, h1]
    by_cases h2 : cd.kind = "FE"
    · simp [OnBytes.Model.Head.lookups, h2]
    · simp [OnBytes.Model.Head.lookups, h1, h2]
  · simp [OnBytes.Model.Head.lookups, h1, h2]

/-- A head call matches the description of its kind. -/
theorem head_matches {L : OnBytes.Model.Head.HL}
    (hy : OnBytes.Model.Head.layout HeadStored.hSW tauFCw = .ok L) {q : ℕ} {c : Call}
    (hc : L.cl[q]? = some c) {cd : CallD} (hcq : L.calls[q]? = some cd) :
    Matches c (headDescOf cd.kind) := by
  obtain ⟨cd', hcd', hk, hτ⟩ := head_call hy hc
  rw [hcq] at hcd'
  cases hcd'
  unfold headDescOf
  by_cases h1 : cd.kind = "FC"
  · rw [if_pos h1]
    exact ⟨tauFCw, Head.cl_tau_FC hy hc hcq h1, by rw [hk, h1]; rfl, rfl⟩
  rw [if_neg h1]
  by_cases h2 : cd.kind = "FE"
  · rw [if_pos h2]
    obtain ⟨e1, e2, e3⟩ := HeadStored.hSW_FE
    refine ⟨Head.tauFEw, ?_, by rw [hk, h2]; rfl, rfl⟩
    rw [Head.cl_tau_FE hy hc hcq h2, e1, e2, e3]
    rfl
  rw [if_neg h2]
  by_cases h4 : cd.kind = "R8"
  · rw [if_pos h4]
    exact ⟨hτ h1 h2, by rw [hk, h4]; rfl⟩
  · rw [if_neg h4]
    refine ⟨hτ h1 h2, ?_⟩
    rw [hk]
    unfold kOf
    simp [h4]

theorem head_cl_size {L : OnBytes.Model.Head.HL}
    (hy : OnBytes.Model.Head.layout HeadStored.hSW tauFCw = .ok L) : L.cl.size = L.calls.size := by
  obtain ⟨fs, e⟩ := Head.cl_of_layoutH hy
  rw [e, Array.size_mapIdx]
  simp [OnBytes.Model.Head.lookups]

/-- **The head's place at the stored files** (`H:3`, `Forest.pad L.cl L.fs.pub h.LIDB`): for every
head layout L that the verifier returns there, the place circuit with 6 calls, cK = 3, kT = 16 and
the description `headDesc` computes the row of `Forest.pad`, for the shape that `Forest.shape`
returns and any pub. -/
theorem head_place {L : OnBytes.Model.Head.HL}
    (hy : OnBytes.Model.Head.layout (Verify.headShape Stored.PWc Values.yFull) Values.yFull.tauFC =
      .ok L)
    {lid : ℕ} {h0 : Forest.Shape} (hs0 : Forest.shape L.cl lid = .ok h0) (pub : Array Nat)
    (i : PIn 16 3 (F E3.P)) (o : E3.Ext (F E3.P)) (hs : (PlaceAt 16 3 6 headDesc).Spec i o)
    (zb0 : Array E) (hzb : 16 + 3 ≤ zb0.size)
    (hu : ∀ j (hj : j < 16), E3.toE i.u[j] = readL zb0.toList j)
    (hz : ∀ j (hj : j < 3), E3.toE i.zc[j] = readL zb0.toList (16 + j))
    (theta : E) (hth : E3.toE i.theta = readE theta) :
    E3.toE o = readE (padRow { h0 with pub := pub } theta zb0) := by
  have hy' := HeadStored.layout_closed hy
  have hkinds := head_kinds hy'
  have hcs : L.calls.size = 6 := by
    have e := congrArg List.length hkinds
    simp only [List.length_map, Array.length_toList] at e
    rw [e]; rfl
  have hm : L.cl.toList.map (·.k) = headKinds.map kOf := by
    rw [← hkinds]
    refine map_k_eq _ _ kOf (head_cl_size hy') fun q c hc => ?_
    obtain ⟨cd, hcd, hk, -⟩ := head_call hy' hc
    exact ⟨cd, hcd, hk⟩
  refine place_of_shape 16 3 6 headDesc (by norm_num) hs0 (by rw [head_cl_size hy', hcs])
    (by decide) (by rw [foldl_k _ _ hm]; decide) (fun q c hc => ?_) pub i o hs zb0 hzb hu hz theta hth
  obtain ⟨cd, hcd, -, -⟩ := head_call hy' hc
  have hk : cd.kind = headKinds.getD q.val "" :=
    kind_of_map (·.kind) _ _ hkinds q.val cd (by rw [Array.getElem?_toList]; exact hcd)
  show Matches _ (headDescOf (headKinds.getD q.val ""))
  rw [← hk]
  exact head_matches hy' hc hcd

/-! ## The attention group's place `A:2` -/

/-- The kinds of the attention lookup's calls at the stored files (one line each: the shift list
is [8]). -/
def attKinds : List Attention.Table := [.kr, .kfd, .r16, .wh]

/-- The place description of an attention call by its kind, at shift 8 and the library's
exponentials `refL` (S = 12, rx = 8, kFD = 16, ldh = 7). -/
def attDescOf : Attention.Table → CallDesc 16
  | .kr => .tab (wordsOf (Att.rowsOf 16 (Attention.rowKR 8)))
  | .wh => .tab (wordsOf (Att.rowsOf 16 Attention.rowWH))
  | .kfd => .tab (wordsOf (Att.rowsOf 16 (Attention.rowKFD OnBytes.Road.L5.refL.toArray
      (Attention.shdOf 2307 Closed.smaxW 8) 8)))
  | .r16 => .range 16 (le_refl _)

/-- **The attention place's description at the stored files.** -/
def attDesc : Fin 4 → CallDesc 16 := fun q => attDescOf (attKinds.getD q.val .r16)

/-- The call lines of the stored parameter file's attention, by kernel evaluation. -/
theorem att_linesB :
    (Attention.readLines Stored.PWc.polCallsA).map (fun l => l.map (·.kind)) = .ok attKinds := by
  decide +kernel

theorem att_lines {l : List Attention.Line} (h : Attention.readLines Stored.PWc.polCallsA = .ok l) :
    l.map (·.kind) = attKinds := by
  have e := att_linesB
  rw [h] at e
  exact Except.ok.inj e

/-- With one shift, a line gives one call, of the line's kind. -/
theorem flat_kinds (ls : List Attention.Line) :
    (ls.flatMap (Attention.expandLine [8])).map (·.2.1) = ls.map (·.kind) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.map_cons]
    unfold Attention.expandLine
    split <;> rfl

theorem getD_of_map {α β : Type} (f : α → β) (l : List α) (ks : List β) (d : β)
    (h : l.map f = ks) (q : ℕ) (x : α) (hx : l[q]? = some x) : f x = ks.getD q d := by
  subst h
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, hx]

theorem mapM_length {α β : Type} (f : α → Except String β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → r.length = l.length
  | [], r, h => by
    rw [List.mapM_nil] at h
    cases h
    rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b0, -, h⟩ := Att.ok_of_bind h
    obtain ⟨r1, h1, h⟩ := Att.ok_of_bind h
    cases h
    simp [mapM_length f l r1 h1]

/-- What `shapeHid` hands the plan: the shape's calls, each with its number of trees set. -/
theorem hidS_calls {lid : ℕ} {cf : Attention.Cfg} {S' : Attention.Shape} {fs : Forest.Shape}
    (h : Attention.shapeHid lid cf = .ok (S', fs)) :
    ∃ A, Attention.shape cf = .ok A ∧ ∃ io : Array ℕ,
      S'.calls = A.calls.mapIdx fun q c => { c with call := { c.call with iota := io.getD q 0 } } := by
  unfold Attention.shapeHid at h
  obtain ⟨A, hA, h⟩ := Att.ok_of_bind h
  obtain ⟨fh, -, h⟩ := Att.ok_of_bind h
  obtain ⟨-, h⟩ := Att.ok_of_refuse h
  obtain ⟨kbA, -, h⟩ := Att.ok_of_bind h
  obtain ⟨counted, -, h⟩ := Att.ok_of_bind h
  obtain ⟨-, -, h⟩ := Att.ok_of_bind h
  have e := (Prod.mk.inj (Except.ok.inj h)).1
  subst e
  exact ⟨A, hA, fh.iota, rfl⟩

/-- A call of an attention shape at the stored configuration matches the description of its
kind. -/
theorem att_matches {cf : Attention.Cfg} {A : Attention.Shape} (hA : Attention.shape cf = .ok A)
    (hS : cf.S = 12) (hr : cf.rx = 8) (hK : cf.kFD = 16) (hsh : ∀ x ∈ cf.sh.toList, x = 8)
    (hldh : cf.ldh = 7) {q : ℕ} {a : Attention.ACall} (ha : A.calls[q]? = some a) (i : ℕ) :
    Matches { a.call with iota := i } (attDescOf a.kind) ∧ a.call.k = 16 := by
  obtain ⟨hτ, hk⟩ := Att.call_of_shape hA ha
  have hk16 : a.call.k = 16 := by rw [hk]; split <;> [exact hK; rfl]
  refine ⟨?_, hk16⟩
  cases e : a.kind with
  | kr =>
    have h8 := hsh _ (Stored.sh_mem hA ha (by rw [e]; rfl))
    refine ⟨Att.rowsOf 16 (Attention.rowKR 8), ?_, hk16, rfl⟩
    show a.call.tau = _
    rw [hτ, e, h8]
    rfl
  | wh =>
    refine ⟨Att.rowsOf 16 Attention.rowWH, ?_, hk16, rfl⟩
    show a.call.tau = _
    rw [hτ, e]
    rfl
  | kfd =>
    have h8 := hsh _ (Stored.sh_mem hA ha (by rw [e]; rfl))
    have ht := Att.tt_ref hA hS hr
    have hsz : OnBytes.Road.L5.refL.toArray.size = 2307 := by
      rw [List.size_toArray, OnBytes.Road.L5.refL_length]
    have hsm : Att.smOf cf = Closed.smaxW := by unfold Att.smOf Closed.smaxW; rw [hldh]
    refine ⟨Att.rowsOf 16 (Attention.rowKFD OnBytes.Road.L5.refL.toArray
      (Attention.shdOf 2307 Closed.smaxW 8) 8), ?_, hk16, rfl⟩
    show a.call.tau = _
    rw [hτ, e, h8, ht]
    unfold Att.tauOfKind
    rw [hsz, hsm, hK]
  | r16 =>
    refine ⟨?_, hk16⟩
    show a.call.tau = none
    rw [hτ, e]
    rfl

/-- The calls of a plan's lookup at the stored configuration: four, of tables of 2^16 rows, each
matching `attDesc`. -/
theorem plan_calls {cf : Attention.Cfg} {lid : ℕ} {X : Attention.Plan}
    (hhid : Attention.shapeHid lid cf = .ok (X.S, X.fs))
    (hS : cf.S = 12) (hr : cf.rx = 8) (hK : cf.kFD = 16) (hsh : ∀ x ∈ cf.sh.toList, x = 8)
    (hldh : cf.ldh = 7) (hshs : Att.shsOf cf = [8]) (hlines : cf.lines.map (·.kind) = attKinds) :
    (X.S.calls.map (·.call)).size = 4 ∧
      (X.S.calls.map (·.call)).foldl (fun m c => max m c.k) 0 = 16 ∧
      ∀ (q : Fin 4) (c : Call), (X.S.calls.map (·.call))[q.val]? = some c → Matches c (attDesc q) := by
  obtain ⟨A, hA, io, eS⟩ := hidS_calls hhid
  obtain ⟨calls, hM, eA⟩ := Att.calls_of_shape hA
  rw [hshs] at hM
  have hlen : calls.length = 4 := by
    rw [mapM_length _ _ _ hM]
    have e1 := congrArg List.length (flat_kinds cf.lines)
    have e2 := congrArg List.length hlines
    simp only [List.length_map] at e1 e2
    rw [e1, e2]; rfl
  have hsz : (X.S.calls.map (·.call)).size = 4 := by
    rw [Array.size_map, eS, Array.size_mapIdx, eA, List.size_toArray, hlen]
  -- each entry
  have hent : ∀ (q : ℕ) (c : Call), (X.S.calls.map (·.call))[q]? = some c →
      ∃ a, A.calls[q]? = some a ∧ c = { a.call with iota := io.getD q 0 } := by
    intro q c hc
    rw [Array.getElem?_map, eS, Array.getElem?_mapIdx] at hc
    simp only [Option.map_map, Option.map_eq_some_iff, Function.comp] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    exact ⟨a, ha, rfl⟩
  refine ⟨hsz, ?_, fun q c hc => ?_⟩
  · have hm : (X.S.calls.map (·.call)).toList.map (fun c : Call => c.k) = List.replicate 4 16 := by
      apply List.ext_getElem (by simpa using hsz)
      intro j h1 h2
      simp only [List.getElem_map, List.getElem_replicate, Array.getElem_toList]
      have hj : j < (X.S.calls.map (·.call)).size := by simpa using h1
      obtain ⟨a, ha, e⟩ := hent j _ (Array.getElem?_eq_getElem hj)
      rw [e]
      exact (att_matches hA hS hr hK hsh hldh ha 0).2
    rw [foldl_k _ _ hm]
    decide
  · obtain ⟨a, ha, rfl⟩ := hent q.val c hc
    have hk : a.kind = attKinds.getD q.val .r16 := by
      rw [eA, List.getElem?_toArray] at ha
      obtain ⟨x, hx, hl⟩ := Att.mapM_getElem? _ _ _ hM q.val a ha
      rw [(Att.layCall_eq hl).1]
      exact getD_of_map (·.2.1) _ _ _ ((flat_kinds cf.lines).trans hlines) q.val x hx
    show Matches _ (attDescOf (attKinds.getD q.val .r16))
    rw [← hk]
    exact (att_matches hA hS hr hK hsh hldh ha _).1

/-- The row of `Forest.pad` at a list of calls, computed by the place circuit. -/
def RowOK (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT) (calls : Array Call) : Prop :=
  ∀ (lid : ℕ) (h0 : Forest.Shape), Forest.shape calls lid = .ok h0 →
    ∀ (pub : Array Nat) (i : PIn kT cK (F E3.P)) (o : E3.Ext (F E3.P)),
    (PlaceAt kT cK NC desc).Spec i o →
    ∀ (zb0 : Array E), kT + cK ≤ zb0.size →
    (∀ j (hj : j < kT), E3.toE i.u[j] = readL zb0.toList j) →
    (∀ j (hj : j < cK), E3.toE i.zc[j] = readL zb0.toList (kT + j)) →
    ∀ (theta : E), E3.toE i.theta = readE theta →
    E3.toE o = readE (padRow { h0 with pub := pub } theta zb0)

theorem rowOK_of (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT) (hk64 : kT ≤ 64)
    {calls : Array Call} (hsz : calls.size = NC) (hcK : Params.clog2 NC = cK)
    (hkT : calls.foldl (fun m c => max m c.k) 0 = kT)
    (hdesc : ∀ (q : Fin NC) (c : Call), calls[q.val]? = some c → Matches c (desc q)) :
    RowOK kT cK NC desc calls :=
  fun _ _ hs0 pub i o hs zb0 hzb hu hz theta hth =>
    place_of_shape kT cK NC desc hk64 hs0 hsz hcK hkT hdesc pub i o hs zb0 hzb hu hz theta hth

theorem klSh_4 {s : Layer.Scales}
    (hs : Layer.scalesOf (Verify.layerShape Stored.PWc) OnBytes.Tie.Pv.Plan.scalesF.toArray = .ok s)
    {g : ℕ} (hg : g < 12) :
    ((Array.range 4).map fun lam => s.klSh (g * 4 + lam)).toList = [8, 8, 8, 8] := by
  have e : ∀ lam, lam < 4 → s.klSh (g * 4 + lam) = 8 := fun lam hl =>
    Stored.klSh_stored hs _ (by omega)
  simp only [Array.toList_map, Array.toList_range]
  show [s.klSh (g * 4 + 0), s.klSh (g * 4 + 1), s.klSh (g * 4 + 2), s.klSh (g * 4 + 3)] = _
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]

/-- **The attention groups' places at the stored files** (`A:2`, `Forest.pad (P.S.calls.map
(·.call)) P.fs.pub P.lid`): the configuration returns with twelve plans, and for each plan the
place circuit with 4 calls (KR, KFD, R16, WH), cK = 2, kT = 16 and the description `attDesc`
computes the row of `Forest.pad`. -/
theorem att_place : ∃ (s : Layer.Scales) (l : List Attention.Line) (ps : List Attention.Plan),
    VerifiableInference.PlanWritten.Attention.configO secondHashFunction AttAtW.PW Values.yFull s (AttAtW.mqOf Values.yFull) = .ok { plans := ps.toArray, hCallsA := VerifiableInference.PlanWritten.Attention.callsDigestO secondHashFunction l } ∧
    ps.length = 12 ∧
    ∀ X ∈ ps, RowOK 16 2 4 attDesc (X.S.calls.map (·.call)) := by
  obtain ⟨s, hs⟩ := Closed.scales_W
  obtain ⟨l, ps, hl, hps, hlen, -, hcfg⟩ := AttAtW.config_returns secondHashFunction
    Closed.base_noFill Closed.shapeNoAsk_W Closed.planeCols_W hs Closed.expHeld_W
  refine ⟨s, l, ps, by rw [← Closed.yFull_eq]; exact hcfg, hlen, fun X hX => ?_⟩
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp hX
  obtain ⟨g', hg', hgX⟩ := Att.mapM_getElem? _ _ _ hps g X hg
  have hg12 : g < 12 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hg).1
  rw [List.getElem?_range hg12] at hg'
  cases hg'
  have hA : attB (some OnBytes.Road.L5.refL.toArray) 4096 AttAtW.PW
      (AttAtW.lookC Values.yBase Values.foW Values.kbmW) s = true := by
    unfold AttAtW.lookC
    rw [AttAtW.attB_look]
    have h1 := AttLaws.onOk_ok AttAtW.attB_W Closed.base_noFill
    have h2 := AttLaws.onOk_ok h1 hs
    exact h2
  have hN : (AttAtW.lookC Values.yBase Values.foW Values.kbmW).NGr = 12 := by
    have h := AttLaws.onOk_ok AttAtW.twelve_W Closed.base_noFill
    exact beq_iff_eq.mp h
  have hgm : g ∈ List.range (AttAtW.lookC Values.yBase Values.foW Values.kbmW).NGr := by
    rw [hN]; exact List.mem_range.mpr hg12
  have hc := AttLaws.att_at hA hl hgm
  have hgrp : Attention.group AttAtW.PW (AttAtW.lookC Values.yBase Values.foW Values.kbmW) s
      (AttAtW.mqOf (AttAtW.lookC Values.yBase Values.foW Values.kbmW)) l g = .ok X := by
    rw [AttLaws.group_eq _ _ _ _ _ _ _ fun cf hcf => (hc cf hcf).2]
    exact hgX
  obtain ⟨cf, hf, hp, -⟩ := OnBytes.Road.L5.group_plan hgrp
  obtain ⟨hhid, -⟩ := OnBytes.Road.L5.plan_shape hp
  have hlam : (AttAtW.lookC Values.yBase Values.foW Values.kbmW).Lam = 4 := by
    have h := AttLaws.onOk_ok Closed.lam_W Closed.base_noFill
    exact beq_iff_eq.mp h
  obtain ⟨c1, c2, c3, c4⟩ := Stored.cfg_stored (y := AttAtW.lookC Values.yBase Values.foW Values.kbmW)
    hf hs (by rw [hlam]; omega)
  have hldh : cf.ldh = 7 := by
    rw [Closed.fill_ldh hf]
    have h := AttLaws.onOk_ok Closed.ldh_W Closed.base_noFill
    exact beq_iff_eq.mp h
  obtain ⟨-, -, -, hsh⟩ := Stored.fill_cfg hf
  have hsh4 : cf.sh.toList = [8, 8, 8, 8] := by
    rw [hsh, hlam]
    exact klSh_4 hs hg12
  have hshs : Att.shsOf cf = [8] := by
    unfold Att.shsOf
    rw [hsh4, List.mergeSort_of_pairwise (by decide)]
    decide
  have hlines : cf.lines = l := by
    unfold Attention.fill at hf
    obtain ⟨-, hf⟩ := Att.ok_of_refuse hf
    obtain ⟨-, hf⟩ := Att.ok_of_refuse hf
    cases hf
    rfl
  obtain ⟨p1, p2, p3⟩ := plan_calls hhid c1 c2 c3 c4 hldh hshs (by rw [hlines]; exact att_lines hl)
  exact rowOK_of 16 2 4 attDesc (by norm_num) p1 (by decide) p2 p3

/-! ## The tail's smallness places (`G:7`, `A:7`, `H:8`) -/

/-- The tail lookup's two calls: R10z, a range table of 2^10 rows, and R8d, of 2^8 rows. -/
def tailDesc : Fin 2 → CallDesc 10 := fun q =>
  if q.val = 0 then .range 10 (le_refl _) else .range 8 (by norm_num)

/-- The two calls that `piecesF` lays (`OnBytes/Model/Tail.lean:368–369`): range tables (no
stored rows) of 10 and t2D1 = 8 bits. -/
theorem pieces_calls {tl0 tl : HTailF2} (h : tl0.piecesF = .ok tl) :
    tl.z1.call.tau = none ∧ tl.z1.call.k = 10 ∧ tl.z2.call.tau = none ∧ tl.z2.call.k = 8 := by
  unfold HTailF2.piecesF at h
  obtain ⟨bz, -, h⟩ := Tables.ok_of_bind h
  dsimp only at h
  split at h
  · cases h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  obtain ⟨f9, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨r, -, h⟩ := Tables.ok_of_bind h
  obtain ⟨-, -, h⟩ := Tables.ok_of_bind h
  cases h
  exact ⟨rfl, rfl, rfl, t2D1_eq⟩

/-- **The tail's place**: for the calls that `piecesF` lays, the place circuit with 2 calls,
cK = 1, kT = 10 and the description `tailDesc` computes the row of `Forest.pad` (Tail.lean:724). -/
theorem tail_place {tl0 tl : HTailF2} (h : tl0.piecesF = .ok tl) :
    RowOK 10 1 2 tailDesc #[tl.z1.call, tl.z2.call] := by
  obtain ⟨t1, k1, t2, k2⟩ := pieces_calls h
  refine rowOK_of 10 1 2 tailDesc (by norm_num) rfl (by decide) ?_ fun q c hc => ?_
  · show max (max 0 tl.z1.call.k) tl.z2.call.k = 10
    rw [k1, k2]
    rfl
  · match q, hc with
    | ⟨0, _⟩, hc =>
      cases hc
      exact ⟨t1, k1⟩
    | ⟨1, _⟩, hc =>
      cases hc
      exact ⟨t2, k2⟩

end FlashVerify.Tables.PlaceS
