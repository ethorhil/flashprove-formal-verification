import FlashVerify.Lane.Lookup.K8SecondAll

/-! The second self-test circuit as a family indexed by the PUBLIC NUMBERS only.

`secondCircuit p tl F g jo nbW W` (K8SecondAll) takes whole per-proof records and a free plan
as family parameters. Here the family parameter is one `P : SecondPub`, which holds no field
element and no per-proof size: the public numbers the rules read. The array sizes the rules
read are `sizesFor P`, the sizes the verifier's shape guards demand. The records handed to
`secondCircuit` are skeletons built from P alone (zero-filled arrays), and the plan
`secondPlanOf P` makes every field-element operand a source cell, so the per-proof values enter
only through cells and `SecondBindingR`.

`secondRules_eq`: two records with the same P and the sizes P demands give the same rules.
`pubOf_skel`, `sizesAre_skel`: the skeletons are such records.
`secondP_soundness`: the P-indexed circuit gives the upstream second self-test. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Weights
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2 Arith Checks
open VerifiableInference.Desc.First.TailClaims
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! ### The shape -/

/-- The routing of one table: which matrix, which vector (U1 or U3), segment length. -/
structure FunRoute where
  mat : Nat := 0
  tree : Nat := 0
  len : Nat := 0
deriving Inhabited

def funRoute (f : HFun) : FunRoute := ⟨f.mat, f.tree, f.len⟩

/-- The lengths of one virtual row's two weight vectors. -/
structure RowSh where
  coef : Nat := 0
  L : Nat := 0
deriving Inhabited

def rowSh (r : HRow) : RowSh := ⟨r.coef.size, r.L.size⟩

/-- The fields of a lookup call that the rules read: the call's name, n, iota, k, kappa, fn,
t0, and its pieces (every field of a piece is read). Not read: `Call.tau`, `Call.pub`,
`Call.heavy`. -/
structure CallPub where
  name : String := ""
  n : Nat := 0
  iota : Nat := 0
  k : Nat := 0
  kappa : Nat := 0
  fn : Nat := 0
  t0 : Nat := 0
  pieces : Array OnBytes.Model.Piece := #[]

def callPub (c : CallZ) : CallPub :=
  ⟨c.call.name, c.call.n, c.call.iota, c.call.k, c.call.kappa, c.call.fn, c.call.t0, c.pieces⟩
def CallPub.toZ (c : CallPub) : CallZ :=
  { call :=
      { name := c.name, n := c.n, iota := c.iota, k := c.k, kappa := c.kappa, fn := c.fn,
        t0 := c.t0 }
    pieces := c.pieces }

/-- The fields of a matrix that the rules read: its rows of cells `m` and columns `k`. -/
structure MatPub where
  m : Nat := 0
  k : Nat := 0

def matPub (M : TMat) : MatPub := ⟨M.m, M.k⟩
def MatPub.toMat (M : MatPub) : TMat := { m := M.m, k := M.k }

/-- The fields of the lookup's public numbers (`HTailF2.f9`) that the rules read. Not read:
`calls`, `callOf`, `pub`. -/
structure F9Pub where
  dT : Nat
  kT : Nat
  NT : Nat
  rK : Nat
  NC : Nat
  cK : Nat
  iota : Array Nat
  first : Array Nat

def f9Pub (h : Forest.Shape) : F9Pub := ⟨h.dT, h.kT, h.NT, h.rK, h.NC, h.cK, h.iota, h.first⟩
def F9Pub.toShape (h : F9Pub) : Forest.Shape :=
  { dT := h.dT, kT := h.kT, NT := h.NT, rK := h.rK, NC := h.NC, cK := h.cK, iota := h.iota,
    first := h.first }

/-- The fields of a symbol-array shape that the rules read. Not read: `cJ`, `aX`, `a`. -/
structure ShpPub where
  m : Nat := 0
  k : Nat := 0
  mS : Nat := 0
  J : Nat := 0
  R : Nat := 0
  Rd : Nat := 0
  Rr : Nat := 0
  K1 : Nat := 0
  Kc : Nat := 0

def shpPub (s : ShP) : ShpPub := ⟨s.m, s.k, s.mS, s.J, s.R, s.Rd, s.Rr, s.K1, s.Kc⟩
def ShpPub.toShP (s : ShpPub) : ShP :=
  { m := s.m, k := s.k, mS := s.mS, J := s.J, R := s.R, Rd := s.Rd, Rr := s.Rr, K1 := s.K1,
    Kc := s.Kc }

/-- The PUBLIC numbers that the second self-test's rules read. Every field is a number, a name
or a list of numbers of the configuration (R4.9) or the plan (R4.3): `tau`, `lidb`, `mz`, `NM`,
`mats` (each matrix's m and k), `off`, `gtTree`, `tieObj`, `ZZ` and `BZ` (indices of two arrays),
`z1`, `z2` (each call's name, n, iota, k, kappa, fn, t0 and pieces), `f9` (dT, kT, NT, rK, NC,
cK, iota, first), `shp` (m, k, mS, J, R, Rd, Rr, K1, Kc of each symbol-array shape),
`nX4Laid`, `funs` (table routing: matrix, vector, segment length; NOT `phi`),
`planClaims` (Fork.planClaimsF), `jo` (the key-vector claim's index), `nbW`, `W` (the expected
pieces). None holds a field element. Each field is a projection that some rule or guard reads
(`secondRules_eq` is proved from exactly these); no unread field of a record is kept.

INSTANTIATION OBLIGATION: the door hypothesis `pubOf ... = P` sets this static parameter to
the run's numbers. Upstream (OnBytes/Model/Hide.lean:192) the caller must tie these numbers to
the parameter bytes that the strict reader hashes. That is sound only because they are public;
tracing each field to R4.3/R4.9 at the stored files is STILL OPEN. -/
structure SecondPub where
  tau : Nat
  lidb : Nat
  mz : Nat
  NM : Nat
  mats : Array MatPub
  off : Array Nat
  gtTree : Array Nat
  tieObj : Array Nat
  ZZ : Nat
  BZ : Nat
  z1 : CallPub
  z2 : CallPub
  f9 : F9Pub
  shp : Array ShpPub
  nX4Laid : Nat
  funs : Array FunRoute
  planClaims : Nat
  jo : Nat
  nbW : Nat
  W : List Want

def pubOf (tl : HTailF2) (F : Fork) (jo nbW : Nat) (W : List Want) : SecondPub :=
  ⟨tl.tau, tl.lidb, tl.mz, tl.NM, tl.mats.map matPub, tl.off, tl.gtTree, tl.tieObj, tl.ix.ZZ,
    tl.ix.BZ, callPub tl.z1, callPub tl.z2, f9Pub tl.f9, tl.shp.map shpPub, tl.nX4Laid,
    tl.funs.map funRoute, F.planClaimsF, jo, nbW, W⟩

/-! ### Numbers derived from P -/

def callP (P : SecondPub) (q : Nat) : CallPub := if q == 0 then P.z1 else P.z2
def lKB (P : SecondPub) : Nat := P.f9.kT + P.f9.cK
def dWP (P : SecondPub) : Nat := min P.z1.n P.lidb
def ioP (P : SecondPub) : Nat := P.z1.n - dWP P
def mS2 (P : SecondPub) (mu : Nat) : Nat := ((P.mats.getD mu {}).m + 2) / 3
def zzIdx (P : SecondPub) : List Nat := P.W.map (·.row) ++ [2 * P.nbW, 2 * P.nbW + 1]

/-- The tables that the reads use (readShapeHeld's filter). -/
def readH (n : Nat) (f : HFun) : Bool := decide (f.mat < n) && (f.tree == 0 || f.tree == 2)
def readRt (n : Nat) (r : FunRoute) : Bool := decide (r.mat < n) && (r.tree == 0 || r.tree == 2)
def readRF {α : Type} (n : Nat) (f : ReadFunction α) : Bool :=
  decide (f.mat < n) && (f.tree == 0 || f.tree == 2)

/-- What the tie guard reads of a symbol array. -/
structure GtSh where
  kind : HKind
  n : Nat
  R : Nat
  K : Nat
  c : Nat
  L : Nat

def gtSh (T : HTree) : GtSh :=
  ⟨T.kind, T.rows.size, T.R, T.K, (T.rows.getD 0 {}).coef.size, (T.rows.getD 0 {}).L.size⟩
def gtFor (P : SecondPub) (mu : Nat) : GtSh :=
  ⟨.symbols, 1, (P.shp.getD mu {}).Rr, (P.shp.getD mu {}).Kc, (P.shp.getD mu {}).Rr,
    (P.shp.getD mu {}).k⟩

/-! ### The sizes -/

/-- The SIZES of the per-proof arrays that the rules and guards read, and nothing else: the ZZ
array's name, R, K and number of rows, and the weight-vector lengths of its rows `zzIdx` (the
pieces' rows, the reads' row 2nbW, the ties' row 2nbW+1); the BZ array's R, K, number of rows
and rows 0..2; for each matrix mu < NM the symbol array `gtTree[mu]` (`GtSh`); the heard
lengths `e`, `zy`, `zx`, `zb0`, `zb1`, `zk[0]`, `zk[1]`; `gamX.size`, `gamV.size` and, for
mu < NM, the lengths of `gamX[mu]`, `gamV[mu]`, `rowX[mu]`, `loX[mu]`; and `phi`'s length for
each table the reads use (`readH`). Every one is a quantity that a shape guard of the second
self-test compares with a function of the public numbers; `sizesFor P` is that function. -/
structure SecondSizes where
  zzName : String
  zzR : Nat
  zzK : Nat
  zzN : Nat
  zzRows : List RowSh
  bzR : Nat
  bzK : Nat
  bzN : Nat
  bzRows : List RowSh
  gt : List GtSh
  e : Nat
  zy : Nat
  zx : Nat
  zb0 : Nat
  zb1 : Nat
  zk0 : Nat
  zk1 : Nat
  gamXn : Nat
  gamVn : Nat
  gamX : List Nat
  gamV : List Nat
  rowX : List Nat
  loX : List Nat
  phi : Array Nat

def sizesOf (tl : HTailF2) (F : Fork) (g : Forest.Heard) (nbW : Nat) (W : List Want) :
    SecondSizes :=
  let Z := F.trees.getD tl.ix.ZZ {}
  let B := F.trees.getD tl.ix.BZ {}
  ⟨Z.name, Z.R, Z.K, Z.rows.size,
    (W.map (·.row) ++ [2 * nbW, 2 * nbW + 1]).map (fun r => rowSh (Z.rows.getD r {})),
    B.R, B.K, B.rows.size, (List.range 3).map (fun r => rowSh (B.rows.getD r {})),
    (List.range tl.NM).map (fun mu => gtSh (F.trees.getD (tl.gtTree.getD mu 0) {})),
    g.e.size, g.zy.size, g.zx.size, g.zb0.size, g.zb1.size,
    (g.zk.getD 0 #[]).size, (g.zk.getD 1 #[]).size, tl.gamX.size, tl.gamV.size,
    (List.range tl.NM).map (fun mu => (tl.gamX.getD mu #[]).size),
    (List.range tl.NM).map (fun mu => (tl.gamV.getD mu #[]).size),
    (List.range tl.NM).map (fun mu => (tl.rowX.getD mu #[]).size),
    (List.range tl.NM).map (fun mu => (tl.loX.getD mu #[]).size),
    (tl.funs.filter (readH tl.NM)).map (·.phi.size)⟩

/-- The sizes that the second self-test's shape guards demand, as functions of the public
numbers (upstream OnBytes/Model/Tail.lean:1271-1530): forestHeld (e, zy, zx), callHeld
(zk[q] = n of call q), shapeGuards and piecesTile (ZZ), tieShapeHeld (symbol arrays, gamX,
gamV, rowX, loX), planesShapeHeld (BZ, zb0, zb1), readShapeHeld (phi = len for read tables). -/
def sizesFor (P : SecondPub) : SecondSizes :=
  ⟨"ZZ", P.tau, 2 * P.mz, 2 * P.nbW + 2, (zzIdx P).map (fun _ => ⟨P.tau, 2 * P.mz⟩),
    32, 2 ^ lKB P, 3, (List.range 3).map (fun _ => ⟨32, 2 ^ lKB P⟩),
    (List.range P.NM).map (gtFor P),
    2, ioP P + 1, dWP P, 5 + lKB P, 5 + lKB P, P.z1.n, P.z2.n, P.NM, P.NM,
    (List.range P.NM).map (fun mu => (P.shp.getD mu {}).k),
    (List.range P.NM).map (fun mu => (P.shp.getD mu {}).k),
    (List.range P.NM).map (mS2 P), (List.range P.NM).map (fun _ => 1),
    (P.funs.filter (readRt P.NM)).map (·.len)⟩

/-! ### Pointwise forms -/

/-- `pubOf ... = P`, as rewrite rules. -/
structure PubAre (tl : HTailF2) (F : Fork) (P : SecondPub) : Prop where
  tau : tl.tau = P.tau
  lidb : tl.lidb = P.lidb
  mz : tl.mz = P.mz
  NM : tl.NM = P.NM
  nX4Laid : tl.nX4Laid = P.nX4Laid
  off : tl.off = P.off
  gtTree : tl.gtTree = P.gtTree
  tieObj : tl.tieObj = P.tieObj
  ZZ : tl.ix.ZZ = P.ZZ
  BZ : tl.ix.BZ = P.BZ
  planClaims : F.planClaimsF = P.planClaims
  cname : ∀ q, (tl.zOf q).call.name = (callP P q).name
  cn : ∀ q, (tl.zOf q).call.n = (callP P q).n
  ciota : ∀ q, (tl.zOf q).call.iota = (callP P q).iota
  ck : ∀ q, (tl.zOf q).call.k = (callP P q).k
  ckappa : ∀ q, (tl.zOf q).call.kappa = (callP P q).kappa
  cfn : ∀ q, (tl.zOf q).call.fn = (callP P q).fn
  ct0 : ∀ q, (tl.zOf q).call.t0 = (callP P q).t0
  cpieces : ∀ q, (tl.zOf q).pieces = (callP P q).pieces
  z1n : tl.z1.call.n = P.z1.n
  z2n : tl.z2.call.n = P.z2.n
  dT : tl.f9.dT = P.f9.dT
  kT : tl.f9.kT = P.f9.kT
  NT : tl.f9.NT = P.f9.NT
  rK : tl.f9.rK = P.f9.rK
  NC : tl.f9.NC = P.f9.NC
  cK : tl.f9.cK = P.f9.cK
  iota : tl.f9.iota = P.f9.iota
  first : tl.f9.first = P.f9.first
  matm : ∀ i, (tl.mats.getD i {}).m = (P.mats.getD i {}).m
  matk : ∀ i, (tl.mats.getD i {}).k = (P.mats.getD i {}).k
  sm : ∀ i, (tl.shp.getD i {}).m = (P.shp.getD i {}).m
  sk : ∀ i, (tl.shp.getD i {}).k = (P.shp.getD i {}).k
  smS : ∀ i, (tl.shp.getD i {}).mS = (P.shp.getD i {}).mS
  sJ : ∀ i, (tl.shp.getD i {}).J = (P.shp.getD i {}).J
  sR : ∀ i, (tl.shp.getD i {}).R = (P.shp.getD i {}).R
  sRd : ∀ i, (tl.shp.getD i {}).Rd = (P.shp.getD i {}).Rd
  sRr : ∀ i, (tl.shp.getD i {}).Rr = (P.shp.getD i {}).Rr
  sK1 : ∀ i, (tl.shp.getD i {}).K1 = (P.shp.getD i {}).K1
  sKc : ∀ i, (tl.shp.getD i {}).Kc = (P.shp.getD i {}).Kc
  shpSum : tl.shp.foldl (fun n s => n + s.m) 0 = P.shp.foldl (fun n s => n + s.m) 0
  funs : tl.funs.map funRoute = P.funs

/-- `sizesOf ... = sizesFor P`, as rewrite rules. -/
structure SizesAre (tl : HTailF2) (F : Fork) (g : Forest.Heard) (P : SecondPub) : Prop where
  zzName : (F.trees.getD P.ZZ {}).name = "ZZ"
  zzR : (F.trees.getD P.ZZ {}).R = P.tau
  zzK : (F.trees.getD P.ZZ {}).K = 2 * P.mz
  zzN : (F.trees.getD P.ZZ {}).rows.size = 2 * P.nbW + 2
  zzWc : ∀ w ∈ P.W, ((F.trees.getD P.ZZ {}).rows.getD w.row {}).coef.size = P.tau
  zzWL : ∀ w ∈ P.W, ((F.trees.getD P.ZZ {}).rows.getD w.row {}).L.size = 2 * P.mz
  zz4c : ((F.trees.getD P.ZZ {}).rows.getD (2 * P.nbW) {}).coef.size = P.tau
  zz4L : ((F.trees.getD P.ZZ {}).rows.getD (2 * P.nbW) {}).L.size = 2 * P.mz
  zz5c : ((F.trees.getD P.ZZ {}).rows.getD (2 * P.nbW + 1) {}).coef.size = P.tau
  zz5L : ((F.trees.getD P.ZZ {}).rows.getD (2 * P.nbW + 1) {}).L.size = 2 * P.mz
  bzR : (F.trees.getD P.BZ {}).R = 32
  bzK : (F.trees.getD P.BZ {}).K = 2 ^ lKB P
  bzN : (F.trees.getD P.BZ {}).rows.size = 3
  bzc : ∀ r ∈ List.range 3, ((F.trees.getD P.BZ {}).rows.getD r {}).coef.size = 32
  bzL : ∀ r ∈ List.range 3, ((F.trees.getD P.BZ {}).rows.getD r {}).L.size = 2 ^ lKB P
  gt : ∀ mu ∈ List.range P.NM, gtSh (F.trees.getD (P.gtTree.getD mu 0) {}) = gtFor P mu
  e : g.e.size = 2
  zy : g.zy.size = ioP P + 1
  zx : g.zx.size = dWP P
  zb0 : g.zb0.size = 5 + lKB P
  zb1 : g.zb1.size = 5 + lKB P
  zk0 : (g.zk.getD 0 #[]).size = P.z1.n
  zk1 : (g.zk.getD 1 #[]).size = P.z2.n
  gamXn : tl.gamX.size = P.NM
  gamVn : tl.gamV.size = P.NM
  gamX : ∀ mu ∈ List.range P.NM, (tl.gamX.getD mu #[]).size = (P.shp.getD mu {}).k
  gamV : ∀ mu ∈ List.range P.NM, (tl.gamV.getD mu #[]).size = (P.shp.getD mu {}).k
  rowX : ∀ mu ∈ List.range P.NM, (tl.rowX.getD mu #[]).size = mS2 P mu
  loX : ∀ mu ∈ List.range P.NM, (tl.loX.getD mu #[]).size = 1
  phi : (tl.funs.filter (readH P.NM)).map (·.phi.size) = (P.funs.filter (readRt P.NM)).map (·.len)

theorem getD_map' {α β : Type} (a : Array α) (f : α → β) (d : α) (i : Nat) :
    (a.map f).getD i (f d) = f (a.getD i d) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? <;> rfl

theorem pubAre_of {tl : HTailF2} {F : Fork} {jo nbW : Nat} {W : List Want} {P : SecondPub}
    (h : pubOf tl F jo nbW W = P) : PubAre tl F P := by
  subst h
  have hz (q : Nat) : callP (pubOf tl F jo nbW W) q = callPub (tl.zOf q) := by
    by_cases hq : q == 0 <;> simp [callP, pubOf, HTailF2.zOf, hq]
  have hm (i : Nat) : (pubOf tl F jo nbW W).mats.getD i {} = matPub (tl.mats.getD i {}) :=
    getD_map' tl.mats matPub {} i
  have hs (i : Nat) : (pubOf tl F jo nbW W).shp.getD i {} = shpPub (tl.shp.getD i {}) :=
    getD_map' tl.shp shpPub {} i
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, rfl⟩ <;> (try intro i) <;> (try simp only [hz, hm, hs]) <;> try rfl
  simp only [pubOf, Array.foldl_map, shpPub]

theorem all_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem foldl_congr_mem {α β : Type} {l : List α} {f g : β → α → β}
    (h : ∀ b, ∀ x ∈ l, f b x = g b x) (b : β) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h b a (by simp)]
    exact ih (fun b x hx => h b x (by simp [hx])) _

theorem sizesAre_of {tl : HTailF2} {F : Fork} {g : Forest.Heard} {P : SecondPub}
    (hp : PubAre tl F P) (hs : sizesOf tl F g P.nbW P.W = sizesFor P) : SizesAre tl F g P := by
  simp only [sizesOf, sizesFor, zzIdx, SecondSizes.mk.injEq, hp.ZZ, hp.BZ, hp.NM, hp.gtTree] at hs
  obtain ⟨hzn, hzR, hzK, hzN, hzr, hbR, hbK, hbN, hbr, hgt, he, hzy, hzx, hzb0, hzb1, hzk0, hzk1,
    hgxn, hgvn, hgx, hgv, hrx, hlx, hphi⟩ := hs
  have zr := List.map_inj_left.mp hzr
  have br := List.map_inj_left.mp hbr
  have gr := List.map_inj_left.mp hgt
  have xr := List.map_inj_left.mp hgx
  have vr := List.map_inj_left.mp hgv
  have rr := List.map_inj_left.mp hrx
  have lr := List.map_inj_left.mp hlx
  have zw (w : Want) (hw : w ∈ P.W) := zr w.row (by
    simp only [List.mem_append, List.mem_map]; exact Or.inl ⟨w, hw, rfl⟩)
  have z4 := zr (2 * P.nbW) (by simp)
  have z5 := zr (2 * P.nbW + 1) (by simp)
  exact ⟨hzn, hzR, hzK, hzN, fun w hw => congrArg RowSh.coef (zw w hw),
    fun w hw => congrArg RowSh.L (zw w hw), congrArg RowSh.coef z4, congrArg RowSh.L z4,
    congrArg RowSh.coef z5, congrArg RowSh.L z5, hbR, hbK, hbN,
    fun r hr => congrArg RowSh.coef (br r hr), fun r hr => congrArg RowSh.L (br r hr),
    gr, he, hzy, hzx, hzb0, hzb1, hzk0, hzk1, hgxn, hgvn, xr, vr, rr, lr, hphi⟩

/-! ### Distinct roles -/

/-- The arrays read in different roles are different arrays, and every piece row is a row of
ZZ (or the ZZ rows are empty). A consequence of `SizesAre` (`ok_of`). -/
structure Ok (P : SecondPub) : Prop where
  zb : P.ZZ ≠ P.BZ
  gz : ∀ mu ∈ List.range P.NM, P.gtTree.getD mu 0 ≠ P.ZZ
  gb : ∀ mu ∈ List.range P.NM, P.gtTree.getD mu 0 ≠ P.BZ
  gg : ∀ mu ∈ List.range P.NM, ∀ nu ∈ List.range P.NM,
    P.gtTree.getD mu 0 = P.gtTree.getD nu 0 → gtFor P mu = gtFor P nu
  rows : ∀ w ∈ P.W, w.row < 2 * P.nbW + 2 ∨ (P.tau = 0 ∧ P.mz = 0)

theorem getD_ge {α : Type} {a : Array α} {i : Nat} {d : α} (h : a.size ≤ i) : a.getD i d = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

theorem ok_of {tl : HTailF2} {F : Fork} {g : Forest.Heard} {P : SecondPub}
    (hs : SizesAre tl F g P) : Ok P := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have a := hs.zzN
    rw [e, hs.bzN] at a
    omega
  · intro mu hm e
    have a := congrArg GtSh.n (hs.gt mu hm)
    simp only [gtSh, gtFor, e, hs.zzN] at a
    omega
  · intro mu hm e
    have a := congrArg GtSh.n (hs.gt mu hm)
    simp only [gtSh, gtFor, e, hs.bzN] at a
    omega
  · intro mu hm nu hn e
    rw [← hs.gt mu hm, ← hs.gt nu hn, e]
  · intro w hw
    by_cases hr : w.row < 2 * P.nbW + 2
    · exact Or.inl hr
    · right
      have hc := hs.zzWc w hw
      have hl := hs.zzWL w hw
      have hn : (F.trees.getD P.ZZ {}).rows.size ≤ w.row := by rw [hs.zzN]; omega
      rw [getD_ge hn] at hc hl
      simp only [Array.size_empty] at hc hl
      exact ⟨by omega, by omega⟩

/-! ### Skeletons, built from P -/

def zeros (k : Nat) : Array E := Array.replicate k zeroE
theorem zeros_size (k : Nat) : (zeros k).size = k := Array.size_replicate

def zzTree (P : SecondPub) : HTree :=
  { name := "ZZ", R := P.tau, K := 2 * P.mz,
    rows := Array.replicate (2 * P.nbW + 2) { coef := zeros P.tau, L := zeros (2 * P.mz) } }
def bzTree (P : SecondPub) : HTree :=
  { R := 32, K := 2 ^ lKB P,
    rows := Array.replicate 3 { coef := zeros 32, L := zeros (2 ^ lKB P) } }
def gtTreeP (P : SecondPub) (mu : Nat) : HTree :=
  { kind := .symbols, R := (P.shp.getD mu {}).Rr, K := (P.shp.getD mu {}).Kc,
    rows := #[{ coef := zeros (P.shp.getD mu {}).Rr, L := zeros (P.shp.getD mu {}).k }] }
def treeAt (P : SecondPub) (i : Nat) : HTree :=
  if i = P.ZZ then zzTree P else if i = P.BZ then bzTree P else
    match (List.range P.NM).find? (fun mu => P.gtTree.getD mu 0 == i) with
    | some mu => gtTreeP P mu
    | none => {}
def treeBound (P : SecondPub) : Nat :=
  P.ZZ + P.BZ + ((List.range P.NM).map (P.gtTree.getD · 0)).sum + 1

def skelTl (P : SecondPub) : HTailF2 :=
  { tau := P.tau, lidb := P.lidb, mz := P.mz, NM := P.NM,
    mats := P.mats.map MatPub.toMat, off := P.off, gtTree := P.gtTree,
    tieObj := P.tieObj, ix := { ZZ := P.ZZ, BZ := P.BZ }, z1 := P.z1.toZ,
    z2 := P.z2.toZ, f9 := P.f9.toShape, shp := P.shp.map ShpPub.toShP,
    nX4Laid := P.nX4Laid,
    funs := P.funs.map fun r => { mat := r.mat, tree := r.tree, len := r.len, phi := zeros r.len },
    gamX := (Array.range P.NM).map fun mu => zeros (P.shp.getD mu {}).k,
    gamV := (Array.range P.NM).map fun mu => zeros (P.shp.getD mu {}).k,
    rowX := (Array.range P.NM).map fun mu => zeros (mS2 P mu),
    loX := Array.replicate P.NM (zeros 1) }

def skelF (P : SecondPub) : Fork :=
  { trees := (Array.range (treeBound P)).map (treeAt P), planClaimsF := P.planClaims }

def skelG (P : SecondPub) : Forest.Heard :=
  { shape := {}, leaves := default, e := zeros 2, zy := zeros (ioP P + 1), zx := zeros (dWP P),
    zb0 := zeros (5 + lKB P), zb1 := zeros (5 + lKB P), zk := #[zeros P.z1.n, zeros P.z2.n] }

theorem map_map_id {α β : Type} (a : Array α) (f : α → β) (g : β → α) (h : ∀ x, g (f x) = x) :
    (a.map f).map g = a := by
  simp [Array.map_map, Function.comp_def, h]

theorem pubOf_skel (P : SecondPub) : pubOf (skelTl P) (skelF P) P.jo P.nbW P.W = P := by
  have h4 := map_map_id P.mats MatPub.toMat matPub (fun _ => rfl)
  have h5 := map_map_id P.shp ShpPub.toShP shpPub (fun _ => rfl)
  have h1 := map_map_id P.funs
    (fun r => ({ mat := r.mat, tree := r.tree, len := r.len, phi := zeros r.len } : HFun))
    funRoute (fun _ => rfl)
  have h6 (c : CallPub) : callPub c.toZ = c := rfl
  have h7 (c : F9Pub) : f9Pub c.toShape = c := rfl
  simp only [pubOf, skelTl, skelF, h1, h4, h5, h6, h7]

theorem le_sum_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem skel_getD (P : SecondPub) (i : Nat) (hi : i < treeBound P) :
    (skelF P).trees.getD i {} = treeAt P i := by
  simp [skelF, Array.getD_eq_getD_getElem?, hi]

theorem gt_lt (P : SecondPub) (mu : Nat) (hm : mu ∈ List.range P.NM) :
    P.gtTree.getD mu 0 < treeBound P := by
  have := le_sum_mem (List.mem_map_of_mem (f := fun x => P.gtTree.getD x 0) hm)
  simp only [treeBound]
  simp only at this
  omega

theorem skel_zz (P : SecondPub) : (skelF P).trees.getD P.ZZ {} = zzTree P := by
  rw [skel_getD P _ (by simp only [treeBound]; omega)]
  simp [treeAt]

theorem skel_bz (P : SecondPub) (hok : Ok P) : (skelF P).trees.getD P.BZ {} = bzTree P := by
  rw [skel_getD P _ (by simp only [treeBound]; omega)]
  simp [treeAt, Ne.symm hok.zb]

theorem skel_gt (P : SecondPub) (hok : Ok P) (mu : Nat) (hm : mu ∈ List.range P.NM) :
    gtSh ((skelF P).trees.getD (P.gtTree.getD mu 0) {}) = gtFor P mu := by
  rw [skel_getD P _ (gt_lt P mu hm)]
  simp only [treeAt, if_neg (hok.gz mu hm), if_neg (hok.gb mu hm)]
  cases hf : (List.range P.NM).find? (fun nu => P.gtTree.getD nu 0 == P.gtTree.getD mu 0) with
  | none =>
    have := List.find?_eq_none.mp hf mu hm
    simp at this
  | some nu =>
    have hn := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    rw [← hok.gg nu hn mu hm he]
    simp [gtSh, gtTreeP, gtFor, zeros]

theorem sizesAre_skel (P : SecondPub) (hok : Ok P) :
    SizesAre (skelTl P) (skelF P) (skelG P) P := by
  have zr (r : Nat) (hr : r < 2 * P.nbW + 2 ∨ (P.tau = 0 ∧ P.mz = 0)) :
      rowSh ((zzTree P).rows.getD r {}) = ⟨P.tau, 2 * P.mz⟩ := by
    rcases hr with hr | ⟨h1, h2⟩
    · simp [zzTree, rowSh, Array.getD_eq_getD_getElem?, hr, zeros]
    · by_cases hr : r < 2 * P.nbW + 2
      · simp [zzTree, rowSh, Array.getD_eq_getD_getElem?, hr, zeros]
      · simp [zzTree, rowSh, Array.getD_eq_getD_getElem?, hr, h1, h2]
  have br (r : Nat) (hr : r ∈ List.range 3) :
      rowSh ((bzTree P).rows.getD r {}) = ⟨32, 2 ^ lKB P⟩ := by
    simp only [List.mem_range] at hr
    simp [bzTree, rowSh, Array.getD_eq_getD_getElem?, hr, zeros]
  have gamk (mu : Nat) (hm : mu ∈ List.range P.NM) (k : Nat → Nat) :
      (((Array.range P.NM).map fun nu => zeros (k nu)).getD mu #[]).size = k mu := by
    simp only [List.mem_range] at hm
    simp [Array.getD_eq_getD_getElem?, hm, zeros]
  have hz := skel_zz P
  have hb := skel_bz P hok
  exact ⟨by rw [hz]; rfl, by rw [hz]; rfl, by rw [hz]; rfl, by rw [hz]; simp [zzTree],
    fun w hw => by rw [hz]; exact congrArg RowSh.coef (zr w.row (hok.rows w hw)),
    fun w hw => by rw [hz]; exact congrArg RowSh.L (zr w.row (hok.rows w hw)),
    by rw [hz]; exact congrArg RowSh.coef (zr _ (Or.inl (by omega))),
    by rw [hz]; exact congrArg RowSh.L (zr _ (Or.inl (by omega))),
    by rw [hz]; exact congrArg RowSh.coef (zr _ (Or.inl (by omega))),
    by rw [hz]; exact congrArg RowSh.L (zr _ (Or.inl (by omega))),
    by rw [hb]; rfl, by rw [hb]; rfl, by rw [hb]; simp [bzTree],
    fun r hr => by rw [hb]; exact congrArg RowSh.coef (br r hr),
    fun r hr => by rw [hb]; exact congrArg RowSh.L (br r hr),
    skel_gt P hok,
    by simp [skelG, zeros], by simp [skelG, zeros], by simp [skelG, zeros],
    by simp [skelG, zeros], by simp [skelG, zeros], by simp [skelG, zeros],
    by simp [skelG, zeros], by simp [skelTl], by simp [skelTl],
    fun mu hm => gamk mu hm (fun nu => (P.shp.getD nu {}).k),
    fun mu hm => gamk mu hm (fun nu => (P.shp.getD nu {}).k),
    fun mu hm => gamk mu hm (mS2 P),
    fun mu hm => by
      simp only [List.mem_range] at hm
      simp [skelTl, Array.getD_eq_getD_getElem?, hm, zeros],
    by
      simp only [skelTl, Array.filter_map, Array.map_map]
      have h1 : (readH P.NM ∘ fun r : FunRoute =>
          ({ mat := r.mat, tree := r.tree, len := r.len, phi := zeros r.len } : HFun)) =
          readRt P.NM := rfl
      rw [h1]
      congr 1
      funext r
      simp [zeros]⟩

/-! ### Congruence: two records with the same P and the sizes it demands give the same rules -/

/-- Everything about a table that readShapeHeld reads. -/
def funFull (f : HFun) : Nat × Nat × Nat × Nat := (f.mat, f.tree, f.len, f.phi.size)

/-- readShapeHeld, over the read tables only. -/
def readShapeT (fs : Array (Nat × Nat × Nat × Nat)) (NM : Nat) (mats : Array TMat)
    (nX mz L4 : Nat) : Bool :=
  L4 == 2 * mz &&
    (fs.all fun Fn =>
      let m := (mats.getD Fn.1 {}).m
      m != 0 && Fn.2.2.1 != 0 && m % Fn.2.2.1 == 0 && Fn.2.2.2 == Fn.2.2.1) &&
    fs.foldl (fun q Fn => q + (mats.getD Fn.1 {}).m / Fn.2.2.1) 0 == nX &&
    (List.range NM).foldl (fun n mu => n + (mats.getD mu {}).m) 0 == mz

theorem readShapeHeld_eq (tl : HTailF2) (L4 : Array E) :
    tl.readShapeHeld L4 = readShapeT ((tl.funs.filter (readH tl.NM)).map funFull) tl.NM tl.mats
      tl.nX4Laid tl.mz L4.size := by
  simp only [HTailF2.readShapeHeld, readShapeT, Array.all_map, Array.foldl_map,
    Function.comp_def, funFull]
  rfl

theorem map_funFull (a : Array HFun) :
    a.map funFull = Array.zipWith (fun r k => (r.mat, r.tree, r.len, k))
      (a.map funRoute) (a.map (·.phi.size)) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp [funFull, funRoute]

theorem filt_full {tl : HTailF2} {F : Fork} {g : Forest.Heard} {P : SecondPub}
    (hp : PubAre tl F P) (hs : SizesAre tl F g P) :
    (tl.funs.filter (readH P.NM)).map funFull =
      (P.funs.filter (readRt P.NM)).map fun r => (r.mat, r.tree, r.len, r.len) := by
  have hr : (tl.funs.filter (readH P.NM)).map funRoute = P.funs.filter (readRt P.NM) := by
    rw [← hp.funs, Array.filter_map]
    rfl
  rw [map_funFull, hr, hs.phi]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp

theorem range3_all (f : Nat → Bool) : (List.range 3).all f = (f 0 && f 1 && f 2) := by
  simp [List.range_succ, Bool.and_assoc]

section Congr
variable {tl tl' : HTailF2} {F F' : Fork} {g g' : Forest.Heard} {P : SecondPub}
  (hp : PubAre tl F P) (hs : SizesAre tl F g P) (hp' : PubAre tl' F' P) (hs' : SizesAre tl' F' g' P)
include hp hs hp' hs'

theorem forestHeld_eq : tl.forestHeld g = tl'.forestHeld g' := by
  simp only [HTailF2.forestHeld, hp.dT, hp.kT, hp.NT, hp.rK, hp.iota, hp.first, hp.z1n, hp.z2n,
    hp.lidb, hs.zy, hs.zx, hs.e, hp'.dT, hp'.kT, hp'.NT, hp'.rK, hp'.iota, hp'.first, hp'.z1n,
    hp'.z2n, hp'.lidb, hs'.zy, hs'.zx, hs'.e]

theorem callHeld_eq (nbW : Nat) :
    [0, 1].all (tl.callHeld g nbW) = [0, 1].all (tl'.callHeld g' nbW) := by
  simp only [List.all_cons, List.all_nil, HTailF2.callHeld, hp.cname, hp.cn, hp.ciota, hp.ck,
    hp.ckappa, hp.cfn, hp.ct0, hp.cpieces, hp.lidb, hs.zk0, hs.zk1, hp'.cname, hp'.cn,
    hp'.ciota, hp'.ck, hp'.ckappa, hp'.cfn, hp'.ct0, hp'.cpieces, hp'.lidb, hs'.zk0, hs'.zk1]

theorem piecesTile_eq : tl.piecesTile F P.W = tl'.piecesTile F' P.W := by
  simp only [HTailF2.piecesTile, hp.ZZ, hp.tau, hp.mz, hp.cpieces, hs.zzName, hs.zzR, hs.zzK,
    hp'.ZZ, hp'.tau, hp'.mz, hp'.cpieces, hs'.zzName, hs'.zzR, hs'.zzK]
  congr 1
  apply all_congr_mem
  intro w hw
  simp only [hs.zzWc w hw, hs.zzWL w hw, hs'.zzWc w hw, hs'.zzWL w hw]

theorem tieShapes_eq :
    (List.range tl.NM).all (tl.tieShapeHeld F) = (List.range tl'.NM).all (tl'.tieShapeHeld F') := by
  rw [hp.NM, hp'.NM]
  apply all_congr_mem
  intro mu hm
  have a := hs.gt mu hm
  have b := hs'.gt mu hm
  simp only [gtSh, gtFor, GtSh.mk.injEq] at a b
  simp only [HTailF2.tieShapeHeld, hp.sk, hp.smS, hp.sJ, hp.sR, hp.sRd, hp.sRr, hp.sK1, hp.sKc,
    hp.gtTree, hp.matm, hp.matk, hp.tieObj, hp.planClaims, a.1, a.2.1, a.2.2.1, a.2.2.2.1,
    a.2.2.2.2.1, a.2.2.2.2.2, hs.rowX mu hm, hs.loX mu hm, hs.gamX mu hm, hs.gamV mu hm,
    hp'.sk, hp'.smS, hp'.sJ, hp'.sR, hp'.sRd, hp'.sRr, hp'.sK1, hp'.sKc, hp'.gtTree, hp'.matm,
    hp'.matk, hp'.tieObj, hp'.planClaims, b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1,
    b.2.2.2.2.2, hs'.rowX mu hm, hs'.loX mu hm, hs'.gamX mu hm, hs'.gamV mu hm]

theorem planesShapeHeld_eq : tl.planesShapeHeld F g = tl'.planesShapeHeld F' g' := by
  simp only [HTailF2.planesShapeHeld, HTailF2.bzColumns, range3_all, hp.BZ, hp.kT, hp.cK, hp.NC,
    hs.bzR, hs.bzK, hs.bzN, hs.bzc 0 (by simp), hs.bzc 1 (by simp), hs.bzc 2 (by simp),
    hs.bzL 0 (by simp), hs.bzL 1 (by simp), hs.bzL 2 (by simp), hs.zb0, hs.zb1,
    hp'.BZ, hp'.kT, hp'.cK, hp'.NC, hs'.bzR, hs'.bzK, hs'.bzN, hs'.bzc 0 (by simp),
    hs'.bzc 1 (by simp), hs'.bzc 2 (by simp), hs'.bzL 0 (by simp), hs'.bzL 1 (by simp),
    hs'.bzL 2 (by simp), hs'.zb0, hs'.zb1]

theorem readShapeHeld_eq' (nbW : Nat) (hn : nbW = P.nbW) :
    tl.readShapeHeld (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW) {}).L) =
      tl'.readShapeHeld (((F'.trees.getD tl'.ix.ZZ {}).rows.getD (2*nbW) {}).L) := by
  subst hn
  rw [readShapeHeld_eq, readShapeHeld_eq, hp.NM, hp'.NM, filt_full hp hs, filt_full hp' hs',
    hp.ZZ, hp'.ZZ, hs.zz4L, hs'.zz4L]
  simp only [readShapeT, hp.matm, hp.nX4Laid, hp.mz, hp'.matm, hp'.nX4Laid, hp'.mz]

theorem shapeGuards_eq :
    shapeGuards tl F g P.nbW P.W = shapeGuards tl' F' g' P.nbW P.W := by
  have hr := readShapeHeld_eq' hp hs hp' hs' P.nbW rfl
  unfold shapeGuards
  rw [hr, forestHeld_eq hp hs hp' hs', callHeld_eq hp hs hp' hs', piecesTile_eq hp hs hp' hs',
    tieShapes_eq hp hs hp' hs', planesShapeHeld_eq hp hs hp' hs']
  simp only [hp.ZZ, hp.tau, hp.mz, hp.NM, hp.shpSum, hs.zzN, hs.zz4c, hs.zz5c, hs.zz5L,
    hs.gamXn, hs.gamVn, hp'.ZZ, hp'.tau, hp'.mz, hp'.NM, hp'.shpSum, hs'.zzN, hs'.zz4c,
    hs'.zz5c, hs'.zz5L, hs'.gamXn, hs'.gamVn]

omit hs hs' in
theorem firstAgain_eq (mu : Nat) : tl.firstAgain mu = tl'.firstAgain mu := by
  simp only [HTailF2.firstAgain, hp.tau, hp.matm, hp'.tau, hp'.matm]

omit hs hs' in
theorem readRules_eq {n : Nat} (theta : Term n) (pc : Nat) (fs : List (ReadFunction (Term n)))
    (L : Array (Term n)) : readRules tl theta pc fs L = readRules tl' theta pc fs L := by
  have hm : readMatrixTerms tl theta pc fs = readMatrixTerms tl' theta pc fs := by
    funext s mu
    simp only [readMatrixTerms, hp.matm, hp.mz, hp.tau, firstAgain_eq hp hp', hp.NM,
      hp'.matm, hp'.mz, hp'.tau, hp'.NM]
  simp only [readRules, readWeightsTerms, hm, hp.mz, hp.NM, hp'.mz, hp'.NM]

theorem secondRules_eq {n : Nat} (p : SecondPlan n) :
    secondRules p tl F g P.jo P.nbW P.W = secondRules p tl' F' g' P.jo P.nbW P.W := by
  unfold secondRules
  rw [shapeGuards_eq hp hs hp' hs', readRules_eq hp hp']
  have hw : weightRules tl P.W P.jo (F.trees.getD tl.ix.BZ {}).K p.planes p.pieces =
      weightRules tl' P.W P.jo (F'.trees.getD tl'.ix.BZ {}).K p.planes p.pieces := by
    simp only [weightRules, hp.cpieces, hp'.cpieces, hp.BZ, hp'.BZ, hs.bzK, hs'.bzK]
  rw [hw]
  simp only [hp.z1n, hp.lidb, hp.tau, hp.NM, hp.planClaims, firstAgain_eq hp hp', hp.sR,
    hp.sm, hp.smS, hp.sk, hp.off, hp.mz, hp'.z1n, hp'.lidb, hp'.tau, hp'.NM, hp'.planClaims,
    hp'.sR, hp'.sm, hp'.smS, hp'.sk, hp'.off, hp'.mz]

end Congr

/-! ### Reads over the read tables only -/

theorem foldl_filter_skip {α β : Type} (p : α → Bool) (step : β → α → β)
    (hs : ∀ a x, p x = false → step a x = a) (l : List α) (a : β) :
    (l.filter p).foldl step a = l.foldl step a := by
  induction l generalizing a with
  | nil => rfl
  | cons x t ih =>
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, if_true, List.foldl_cons]
      exact ih _
    · have hx' : p x = false := by simpa using hx
      simp only [List.filter_cons, hx', Bool.false_eq_true, if_false, List.foldl_cons,
        hs a x hx']
      exact ih _

theorem readWeightsWord_filter (tl : HTailF2) (theta : E) (pc : Nat) (l : List (ReadFunction E)) :
    readWeightsWord tl theta pc (l.filter (readRF tl.NM)) = readWeightsWord tl theta pc l := by
  unfold readWeightsWord
  congr 2
  apply foldl_congr_mem
  intro s mu hm
  simp only [List.mem_range] at hm
  have skip (un : Nat) (hu : un = 0 ∨ un = 2) (a : MProd Nat (Array E)) :
      (l.filter (readRF tl.NM)).foldl (readFunctionStepWord tl.mz s.fst
        (tl.mats.getD mu {}).m (pow2Again tl.tau) (pc + tl.firstAgain tl.NM) theta mu un) a =
      l.foldl (readFunctionStepWord tl.mz s.fst (tl.mats.getD mu {}).m (pow2Again tl.tau)
        (pc + tl.firstAgain tl.NM) theta mu un) a := by
    apply foldl_filter_skip
    intro a f hf
    unfold readFunctionStepWord
    rw [if_neg]
    intro hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [readRF, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at hf
    rcases hf with hf | hf
    · exact hf (hc.1 ▸ hm)
    · rcases hu with rfl | rfl <;> simp_all
  simp only [readMatrixStepWord, List.foldl_cons, List.foldl_nil, skip 0 (Or.inl rfl),
    skip 2 (Or.inr rfl)]

/-- `SecondBinding` with the tables narrowed to those the reads use: `fs` binds only the tables
with mat < NM and tree 0 or 2, the only ones `readWeightsTerms` reads. -/
structure SecondBindingR {n : Nat} (xs : Vector E n) (p : SecondPlan n)
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (nbW : Nat) (W : List Want) : Prop where
  points : p.points.word xs = pointData g
  planes : p.planes.word xs = planesData tl F g
  pieces : ∀ w ∈ W, (p.pieces w).word xs = pieceData tl F g w
  ties : ∀ mu < tl.NM, (p.ties mu).word xs =
    tieData tl F (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW+1) {}).L) mu
  theta : p.theta.word xs = F.theta
  c4 : termsWord xs p.c4 = ((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW) {}).coef
  c5 : termsWord xs p.c5 = ((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW+1) {}).coef
  fs : p.fs.map (ReadFunction.word xs) = (tl.funs.toList.filter (readH tl.NM)).map readFunction
  L4 : termsWord xs p.L4 = ((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW) {}).L

theorem read_rows_iffR {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (tl : HTailF2) (F : Fork) (L4 : Array E)
    (theta : Term n) (fs : List (ReadFunction (Term n))) (L : Array (Term n))
    (ht : theta.word xs = F.theta)
    (hf : fs.map (ReadFunction.word xs) = (tl.funs.toList.filter (readH tl.NM)).map readFunction)
    (hL : termsWord xs L = L4) :
    Holds (readRules tl theta F.planClaimsF fs L) (xs.map Self.readExt) ↔
      tl.readWeightsHeld F L4 = true := by
  have hf' : (tl.funs.toList.filter (readH tl.NM)).map readFunction =
      (tl.funs.toList.map readFunction).filter (readRF tl.NM) := by
    rw [List.filter_map]
    rfl
  rw [readRules, arrayEqualRules_iff xs hx, readWeightsTerms_word xs hx, ht, hf, hf',
    readWeightsWord_filter, hL, readWeightsWord_upstream]
  rfl

theorem second_rows_iffR {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : SecondPlan n)
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (jo nbW : Nat) (W : List Want)
    (hg : tl.heard = some g) (hj : tl.joinObj9 = some jo) (hw : tl.wants = some (nbW,W))
    (binds : SecondBindingR xs p tl F g nbW W) :
    Holds (secondRules p tl F g jo nbW W) (xs.map Self.readExt) ↔ rkSelfTestP tl F = .ok () := by
  have ht : Holds ((List.range tl.NM).flatMap fun mu =>
      tieRules (p.ties mu) tl.tau (F.planClaimsF+tl.firstAgain mu)
        (tl.shp.getD mu {}).R (tl.shp.getD mu {}).m (tl.shp.getD mu {}).mS
        (tl.shp.getD mu {}).k (tl.off.getD mu 0) tl.mz) (xs.map Self.readExt) ↔
      (List.range tl.NM).all (tl.tieWeightsHeld F
        (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW+1) {}).L)) = true := by
    rw [holds_flatMap, List.all_eq_true]
    exact forall_congr' fun mu => imp_congr_right fun hm =>
      tie_rows_iff xs hx (p.ties mu) tl F _ mu (binds.ties mu (List.mem_range.mp hm))
  simp only [secondRules, holds_append, staticRules_iff, point_rows_iff xs hx _ tl g binds.points,
    powersRules_iff xs hx, weightRules_iff xs hx tl F g W jo p.planes p.pieces binds.planes binds.pieces,
    ht, read_rows_iffR xs hx tl F _ p.theta p.fs p.L4 binds.theta binds.fs binds.L4,
    binds.theta, binds.c4, binds.c5]
  unfold rkSelfTestP
  simp only [hg, hj, hw, bind, Except.bind, pure, Except.pure]
  have lastGuard (b : Bool) (e : String) :
      (if b then (.ok () : Except String Unit) else throw e) = .ok () ↔ b = true := by
    cases b <;> simp
  simp only [Self.guard_next_iff, lastGuard, shapeGuards, Bool.and_eq_true]
  constructor <;> intro h <;> casesm* _ ∧ _ <;> and_intros <;> with_reducible assumption

/-! ### The plan: every field-element operand is a source cell -/

/-- Cell j of a vector of m+1 cells. j is taken modulo m+1, so the term is a source whatever j
is; in `secondPlanOf` the layout's indices are below `cells P` (not proved; it bears only on
completeness, not soundness). -/
def srcAt (m j : Nat) : Term (m+1) := .source ⟨j % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩
def srcBlock (m base len : Nat) : Array (Term (m+1)) :=
  (Array.range len).map fun i => srcAt m (base + i)

def preSum (a : List Nat) (i : Nat) : Nat := (a.take i).sum

def kLens (P : SecondPub) : List Nat := (List.range P.NM).map fun mu => (P.shp.getD mu {}).k
def gtLens (P : SecondPub) : List Nat :=
  (List.range P.NM).map fun mu => (P.shp.getD mu {}).Rr + (P.shp.getD mu {}).k
def phiLens (P : SecondPub) : List Nat := ((P.funs.filter (readRt P.NM)).map (·.len)).toList
def zzStride (P : SecondPub) : Nat := P.tau + 2 * P.mz
def bzStride (P : SecondPub) : Nat := 32 + 2 ^ lKB P

/-- The cell layout, in order: theta, bitFactor9, loX[mu][0] for mu < NM, e, zy, zx, zk[0],
zk[1], zb0, zb1, the 2nbW+2 rows of ZZ, the 3 rows of BZ, row 0 of each symbol array, gamX,
gamV, the recomputed column sums gamma, the phi of each read table. Every length is
`sizesFor P`'s. -/
def oE (P : SecondPub) : Nat := 2 + P.NM
def oZy (P : SecondPub) : Nat := oE P + 2
def oZx (P : SecondPub) : Nat := oZy P + (ioP P + 1)
def oZk (P : SecondPub) : Nat := oZx P + dWP P
def oZb0 (P : SecondPub) : Nat := oZk P + P.z1.n + P.z2.n
def oZb1 (P : SecondPub) : Nat := oZb0 P + (5 + lKB P)
def oZZ (P : SecondPub) : Nat := oZb1 P + (5 + lKB P)
def oBZ (P : SecondPub) : Nat := oZZ P + (2 * P.nbW + 2) * zzStride P
def oGt (P : SecondPub) : Nat := oBZ P + 3 * bzStride P
def oGx (P : SecondPub) : Nat := oGt P + (gtLens P).sum
def oGv (P : SecondPub) : Nat := oGx P + (kLens P).sum
def oGam (P : SecondPub) : Nat := oGv P + (kLens P).sum
def oPhi (P : SecondPub) : Nat := oGam P + (kLens P).sum
def cells (P : SecondPub) : Nat := oPhi P + (phiLens P).sum

def zkB (P : SecondPub) (q : Nat) : Array (Term (cells P + 1)) :=
  srcBlock (cells P) (oZk P + (if q == 0 then 0 else P.z1.n)) (callP P q).n
def zzCoef (P : SecondPub) (r : Nat) : Array (Term (cells P + 1)) :=
  srcBlock (cells P) (oZZ P + r * zzStride P) P.tau
def zzL (P : SecondPub) (r : Nat) : Array (Term (cells P + 1)) :=
  srcBlock (cells P) (oZZ P + r * zzStride P + P.tau) (2 * P.mz)
def bzCoef (P : SecondPub) (r : Nat) : Array (Term (cells P + 1)) :=
  srcBlock (cells P) (oBZ P + r * bzStride P) 32
def bzL (P : SecondPub) (r : Nat) : Array (Term (cells P + 1)) :=
  srcBlock (cells P) (oBZ P + r * bzStride P + 32) (2 ^ lKB P)

/-- The plan of the P-indexed circuit. Its Nat data (array lengths, rows, table routing) comes
from P; every field-element operand is `srcAt`/`srcBlock`, so the plan bakes no per-proof value
into the constraints (`secondPlanOf_sources`). -/
def secondPlanOf (P : SecondPub) : SecondPlan (cells P + 1) :=
  let m := cells P
  let th := srcAt m 0
  let r4 := 2 * P.nbW
  { points := ⟨srcBlock m (oE P) 2, srcBlock m (oZy P) (ioP P + 1), srcBlock m (oZx P) (dWP P),
      zkB P 0, zkB P 1⟩
    planes := ⟨th, srcAt m 1, srcBlock m (oZb0 P) (5 + lKB P), srcBlock m (oZb1 P) (5 + lKB P),
      bzCoef P 0, bzCoef P 1, bzCoef P 2, bzL P 0, bzL P 1, bzL P 2⟩
    pieces := fun w => ⟨th, srcAt m (oZy P), zkB P w.call, zzCoef P w.row, zzL P w.row⟩
    ties := fun mu => ⟨th, srcAt m (2 + mu),
      srcBlock m (oGt P + preSum (gtLens P) mu) (P.shp.getD mu {}).Rr,
      srcBlock m (oGt P + preSum (gtLens P) mu + (P.shp.getD mu {}).Rr) (P.shp.getD mu {}).k,
      srcBlock m (oGx P + preSum (kLens P) mu) (P.shp.getD mu {}).k,
      srcBlock m (oGv P + preSum (kLens P) mu) (P.shp.getD mu {}).k,
      srcBlock m (oGam P + preSum (kLens P) mu) (P.shp.getD mu {}).k,
      zzL P (r4 + 1)⟩
    theta := th
    c4 := zzCoef P r4
    c5 := zzCoef P (r4 + 1)
    fs := ((P.funs.filter (readRt P.NM)).mapIdx fun i r => (⟨r.mat, r.tree, r.len,
      srcBlock m (oPhi P + preSum (phiLens P) i) r.len⟩ : ReadFunction _)).toList
    L4 := zzL P r4 }

def IsSrc {n : Nat} : Term n → Prop
  | .source _ => True
  | _ => False
def AllSrc {n : Nat} (a : Array (Term n)) : Prop := ∀ t ∈ a, IsSrc t

/-- Every field-element operand of a plan is a source cell: no `.literal` in the plan. (The rule
builders add their own constants, such as `.literal 0` defaults and `.literal 1`.) -/
structure SourcesOnly {n : Nat} (p : SecondPlan n) : Prop where
  points : AllSrc p.points.e ∧ AllSrc p.points.zy ∧ AllSrc p.points.zx ∧
    AllSrc p.points.zk0 ∧ AllSrc p.points.zk1
  planes : IsSrc p.planes.theta ∧ IsSrc p.planes.bitFactor ∧ AllSrc p.planes.zb0 ∧
    AllSrc p.planes.zb1 ∧ AllSrc p.planes.c0 ∧ AllSrc p.planes.c1 ∧ AllSrc p.planes.c2 ∧
    AllSrc p.planes.L0 ∧ AllSrc p.planes.L1 ∧ AllSrc p.planes.L2
  pieces : ∀ w, IsSrc (p.pieces w).theta ∧ IsSrc (p.pieces w).zy0 ∧ AllSrc (p.pieces w).zk ∧
    AllSrc (p.pieces w).cv ∧ AllSrc (p.pieces w).L
  ties : ∀ mu, IsSrc (p.ties mu).theta ∧ IsSrc (p.ties mu).lo0 ∧ AllSrc (p.ties mu).coef ∧
    AllSrc (p.ties mu).L ∧ AllSrc (p.ties mu).gx ∧ AllSrc (p.ties mu).gv ∧
    AllSrc (p.ties mu).gamma ∧ AllSrc (p.ties mu).L5
  theta : IsSrc p.theta
  c4 : AllSrc p.c4
  c5 : AllSrc p.c5
  fs : ∀ f ∈ p.fs, AllSrc f.phi
  L4 : AllSrc p.L4

theorem srcAt_src (m j : Nat) : IsSrc (srcAt m j) := trivial
theorem srcBlock_src (m base len : Nat) : AllSrc (srcBlock m base len) := by
  intro t ht
  simp only [srcBlock, Array.mem_map] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact trivial

theorem secondPlanOf_sources (P : SecondPub) : SourcesOnly (secondPlanOf P) := by
  have b := srcBlock_src (cells P)
  refine ⟨⟨b _ _, b _ _, b _ _, b _ _, b _ _⟩,
    ⟨trivial, trivial, b _ _, b _ _, b _ _, b _ _, b _ _, b _ _, b _ _, b _ _⟩,
    fun _ => ⟨trivial, trivial, b _ _, b _ _, b _ _⟩,
    fun _ => ⟨trivial, trivial, b _ _, b _ _, b _ _, b _ _, b _ _, b _ _⟩,
    trivial, b _ _, b _ _, ?_, b _ _⟩
  intro f hf
  simp only [secondPlanOf, Array.mem_toList_iff, Array.mem_iff_getElem, Array.size_mapIdx,
    Array.getElem_mapIdx] at hf
  obtain ⟨i, -, rfl⟩ := hf
  exact b _ _

/-! ### The P-indexed circuit -/

/-- The second self-test circuit whose ONLY family parameter is the public numbers `P`. -/
def secondCircuitP (P : SecondPub) :=
  secondCircuit (secondPlanOf P) (skelTl P) (skelF P) (skelG P) P.jo P.nbW P.W

/-- Soundness of the P-indexed circuit.

`hP` is an INSTANTIATION OBLIGATION (see `SecondPub`): tracing each P field to R4.3/R4.9 at the
stored files is STILL OPEN.

`hS` is a CLASS (b) tie. It is NOT checkable inside this circuit, because sizes fix the layout;
it is discharged by the cut that carries the K8 record (UNOWNED). The verifier's own shape
guards establish it only on the verifier's run, which may not be cited.

`binds` are the CLASS (b) cut obligations of `SecondBindingR`. -/
theorem secondP_soundness (P : SecondPub) (xs : Vector E (cells P + 1))
    (hx : ∀ j : Fin (cells P + 1), okE xs[j] = true)
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (jo nbW : Nat) (W : List Want)
    (hg : tl.heard = some g) (hj : tl.joinObj9 = some jo) (hw : tl.wants = some (nbW,W))
    (hP : pubOf tl F jo nbW W = P) (hS : sizesOf tl F g nbW W = sizesFor P)
    (binds : SecondBindingR xs (secondPlanOf P) tl F g nbW W)
    {o : Ext (ZMod Code.pGold)} {d : ProverData (ZMod Code.pGold)}
    (h : (secondCircuitP P).Spec (xs.map Self.readExt) o d) :
    rkSelfTestP tl F = .ok () := by
  have hjo : jo = P.jo := by rw [← hP]; rfl
  have hnb : nbW = P.nbW := by rw [← hP]; rfl
  have hW : W = P.W := by rw [← hP]; rfl
  subst hjo hnb hW
  have hp := pubAre_of hP
  have hs := sizesAre_of hp hS
  have e : secondCircuit (secondPlanOf P) tl F g P.jo P.nbW P.W = secondCircuitP P := by
    simp only [secondCircuitP, secondCircuit,
      secondRules_eq hp hs (pubAre_of (pubOf_skel P)) (sizesAre_skel P (ok_of hs))]
  exact (second_rows_iffR xs hx _ tl F g P.jo P.nbW P.W hg hj hw binds).1
    (Checks.circuit_spec _ (e ▸ h))

end FlashVerify.Lane.Lookup.K8Claims.Weights
