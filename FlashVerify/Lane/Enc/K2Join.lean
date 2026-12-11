import FlashVerify.Lane.Enc.K2Behind
import Johnson.Desc.K2.Honest.Returns.Behind

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-2b: K2-2's open hypotheses as rows (joins, ledger, adding the rows, `logN`)

`K2Behind.behind_of_cells` left `hLedger`, `hJoinG`, `hJoinKept`, `hAdd` and `hcL` open. Here:

| hypothesis | now |
|---|---|
| `hJoinG`, `hJoinKept` (G17–G22, `joinL`'s eight clauses) | the join row `Join.circuit nM` (one row a join; `nM` = the group's members then, a plan-fixed width), `joinG_of_spec`; the states between joins are the pure `joinS`/`stAt` |
| `hLedger` (G31) | maskRows = 0 at every request target (`maskRows_zero`, from `AddFits`): no ledger is shut; else `ledger_of_lt` (SW-5's `Lt` row, `K2Behind.g31_of_lt`) |
| `hAdd` (G23–G29) | **no row**: upstream `madeRows_pass` + `addRowsG_returns`: every made row passes `rowL` under frame facts (`AddFits`), whatever the symbols `y`. G32's two clauses come from SW-5's guard row, the positions' range from LOC (`inRange_of_rep`) |
| `hcL` | a plan constant: `hcode : (i.st.codes.base.getD i.old.code default).logN = e.logN` (the LOC entry's `logN`; the LOC row pins its cell to it) |

**The join row** (`Join.circuit nM`, a `FormalAssertion`; 2 witness cells):
| clause of `joinL` | constraint |
|---|---|
| 1 the group is there | `there = 1` |
| 2 the message is there | `msg = 1` |
| 3 sampled | `sampled = 1` |
| 4 no test has begun | `inRun = 0` |
| 5 the group's main code | `mainRows · (code − gCode) = 0` |
| 6 the group's mask code | `maskRows · (maskCode − gMaskCode) = 0` |
| 7 no member twice | `∏_j (o − members_j) · z = 1` (`z` witnessed: the inverse) |
| 8 kept only with main rows | `kept · (mainRows · w − 1) = 0` (`w` witnessed: the inverse) |

`JTie` says the cells are the record's numbers (bits for the Bools, every number below `P`).
Soundness against upstream: `joinL_of_spec`, `joinG_of_spec`; completeness: `spec_of_joinL`
(clauses ⇒ spec at tied cells) and the circuit's completeness (honest inverses).

Main theorem `behind_of_rows`. Left as hypotheses: readOld's caller items (as in `behind_of_cells`),
`hTie` (SW-5's tie at `S3`), the join rows' ties `JTie`, `hcode`, and `AddFits` (frame facts of the
statement behind the joins: upstream `BehindFits` less what is derived here; since SW-ADDFITS,
`check` sits at the front statement `S0` with an open transport `checkAt`, and upstream's
`seated` is split into `SeatNew` (a) and `SeatOld` (open), reassembled by `seatedAt_of`).
-/

namespace FlashVerify.Lane.Enc.K2Join
open FlashVerify.Draw (P P_eq)

/-! ## 1. The join row -/

/-- The cells of one join (`joinL S g o kept`). `nM`: the number of the group's members then. -/
structure JCells (nM : ℕ) (F : Type) where
  /-- 1 if the group is in the statement -/
  there : F
  /-- 1 if the message is in the statement -/
  msg : F
  /-- 1 if the message is sampled -/
  sampled : F
  /-- 1 if the group's test has begun -/
  inRun : F
  /-- the message's shape: main rows, main code, mask rows, mask code -/
  mainRows : F
  code : F
  maskRows : F
  maskCode : F
  /-- the group's main and mask code -/
  gCode : F
  gMaskCode : F
  /-- the message's number -/
  o : F
  /-- 1 if it joins as kept -/
  kept : F
  /-- the group's members -/
  members : Vector F nM
deriving ProvableStruct

def jMain (nM : ℕ) (x : Var (JCells nM) (F P)) : Circuit (F P) Unit := do
  assertZero (x.there - 1)
  assertZero (x.msg - 1)
  assertZero (x.sampled - 1)
  assertZero x.inRun
  assertZero (x.mainRows * (x.code - x.gCode))
  assertZero (x.maskRows * (x.maskCode - x.gMaskCode))
  let z : Expression (F P) ← witness
    (Witgen.FExpr.inv (.expr (Rows.prodExpr x.o x.members.toList)) : field (Witgen.FExpr (F P)))
  assertZero (Rows.prodExpr x.o x.members.toList * z - 1)
  let w : Expression (F P) ← witness
    (Witgen.FExpr.inv (.expr x.mainRows) : field (Witgen.FExpr (F P)))
  assertZero (x.kept * (x.mainRows * w - 1))

instance jElaborated (nM : ℕ) : ElaboratedCircuit (F P) (JCells nM) unit (jMain nM) := by
  elaborate_circuit

/-- **The spec on the cells.** -/
def JSpec {nM : ℕ} (x : JCells nM (F P)) : Prop :=
  x.there = 1 ∧ x.msg = 1 ∧ x.sampled = 1 ∧ x.inRun = 0 ∧
    (x.mainRows = 0 ∨ x.code = x.gCode) ∧ (x.maskRows = 0 ∨ x.maskCode = x.gMaskCode) ∧
    x.o ∉ x.members.toList ∧ (x.kept = 0 ∨ x.mainRows ≠ 0)

theorem notMem_of_prod {n : ℕ} (env : Environment (F P)) {mv : Vector (Expression (F P)) n}
    {m : Vector (F P) n} {ov : Expression (F P)} {z : F P} (hm : mv.map (Expression.eval env) = m)
    (h : Expression.eval env (Rows.prodExpr ov mv.toList) * z - 1 = 0) :
    Expression.eval env ov ∉ m.toList := by
  intro hin
  rw [Rows.eval_prodExpr] at h
  have h0 : (mv.toList.map fun s => Expression.eval env ov - Expression.eval env s).prod = 0 := by
    rw [List.prod_eq_zero_iff]
    rw [← hm, Vector.toList_map] at hin
    obtain ⟨s, hs, e⟩ := List.mem_map.1 hin
    exact List.mem_map.2 ⟨s, hs, by rw [e, sub_self]⟩
  rw [h0, zero_mul, zero_sub] at h
  exact Rows.one_ne_zero' (neg_eq_zero.1 h)

theorem prod_ne_zero {n : ℕ} (env : Environment (F P)) {mv : Vector (Expression (F P)) n}
    {m : Vector (F P) n} {ov : Expression (F P)} (hm : mv.map (Expression.eval env) = m)
    (h : Expression.eval env ov ∉ m.toList) :
    Expression.eval env (Rows.prodExpr ov mv.toList) ≠ 0 := by
  rw [Rows.eval_prodExpr]
  intro h0
  rw [List.prod_eq_zero_iff] at h0
  obtain ⟨s, hs, e⟩ := List.mem_map.1 h0
  apply h
  rw [← hm, Vector.toList_map]
  exact List.mem_map.2 ⟨s, hs, (sub_eq_zero.1 e).symm⟩

theorem jSoundness (nM : ℕ) :
    FormalAssertion.Soundness (F P) (jMain nM) (fun _ => True) (fun x => JSpec x) := by
  circuit_proof_start [jMain]
  dsimp only [JSpec]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h_holds
  obtain ⟨-, -, -, -, -, -, -, -, -, -, eO, -, eM⟩ := h_input
  refine ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3, h4, ?_, ?_, ?_, ?_⟩
  · rcases mul_eq_zero.1 h5 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  · rcases mul_eq_zero.1 h6 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  · rw [← eO]; exact notMem_of_prod env eM h7
  · rcases mul_eq_zero.1 h8 with h | h
    · exact Or.inl h
    · refine Or.inr fun h0 => ?_
      rw [h0, zero_mul, zero_sub] at h
      exact Rows.one_ne_zero' (neg_eq_zero.1 h)

theorem jCompleteness (nM : ℕ) :
    FormalAssertion.Completeness (F P) (jMain nM) (fun _ => True) (fun x => JSpec x) := by
  circuit_proof_start [jMain]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, eO, -, eM⟩ := h_input
  dsimp only [JSpec] at h_spec
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := h_spec
  obtain ⟨hz, hw⟩ := h_env
  refine ⟨by rw [s1, sub_self], by rw [s2, sub_self], by rw [s3, sub_self], s4, ?_, ?_, ?_, ?_⟩
  · rcases s5 with h | h
    · rw [h, zero_mul]
    · rw [h, sub_self, mul_zero]
  · rcases s6 with h | h
    · rw [h, zero_mul]
    · rw [h, sub_self, mul_zero]
  · rw [hz, mul_inv_cancel₀ (prod_ne_zero env eM (by rw [eO]; exact s7)), sub_self]
  · rcases s8 with h | h
    · rw [h, zero_mul]
    · rw [hw, mul_inv_cancel₀ h, sub_self, mul_zero]

/-- **The join row** (`joinL`'s eight clauses on cells; `nM` the group's members). -/
def Join.circuit (nM : ℕ) : FormalAssertion (F P) (JCells nM) where
  main := jMain nM
  elaborated := jElaborated nM
  Assumptions _ := True
  Spec x := JSpec x
  soundness := jSoundness nM
  completeness := jCompleteness nM

/-! ## 2. The tie to the record, and the join against upstream -/

open OnBytes
open _root_.Tw.K2 (SwIn SwOut switchBehind closeLedgerG joinG addRowsG readOld)
open VerifiableInference.Desc.Ground (ok joinL rowsL rowL)
open FlashVerify.Lane.Enc.Rows (bit cellOf val_cast cast_inj bit_one bit_zero)

/-- **The cells hold the numbers that `joinL S g o kept` reads**, each below `P`. -/
structure JTie {nM : ℕ} (x : JCells nM (F P)) (S : Statement) (g o : ℕ) (kept : Bool) : Prop where
  there : x.there = bit (S.groups[g]?).isSome
  msg : x.msg = bit (S.oracles[o]?).isSome
  sampled : x.sampled = bit (S.oracles.getD o default).sampled
  inRun : x.inRun = bit (S.groups.getD g default).inRun
  mainRows : x.mainRows = (((S.oracles.getD o default).shape.mainRows : ℕ) : F P)
  code : x.code = (((S.oracles.getD o default).shape.code : ℕ) : F P)
  maskRows : x.maskRows = (((S.oracles.getD o default).shape.maskRows : ℕ) : F P)
  maskCode : x.maskCode = (((S.oracles.getD o default).shape.maskCode : ℕ) : F P)
  gCode : x.gCode = (((S.groups.getD g default).code : ℕ) : F P)
  gMaskCode : x.gMaskCode = (((S.groups.getD g default).maskCode : ℕ) : F P)
  oNum : x.o = ((o : ℕ) : F P)
  keptBit : x.kept = bit kept
  members : x.members.toList = (S.groups.getD g default).members.toList.map cellOf
  lt : (S.oracles.getD o default).shape.mainRows < P ∧ (S.oracles.getD o default).shape.code < P ∧
    (S.oracles.getD o default).shape.maskRows < P ∧
    (S.oracles.getD o default).shape.maskCode < P ∧ (S.groups.getD g default).code < P ∧
    (S.groups.getD g default).maskCode < P ∧ o < P
  ltMembers : ∀ q ∈ (S.groups.getD g default).members.toList, q < P

theorem getD_of_some {α : Type} [Inhabited α] {a : Array α} {k : ℕ} {v : α} (h : a[k]? = some v) :
    a.getD k default = v := by
  rw [Array.getD_eq_getD_getElem?, h]; rfl

theorem bit_ne_zero_one {b : Bool} : bit b = 1 ∨ bit b = 0 := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A number below `P` whose cell is 0 is 0. -/
theorem zero_of_cast {a : ℕ} (ha : a < P) (h : ((a : ℕ) : F P) = 0) : a = 0 :=
  cast_inj ha (by rw [P_eq]; norm_num) (by rw [h, Nat.cast_zero])

/-- **`joinL` from the row's spec** (soundness against upstream). -/
theorem joinL_of_spec {nM : ℕ} {x : JCells nM (F P)} {S : Statement} {g o : ℕ} {kept : Bool}
    (h : JSpec x) (t : JTie x S g o kept) : ok (joinL S g o kept) = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := t.lt
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 (bit_one (t.there ▸ h1))
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 (bit_one (t.msg ▸ h2))
  have eG := getD_of_some hG
  have eX := getD_of_some hX
  rw [eG] at l5 l6
  rw [eX] at l1 l2 l3 l4
  have c3 : X.sampled = true := by have := bit_one (t.sampled ▸ h3); rwa [eX] at this
  have c4 : G.inRun = false := by have := bit_zero (t.inRun ▸ h4); rwa [eG] at this
  have c5 : (X.shape.mainRows == 0 || X.shape.code == G.code) = true := by
    rcases h5 with h | h
    · rw [t.mainRows, eX] at h; simp [zero_of_cast l1 h]
    · rw [t.code, t.gCode, eX, eG] at h; simp [cast_inj l2 l5 h]
  have c6 : (X.shape.maskRows == 0 || X.shape.maskCode == G.maskCode) = true := by
    rcases h6 with h | h
    · rw [t.maskRows, eX] at h; simp [zero_of_cast l3 h]
    · rw [t.maskCode, t.gMaskCode, eX, eG] at h; simp [cast_inj l4 l6 h]
  have c7 : G.members.contains o = false := by
    rw [Bool.eq_false_iff]
    intro hc
    have hm : o ∈ G.members := by simpa using hc
    apply h7
    rw [t.oNum, t.members, eG]
    exact List.mem_map.2 ⟨o, Array.mem_toList_iff.2 hm, rfl⟩
  have c8 : (!kept || decide (0 < X.shape.mainRows)) = true := by
    cases kept
    · rfl
    · rcases h8 with h | h
      · rw [t.keptBit] at h; exact absurd (bit_zero h) (by decide)
      · have : X.shape.mainRows ≠ 0 := by
          intro h0; apply h; rw [t.mainRows, eX, h0, Nat.cast_zero]
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]; omega
  simp only [joinL, ok, VerifiableInference.Desc.Ground.has, hG, hX, Option.isSome_some,
    Option.map_some, Option.getD_some, List.all_cons, List.all_nil, c3, c4, c5, c6, c7, c8,
    Bool.not_false, Bool.and_true]

/-- **`joinL` gives the row's spec** at tied cells (completeness against upstream). -/
theorem spec_of_joinL {nM : ℕ} {x : JCells nM (F P)} {S : Statement} {g o : ℕ} {kept : Bool}
    (hok : ok (joinL S g o kept) = true) (t : JTie x S g o kept) : JSpec x := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := t.lt
  cases hG : S.groups[g]? with
  | none => simp [joinL, ok, VerifiableInference.Desc.Ground.has, hG] at hok
  | some G =>
    cases hX : S.oracles[o]? with
    | none => simp [joinL, ok, VerifiableInference.Desc.Ground.has, hX] at hok
    | some X =>
      have eG := getD_of_some hG
      have eX := getD_of_some hX
      rw [eG] at l5 l6
      rw [eX] at l1 l2 l3 l4
      simp only [joinL, ok, VerifiableInference.Desc.Ground.has, hG, hX, Option.isSome_some,
        Option.map_some, Option.getD_some, List.all_cons, List.all_nil, Bool.and_true,
        Bool.true_and, Bool.and_eq_true] at hok
      obtain ⟨c3, c4, c5, c6, c7, c8⟩ := hok
      refine ⟨by rw [t.there, hG]; rfl, by rw [t.msg, hX]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [t.sampled, eX, c3]; rfl
      · have c4' : G.inRun = false := by simpa using c4
        rw [t.inRun, eG, c4']; rfl
      · rw [t.mainRows, t.code, t.gCode, eX, eG]
        rcases Bool.or_eq_true_iff.1 c5 with h | h
        · left; rw [beq_iff_eq.1 h, Nat.cast_zero]
        · right; rw [beq_iff_eq.1 h]
      · rw [t.maskRows, t.maskCode, t.gMaskCode, eX, eG]
        rcases Bool.or_eq_true_iff.1 c6 with h | h
        · left; rw [beq_iff_eq.1 h, Nat.cast_zero]
        · right; rw [beq_iff_eq.1 h]
      · rw [t.oNum, t.members, eG]
        intro hin
        obtain ⟨q, hq, e⟩ := List.mem_map.1 hin
        have hq' : q < P := t.ltMembers q (by rw [eG]; exact hq)
        have hqo : q = o := cast_inj hq' l7 e
        subst hqo
        have hc : G.members.contains q = true := by
          have := Array.mem_toList_iff.1 hq; simpa using this
        rw [hc] at c7; exact absurd c7 (by decide)
      · rw [t.keptBit, t.mainRows, eX]
        cases kept
        · left; rfl
        · right
          have c8' : 0 < X.shape.mainRows := by simpa using c8
          intro h0
          exact absurd (zero_of_cast l1 h0) (by omega)

/-- The statement behind a join (as `joinG` leaves it where it says yes). -/
def joinS (S : Statement) (g o : ℕ) (kept : Bool) : Statement :=
  match S.groups[g]? with
  | some G => OnBytes.Slice.withMessageInGroup S g o kept G
  | none => S

/-- **A join from the row** (soundness against upstream): `joinG` says yes, with `joinS`. -/
theorem joinG_of_spec {nM : ℕ} {x : JCells nM (F P)} {S : Statement} {g o : ℕ} {kept : Bool}
    (h : JSpec x) (t : JTie x S g o kept) : joinG S g o kept = .ok (joinS S g o kept) := by
  obtain ⟨G, hG, he⟩ := K2Behind.joinG_of (joinL_of_spec h t)
  rw [he]; unfold joinS; rw [hG]

/-- **A yes of `joinG` gives the row's spec** at tied cells (completeness against upstream). -/
theorem spec_of_joinG {nM : ℕ} {x : JCells nM (F P)} {S S' : Statement} {g o : ℕ} {kept : Bool}
    (h : joinG S g o kept = .ok S') (t : JTie x S g o kept) : JSpec x :=
  spec_of_joinL (K2Behind.joinG_iff.1 h).1 t

/-! ## 3. The states between the joins -/

/-- A fold whose every step says yes with `g` says yes with the plain fold. -/
theorem foldlM_ok {α : Type} (f : Statement → α → Except String Statement)
    (g : Statement → α → Statement) :
    ∀ (l : List α) (s : Statement), (∀ k (hk : k < l.length),
      f ((l.take k).foldl g s) l[k] = .ok (g ((l.take k).foldl g s) l[k])) →
      l.foldlM f s = .ok (l.foldl g s)
  | [], _, _ => rfl
  | a :: l, s, h => by
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.foldl_nil, List.getElem_cons_zero] at h0
    simp only [List.foldlM_cons, List.foldl_cons, bind, Except.bind, h0]
    exact foldlM_ok f g l (g s a) fun k hk => by
      have := h (k + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ] using this

/-- g's number, the copies' numbers. -/
def id0 (i : SwIn) : ℕ := i.ids.getD 0 noId
def keptIds (i : SwIn) : Array ℕ := i.ids.extract 1 (1 + i.T.kept.size)

/-- The copies with their kept targets, in the order they join. -/
def pairs (i : SwIn) : List (ℕ × KeptTarget) := ((keptIds i).zip i.T.kept).toList

/-- One copy joins. -/
def stepS (grp : ℕ) (S : Statement) (p : ℕ × KeptTarget) : Statement := joinS S grp p.1 p.2.keptAgain

/-- [G31] behind the ledger; [G17–G19] behind g's join; behind `k` copies' joins; [S3] behind all. -/
def S1 (i : SwIn) : Statement :=
  if 0 < i.T.shape.maskRows then OnBytes.Slice.closeLedgers i.st [id0 i] else i.st
def S2 (i : SwIn) : Statement := joinS (S1 i) i.grp (id0 i) false
def stAt (i : SwIn) (k : ℕ) : Statement := ((pairs i).take k).foldl (stepS i.grp) (S2 i)
def S3 (i : SwIn) : Statement := (pairs i).foldl (stepS i.grp) (S2 i)

/-- **G31 from SW-5's `Lt` row** (cells `a = id0`, `b = oracles.size`), where g has mask rows. -/
theorem ledger_of_lt {i : SwIn} {a b : F P}
    (h : 0 < i.T.shape.maskRows → Rows.LtSpec ⟨a, b⟩ ∧ a = ((id0 i : ℕ) : F P) ∧
      b = ((i.st.oracles.size : ℕ) : F P) ∧ id0 i < P ∧ i.st.oracles.size < P) :
    (if 0 < i.T.shape.maskRows then closeLedgerG i.st (i.ids.getD 0 noId) else .ok i.st) =
      .ok (S1 i) := by
  unfold S1
  by_cases hm : 0 < i.T.shape.maskRows
  · rw [if_pos hm, if_pos hm]
    obtain ⟨hl, ha, hb, hoP, hsP⟩ := h hm
    exact K2Behind.g31_of_lt hl ha hb hoP hsP
  · rw [if_neg hm, if_neg hm]

/-- **G17–G22 for g** from its join row. -/
theorem joinG_g {i : SwIn} {nG : ℕ} {xg : JCells nG (F P)} (h : JSpec xg)
    (t : JTie xg (S1 i) i.grp (id0 i) false) :
    joinG (S1 i) i.grp (i.ids.getD 0 noId) false = .ok (S2 i) :=
  joinG_of_spec h t

/-- **G17–G22 for the copies** from one join row each (row `k` at the state behind `k` joins;
`nM k` its group's members then). -/
theorem joinG_kept {i : SwIn} (nM : ℕ → ℕ) (xk : (k : ℕ) → JCells (nM k) (F P))
    (h : ∀ k (hk : k < (pairs i).length), JSpec (xk k) ∧
      JTie (xk k) (stAt i k) i.grp ((pairs i)[k]).1 ((pairs i)[k]).2.keptAgain) :
    ((i.ids.extract 1 (1 + i.T.kept.size)).zip i.T.kept).foldlM (fun S p =>
      joinG S i.grp p.1 p.2.keptAgain) (S2 i) = .ok (S3 i) := by
  rw [← Array.foldlM_toList]
  exact foldlM_ok _ (stepS i.grp) (pairs i) (S2 i) fun k hk => joinG_of_spec (h k hk).1 (h k hk).2

/-! ## 4. Adding the rows: no row (upstream `madeRows_pass`) -/

open VerifiableInference.Desc.K2.Honest (OldFits SeatedAt PadsStored atPublic g_bare)
open VerifiableInference.Desc.K2.Honest.Returns (MakeFits madeRows_pass addRowsG_returns)

/-- **The seats of the new messages** (upstream `SeatedAt`'s `carrying`, `copies`, and the fresh-id
part of `apart`): g and the copies stand in `S` at the target's shapes, under numbers apart from
each other. Class (a) (SW-ADDFITS: the switch step's own receive lays the notices' shapes and
numbers them from the size in front). -/
structure SeatNew (i : SwIn) (S : Statement) : Prop where
  carrying : (S.oracles[id0 i]?).map (fun x : OnBytes.Oracle => x.shape) = some i.T.shape
  copies : ∀ (a : ℕ) (k : KeptTarget), i.T.kept[a]? = some k →
    (((keptIds i)[a]?).bind fun o => (S.oracles[o]?).map fun x : OnBytes.Oracle => x.shape) =
      some k.shape
  fresh : (id0 i :: (keptIds i).toList).Nodup

/-- **The seats of the old kept members** (upstream `SeatedAt.olds`, and the part of `apart` that
mentions `switchKept`: apart from g and the copies). **OPEN** (SW-ADDFITS: "could not tell"); no
producer, and none may come from an `Honest` folder, a `*_of_yes`, a `close_yes_of` or
`P5J.AtMgA`. (`switchKept`'s own `Nodup` is `OldFits.once`, taken from `AddFits.fits`.) -/
structure SeatOld (i : SwIn) (S : Statement) : Prop where
  olds : ∀ o ∈ (switchKept i.old).toList, o < S.oracles.size
  apart : ∀ a ∈ id0 i :: (keptIds i).toList, ∀ b ∈ (switchKept i.old).toList, a ≠ b

/-- **Reassembly:** the two halves and `switchKept`'s own `Nodup` give upstream's `SeatedAt`
(nothing downstream weakens). -/
theorem seatedAt_of {i : SwIn} {S : Statement} (n : SeatNew i S) (o : SeatOld i S)
    (once : (switchKept i.old).toList.Nodup) : SeatedAt S i.old i.T (id0 i) (keptIds i) :=
  ⟨n.carrying, n.copies, o.olds, List.nodup_append.mpr ⟨n.fresh, once, o.apart⟩⟩

/-- **The frame facts** at the statement `S` behind the joins: upstream `BehindFits` less what the
rows give (`group`/`noRun`: SW-5's G32; `inRange`: LOC; `can`: SW-5's G33). `restMain`,
`keptPos`, `lengths`, `logC`, `logZ` are plan constants (every request target has its rest in the
main part, `OnBytes.Iop.Req.reqGroupAt`); `check` is SW-4's `targetOk` at the switch step's FRONT
statement `S0` (`x.st`, in front of the sending, where SW-4's gadget sits); `checkAt` carries it to
`S` (Enc-K12's transport through the sending, `closeLedgers` and the joins: OPEN; upstream's route
is `Johnson.Top.H.check_congr` with `KeptOld S0` from `First.K2.keptOld_of`, closure not checked);
`fits`, `seatNew`, `seatOld`, `stored`, `make` are facts of the statement the switch is handed
(`seated` split: `seatNew` (a), `seatOld` OPEN; reassembled by `AddFits.seated`).
(`BehindFits.members` is derived: `memOk_S3`.) -/
structure AddFits (i : SwIn) (S0 S : Statement) : Prop where
  check : switchTargetCheck S0 i.old i.T = true
  checkAt : switchTargetCheck S i.old i.T = switchTargetCheck S0 i.old i.T
  restMain : i.T.rest.part = .main
  fits : OldFits S i.old
  keptPos : ∀ k ∈ i.T.kept.toList, 0 < k.shape.mainRows
  seatNew : SeatNew i S
  seatOld : SeatOld i S
  lengths : S.codes.lengthsOk = true
  logC : (S.codes.base.getD i.old.code default).logN ≤ 32
  logZ : (S.codes.mask.getD i.old.maskCode default).logN ≤ 32
  stored : PadsStored S i.T (id0 i) (keptIds i)
  make : ∀ G, S.groups[i.grp]? = some G → MakeFits S i.old i.T (id0 i) (keptIds i) G

/-- The target's test at the statement behind the joins (what `atPublic`/`madeRows_pass` take). -/
theorem AddFits.checkBehind {i : SwIn} {S0 S : Statement} (F : AddFits i S0 S) :
    switchTargetCheck S i.old i.T = true :=
  F.checkAt.trans F.check

/-- Upstream's `SeatedAt`, reassembled from the split (`seatedAt_of`, `once` from `fits`). -/
theorem AddFits.seated {i : SwIn} {S0 S : Statement} (F : AddFits i S0 S) :
    SeatedAt S i.old i.T (id0 i) (keptIds i) :=
  seatedAt_of F.seatNew F.seatOld F.fits.once

/-- The members the frame allows in the group: g and the copies. -/
def Allowed (i : SwIn) (q : ℕ) : Prop :=
  q = id0 i ∨ ∃ a k, i.T.kept[a]? = some k ∧ q = (keptIds i).getD a noId

/-- Every member of the group is allowed. -/
def MemOk (i : SwIn) (S : Statement) : Prop :=
  ∀ G, S.groups[i.grp]? = some G → ∀ q ∈ G.members.toList, Allowed i q

theorem mem_insertIdxIfInBounds {xs : Array ℕ} {k o q : ℕ}
    (h : q ∈ (xs.insertIdxIfInBounds k o).toList) : q = o ∨ q ∈ xs.toList := by
  rw [Array.mem_toList_iff] at h ⊢
  unfold Array.insertIdxIfInBounds at h
  split at h
  · exact Array.mem_insertIdx.1 h
  · exact Or.inr h

/-- A join of an allowed message keeps the members allowed. -/
theorem memOk_joinS {i : SwIn} {S : Statement} {o : ℕ} {kept : Bool} (h : MemOk i S)
    (ho : Allowed i o) : MemOk i (joinS S i.grp o kept) := by
  intro G hG q hq
  unfold joinS at hG
  cases hS : S.groups[i.grp]? with
  | none => rw [hS] at hG; exact h G hG q hq
  | some G0 =>
    rw [hS] at hG
    simp only [OnBytes.Slice.withMessageInGroup, Array.getElem?_modify, hS, if_pos,
      Option.map_some, Option.some.injEq] at hG
    subst hG
    rcases mem_insertIdxIfInBounds hq with e | e
    · rw [e]; exact ho
    · exact h G0 hS q e

theorem memOk_fold {i : SwIn} : ∀ (l : List (ℕ × KeptTarget)) (S : Statement), MemOk i S →
    (∀ p ∈ l, Allowed i p.1) → MemOk i (l.foldl (stepS i.grp) S)
  | [], _, h, _ => h
  | p :: l, _, h, hl => memOk_fold l _ (memOk_joinS h (hl p (List.mem_cons_self ..)))
      fun q hq => hl q (List.mem_cons_of_mem _ hq)

theorem allowed_pairs (i : SwIn) : ∀ p ∈ pairs i, Allowed i p.1 := by
  intro p hp
  unfold pairs at hp
  rw [Array.toList_zip] at hp
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem hp
  rw [List.getElem_zip] at e
  subst e
  simp only [List.length_zip, Array.length_toList] at hn
  have hn1 : n < (keptIds i).size := by omega
  have hn2 : n < i.T.kept.size := by omega
  right
  refine ⟨n, i.T.kept[n], Array.getElem?_eq_getElem hn2, ?_⟩
  simp only [Array.getElem_toList]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn1]
  rfl

/-- **The group's members behind the joins are g and the copies**, where the group had no member
before g joined (g's join row has no member cell: `nG = 0`). -/
theorem memOk_S3 {i : SwIn} {xg : JCells 0 (F P)} (t : JTie xg (S1 i) i.grp (id0 i) false) :
    MemOk i (S3 i) := by
  refine memOk_fold (pairs i) (S2 i) (memOk_joinS ?_ (Or.inl rfl)) (allowed_pairs i)
  intro G hG q hq
  have e := t.members
  rw [getD_of_some hG] at e
  have h0 : xg.members.toList = [] := List.eq_nil_of_length_eq_zero (by simp)
  have : cellOf q ∈ xg.members.toList := by rw [e]; exact List.mem_map_of_mem hq
  rw [h0] at this
  exact absurd this List.not_mem_nil

/-- Under the frame facts g has no mask row, so no ledger is shut. -/
theorem maskRows_zero {i : SwIn} {S0 S : Statement} (F : AddFits i S0 S) :
    i.T.shape.maskRows = 0 :=
  g_bare (atPublic (g := id0 i) (anew := keptIds i) F.checkBehind F.restMain F.fits F.keptPos F.seated
    F.lengths)

/-- **The rows are added** [G23–G29]: G32 (from SW-5's row), the positions in range (LOC) and the
frame facts; whatever the symbols `y`. -/
theorem add_of_fits {i : SwIn} {S0 S : Statement} {pos : Positions} {y : Array E}
    {rows : List Row} (F : AddFits i S0 S) (hm : MemOk i S) (hg : ok (rowsL S i.grp) = true)
    (hx : ∀ x ∈ pos.all.toList, x < 2 ^ (S.codes.base.getD i.old.code default).logN)
    (hrows : VerifiableInference.Desc.Own.swRows S i.old i.T (id0 i) (keptIds i) pos y = some rows) :
    addRowsG S i.grp rows = .ok (OnBytes.Slice.withRows S i.grp rows) := by
  cases hG : S.groups[i.grp]? with
  | none => simp [rowsL, ok, hG] at hg
  | some G =>
    have hrun : G.inRun = false := by
      simpa [rowsL, ok, VerifiableInference.Desc.Ground.has, hG] using hg
    exact addRowsG_returns S i.grp rows hg (madeRows_pass S i.old i.T (id0 i) (keptIds i) pos y
      rows F.checkBehind F.restMain F.fits F.keptPos F.seated F.lengths F.logC F.logZ hx hrows F.stored
      i.grp G hG hrun (F.make G hG) (hm G hG))

/-- **The positions are in range** (LOC's row: each draw is `r j mod 2^logN`). -/
theorem inRange_of_rep {e : Fmt.Entry} {m nE nT : ℕ} {r : Fmt.Row} {xl : Loc.LocIn m (F P)}
    {i : SwIn} (hr : Loc.Rep e m nE nT r xl i) (L : ℕ) :
    ∀ x ∈ (Positions.ofDraws L i.drawn.poss).all.toList, x < 2 ^ e.logN := by
  intro x hx
  have hm : x ∈ i.drawn.poss := by
    simp only [Positions.ofDraws, List.toList_toArray] at hx
    rw [listOfT_eq, Fmt.listOf_mem] at hx
    exact hx
  rw [hr.poss, List.mem_ofFn] at hm
  obtain ⟨j, rfl⟩ := hm
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-! ## 5. The step behind the sending, from rows -/

open VerifiableInference.Desc.First.K2 (switchBehind_of outOf)
open FlashVerify.Lane.Enc.ReadOld FlashVerify.Lane.Enc.ReadOld.Sym FlashVerify.Lane.Enc.ReadOld.SymC
  FlashVerify.Lane.Enc.ReadOld.Glue

/-- **`switchBehind` from rows.** LOC (SW-2 row and `Rep`); the old code's `logN` = the LOC
entry's (`hcode`, a plan constant); readOld's caller items (as `behind_of_cells`); g's join row and
one join row per copy (`JSpec` + `JTie` at the pure states `S1`, `stAt`); SW-5's guard row with its
tie at `S3`; the frame facts `AddFits` at `S3`. Then the step behind says yes: the statement `S3`
with the made rows added, the book, the columns `left`, the out record. (`behind_of_cells`'s `hAdd`
fixes one `S4` for every `y`, so this restates its proof with `S4 = withRows S3 grp rows`.) -/
theorem behind_of_rows {i : SwIn}
    -- LOC (SW-1/SW-2)
    {e : Fmt.Entry} (hk : e.logN ≤ 32) {m nE nT : ℕ} {r : Fmt.Row} {xl : Loc.LocIn m (F P)}
    {ys : fields m (F P)} (hLoc : Loc.Spec e m nE nT xl ys) (hRep : Loc.Rep e m nE nT r xl i)
    -- the old main code's logN: a plan constant
    (hcode : (i.st.codes.base.getD i.old.code default).logN = e.logN)
    -- readOld (SW-3/SW-3b): the caller's items
    {pl : Array (ℕ × ℕ)} {cnt : ℕ} (av : ℕ → ℕ) (w : ℕ → ℕ → List UInt64) (left : List _root_.Tw.K2.Col)
    (hc : (List.range cnt).map av = OnBytes.listOfT i.drawn.poss)
    (hpl : placesOf i = some pl) (hS : ReadOld.staticOk i e.logN = true) (hG : g16Ok i pl = true)
    (hw : ∀ t ∈ treesOf pl, ∀ k, k < cnt → (w t k).length = widthAt i.book t)
    (ho : i.opened = (treesOf pl).flatMap (fun t =>
      (List.range cnt).map fun k => (keyAt i.firstTree i.book t, av k, w t k)) ++ left)
    (idx : ℕ → ℕ → ℕ) {NW : ℕ} (x : ℕ → Vector (F P) NW)
    (hx : ∀ slot, slot < cnt → ∀ t ∈ treesOf pl, ∀ q, q < widthAt i.book t →
      ∃ h : idx t q < NW, (x slot)[idx t q] = OnBytes.Slice.toF ((w t slot).getD q 0))
    (out : ℕ → RowsOut i.old.keptRows (F P))
    (hout : ∀ slot, slot < cnt → RowsSpec (selOf i pl idx) (OnBytes.Slice.readL i.old.gamma)
      (OnBytes.Slice.readL (i.old.gamma.take i.old.layout.h)) (x slot) (out slot))
    -- the joins (one row each; g's row has no member cell: the group is new)
    {xg : JCells 0 (F P)} (hJg : JSpec xg) (tJg : JTie xg (S1 i) i.grp (id0 i) false)
    (nM : ℕ → ℕ) (xk : (k : ℕ) → JCells (nM k) (F P))
    (hJk : ∀ k (hk : k < (pairs i).length), JSpec (xk k) ∧
      JTie (xk k) (stAt i k) i.grp ((pairs i)[k]).1 ((pairs i)[k]).2.keptAgain)
    -- G32/G33 (SW-5)
    {nK nC nPr nPt : ℕ} {xr : Rows.Cells nK nC nPr nPt (F P)} (hR : Rows.Spec xr)
    (hTie : ∀ y : Array E, y.size = cnt * i.old.rows → Rows.Tie xr (S3 i) i.old i.T i.grp
      (keptIds i) (OnBytes.Positions.ofDraws e.logN i.drawn.poss) y)
    -- the frame facts behind the joins (`check` at the front statement `S0`)
    {S0 : Statement} (hF : AddFits i S0 (S3 i)) :
    ∃ y rows, VerifiableInference.Desc.Own.swRows (S3 i) i.old i.T (id0 i) (keptIds i)
        (OnBytes.Positions.ofDraws e.logN i.drawn.poss) y = some rows ∧
      switchBehind i = .ok (⟨OnBytes.Slice.withRows (S3 i) i.grp rows, bookOf i e.logN, left,
        outOf i (OnBytes.Positions.ofDraws e.logN i.drawn.poss)⟩ : SwOut) := by
  have hL : xl.logN.val = e.logN := Loc.logN_val hk hLoc.2.2.2.1
  obtain ⟨hok, -⟩ := Loc.loc_sound hk hLoc hRep hL
  obtain ⟨y, hy, hsz, -⟩ := readOld_eq' (L := e.logN) (ds := i.drawn.poss) av w left hc hpl hS hG
    hw ho idx x hx out hout
  obtain ⟨hgrp, hcan, rows, hrows, -, -⟩ :=
    Rows.guards (g := i.ids.getD 0 noId) hR (hTie y hsz)
  have hLedger : (if 0 < i.T.shape.maskRows then closeLedgerG i.st (i.ids.getD 0 noId) else
      .ok i.st) = .ok (S1 i) :=
    ledger_of_lt (a := 0) (b := 0) fun hm => absurd hm (by rw [maskRows_zero hF]; exact Nat.lt_irrefl 0)
  have hJ1 := joinG_g hJg tJg
  have hJ2 := joinG_kept nM xk hJk
  have hlt := (Tw.K2.rowsCan_iff_facts.1 hcan).oldCode
  rw [K2Behind.codes_S3 hLedger hJ1 hJ2] at hlt
  obtain ⟨c, hcc⟩ : ∃ c, i.st.codes.base[i.old.code]? = some c :=
    ⟨_, Array.getElem?_eq_getElem hlt⟩
  have hcl : c.logN = e.logN := by rw [← hcode, getD_of_some hcc]
  have hcodes : (S3 i).codes = i.st.codes := K2Behind.codes_S3 hLedger hJ1 hJ2
  have hxr : ∀ z ∈ (Positions.ofDraws e.logN i.drawn.poss).all.toList,
      z < 2 ^ ((S3 i).codes.base.getD i.old.code default).logN := by
    rw [hcodes, hcode]; exact inRange_of_rep hRep e.logN
  have hAdd := add_of_fits hF (memOk_S3 tJg) hgrp hxr hrows
  refine ⟨y, rows, hrows, ?_⟩
  rw [← hcl] at hok hy hrows hcan ⊢
  exact switchBehind_of (c := c) (y := y) (S1 := S1 i) (S2 := S2 i) (S3 := S3 i) (rows := rows)
    ⟨hcc, hok, hy, hLedger, hJ1, hJ2, hgrp, hcan, hrows, hAdd, rfl⟩

end FlashVerify.Lane.Enc.K2Join
