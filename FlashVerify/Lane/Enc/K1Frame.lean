import FlashVerify.Lane.Enc.K1Later
import FlashVerify.Lane.Enc.K1First
import FlashVerify.Lane.Enc.K2Join

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K1-3c: K1-3's and K1-4's carried-record tests as rows

K1-3 (`K1Later`) and K1-4 (`K1First`) left the tests on the carried record (the walk's state of
the calls, its frame, the link's record, the fork, the debt of rows) and the joining as hypotheses.
Here each is a row (sound and complete against upstream), with a tie that binds its cells to the
carried state (every number below `P`, a Bool as a bit, the frame's `next` as 0/1/2):

| test | row |
|---|---|
| `laterOwn`: a moment is due, the frame awaits a later moment, the link is in the shape | `Later.circuit`: `inLink = 1`, `next = 1`, `Lt moments due`, `Lt moment due` (`due` = `momentsDue` = the link's `reqMoments`: no own cell for the link's presence) |
| `joinOwnP`'s length test | in `Later.circuit` / `Opening.circuit`: `nSent = nIds` (laterOwn); derived (firstOwn) |
| `joinOwnP`'s joins | one K2-2b join row `K2Join.Join.circuit` a message, at the states between the joins (`joinsD`) |
| `commitOwn`'s place test, `L3.commitFront`, `commitBehind`'s count | `Commit.circuit link moment nT`: `cLink = link`, `moment = moment`, `lLink = cLink`, `handed = 0`, `done = 0`, `nLaid = nT`; the notices test is a plan test (`noticesAt`) at the carried shape |
| `commitBehind`'s `commitOne` per array | `Tree.circuit`: `cm = 0`, `there = 1`, `born = lLink`, `named = 1`, at the forks between (`forkAt`) |
| nothing owed (`owedOf s = none`) | `Owed.circuit`: `has · n = 0` |
| `firstOwn`'s record tests | `Opening.circuit`: `inLink = 0`, `link = 0`, `next = 0`, `links ≠ 0`, `nGroups ≠ 0` (inverses), `nIds = nOthers` |
| `firstOwn`'s `newGroupP`, `others == P.sent`, `L.plain == 0` | plan tests at the carried shape and groups (`groupL` on the plan's codes; `othersOf_frame₀`) |

Corollaries: `laterOwn_of_rows`, `commitOwn_of_rows`, `commitAtS_of_rows`, `firstOwn_of_rows`,
`firstSegmentOpening_of_rows` (with `Send.Spec` as the send-side hypothesis).

Left as hypotheses: the ties (cells = carried state) and that the carried frame's shape (and, at the
first segment, its groups) are the plan's (`hsh`, `hgs`: the frame never changes them after
`ChainCheck.start`); the plan tests named above; `Send.Spec`.
-/

namespace FlashVerify.Lane.Enc.K1Frame
open FlashVerify.Draw (P P_eq)
open FlashVerify.Lane.Enc.Rows (Lt LtSpec)

/-! ## 1. The rows -/

/-! ### laterOwn's frame tests -/

/-- The cells of `laterOwn`'s frame tests. -/
structure LCells (F : Type) where
  /-- 1 between a link's first and its close -/
  inLink : F
  /-- the frame's next call (first 0, laterOrClose 1, done 2) -/
  next : F
  /-- the moments received of the present link -/
  moments : F
  /-- the moments the shape gives the present link (`momentsDue`) -/
  due : F
  /-- the frame's next moment -/
  moment : F
  /-- the messages of that moment -/
  nSent : F
  /-- the numbers the sending returned -/
  nIds : F
deriving ProvableStruct

def lMain (x : Var LCells (F P)) : Circuit (F P) Unit := do
  assertZero (x.inLink - 1)
  assertZero (x.next - 1)
  Lt ⟨x.moments, x.due⟩
  Lt ⟨x.moment, x.due⟩
  assertZero (x.nSent - x.nIds)

instance lElaborated : ElaboratedCircuit (F P) LCells unit lMain := by
  elaborate_circuit

/-- The spec on the cells. -/
def LSpec (x : LCells (F P)) : Prop :=
  x.inLink = 1 ∧ x.next = 1 ∧ LtSpec ⟨x.moments, x.due⟩ ∧ LtSpec ⟨x.moment, x.due⟩ ∧
    x.nSent = x.nIds

theorem lSoundness :
    GeneralFormalCircuit.Soundness (Input := LCells) (Output := unit) (F P) lMain
      (fun _ _ => True) (fun x _ _ => LSpec x) := by
  circuit_proof_start [lMain, Lt, Gadgets.ToBits.rangeCheck]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_holds
  exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2, h3, h4, sub_eq_zero.1 h5⟩

theorem lCompleteness :
    GeneralFormalCircuit.Completeness (Input := LCells) (Output := unit) (F P) lMain
      (fun x _ _ => LSpec x ∧ x.due.val ≤ 2 ^ 32) (fun x _ _ => LSpec x) := by
  circuit_proof_start [lMain, Lt, Gadgets.ToBits.rangeCheck]
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hb⟩ := h_assumptions
  exact ⟨⟨sub_eq_zero.2 h1, sub_eq_zero.2 h2, ⟨h3, hb⟩, ⟨h4, hb⟩, sub_eq_zero.2 h5⟩,
    h1, h2, h3, h4, h5⟩

/-- **laterOwn's frame tests as a row** (sound for any cells; complete where `due ≤ 2^32`). -/
def Later.circuit : GeneralFormalCircuit (F P) LCells unit where
  main := lMain
  elaborated := lElaborated
  Assumptions _ _ := True
  Spec x _ _ := LSpec x
  ProverAssumptions x _ _ := LSpec x ∧ x.due.val ≤ 2 ^ 32
  ProverSpec x _ _ := LSpec x
  soundness := lSoundness
  completeness := lCompleteness


/-! ### commitOwn's place test, `commitFront`, `commitBehind`'s count -/

/-- The cells of the commitment's tests on the link's record. -/
structure CCells (F : Type) where
  /-- the frame's link (the walk's present link) -/
  cLink : F
  /-- the frame's next moment -/
  moment : F
  /-- the link record's number -/
  lLink : F
  /-- 1 if the sub-proof's last challenge is drawn -/
  handed : F
  /-- 1 if the link is closed -/
  done : F
  /-- the arrays the layout lays at the link's present moment -/
  nLaid : F
deriving ProvableStruct

def cMain (link moment nT : ℕ) (x : Var CCells (F P)) : Circuit (F P) Unit := do
  assertZero (x.cLink - Expression.const ((link : ℕ) : F P))
  assertZero (x.moment - Expression.const ((moment : ℕ) : F P))
  assertZero (x.lLink - x.cLink)
  assertZero x.handed
  assertZero x.done
  assertZero (x.nLaid - Expression.const ((nT : ℕ) : F P))

instance cElaborated (link moment nT : ℕ) : ElaboratedCircuit (F P) CCells unit (cMain link moment nT) := by
  elaborate_circuit

/-- The spec on the cells. -/
def CSpec (link moment nT : ℕ) (x : CCells (F P)) : Prop :=
  x.cLink = ((link : ℕ) : F P) ∧ x.moment = ((moment : ℕ) : F P) ∧ x.lLink = x.cLink ∧
    x.handed = 0 ∧ x.done = 0 ∧ x.nLaid = ((nT : ℕ) : F P)

theorem cSoundness (link moment nT : ℕ) :
    FormalAssertion.Soundness (F P) (cMain link moment nT) (fun _ => True)
      (fun x => CSpec link moment nT x) := by
  circuit_proof_start [cMain]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_holds
  exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3, h4, h5, sub_eq_zero.1 h6⟩

theorem cCompleteness (link moment nT : ℕ) :
    FormalAssertion.Completeness (F P) (cMain link moment nT) (fun _ => True)
      (fun x => CSpec link moment nT x) := by
  circuit_proof_start [cMain]
  dsimp only [CSpec] at h_spec
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_spec
  exact ⟨sub_eq_zero.2 h1, sub_eq_zero.2 h2, sub_eq_zero.2 h3, h4, h5, sub_eq_zero.2 h6⟩

/-- **The commitment's tests on the link's record as a row** (`link`, `moment`: the place; `nT`: the
plan's number of arrays). -/
def Commit.circuit (link moment nT : ℕ) : FormalAssertion (F P) CCells where
  main := cMain link moment nT
  elaborated := cElaborated link moment nT
  Assumptions _ := True
  Spec x := CSpec link moment nT x
  soundness := cSoundness link moment nT
  completeness := cCompleteness link moment nT

/-! ### `commitBehind`'s test of one array (`L3.commitOne`) -/

/-- The cells of one array's mark. -/
structure TCells (F : Type) where
  /-- 1 if the array has a root already, or is no tree of the fork -/
  cm : F
  /-- 1 if the link's record lists the array -/
  there : F
  /-- the link that committed to it -/
  born : F
  /-- the link record's number -/
  lLink : F
  /-- 1 if its name is laid at the link's present moment -/
  named : F
deriving ProvableStruct

def tMain (x : Var TCells (F P)) : Circuit (F P) Unit := do
  assertZero x.cm
  assertZero (x.there - 1)
  assertZero (x.born - x.lLink)
  assertZero (x.named - 1)

instance tElaborated : ElaboratedCircuit (F P) TCells unit tMain := by
  elaborate_circuit

/-- The spec on the cells. -/
def TSpec (x : TCells (F P)) : Prop := x.cm = 0 ∧ x.there = 1 ∧ x.born = x.lLink ∧ x.named = 1

theorem tSoundness :
    FormalAssertion.Soundness (F P) tMain (fun _ => True) (fun x => TSpec x) := by
  circuit_proof_start [tMain]
  obtain ⟨h1, h2, h3, h4⟩ := h_holds
  exact ⟨h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3, sub_eq_zero.1 h4⟩

theorem tCompleteness :
    FormalAssertion.Completeness (F P) tMain (fun _ => True) (fun x => TSpec x) := by
  circuit_proof_start [tMain]
  dsimp only [TSpec] at h_spec
  obtain ⟨h1, h2, h3, h4⟩ := h_spec
  exact ⟨h1, sub_eq_zero.2 h2, sub_eq_zero.2 h3, sub_eq_zero.2 h4⟩

/-- **One array's mark as a row.** -/
def Tree.circuit : FormalAssertion (F P) TCells where
  main := tMain
  elaborated := tElaborated
  Assumptions _ := True
  Spec x := TSpec x
  soundness := tSoundness
  completeness := tCompleteness

/-! ### Nothing owed -/

/-- The cells of the debt of rows. -/
structure OCells (F : Type) where
  /-- 1 if a number of rows is carried -/
  has : F
  /-- that number (0 where none) -/
  n : F
deriving ProvableStruct

def oMain (x : Var OCells (F P)) : Circuit (F P) Unit := do
  assertZero (x.has * x.n)

instance oElaborated : ElaboratedCircuit (F P) OCells unit oMain := by
  elaborate_circuit

/-- The spec on the cells. -/
def OSpec (x : OCells (F P)) : Prop := x.has * x.n = 0

theorem oSoundness :
    FormalAssertion.Soundness (F P) oMain (fun _ => True) (fun x => OSpec x) := by
  circuit_proof_start [oMain]
  exact h_holds

theorem oCompleteness :
    FormalAssertion.Completeness (F P) oMain (fun _ => True) (fun x => OSpec x) := by
  circuit_proof_start [oMain]
  dsimp only [OSpec] at h_spec
  exact h_spec

/-- **"Nothing owed" as a row.** -/
def Owed.circuit : FormalAssertion (F P) OCells where
  main := oMain
  elaborated := oElaborated
  Assumptions _ := True
  Spec x := OSpec x
  soundness := oSoundness
  completeness := oCompleteness

/-! ### firstOwn's record tests -/

/-- The cells of `firstOwn`'s tests on the carried record. -/
structure FCells (F : Type) where
  /-- 1 between a link's first and its close -/
  inLink : F
  /-- the frame's link -/
  link : F
  /-- the shape's number of links -/
  links : F
  /-- the frame's number of groups -/
  nGroups : F
  /-- the frame's next call (first 0) -/
  next : F
  /-- the numbers the sending returned -/
  nIds : F
  /-- the messages the record announces -/
  nOthers : F
deriving ProvableStruct

def fMain (x : Var FCells (F P)) : Circuit (F P) Unit := do
  assertZero x.inLink
  assertZero x.link
  assertZero x.next
  let w : Expression (F P) ← witness
    (Witgen.FExpr.inv (.expr x.links) : field (Witgen.FExpr (F P)))
  assertZero (x.links * w - 1)
  let v : Expression (F P) ← witness
    (Witgen.FExpr.inv (.expr x.nGroups) : field (Witgen.FExpr (F P)))
  assertZero (x.nGroups * v - 1)
  assertZero (x.nIds - x.nOthers)

instance fElaborated : ElaboratedCircuit (F P) FCells unit fMain := by
  elaborate_circuit

/-- The spec on the cells. -/
def FSpec (x : FCells (F P)) : Prop :=
  x.inLink = 0 ∧ x.link = 0 ∧ x.next = 0 ∧ x.links ≠ 0 ∧ x.nGroups ≠ 0 ∧ x.nIds = x.nOthers

theorem ne_zero_of_inv {a w : F P} (h : a * w - 1 = 0) : a ≠ 0 := by
  intro h0
  rw [h0, zero_mul, zero_sub] at h
  exact Rows.one_ne_zero' (neg_eq_zero.1 h)

theorem fSoundness :
    FormalAssertion.Soundness (F P) fMain (fun _ => True) (fun x => FSpec x) := by
  circuit_proof_start [fMain]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_holds
  exact ⟨h1, h2, h3, ne_zero_of_inv h4, ne_zero_of_inv h5, sub_eq_zero.1 h6⟩

theorem fCompleteness :
    FormalAssertion.Completeness (F P) fMain (fun _ => True) (fun x => FSpec x) := by
  circuit_proof_start [fMain]
  dsimp only [FSpec] at h_spec
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h_spec
  obtain ⟨hw, hv⟩ := h_env
  exact ⟨s1, s2, s3, by rw [hw, mul_inv_cancel₀ s4, sub_self],
    by rw [hv, mul_inv_cancel₀ s5, sub_self], sub_eq_zero.2 s6⟩

/-- **firstOwn's record tests as a row** (two witness cells: the inverses). -/
def Opening.circuit : FormalAssertion (F P) FCells where
  main := fMain
  elaborated := fElaborated
  Assumptions _ := True
  Spec x := FSpec x
  soundness := fSoundness
  completeness := fCompleteness


/-! ## 2. The ties to the carried record, and the tests against upstream -/

open OnBytes OnBytes.Model Desc.Plain
open OnBytes.Params (ReqLink ReqMessage ReqShape)
open FlashVerify.Lane.Enc.Rows (bit val_cast cast_inj bit_one bit_zero)
open FlashVerify.Lane.Enc.K2Join (JCells JSpec JTie joinL_of_spec spec_of_joinL getD_of_some)
open VerifiableInference.Desc.Ground (ok joinL joinP)
open VerifiableInference.Desc.First.Send (joinOwnP joinAll)

theorem one_lt_P : 1 < P := by rw [P_eq]; norm_num

/-- The frame's next call as a number. -/
def nextNum : ReqNext → ℕ
  | .first => 0
  | .laterOrClose => 1
  | .done => 2

theorem nextNum_lt (n : ReqNext) : nextNum n < P := by
  cases n <;> simp only [nextNum] <;> rw [P_eq] <;> norm_num

theorem nextNum_one {n : ReqNext} (h : ((nextNum n : ℕ) : F P) = 1) : n = .laterOrClose := by
  have e : nextNum n = 1 := cast_inj (nextNum_lt n) one_lt_P (by rw [h, Nat.cast_one])
  cases n <;> simp_all [nextNum]

theorem nextNum_zero {n : ReqNext} (h : ((nextNum n : ℕ) : F P) = 0) : n = .first := by
  have e : nextNum n = 0 := cast_inj (nextNum_lt n) (by rw [P_eq]; norm_num)
    (by rw [h, Nat.cast_zero])
  cases n <;> simp_all [nextNum]

/-- `a < b` from the less-than row at cells holding `a` and `b`. -/
theorem lt_of_ltSpec {a b : ℕ} {u v : F P} (h : LtSpec ⟨u, v⟩) (hu : u = ((a : ℕ) : F P))
    (hv : v = ((b : ℕ) : F P)) (ha : a < P) (hb : b < P) : a < b := by
  have := h.2
  simp only at this
  rw [hu, hv, val_cast ha, val_cast hb] at this
  exact this

/-- The less-than row's spec at cells holding `a < b ≤ 2^32`. -/
theorem ltSpec_of_lt {a b : ℕ} {u v : F P} (hu : u = ((a : ℕ) : F P)) (hv : v = ((b : ℕ) : F P))
    (hab : a < b) (hb : b ≤ 2 ^ 32) (hbP : b < P) : LtSpec ⟨u, v⟩ := by
  have haP : a < P := by omega
  refine ⟨?_, ?_⟩ <;> simp only <;> rw [hu] <;> try rw [hv]
  · rw [val_cast haP]; omega
  · rw [val_cast haP, val_cast hbP]; exact hab

/-- A number below `P` whose cell is 0 is 0. -/
theorem zero_of_cast {a : ℕ} (ha : a < P) (h : ((a : ℕ) : F P) = 0) : a = 0 :=
  cast_inj ha (by rw [P_eq]; norm_num) (by rw [h, Nat.cast_zero])

/-! ### laterOwn's frame tests -/

/-- **The cells hold the carried record's numbers** that `laterOwn`'s frame tests read (`ids`: the
numbers the sending returned). -/
structure LTie (x : LCells (F P)) (c : ChainCheck) (ids : Array ℕ) : Prop where
  inLink : x.inLink = bit c.inLink
  next : x.next = ((nextNum c.frame.next : ℕ) : F P)
  moments : x.moments = ((c.moments : ℕ) : F P)
  due : x.due = ((c.momentsDue : ℕ) : F P)
  moment : x.moment = ((c.frame.moment : ℕ) : F P)
  nSent : x.nSent = (((c.frame.atMoment c.frame.moment).length : ℕ) : F P)
  nIds : x.nIds = ((ids.size : ℕ) : F P)
  lt : c.moments < P ∧ c.momentsDue < P ∧ c.frame.moment < P ∧
    (c.frame.atMoment c.frame.moment).length < P ∧ ids.size < P

theorem momentsDue_some {c : ChainCheck} {Lk : ReqLink}
    (h : c.frame.shape.link[c.frame.link]? = some Lk) : c.momentsDue = reqMoments Lk := by
  simp only [ChainCheck.momentsDue, ChainCheck.momentsOf, ChainCheck.link, h, Option.map_some,
    Option.getD_some]

theorem momentsDue_none {c : ChainCheck} (h : c.frame.shape.link[c.frame.link]? = none) :
    c.momentsDue = 0 := by
  simp only [ChainCheck.momentsDue, ChainCheck.momentsOf, ChainCheck.link, h, Option.map_none,
    Option.getD_none]

/-- **laterOwn's frame tests from the row** (soundness against upstream). -/
theorem later_of_spec {x : LCells (F P)} {c : ChainCheck} {ids : Array ℕ} (h : LSpec x)
    (t : LTie x c ids) :
    (c.inLink && decide (c.moments < c.momentsDue)) = true ∧
    ∃ Lk, c.frame.shape.link[c.frame.link]? = some Lk ∧
      (c.frame.next == ReqNext.laterOrClose && decide (c.frame.moment < reqMoments Lk)) = true ∧
      (c.frame.atMoment c.frame.moment).length = ids.size := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨l1, l2, l3, l4, l5⟩ := t.lt
  have e1 : c.inLink = true := bit_one (t.inLink ▸ h1)
  have e2 : c.frame.next = .laterOrClose := nextNum_one (t.next ▸ h2)
  have e3 : c.moments < c.momentsDue := lt_of_ltSpec h3 t.moments t.due l1 l2
  have e4 : c.frame.moment < c.momentsDue := lt_of_ltSpec h4 t.moment t.due l3 l2
  have e5 : (c.frame.atMoment c.frame.moment).length = ids.size :=
    cast_inj l4 l5 (by rw [← t.nSent, ← t.nIds, h5])
  cases hL : c.frame.shape.link[c.frame.link]? with
  | none => rw [momentsDue_none hL] at e3; omega
  | some Lk =>
    rw [momentsDue_some hL] at e4
    refine ⟨by simp [e1, e3], Lk, rfl, by simp [e2, e4], e5⟩

/-- **laterOwn's frame tests give the row's spec** at tied cells (completeness against upstream),
where the link has at most `2^32` moments. -/
theorem spec_of_later {x : LCells (F P)} {c : ChainCheck} {ids : Array ℕ} {Lk : ReqLink}
    (hdue : (c.inLink && decide (c.moments < c.momentsDue)) = true)
    (hLk : c.frame.shape.link[c.frame.link]? = some Lk)
    (hnext : (c.frame.next == ReqNext.laterOrClose && decide (c.frame.moment < reqMoments Lk)) = true)
    (hlen : (c.frame.atMoment c.frame.moment).length = ids.size) (hb : c.momentsDue ≤ 2 ^ 32)
    (t : LTie x c ids) : LSpec x ∧ x.due.val ≤ 2 ^ 32 := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := t.lt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdue hnext
  rw [← momentsDue_some hLk] at hnext
  refine ⟨⟨?_, ?_, ltSpec_of_lt t.moments t.due hdue.2 hb l2,
    ltSpec_of_lt t.moment t.due hnext.2 hb l2, ?_⟩, ?_⟩
  · rw [t.inLink, hdue.1]; rfl
  · rw [t.next, hnext.1]; simp [nextNum]
  · rw [t.nSent, t.nIds, hlen]
  · rw [t.due, val_cast l2]; exact hb

/-! ### The joins of `joinOwnP` -/

variable {L : Type}

/-- The state behind one join (as `joinP` leaves it where it says yes). -/
def joinD (d : DState L) (g o : ℕ) (kept : Bool) : DState L := (joinP d g o kept).getD d

/-- **A join from the row** (soundness against upstream). -/
theorem joinP_of_spec {nM : ℕ} {x : JCells nM (F P)} {d : DState L} {g o : ℕ} {kept : Bool}
    (h : JSpec x) (t : JTie x d.st g o kept) : joinP d g o kept = some (joinD d g o kept) := by
  have hok := joinL_of_spec h t
  obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 (bit_one (t.there ▸ h.1))
  simp only [joinD, joinP, hok, if_true, hG, Option.map_some, Option.getD_some]

/-- **A yes of `joinP` gives the row's spec** at tied cells (completeness against upstream). -/
theorem spec_of_joinP {nM : ℕ} {x : JCells nM (F P)} {d d' : DState L} {g o : ℕ} {kept : Bool}
    (h : joinP d g o kept = some d') (t : JTie x d.st g o kept) : JSpec x := by
  by_cases hok : ok (joinL d.st g o kept) = true
  · exact spec_of_joinL hok t
  · simp [joinP, hok] at h

theorem joinD_of_some {d d' : DState L} {g o : ℕ} {kept : Bool} (h : joinP d g o kept = some d') :
    joinD d g o kept = d' := by
  simp only [joinD, h, Option.getD_some]

/-- One message joins group `g`. -/
def stepJ (g : ℕ) (d : DState L) (x : ReqMessage × ℕ) : DState L :=
  joinD d g x.2 (decide (0 < x.1.life))

/-- The state behind the joins of `l`. -/
def joinsD (g : ℕ) (l : List (ReqMessage × ℕ)) (d : DState L) : DState L := l.foldl (stepJ g) d

/-- **The join rows**: row `k` at the state behind the first `k` joins (`nM k`: the group's members
then). -/
def JRows (g : ℕ) (l : List (ReqMessage × ℕ)) (d : DState L) (nM : ℕ → ℕ)
    (xk : (k : ℕ) → JCells (nM k) (F P)) : Prop :=
  ∀ k (hk : k < l.length), JSpec (xk k) ∧
    JTie (xk k) (joinsD g (l.take k) d).st g l[k].2 (decide (0 < l[k].1.life))

theorem joinsD_cons (g : ℕ) (a : ReqMessage × ℕ) (l : List (ReqMessage × ℕ)) (d : DState L) :
    joinsD g (a :: l) d = joinsD g l (stepJ g d a) := rfl

/-- **`joinAll` from the join rows.** -/
theorem joinAll_of_rows (p : GPar) (g : ℕ) :
    ∀ (l : List (ReqMessage × ℕ)) (d : DState L) (nM : ℕ → ℕ) (xk : (k : ℕ) → JCells (nM k) (F P)),
      JRows g l d nM xk → joinAll groundG p g l d = some (joinsD g l d)
  | [], _, _, _, _ => rfl
  | a :: l, d, nM, xk, h => by
    have h0 := h 0 (by simp)
    simp only [List.take_zero, joinsD, List.foldl_nil, List.getElem_cons_zero] at h0
    have e := joinP_of_spec h0.1 h0.2
    have ih := joinAll_of_rows p g l (stepJ g d a) (fun k => nM (k + 1)) (fun k => xk (k + 1))
      fun k hk => by
        have := h (k + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.take_succ_cons, joinsD_cons, List.getElem_cons_succ] using this
    simp only [joinAll]
    show (joinP d g a.2 (decide (0 < a.1.life))).bind (joinAll groundG p g l) = _
    exact (congrArg (fun o => Option.bind o (joinAll groundG p g l)) e).trans ih

/-- **A yes of `joinAll` gives each join row's spec** at tied cells (completeness against
upstream). -/
theorem rows_of_joinAll (p : GPar) (g : ℕ) :
    ∀ (l : List (ReqMessage × ℕ)) (d d' : DState L), joinAll groundG p g l d = some d' →
      ∀ k (hk : k < l.length) {nM : ℕ} (x : JCells nM (F P)),
        JTie x (joinsD g (l.take k) d).st g l[k].2 (decide (0 < l[k].1.life)) → JSpec x
  | [], _, _, _, k, hk, _, _, _ => absurd hk (by simp)
  | a :: l, d, d', h, k, hk, nM, x, t => by
    simp only [joinAll] at h
    change (joinP d g a.2 (decide (0 < a.1.life))).bind (joinAll groundG p g l) = some d' at h
    obtain ⟨d₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    cases k with
    | zero =>
      simp only [List.take_zero, joinsD, List.foldl_nil, List.getElem_cons_zero] at t
      exact spec_of_joinP h₁ t
    | succ k =>
      have e : stepJ g d a = d₁ := joinD_of_some h₁
      simp only [List.take_succ_cons, joinsD_cons, List.getElem_cons_succ, e] at t
      exact rows_of_joinAll p g l d₁ d' h₂ k (by simp only [List.length_cons] at hk; omega) x t

/-- **`joinOwnP` from the join rows** and the length test. -/
theorem joinOwnP_of_rows (p : GPar) (d : DState L) (f : ReqFrame) (sent : List ReqMessage)
    (ids : Array ℕ) (hlen : sent.length = ids.size) (nM : ℕ → ℕ)
    (xk : (k : ℕ) → JCells (nM k) (F P)) (h : JRows f.group (zipT sent ids.toList) d nM xk) :
    joinOwnP groundG p d f sent ids =
      some ({ f with own := f.own ++ ids }, joinsD f.group (zipT sent ids.toList) d) := by
  unfold joinOwnP
  rw [if_pos (by simp [hlen]), joinAll_of_rows p f.group _ d nM xk h]
  rfl

/-- **A yes of `joinOwnP` gives the length test and each join row's spec** at tied cells. -/
theorem rows_of_joinOwnP (p : GPar) (d : DState L) (f : ReqFrame) (sent : List ReqMessage)
    (ids : Array ℕ) (y : ReqFrame × DState L) (h : joinOwnP groundG p d f sent ids = some y) :
    sent.length = ids.size ∧ ∀ k (hk : k < (zipT sent ids.toList).length) {nM : ℕ}
      (x : JCells nM (F P)), JTie x (joinsD f.group ((zipT sent ids.toList).take k) d).st f.group
        (zipT sent ids.toList)[k].2 (decide (0 < (zipT sent ids.toList)[k].1.life)) → JSpec x := by
  unfold joinOwnP at h
  by_cases hl : (sent.length == ids.size) = true
  · rw [if_pos hl] at h
    obtain ⟨d', hd, -⟩ := Option.map_eq_some_iff.1 h
    exact ⟨beq_iff_eq.1 hl, rows_of_joinAll p f.group _ d d' hd⟩
  · rw [if_neg hl] at h; exact absurd h (by simp)


/-! ### commitOwn's place test, `commitFront`, `commitBehind`'s count -/

open L3 (commitFront commitBehind commitOne laidHere)

/-- **The cells hold the link record's numbers** that the commitment's tests read (`link`, `moment`:
the place; `nT`: the plan's number of arrays). -/
structure CTie (x : CCells (F P)) (Lc : LinkCtx) (link moment nT : ℕ) : Prop where
  cLink : x.cLink = ((Lc.check.frame.link : ℕ) : F P)
  mom : x.moment = ((Lc.check.frame.moment : ℕ) : F P)
  lLink : x.lLink = ((Lc.link : ℕ) : F P)
  handed : x.handed = bit Lc.handed
  done : x.done = bit Lc.done
  nLaid : x.nLaid = (((laidHere Lc).length : ℕ) : F P)
  lt : Lc.check.frame.link < P ∧ Lc.check.frame.moment < P ∧ Lc.link < P ∧
    (laidHere Lc).length < P ∧ link < P ∧ moment < P ∧ nT < P

/-- **The commitment's tests from the row** (soundness against upstream). -/
theorem commit_of_spec {x : CCells (F P)} {Lc : LinkCtx} {link moment nT : ℕ}
    (h : CSpec link moment nT x) (t : CTie x Lc link moment nT) :
    Lc.check.frame.link = link ∧ Lc.check.frame.moment = moment ∧ commitFront Lc = .ok () ∧
      (laidHere Lc).length = nT := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := t.lt
  have e1 : Lc.check.frame.link = link := cast_inj l1 l5 (by rw [← t.cLink, h1])
  have e2 : Lc.check.frame.moment = moment := cast_inj l2 l6 (by rw [← t.mom, h2])
  have e3 : Lc.link = Lc.check.frame.link := cast_inj l3 l1 (by rw [← t.lLink, ← t.cLink, h3])
  have e4 : Lc.handed = false := bit_zero (t.handed ▸ h4)
  have e5 : Lc.done = false := bit_zero (t.done ▸ h5)
  have e6 : (laidHere Lc).length = nT := cast_inj l4 l7 (by rw [← t.nLaid, h6])
  refine ⟨e1, e2, ?_, e6⟩
  simp [commitFront, e4, e5, ChainCheck.link, e3]

/-- **The commitment's tests give the row's spec** at tied cells (completeness against upstream). -/
theorem spec_of_commit {x : CCells (F P)} {Lc : LinkCtx} {link moment nT : ℕ}
    (hl : Lc.check.frame.link = link) (hm : Lc.check.frame.moment = moment)
    (hf : commitFront Lc = .ok ()) (hn : (laidHere Lc).length = nT) (t : CTie x Lc link moment nT) :
    CSpec link moment nT x := by
  have hf' : Lc.handed = false ∧ Lc.done = false ∧ Lc.link = Lc.check.frame.link := by
    cases hh : Lc.handed <;> cases hd : Lc.done <;>
      simp [commitFront, hh, hd, ChainCheck.link] at hf ⊢
    exact hf
  obtain ⟨e4, e5, e3⟩ := hf'
  refine ⟨by rw [t.cLink, hl], by rw [t.mom, hm], by rw [t.lLink, t.cLink, e3], ?_, ?_,
    by rw [t.nLaid, hn]⟩
  · rw [t.handed, e4]; rfl
  · rw [t.done, e5]; rfl

/-! ### `commitBehind`'s test of one array -/

/-- **The cells hold the numbers that `commitOne Lc Fk t` reads.** -/
structure TTie (x : TCells (F P)) (Lc : LinkCtx) (Fk : Fork) (t : ℕ) : Prop where
  cm : x.cm = bit (((Fk.trees[t]?).map (·.root.isSome)).getD true)
  there : x.there = bit (Lc.arrayOf[t]?).isSome
  born : x.born = (((Lc.arrayOf.getD t default).1 : ℕ) : F P)
  lLink : x.lLink = ((Lc.link : ℕ) : F P)
  named : x.named = bit ((laidHere Lc).any fun a => a.1 == (Lc.arrayOf.getD t default).2)
  lt : (Lc.arrayOf.getD t default).1 < P ∧ Lc.link < P

/-- **One array's mark from the row** (soundness against upstream). -/
theorem commitOne_of_spec {x : TCells (F P)} {Lc : LinkCtx} {Fk : Fork} {t : ℕ} (h : TSpec x)
    (tt : TTie x Lc Fk t) : commitOne Lc Fk t = .ok (Fk.rootTaken t 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨l1, l2⟩ := tt.lt
  have e1 := bit_zero (tt.cm ▸ h1)
  obtain ⟨a, hA⟩ := Option.isSome_iff_exists.1 (bit_one (tt.there ▸ h2))
  have eA := getD_of_some hA
  have hb := tt.born
  have hn := tt.named
  rw [eA] at hb hn l1
  have e3 : a.1 = Lc.link := cast_inj l1 l2 (by rw [← hb, ← tt.lLink, h3])
  have e4 := bit_one (hn ▸ h4)
  obtain ⟨born, name⟩ := a
  simp only at e3 e4
  subst e3
  simp only [commitOne, e1, hA, beq_self_eq_true, e4, Bool.not_false, Bool.and_self, if_true]

theorem commitOne_val {Lc : LinkCtx} {Fk Fk' : Fork} {t : ℕ} (h : commitOne Lc Fk t = .ok Fk') :
    Fk' = Fk.rootTaken t 0 := by
  simp only [commitOne] at h
  split_ifs at h
  · injection h with h; exact h.symm

/-- **A yes of `commitOne` gives the row's spec** at tied cells (completeness against upstream). -/
theorem spec_of_commitOne {x : TCells (F P)} {Lc : LinkCtx} {Fk Fk' : Fork} {t : ℕ}
    (h : commitOne Lc Fk t = .ok Fk') (tt : TTie x Lc Fk t) : TSpec x := by
  obtain ⟨l1, l2⟩ := tt.lt
  simp only [commitOne] at h
  cases hA : Lc.arrayOf[t]? with
  | none => simp [hA] at h
  | some a =>
    obtain ⟨born, name⟩ := a
    have eA := getD_of_some hA
    simp only [hA] at h
    split_ifs at h with hc
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    refine ⟨by rw [tt.cm, c1]; rfl, by rw [tt.there, hA]; rfl, by rw [tt.born, tt.lLink, eA, c2],
      by rw [tt.named, eA]; simp only [c3]; rfl⟩

/-! ### The arrays of a commitment -/

/-- The fork behind the marks of `ts`. -/
def forkAt (ts : List ℕ) (Fk : Fork) : Fork := ts.foldl (fun F t => F.rootTaken t 0) Fk

/-- **The arrays' rows**: row `k` at the fork behind the first `k` marks. -/
def TRows (Lc : LinkCtx) (Fk : Fork) (ts : List ℕ) (xt : ℕ → TCells (F P)) : Prop :=
  ∀ k (hk : k < ts.length), TSpec (xt k) ∧ TTie (xt k) Lc (forkAt (ts.take k) Fk) ts[k]

/-- A fold whose every step says yes with `g` says yes with the plain fold. -/
theorem foldlM_ok {α β : Type} (f : β → α → Except String β) (g : β → α → β) :
    ∀ (l : List α) (s : β), (∀ k (hk : k < l.length),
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

/-- A fold that says yes, whose steps say yes only with `g`: every step says yes, from the plain
fold's states. -/
theorem foldlM_steps {α β : Type} (f : β → α → Except String β) (g : β → α → β)
    (hg : ∀ s a s', f s a = .ok s' → s' = g s a) :
    ∀ (l : List α) (s s' : β), l.foldlM f s = .ok s' →
      ∀ k (hk : k < l.length), ∃ s'', f ((l.take k).foldl g s) l[k] = .ok s''
  | [], _, _, _, k, hk => absurd hk (by simp)
  | a :: l, s, s', h, k, hk => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases e : f s a with
    | error err => rw [e] at h; cases h
    | ok s₁ =>
      rw [e] at h
      have hs := hg s a s₁ e
      subst hs
      cases k with
      | zero => exact ⟨_, by simpa using e⟩
      | succ k =>
        simpa only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ] using
          foldlM_steps f g hg l (g s a) s' h k (by simp only [List.length_cons] at hk; omega)

/-- **`commitBehind` from the rows**: the count (the commitment's row) and one row an array. -/
theorem commitBehind_of_rows (Lc : LinkCtx) (check : ChainCheck) (Fk : Fork) (ts : List ℕ)
    (hn : (laidHere Lc).length = ts.length) (xt : ℕ → TCells (F P)) (h : TRows Lc Fk ts xt) :
    commitBehind Lc check Fk ts =
      .ok ({ Lc with check := check, moments := Lc.moments + 1 }, forkAt ts Fk) := by
  unfold commitBehind
  rw [foldlM_ok (commitOne Lc) (fun F t => F.rootTaken t 0) ts Fk
    fun k hk => commitOne_of_spec (h k hk).1 (h k hk).2]
  simp only [bind, Except.bind, hn, beq_self_eq_true, if_true, pure, Except.pure]
  rfl

/-- **A yes of `commitBehind` gives the count and each array row's spec** at tied cells. -/
theorem rows_of_commitBehind {Lc : LinkCtx} {check : ChainCheck} {Fk : Fork} {ts : List ℕ}
    {LF : LinkCtx × Fork} (h : commitBehind Lc check Fk ts = .ok LF) :
    (laidHere Lc).length = ts.length ∧ ∀ k (hk : k < ts.length) (x : TCells (F P)),
      TTie x Lc (forkAt (ts.take k) Fk) ts[k] → TSpec x := by
  unfold commitBehind at h
  cases e : ts.foldlM (commitOne Lc) Fk with
  | error err => rw [e] at h; cases h
  | ok F' =>
    rw [e] at h
    simp only [bind, Except.bind] at h
    refine ⟨?_, fun k hk x tt => ?_⟩
    · split_ifs at h with hc
      exact (beq_iff_eq.1 hc).symm
    · obtain ⟨s'', hs⟩ := foldlM_steps (commitOne Lc) (fun F t => F.rootTaken t 0)
        (fun _ _ _ h => commitOne_val h) ts Fk F' e k hk
      exact spec_of_commitOne hs tt

/-! ### Nothing owed -/

open VerifiableInference.Desc.First (S)

/-- **The cells hold the carried debt of rows.** -/
structure OTie (x : OCells (F P)) (s : S) : Prop where
  has : x.has = bit s.rowsOwed.isSome
  n : x.n = ((s.rowsOwed.getD 0 : ℕ) : F P)
  lt : s.rowsOwed.getD 0 < P

/-- **Nothing owed, from the row** (soundness against upstream). -/
theorem owed_of_spec {x : OCells (F P)} {s : S} (h : OSpec x) (t : OTie x s) :
    VerifiableInference.Desc.K1.owedOf s = none := by
  unfold VerifiableInference.Desc.K1.owedOf
  have hs := t.has
  have hn := t.n
  have hl := t.lt
  cases hr : s.rowsOwed with
  | none => rfl
  | some m =>
    rw [hr] at hs hn hl
    simp only [Option.isSome_some, Option.getD_some] at hs hn hl
    have e : (1 : F P) * ((m : ℕ) : F P) = 0 := by
      rw [← show bit true = 1 from rfl, ← hs, ← hn]; exact h
    rw [one_mul] at e
    rw [zero_of_cast hl e]; rfl

/-- **Nothing owed gives the row's spec** at tied cells (completeness against upstream). -/
theorem spec_of_owed {x : OCells (F P)} {s : S} (h : VerifiableInference.Desc.K1.owedOf s = none)
    (t : OTie x s) : OSpec x := by
  unfold OSpec
  rw [t.has, t.n]
  unfold VerifiableInference.Desc.K1.owedOf at h
  cases hr : s.rowsOwed with
  | none => simp [bit]
  | some m =>
    rw [hr] at h
    have hm : m = 0 := by
      by_contra hne
      simp [Option.filter, hne] at h
    subst hm
    simp

/-! ### firstOwn's record tests -/

open FlashVerify.Lane.Enc.K1First (othersOf frame₁)

/-- **The cells hold the carried record's numbers** that `firstOwn`'s tests read (`ids`: the
numbers the sending returned). -/
structure FTie (x : FCells (F P)) (c : ChainCheck) (ids : Array ℕ) : Prop where
  inLink : x.inLink = bit c.inLink
  link : x.link = ((c.frame.link : ℕ) : F P)
  links : x.links = ((c.links : ℕ) : F P)
  nGroups : x.nGroups = ((c.frame.groups.size : ℕ) : F P)
  next : x.next = ((nextNum c.frame.next : ℕ) : F P)
  nIds : x.nIds = ((ids.size : ℕ) : F P)
  nOthers : x.nOthers = (((othersOf c.frame).size : ℕ) : F P)
  lt : c.frame.link < P ∧ c.links < P ∧ c.frame.groups.size < P ∧ ids.size < P ∧
    (othersOf c.frame).size < P

/-- **firstOwn's record tests from the row** (soundness against upstream). -/
theorem first_of_spec {x : FCells (F P)} {c : ChainCheck} {ids : Array ℕ} (h : FSpec x)
    (t : FTie x c ids) :
    (!c.inLink && decide (c.link < c.links)) = true ∧ (c.frame.next == .first) = true ∧
      (c.frame.link == 0) = true ∧ (∃ Lk, c.frame.shape.link[c.frame.link]? = some Lk) ∧
      (∃ Gr, c.frame.groups[c.frame.link]? = some Gr) ∧ ids.size = (othersOf c.frame).size := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨l1, l2, l3, l4, l5⟩ := t.lt
  have e1 : c.inLink = false := bit_zero (t.inLink ▸ h1)
  have e2 : c.frame.link = 0 := zero_of_cast l1 (t.link ▸ h2)
  have e3 : c.frame.next = .first := nextNum_zero (t.next ▸ h3)
  have e4 : 0 < c.links := Nat.pos_of_ne_zero fun h0 => h4 (by rw [t.links, h0, Nat.cast_zero])
  have e5 : 0 < c.frame.groups.size :=
    Nat.pos_of_ne_zero fun h0 => h5 (by rw [t.nGroups, h0, Nat.cast_zero])
  have e6 : ids.size = (othersOf c.frame).size :=
    cast_inj l4 l5 (by rw [← t.nIds, ← t.nOthers, h6])
  have hlk : c.links = c.frame.shape.link.length := rfl
  refine ⟨by simp [e1, ChainCheck.link, e2, e4], by simp [e3], by simp [e2],
    ⟨_, List.getElem?_eq_getElem (by rw [e2]; omega)⟩,
    ⟨_, Array.getElem?_eq_getElem (by rw [e2]; omega)⟩, e6⟩

/-- **firstOwn's record tests give the row's spec** at tied cells (completeness against
upstream). -/
theorem spec_of_first {x : FCells (F P)} {c : ChainCheck} {ids : Array ℕ}
    (hlink : (!c.inLink && decide (c.link < c.links)) = true) (hnext : (c.frame.next == .first) = true)
    (h0 : (c.frame.link == 0) = true) (hG : ∃ Gr, c.frame.groups[c.frame.link]? = some Gr)
    (hsize : ids.size = (othersOf c.frame).size) (t : FTie x c ids) : FSpec x := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := t.lt
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hlink
  have hn : c.frame.next = .first := beq_iff_eq.1 hnext
  have e0 : c.frame.link = 0 := beq_iff_eq.1 h0
  obtain ⟨Gr, hGr⟩ := hG
  have hgs : c.frame.link < c.frame.groups.size := by
    by_contra hne
    rw [Array.getElem?_eq_none (by omega)] at hGr
    cases hGr
  refine ⟨by rw [t.inLink, hlink.1]; rfl, by rw [t.link, e0, Nat.cast_zero],
    by rw [t.next, hn]; simp [nextNum], ?_, ?_, by rw [t.nIds, t.nOthers, hsize]⟩
  · rw [t.links]
    intro h
    have := zero_of_cast l2 h
    have : c.link < c.links := hlink.2
    omega
  · rw [t.nGroups]
    intro h
    have := zero_of_cast l3 h
    omega

/-! ## 3. The corollaries: K1-3's and K1-4's yeses from the rows -/

open VerifiableInference.Desc.K1 (planOkOwn laterOwn commitOwn firstOwn)
open FlashVerify.Lane.Enc.Send (Spec)

/-- The frame behind a later moment. -/
def laterFrame (f : ReqFrame) (ids : Array ℕ) : ReqFrame :=
  { f with moment := f.moment + 1, own := f.own ++ ids }

/-- The walk's record behind a later moment. -/
def laterCheck (c : ChainCheck) (ids : Array ℕ) : ChainCheck :=
  { c with frame := laterFrame c.frame ids, sent := ids, moments := c.moments + 1 }

/-- The joins of a later moment: its messages with their numbers. -/
def laterJoins (f : ReqFrame) (ids : Array ℕ) : List (ReqMessage × ℕ) :=
  zipT (f.atMoment f.moment) ids.toList

/-- **`laterOwn` from the rows**: the send gadget's spec, laterOwn's frame row, one join row a
message. -/
theorem laterOwn_of_rows (Q : VerifiableInference.Desc.K1.Par) (c : ChainCheck) (d d' : DState Unit)
    (r₁ r₂ : Fmt.RoundView) (ids : Array ℕ) (sd an : List E) (need : ℕ)
    (hB : planOkOwn Q = true) (hl : Q.codes.lengthsOk = true) (hc : d.st.codes = Q.codes)
    (hs : Spec groundG Q.gp true d Q.sent r₁ r₂ (ids, sd, an, need, d'))
    {xl : LCells (F P)} (hxl : LSpec xl) (txl : LTie xl c ids)
    (nM : ℕ → ℕ) (xk : (k : ℕ) → JCells (nM k) (F P))
    (hj : JRows c.frame.group (laterJoins c.frame ids) d' nM xk) :
    laterOwn Q none c d [r₁, r₂] =
      .ok (laterCheck c ids, joinsD c.frame.group (laterJoins c.frame ids) d') := by
  obtain ⟨hdue, Lk, hLk, hnext, hlen⟩ := later_of_spec hxl txl
  have hjoin := joinOwnP_of_rows Q.gp d' { c.frame with moment := c.frame.moment + 1 }
    (c.frame.atMoment c.frame.moment) ids hlen nM xk hj
  exact K1Later.laterOwn_of_spec Q c d d' r₁ r₂ ids sd an need Lk _ hB hl hc hs hdue hLk hnext hjoin

/-- The notices of a link's moment, out of the shape. -/
def noticesAt (sh : ReqShape) (link moment : ℕ) : Array OracleNotice :=
  ReqFrame.notices (((sh.link[link]?.map (·.messages)).getD []).filter fun m => m.moment == moment)

/-- **commitOwn's place test from the commitment's row**, the carried shape and the plan's
notices. -/
theorem place_of_rows {Q : VerifiableInference.Desc.K1.Par} {link moment : ℕ} {Lc : LinkCtx}
    {sh : ReqShape} (e1 : Lc.check.frame.link = link) (e2 : Lc.check.frame.moment = moment)
    (hsh : Lc.check.frame.shape = sh) (hnt : (noticesAt sh link moment == Q.sent) = true) :
    (Lc.check.frame.link == link && Lc.check.frame.moment == moment &&
      ReqFrame.notices (Lc.check.frame.atMoment Lc.check.frame.moment) == Q.sent) = true := by
  have ha : Lc.check.frame.atMoment Lc.check.frame.moment =
      ((sh.link[link]?.map (·.messages)).getD []).filter fun m => m.moment == moment := by
    unfold ReqFrame.atMoment; rw [hsh, e1, e2]
  rw [ha, e1, e2, beq_self_eq_true, beq_self_eq_true, Bool.true_and, Bool.true_and]
  exact hnt

variable {Cl : Type}

/-- **`commitOwn`'s decide from the rows**: the send gadget's spec; the commitment's row (place,
front, count) with the plan's notices at the carried shape; laterOwn's frame row; one join row a
message; one row an array. -/
theorem commitOwn_of_rows (Q : VerifiableInference.Desc.K1.Par) (link moment : ℕ) (ts : List ℕ)
    (s : L3.St (DState Unit)) (d' : DState Unit) (r₁ r₂ : Fmt.RoundView) (ids : Array ℕ)
    (sd an : List E) (need : ℕ) (gs : List (List (ℕ × List UInt64))) (sh : ReqShape)
    (hB : planOkOwn Q = true) (hl : Q.codes.lengthsOk = true) (hc : s.w.st.codes = Q.codes)
    (hs : Spec groundG Q.gp true s.w Q.sent r₁ r₂ (ids, sd, an, need, d'))
    {xc : CCells (F P)} (hxc : CSpec link moment ts.length xc)
    (txc : CTie xc s.L link moment ts.length)
    (hsh : s.L.check.frame.shape = sh) (hnt : (noticesAt sh link moment == Q.sent) = true)
    {xl : LCells (F P)} (hxl : LSpec xl) (txl : LTie xl s.L.check ids)
    (nM : ℕ → ℕ) (xk : (k : ℕ) → JCells (nM k) (F P))
    (hj : JRows s.L.check.frame.group (laterJoins s.L.check.frame ids) d' nM xk)
    (xt : ℕ → TCells (F P)) (ht : TRows s.L s.F ts xt) :
    (commitOwn (Cl := Cl) Q link moment (some ts)).decide { owed := none, held := s } [r₁, r₂] gs =
      .ok { owed := none, held := { s with
              L := { s.L with check := laterCheck s.L.check ids, moments := s.L.moments + 1 },
              F := forkAt ts s.F,
              w := joinsD s.L.check.frame.group (laterJoins s.L.check.frame ids) d' } } := by
  obtain ⟨e1, e2, hfront, hn⟩ := commit_of_spec hxc txc
  obtain ⟨hdue, Lk, hLk, hnext, hlen⟩ := later_of_spec hxl txl
  have hjoin := joinOwnP_of_rows Q.gp d' { s.L.check.frame with moment := s.L.check.frame.moment + 1 }
    (s.L.check.frame.atMoment s.L.check.frame.moment) ids hlen nM xk hj
  have hbehind := commitBehind_of_rows s.L (laterCheck s.L.check ids) s.F ts hn xt ht
  exact K1Later.commitOwn_of_spec (Cl := Cl) Q link moment ts s d' r₁ r₂ ids sd an need Lk _ _ gs
    hB hl hc hs (place_of_rows e1 e2 hsh hnt) hfront hdue hLk hnext hjoin hbehind

/-- **The seat `commitAtS` from the rows** (proof places (1,some p,4/5/6/7)): as
`commitOwn_of_rows`, plus the row "nothing owed". -/
theorem commitAtS_of_rows (Q : VerifiableInference.Desc.K1.Par) (link moment : ℕ) (ts : List ℕ)
    (s : VerifiableInference.Desc.First.S) (Lc : LinkCtx) (Fk : Fork) (tl : HTailF2)
    (d' : DState Unit) (r₁ r₂ : Fmt.RoundView) (ids : Array ℕ) (sd an : List E) (need : ℕ)
    (gs : List (List (ℕ × List UInt64))) (sh : ReqShape)
    (hL : s.link? = some Lc) (hF : s.fork? = some Fk) (htl : s.tl? = some tl)
    {xo : OCells (F P)} (hxo : OSpec xo) (txo : OTie xo s)
    (hB : planOkOwn Q = true) (hl : Q.codes.lengthsOk = true) (hc : s.st.codes = Q.codes)
    (hs : Spec groundG Q.gp true (VerifiableInference.Desc.K1.stateOf s ()) Q.sent r₁ r₂
      (ids, sd, an, need, d'))
    {xc : CCells (F P)} (hxc : CSpec link moment ts.length xc)
    (txc : CTie xc Lc link moment ts.length)
    (hsh : Lc.check.frame.shape = sh) (hnt : (noticesAt sh link moment == Q.sent) = true)
    {xl : LCells (F P)} (hxl : LSpec xl) (txl : LTie xl Lc.check ids)
    (nM : ℕ → ℕ) (xk : (k : ℕ) → JCells (nM k) (F P))
    (hj : JRows Lc.check.frame.group (laterJoins Lc.check.frame ids) d' nM xk)
    (xt : ℕ → TCells (F P)) (ht : TRows Lc Fk ts xt) :
    (VerifiableInference.Desc.K1.commitAtS (Cl := Cl) Q link moment (some ts)).decide s [r₁, r₂] gs =
      .ok (((VerifiableInference.Desc.K1.laid s
          (joinsD Lc.check.frame.group (laterJoins Lc.check.frame ids) d')).putLink
          { Lc with check := laterCheck Lc.check ids, moments := Lc.moments + 1 }).putFork
          (forkAt ts Fk)) := by
  obtain ⟨e1, e2, hfront, hn⟩ := commit_of_spec hxc txc
  obtain ⟨hdue, Lk, hLk, hnext, hlen⟩ := later_of_spec hxl txl
  have hjoin := joinOwnP_of_rows Q.gp d' { Lc.check.frame with moment := Lc.check.frame.moment + 1 }
    (Lc.check.frame.atMoment Lc.check.frame.moment) ids hlen nM xk hj
  have hbehind := commitBehind_of_rows Lc (laterCheck Lc.check ids) Fk ts hn xt ht
  exact K1Later.commitAtS_of_spec (Cl := Cl) Q link moment ts s Lc Fk tl d' r₁ r₂ ids sd an need Lk
    _ _ gs hL hF htl (owed_of_spec hxo txo) hB hl hc hs (place_of_rows e1 e2 hsh hnt) hfront hdue
    hLk hnext hjoin hbehind

/-! ### The first segment -/

/-- The statement's part with the first segment's group opened. -/
def withGroupD (d : DState Unit) (sh : ReqShape) : DState Unit :=
  { d with st := VerifiableInference.Desc.Ground.withGroup d.st sh.code sh.maskCode }

/-- The numbers of the segment's own messages of moment 0. -/
def mineOf (f : ReqFrame) (ids : Array ℕ) : Array ℕ := ids.extract 0 (f.atMoment 0).length

/-- The number of the fold's mask. -/
def maskOf (f : ReqFrame) (ids : Array ℕ) : ℕ := ids.getD (f.atMoment 0).length 0

/-- The joins of the first segment's opening. -/
def firstJoins (f : ReqFrame) (ids : Array ℕ) : List (ReqMessage × ℕ) :=
  zipT (f.atMoment 0) (mineOf f ids).toList

/-- The frame behind the first segment's opening. -/
def firstFrame (f : ReqFrame) (g : ℕ) (ids : Array ℕ) : ReqFrame :=
  { frame₁ f g (maskOf f ids) ids with own := #[] ++ mineOf f ids, next := .laterOrClose }

/-- `othersOf` reads the frame's shape and groups alone, at link 0. -/
theorem othersOf_eq {f : ReqFrame} {sh : ReqShape} {gsh : Array ReqGroup} (h1 : f.shape = sh)
    (h2 : f.groups = gsh) (h0 : f.link = 0) :
    othersOf f = othersOf { shape := sh, groups := gsh } := by
  simp only [othersOf, ReqFrame.atMoment, ReqFrame.foldShape, h1, h2, h0]

theorem size_othersOf (f : ReqFrame) :
    (othersOf f).size = (f.atMoment 0).length + 1 + f.shape.atStart.length := by
  simp [othersOf, ReqFrame.notices]
  omega

/-- **`firstOwn` from the rows**: the send gadget's spec at the state with the group opened;
firstOwn's record row; the plan tests at the carried shape and groups (`groupL` on the plan's codes,
no plain scalars in the first link, the notices); one join row a message. -/
theorem firstOwn_of_rows (Q : VerifiableInference.Desc.K1.Par) (c : ChainCheck) (d : DState Unit)
    (r₁ r₂ : Fmt.RoundView) (sh : ReqShape) (gsh : Array ReqGroup) (ids : Array ℕ)
    (sd an : List E) (need : ℕ) (d₂ : DState Unit)
    (hB : planOkOwn Q = true) (hl : Q.codes.lengthsOk = true) (hc : d.st.codes = Q.codes)
    (hsh : c.frame.shape = sh) (hgs : c.frame.groups = gsh)
    (hgp : ok (VerifiableInference.Desc.Ground.groupL Q.codes sh.code sh.maskCode) = true)
    (hpl : (sh.link[0]?.all fun Lk => Lk.plain == 0) = true)
    (hoth : (othersOf { shape := sh, groups := gsh } == Q.sent) = true)
    {xf : FCells (F P)} (hxf : FSpec xf) (txf : FTie xf c ids)
    (hs : Spec groundG Q.gp true (withGroupD d sh) Q.sent r₁ r₂ (ids, sd, an, need, d₂))
    (nM : ℕ → ℕ) (xk : (k : ℕ) → JCells (nM k) (F P))
    (hj : JRows d.st.groups.size (firstJoins c.frame ids) d₂ nM xk) :
    firstOwn Q none c d [r₁, r₂] =
      .ok ({ c with frame := firstFrame c.frame d.st.groups.size ids, sent := mineOf c.frame ids,
                    inLink := true, moments := 1 },
           joinsD d.st.groups.size (firstJoins c.frame ids) d₂) := by
  obtain ⟨hlink, hnext, h0, ⟨Lk, hLk⟩, ⟨Gr, hGr⟩, hsize⟩ := first_of_spec hxf txf
  have e0 : c.frame.link = 0 := beq_iff_eq.1 h0
  have hoth' : (othersOf c.frame == Q.sent) = true := by rw [othersOf_eq hsh hgs e0]; exact hoth
  have hgrp : VerifiableInference.Desc.Ground.newGroupP d c.frame.shape.code
      c.frame.shape.maskCode = some (d.st.groups.size, withGroupD d sh) := by
    rw [hsh]
    unfold VerifiableInference.Desc.Ground.newGroupP VerifiableInference.Desc.Ground.newGroupL
    rw [hc, if_pos hgp]
    rfl
  have hplain : (Lk.plain == 0) = true := by
    have h' := hLk
    rw [hsh, e0] at h'
    rw [h'] at hpl
    simpa using hpl
  have hlt : (c.frame.atMoment 0).length < ids.size := by
    rw [hsize, size_othersOf]; omega
  have hmask : ids[(c.frame.atMoment 0).length]? = some (maskOf c.frame ids) := by
    unfold maskOf
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rfl
  have hlen : (c.frame.atMoment 0).length = (mineOf c.frame ids).size := by
    unfold mineOf; simp only [Array.size_extract]; omega
  have hjoin := joinOwnP_of_rows Q.gp d₂ (frame₁ c.frame d.st.groups.size (maskOf c.frame ids) ids)
    (c.frame.atMoment 0) (mineOf c.frame ids) hlen nM xk hj
  exact K1First.firstOwn_of_spec Q c d r₁ r₂ Lk Gr d.st.groups.size (maskOf c.frame ids)
    (withGroupD d sh) d₂ _ ids sd an need _ hB hl hlink hnext h0 hLk hGr hoth' hgrp hplain hc hs
    (beq_iff_eq.2 hsize) hmask hjoin

/-- The first segment's notices are the plan's: `othersOf` at `frame₀ q` is `firstPar`'s `sent`. -/
theorem othersOf_frame₀ (q : OnBytes.Params.First) (gp : GPar) :
    othersOf (VerifiableInference.Desc.K1.frame₀ q) = (VerifiableInference.Desc.K1.firstPar q gp).sent := by
  apply Array.toList_inj.1
  simp [othersOf, VerifiableInference.Desc.K1.frame₀, VerifiableInference.Desc.K1.firstPar,
    VerifiableInference.Desc.K1.Par.sent, VerifiableInference.Desc.K1.firstParts,
    VerifiableInference.Desc.K1.firstLaid]

/-- **The first segment's opening at S from the rows** (proof (1, some 0, 1)): as
`firstOwn_of_rows` at `firstPar q gp`, with the notices test proved (`othersOf_frame₀`) where the
carried frame's shape and groups are `frame₀ q`'s, plus the row "nothing owed". -/
theorem firstSegmentOpening_of_rows (q : OnBytes.Params.First) (gp : GPar)
    (s : VerifiableInference.Desc.First.S) (gs : List (List (ℕ × List UInt64)))
    (r₁ r₂ : Fmt.RoundView) (ids : Array ℕ) (sd an : List E) (need : ℕ) (d₂ : DState Unit)
    (hB : planOkOwn (VerifiableInference.Desc.K1.firstPar q gp) = true)
    (hl : (VerifiableInference.Desc.K1.firstPar q gp).codes.lengthsOk = true)
    (hat : s.atBetween = true) {xo : OCells (F P)} (hxo : OSpec xo) (txo : OTie xo s)
    (hc : s.st.codes = (VerifiableInference.Desc.K1.firstPar q gp).codes)
    (hsh : s.check.frame.shape = q.shape) (hgs : s.check.frame.groups = reqGroups q.shape)
    (hgp : ok (VerifiableInference.Desc.Ground.groupL (VerifiableInference.Desc.K1.firstPar q gp).codes
      q.shape.code q.shape.maskCode) = true)
    (hpl : (q.shape.link[0]?.all fun Lk => Lk.plain == 0) = true)
    {xf : FCells (F P)} (hxf : FSpec xf) (txf : FTie xf s.check ids)
    (hs : Spec groundG (VerifiableInference.Desc.K1.firstPar q gp).gp true
      (withGroupD (VerifiableInference.Desc.K1.stateOf s ()) q.shape)
      (VerifiableInference.Desc.K1.firstPar q gp).sent r₁ r₂ (ids, sd, an, need, d₂))
    (nM : ℕ → ℕ) (xk : (k : ℕ) → JCells (nM k) (F P))
    (hj : JRows s.st.groups.size (firstJoins s.check.frame ids) d₂ nM xk) :
    (VerifiableInference.Desc.K1.firstSegmentOpening (Cl := Cl) q gp).decide s [r₁, r₂] gs =
      .ok { VerifiableInference.Desc.K1.laid s (joinsD s.st.groups.size (firstJoins s.check.frame ids) d₂) with
        check := { s.check with
          frame := firstFrame s.check.frame s.st.groups.size ids, sent := mineOf s.check.frame ids,
          inLink := true, moments := 1 } } := by
  have hoth : (othersOf { shape := q.shape, groups := reqGroups q.shape } ==
      (VerifiableInference.Desc.K1.firstPar q gp).sent) = true := by
    rw [show ({ shape := q.shape, groups := reqGroups q.shape } : ReqFrame) =
      VerifiableInference.Desc.K1.frame₀ q from rfl, othersOf_frame₀ q gp]
    exact beq_self_eq_true _
  have h := firstOwn_of_rows (VerifiableInference.Desc.K1.firstPar q gp) s.check
    (VerifiableInference.Desc.K1.stateOf s ()) r₁ r₂ q.shape (reqGroups q.shape) ids sd an need d₂
    hB hl hc hsh hgs hgp hpl hoth hxf txf hs nM xk hj
  simp only [VerifiableInference.Desc.K1.firstSegmentOpening, VerifiableInference.Desc.need, hat,
    if_true, owed_of_spec hxo txo, h]
  rfl

end FlashVerify.Lane.Enc.K1Frame
