import FlashVerify.Lane.Enc.K2ChunkCloseCirc
import Johnson.Top.H0.K2Hears.SentKeeps
import Johnson.Top.H0.Tw.K2C.BookKept
import Johnson.Desc.Book.BookFitsGround

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-CT4: the close's static ties from the block-entry record (semantics)

The close (`K2ChunkCloseCirc.Ties`) reads the switch input `sd.inp = pre.args cols` (the statement
and book after `firstFront`'s `newGroupG` and the sending). The record core `π` (K2-CT1) holds
numbers of the block-entry record `s`. This file proves, against plain Lean functions of `s` (the
abstract view; `piK` will store them as cells), what the switch input's numbers are.

* `FrontIs` / `frontIs_of`: what a yes of `firstFront S f` says (F0–F6): the frame's rows are kept,
  the group number is `S.groups.size`, the statement gets one group and nothing else.
* `Moved` / `moved_of_pre`: what the sending's `Send.Spec` (inside `RestPre`) says of the switch
  input against the statement and book in front of it: codes and groups kept, every old oracle
  message, place and tree kept, `ids` are the next numbers, the new messages' shapes are the
  notices'. Through upstream's function laws `sendP_keeps`, `sendP_book`, `recvP_seat` (no honest
  run).
* `liveRep_transfer`: `LiveRep` at the block-entry view gives `LiveRep` at the switch input,
  where the view's ids are old (`InRange`; each part follows from a view cell being 1, or a range
  check against the view's `oracles.size` cell).
* `hcode`, `hLt`, the group and flag premises of `side_link`: see the theorems below.

Soundness rule: every lemma here is a function law of upstream's step functions; nothing is read
from an honest run.
-/

namespace FlashVerify.Lane.Enc.K2CloseSem

open VerifiableInference.Desc
open OnBytes
open Tw.K2 (Par9 S9 Front SwOut SwIn switchNotices firstFront newGroupG)
open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Enc.K2ChunkClose (RestPre)
open OnBytes.Params (ReqLink)

/-! ## 1. The front (F0–F6) -/

/-- **What a yes of `firstFront S f` says.** -/
structure FrontIs (S0 : Statement) (f : ReqFrame) (x : Front) : Prop where
  next : f.next = .first
  link : f.link ≠ 0
  hasL : ∃ L, f.shape.link[f.link]? = some L ∧ x.plain = L.plain
  hasG : ∃ G, f.groups[f.link]? = some G ∧ x.T = G.target
  ok : Ground.ok (Ground.newGroupL S0 f.shape.code f.shape.maskCode) = true
  st : x.st = Ground.withGroup S0 f.shape.code f.shape.maskCode
  fr : x.f = { f with group := S0.groups.size, moment := 1, own := #[] }
  own : x.own = f.atMoment 0
  others : x.others = ReqFrame.notices (f.atMoment 0) ++
    #[foldMaskNotice (f.foldShape f.link {})]

theorem frontIs_of {S0 : Statement} {f : ReqFrame} {x : Front} (h : firstFront S0 f = .ok x) :
    FrontIs S0 f x := by
  unfold firstFront at h
  split at h
  · cases h
  rename_i hn
  split at h
  · cases h
  rename_i hl
  split at h
  · rename_i L G hL hG
    unfold newGroupG Ground.newGroupP at h
    by_cases hok : Ground.ok (Ground.newGroupL (Tw.K2.dOf S0).st f.shape.code f.shape.maskCode) = true
    · rw [if_pos hok] at h
      simp only at h
      cases h
      exact ⟨by simpa using hn, by simpa using hl, ⟨L, hL, rfl⟩, ⟨G, hG, rfl⟩, hok, rfl, rfl, rfl,
        rfl⟩
    · rw [if_neg hok] at h
      simp at h
  · cases h
  · cases h

/-- **The converse**: the five clauses give `firstFront`'s yes, with the front spelled out (so `π`'s
one flag cell for the clauses gives `side_link`'s `front`). -/
theorem firstFront_of {S0 : Statement} {f : ReqFrame} {L : ReqLink} {G : ReqGroup}
    (hn : f.next = .first) (hl : f.link ≠ 0) (hL : f.shape.link[f.link]? = some L)
    (hG : f.groups[f.link]? = some G)
    (hok : Ground.ok (Ground.newGroupL S0 f.shape.code f.shape.maskCode) = true) :
    firstFront S0 f = .ok ⟨Ground.withGroup S0 f.shape.code f.shape.maskCode,
      { f with group := S0.groups.size, moment := 1, own := #[] }, f.atMoment 0,
      ReqFrame.notices (f.atMoment 0) ++ #[foldMaskNotice (f.foldShape f.link {})], G.target,
      L.plain⟩ := by
  unfold firstFront newGroupG Ground.newGroupP
  simp [Tw.K2.dOf, hn, hl, hL, hG, hok]

/-- `firstBehind` keeps the front's group number (G35 reads it). -/
theorem firstBehind_group {S0 S' : Statement} {x : Front} {sw : OnBytes.Switched} {pl : List E}
    {f : ReqFrame} {mine : Array ℕ} (h : Tw.K2.firstBehind S0 x sw pl = .ok (S', f, mine)) :
    f.group = x.f.group := by
  unfold Tw.K2.firstBehind at h
  simp only at h
  repeat' split at h
  all_goals (try cases h)
  all_goals rfl

/-! ## 2. The sending -/

/-- **What the sending keeps and adds** (the switch input `i` against the statement `S0` and book
`B0` in front of the sending of the notices `ns`). -/
structure Moved (S0 : Statement) (B0 : TreeBook) (ns : Array OracleNotice) (i : SwIn) : Prop where
  codes : i.st.codes = S0.codes
  groups : i.st.groups = S0.groups
  ids : i.ids = (Array.range ns.size).map (· + S0.oracles.size)
  size : i.st.oracles.size = S0.oracles.size + ns.size
  msgs : ∀ o, o < S0.oracles.size → i.st.oracles[o]? = S0.oracles[o]?
  shape : ∀ k, (i.st.oracles[S0.oracles.size + k]?).map (·.shape) = (ns[k]?).map (·.shape)
  places : ∀ o, o < B0.place.size → i.book.place[o]? = B0.place[o]?
  trees : ∀ t, t < B0.trees.size → i.book.trees[t]? = B0.trees[t]?

/-- **The sending's spec gives `Moved`** (upstream function laws `sendP_keeps`, `sendP_book`,
`recvP_seat`). -/
theorem moved_of_pre {Q : Par9} {s : S9} {x : Front} {rS rL : Fmt.RoundView} {roots K : ℕ}
    (r : RestPre Q s x rS rL roots K) (cols : List Tw.K2.Col) :
    Moved x.st s.book (switchNotices x.T x.others) (r.args cols) := by
  obtain ⟨h⟩ := r.send
  have hp := (Send.spec_iff _ _ _ _ _ _ _ _).1 ⟨h⟩
  have k := First.K2.sendP_keeps hp
  obtain ⟨d₁, hr, hb, -⟩ := First.K2.sendP_book hp
  obtain ⟨-, lay, -, seat⟩ := Book.recvP_seat _ _ _ _ _ hr
  exact ⟨k.codes, k.groups, k.ids, k.size, k.old, k.shape,
    fun o ho => by
      change r.d.book.place[o]? = _
      rw [hb]; exact seat.places o ho,
    fun t ht => by
      change r.d.book.trees[t]? = _
      rw [hb]; exact seat.trees t ht⟩

/-! ## 3. `LiveRep` from the block-entry view -/

section Live
open FlashVerify.Draw (P)
open FlashVerify.Lane.Enc.ReadOld.Live

variable {m nT NP G : ℕ}

/-- **The view's numbers are old ones**: the members, the fresh message and every tree part the
view reads are numbers below the entry statement's and book's sizes, and the tree keys below the
book's tree count. (`placed`/`stated`/`treeIn` cells at 1 give the first three, `inRange_of_cells`;
parts need a range check against the view's `oracles.size` cell.) -/
structure InRange (x : LiveIn m nT NP G (F P)) (j : SwIn) : Prop where
  mem : ∀ w : Fin m, j.old.layout.members.getD w 0 < j.st.oracles.size ∧
    j.old.layout.members.getD w 0 < j.book.place.size
  fresh : j.old.fresh < j.st.oracles.size ∧ j.old.fresh < j.book.place.size
  tree : ∀ s : Fin nT, x.tree[s].key.val < j.book.trees.size
  part : ∀ s : Fin nT, ∀ p : Fin NP, partAt (treeAt j.book x.tree[s].key.val) p < j.st.oracles.size

/-- The statement and book of `i` keep those of `j` at old numbers. -/
structure Keeps (j i : SwIn) : Prop where
  old : i.old = j.old
  msgs : ∀ o, o < j.st.oracles.size → i.st.oracles[o]? = j.st.oracles[o]?
  places : ∀ o, o < j.book.place.size → i.book.place[o]? = j.book.place[o]?
  trees : ∀ t, t < j.book.trees.size → i.book.trees[t]? = j.book.trees[t]?

theorem slotRep_keep {y : SlotC (F P)} {j i : SwIn} {o : ℕ} (K : Keeps j i)
    (R : SlotRep y j.st j.book o) (ho : o < j.st.oracles.size) (hp : o < j.book.place.size) :
    SlotRep y i.st i.book o := by
  have e1 := K.msgs o ho
  have e2 := K.places o hp
  exact ⟨R.key, by rw [e2]; exact R.placed, by rw [e2]; exact R.tree, by rw [e1]; exact R.stated,
    by unfold mainRowsOf; rw [e1]; exact R.mainRows, by unfold maskRowsOf; rw [e1]; exact R.maskRows⟩

theorem treeRep_keep {y : TreeC NP G (F P)} {j i : SwIn} (K : Keeps j i)
    (R : TreeRep y j.st j.book) (hk : y.key.val < j.book.trees.size)
    (hp : ∀ p : Fin NP, partAt (treeAt j.book y.key.val) p < j.st.oracles.size) :
    TreeRep y i.st i.book := by
  have et := K.trees _ hk
  have eT : treeAt i.book y.key.val = treeAt j.book y.key.val := by unfold treeAt; rw [et]
  refine ⟨by rw [et]; exact R.treeIn, by rw [eT]; exact R.nParts, by rw [eT]; exact R.oneList,
    by rw [eT]; exact R.lists, by rw [eT]; exact R.logN, fun p => ?_⟩
  have e1 := K.msgs _ (hp p)
  obtain ⟨r1, r2, r3, r4⟩ := R.parts p
  rw [eT]
  exact ⟨r1, by unfold answersOf; rw [e1]; exact r2,
    by unfold FlashVerify.Lane.Enc.ReadOld.Live.groupsOf; rw [e1]; exact r3,
    fun q => by unfold FlashVerify.Lane.Enc.ReadOld.Live.groupsOf; rw [e1]; exact r4 q⟩

/-- **`LiveRep` moves from the block-entry view to the switch input.** -/
theorem liveRep_transfer {x : LiveIn m nT NP G (F P)} {j i : SwIn} (R : LiveRep x j)
    (rg : InRange x j) (K : Keeps j i) : LiveRep x i := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [K.old]; exact R.scal
  · intro w; rw [K.old]; exact R.mem w
  · intro w; rw [K.old]; exact slotRep_keep K (R.slot w) (rg.mem w).1 (rg.mem w).2
  · rw [K.old]; exact slotRep_keep K R.fresh rg.fresh.1 rg.fresh.2
  · intro s; exact treeRep_keep K (R.tree s) (rg.tree s) (rg.part s)

end Live

/-! ## 4. At a link: the switch input against the block-entry record -/

section Link
open FlashVerify.Draw (P)
open FlashVerify.Lane.Enc.ReadOld.Live
open FlashVerify.Lane.Enc.K2Join (id0)

variable {Q : Par9} {s : S} {x : Front} {rS rL : Fmt.RoundView} {roots K : ℕ}

/-- The block-entry view as a switch input: `s`'s statement, book and carried rows. -/
def entryOf (s : S) (i : SwIn) : SwIn :=
  { i with st := s.st, book := s.book, old := s.check.frame.rows }

theorem keeps_link (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col) :
    Keeps (entryOf s (pre.args cols)) (pre.args cols) := by
  have F := frontIs_of front
  have M := moved_of_pre pre cols
  have ho : x.st.oracles = s.st.oracles := by rw [F.st]; rfl
  refine ⟨?_, fun o h => ?_, M.places, M.trees⟩
  · change x.f.rows = s.check.frame.rows
    rw [F.fr]
  · have e := M.msgs o (by rw [ho]; exact h)
    rw [e, ho]; rfl

/-- **`live`** at a link: `LiveRep` at the block-entry view (π's live cells) and `InRange` give
`LiveRep` at the switch input. -/
theorem live_link {m nT NP G : ℕ} {xl : LiveIn m nT NP G (F P)}
    (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col)
    (R : LiveRep xl (entryOf s (pre.args cols))) (rg : InRange xl (entryOf s (pre.args cols))) :
    LiveRep xl (pre.args cols) :=
  liveRep_transfer R rg (keeps_link front pre cols)

/-- The carried rows at the switch are the record's frame rows. -/
theorem old_link (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col) :
    (pre.args cols).old = s.check.frame.rows := by
  change x.f.rows = _
  rw [(frontIs_of front).fr]

/-- The codes at the switch are the record's. -/
theorem codes_link (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col) :
    (pre.args cols).st.codes = s.st.codes := by
  rw [(moved_of_pre pre cols).codes, (frontIs_of front).st]; rfl

/-- **`hcode`** at a link: the old main code's `logN` at the switch is the record's (one π cell). -/
theorem code_link (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col) :
    ((pre.args cols).st.codes.base.getD (pre.args cols).old.code default).logN =
      (s.st.codes.base.getD s.check.frame.rows.code default).logN := by
  rw [codes_link front pre cols, old_link front pre cols]

/-- The new group's number is the record's group count. -/
theorem grp_link (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col) :
    (pre.args cols).grp = s.st.groups.size := by
  change x.f.group = _
  rw [(frontIs_of front).fr]

/-- The groups at the switch: the record's and the new one. -/
theorem groups_link (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col) :
    (pre.args cols).st.groups = s.st.groups.push
      { code := s.check.frame.shape.code, maskCode := s.check.frame.shape.maskCode } := by
  rw [(moved_of_pre pre cols).groups, (frontIs_of front).st]; rfl

theorem notices_size (T : SwitchTarget) (o : Array OracleNotice) :
    (switchNotices T o).size = 1 + T.kept.size + o.size := by
  simp [switchNotices]
  omega

/-- g's number is the record's message count. -/
theorem id0_link (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col) :
    id0 (pre.args cols) = s.st.oracles.size := by
  have M := moved_of_pre pre cols
  have ho : x.st.oracles.size = s.st.oracles.size := by rw [(frontIs_of front).st]; rfl
  have hpos : 0 < (switchNotices x.T x.others).size := by rw [notices_size]; omega
  unfold id0
  rw [M.ids, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hpos]
  simp [ho]

/-- The message count at the switch: the record's plus the notices. -/
theorem size_link (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col) :
    (pre.args cols).st.oracles.size = s.st.oracles.size + (switchNotices x.T x.others).size := by
  rw [(moved_of_pre pre cols).size, (frontIs_of front).st]; rfl

/-- **`hLt`** at a link, from π's message-count cell value `n` and the notices' count `c` (a plan
constant): cells `a = n` and `b = n + c` are g's number and the switch's message count. -/
theorem lt_link (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col)
    {a b : F P} {n c : ℕ} (hn : n = s.st.oracles.size) (hc : c = (switchNotices x.T x.others).size)
    (ha : a = (n : F P)) (hb : b = ((n + c : ℕ) : F P)) (hP : n + c < P) :
    a = ((id0 (pre.args cols) : ℕ) : F P) ∧ b = (((pre.args cols).st.oracles.size : ℕ) : F P) ∧
      id0 (pre.args cols) < P ∧ (pre.args cols).st.oracles.size < P := by
  rw [id0_link front pre cols, size_link front pre cols, ← hn, ← hc]
  exact ⟨ha, hb, by omega, hP⟩

/-- **G35** at a link: the frame behind the switch has the record's group count as its group. -/
theorem group_link (front : firstFront s.st s.check.frame = .ok x) {S0 S' : Statement}
    {sw : OnBytes.Switched} {pl : List E} {f : ReqFrame} {mine : Array ℕ} {g : ℕ}
    (hb : Tw.K2.firstBehind S0 x sw pl = .ok (S', f, mine)) (hg : s.st.groups.size = g) :
    f.group = g := by
  rw [firstBehind_group hb, (frontIs_of front).fr, hg]

/-- A flag cell holding `bn b` and asserted 1 gives `b`. -/
theorem flag_of_cell {c : F P} {b : Bool} (hc : c.val = bn b) (h1 : c = 1) : b = true := by
  apply bn_true
  rw [← hc, h1, ZMod.val_one]

end Link

/-! ## 5. g's join row (`tJg`) at a link -/

section JoinG
open FlashVerify.Draw (P)
open FlashVerify.Lane.Enc.K2Join (JCells JTie id0 getD_of_some)
open FlashVerify.Lane.Enc.Rows (bit cellOf)

variable {Q : Par9} {s : S} {x : Front} {rS rL : Fmt.RoundView} {roots K : ℕ}

theorem S1_groups (i : SwIn) : (K2Join.S1 i).groups = i.st.groups := by
  unfold K2Join.S1 OnBytes.Slice.closeLedgers
  split <;> rfl

/-- G31's ledger closing keeps every message's shape and sampled flag. -/
theorem S1_msg (i : SwIn) (o : ℕ) :
    ((K2Join.S1 i).oracles[o]?).map (fun y => (y.shape, y.sampled)) =
      (i.st.oracles[o]?).map (fun y => (y.shape, y.sampled)) := by
  unfold K2Join.S1 OnBytes.Slice.closeLedgers
  split
  · simp only [List.foldl_cons, List.foldl_nil, Array.getElem?_modify]
    split <;> simp [Function.comp_def] <;> rfl
  · rfl

/-- **`tJg`** at a link: g's join row holds the new group (the record's group count; its codes the
frame shape's; no member; not in run) and g (the record's message count; its shape the target's;
sampled, `hsamp`, from the sending). The cells are wired to these values (π cells and plan
constants); `hP` bounds them below `P`. -/
theorem tJg_link (front : firstFront s.st s.check.frame = .ok x)
    (pre : RestPre Q (K2ChainFirst.s9 s) x rS rL roots K) (cols : List Tw.K2.Col)
    {c : JCells 0 (F P)}
    (hsamp : ∀ y, (pre.args cols).st.oracles[s.st.oracles.size]? = some y → y.sampled = true)
    (ht : c.there = 1) (hm : c.msg = 1) (hs : c.sampled = 1) (hr : c.inRun = 0)
    (hmr : c.mainRows = ((x.T.shape.mainRows : ℕ) : F P)) (hcd : c.code = ((x.T.shape.code : ℕ) : F P))
    (hkr : c.maskRows = ((x.T.shape.maskRows : ℕ) : F P))
    (hkc : c.maskCode = ((x.T.shape.maskCode : ℕ) : F P))
    (hgc : c.gCode = ((s.check.frame.shape.code : ℕ) : F P))
    (hgk : c.gMaskCode = ((s.check.frame.shape.maskCode : ℕ) : F P))
    (ho : c.o = ((s.st.oracles.size : ℕ) : F P)) (hk : c.kept = 0)
    (hP : x.T.shape.mainRows < P ∧ x.T.shape.code < P ∧ x.T.shape.maskRows < P ∧
      x.T.shape.maskCode < P ∧ s.check.frame.shape.code < P ∧ s.check.frame.shape.maskCode < P ∧
      s.st.oracles.size < P) :
    JTie c (K2Join.S1 (pre.args cols)) (pre.args cols).grp (id0 (pre.args cols)) false := by
  have M := moved_of_pre pre cols
  have ho' : x.st.oracles.size = s.st.oracles.size := by rw [(frontIs_of front).st]; rfl
  rw [id0_link front pre cols, grp_link front pre cols]
  -- the group
  have hG : (K2Join.S1 (pre.args cols)).groups[s.st.groups.size]? =
      some { code := s.check.frame.shape.code, maskCode := s.check.frame.shape.maskCode } := by
    rw [S1_groups, groups_link front pre cols]; simp
  -- the message
  have hpos : 0 < (switchNotices x.T x.others).size := by rw [notices_size]; omega
  have hsh := M.shape 0
  rw [ho', Nat.add_zero] at hsh
  obtain ⟨y, hy⟩ : ∃ y, (pre.args cols).st.oracles[s.st.oracles.size]? = some y := by
    cases e : (pre.args cols).st.oracles[s.st.oracles.size]? with
    | some y => exact ⟨y, rfl⟩
    | none =>
      rw [e] at hsh
      have : ((switchNotices x.T x.others)[0]?) = some (switchNotices x.T x.others)[0] :=
        Array.getElem?_eq_getElem hpos
      rw [this] at hsh; cases hsh
  have hysh : y.shape = x.T.shape := by
    rw [hy] at hsh
    simp only [Option.map_some] at hsh
    rw [Array.getElem?_eq_getElem hpos] at hsh
    have := Option.some.inj hsh
    rw [this]; simp [switchNotices]
  have hys := hsamp y hy
  have h1 := S1_msg (pre.args cols) s.st.oracles.size
  rw [hy] at h1
  obtain ⟨y1, hy1, e1⟩ := Option.map_eq_some_iff.1 h1
  simp only [Prod.mk.injEq] at e1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try rw [getD_of_some hy1])
  all_goals (try rw [getD_of_some hG])
  · rw [ht, hG]; rfl
  · rw [hm, hy1]; rfl
  · rw [hs, e1.2, hys]; rfl
  · rw [hr]; rfl
  · rw [hmr, e1.1, hysh]
  · rw [hcd, e1.1, hysh]
  · rw [hkr, e1.1, hysh]
  · rw [hkc, e1.1, hysh]
  · exact hgc
  · exact hgk
  · exact ho
  · rw [hk]; rfl
  · simp
  · rw [e1.1, hysh]; exact hP
  · simp
end JoinG

end FlashVerify.Lane.Enc.K2CloseSem
