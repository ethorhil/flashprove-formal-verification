import FlashVerify.Lane.Head.RoundChannel.Spec

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The roots read: the reader's roots from the carry's roots log digest

4.4's value law r2b (`docs/lane-notes/value-law-r2.md` §5.2, main 07c31ac) carries a chain's Merkle
roots in the carry as a log digest (`CarryCutH.nRoots`, `CarryCutH.rootsL`), not as cells. Head's
round reader takes roots as cells (`TreeReader.rootIn`, RC-1). This file is Head's duty from r2b:
a `partRel_read`-style lemma that the roots a reader holds are the carried ones, or a collision.

**Interface status.** `CarryCutH` exists only as a design (§5.2); no Lean definition is on main or on
any draft branch. So the lemma is stated against the abstract interface it needs: `RootsCut` (the
roots half of `CarryCutH`) and `RootsLog` (the log's hash, pair encoding and IV). `RootsLog.std`
is exactly §5.2's `logDigest` (`std_digest`). The survey and open questions are in
`docs/lanes/head/roots-read.md`.

Main results: `roots_read` (and `roots_read_b2`, the `Blake2bCollision` form), `roots_read_walk`
(from per-root step checks), `roots_read_own` (the reader's own-tree root is `rootOf`'s),
`rootsCut_unique`. Trivial instance: `holds0`, `read0`.
-/

namespace FlashVerify.Lane.Head.RoundChannel.RootsRead

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel (rootOf)

/-! ## 1. The roots log, over a swappable hash -/

/-- **The roots log's hash**: the cut hash `H`, the encoding `pe` of (previous digest, root) that
one step hashes (one to one when the previous digest has 32 bytes), and the IV (32 bytes). -/
structure RootsLog where
  H : CutHashI
  pe : ByteArray → ByteArray → ByteArray
  pe_inj : ∀ a b a' b' : ByteArray, a.size = 32 → a'.size = 32 → pe a b = pe a' b' → a = a' ∧ b = b'
  iv : ByteArray
  iv_size : iv.size = 32

/-- One step of the roots log: hash the previous digest with the next root. -/
def RootsLog.step (L : RootsLog) (d r : ByteArray) : ByteArray := L.H.hash (L.pe d r)

/-- **The digest of a list of roots**, oldest first. -/
def RootsLog.digest (L : RootsLog) (l : List ByteArray) : ByteArray := l.foldl L.step L.iv

theorem RootsLog.foldl_inj (L : RootsLog) : ∀ (l₁ l₂ : List ByteArray) (a₁ a₂ : ByteArray),
    a₁.size = 32 → a₂.size = 32 → l₁.length = l₂.length →
    l₁.foldl L.step a₁ = l₂.foldl L.step a₂ → (a₁ = a₂ ∧ l₁ = l₂) ∨ L.H.Collision
  | [], [], _, _, _, _, _, h => Or.inl ⟨h, rfl⟩
  | [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | b₁ :: l₁, b₂ :: l₂, a₁, a₂, h1, h2, hl, h => by
    rcases L.foldl_inj l₁ l₂ (L.step a₁ b₁) (L.step a₂ b₂) (L.H.size _) (L.H.size _)
      (by simpa using hl) h with ⟨hs, hr⟩ | hc
    · by_cases he : L.pe a₁ b₁ = L.pe a₂ b₂
      · obtain ⟨ha, hb⟩ := L.pe_inj _ _ _ _ h1 h2 he
        exact Or.inl ⟨ha, by rw [hb, hr]⟩
      · exact Or.inr (L.H.collide _ _ he hs)
    · exact Or.inr hc

/-- **The roots log's law**: equal lengths and equal digests give equal root lists, or a collision
of the log's hash. -/
theorem RootsLog.digest_inj (L : RootsLog) {l₁ l₂ : List ByteArray} (hl : l₁.length = l₂.length)
    (h : L.digest l₁ = L.digest l₂) : l₁ = l₂ ∨ L.H.Collision := by
  rcases L.foldl_inj l₁ l₂ L.iv L.iv L.iv_size L.iv_size hl h with ⟨_, e⟩ | c
  · exact Or.inl e
  · exact Or.inr c

/-- **§5.2's log**: the statement's cut hash, the plain concatenation, `logIV`. -/
def RootsLog.std : RootsLog where
  H := stateHashI
  pe a b := a ++ b
  pe_inj _ _ _ _ h h' e := append_cancel (h.trans h'.symm) e
  iv := logIV
  iv_size := size_logIV

/-- `std`'s digest is the contract's `logDigest`. -/
theorem std_digest (l : List ByteArray) : RootsLog.std.digest l = logDigest l := rfl

theorem std_inStatement : RootsLog.std.H.InStatement := stateHashI_inStatement

/-! ## 2. The roots half of the carry cut -/

/-- **The roots part of the carry's cut cells** (r2b §5.2, `CarryCutH.nRoots`, `CarryCutH.rootsL`). -/
structure RootsCut (F : Type) where
  nRoots : F
  rootsL : Digest32 F

/-- The cells stand for the carry's roots: the count and the log digest (§5.2's roots conjuncts of
`CarryCutH.Holds`). -/
def RootsCut.Holds (L : RootsLog) (x : RootsCut (F P)) (c : ChainCarry) : Prop :=
  c.roots.length = x.nRoots.val ∧ digestOf x.rootsL = L.digest c.roots

/-- The roots half of `carryCutH_unique`. -/
theorem rootsCut_unique (L : RootsLog) (hH : L.H.InStatement) {x : RootsCut (F P)}
    {c c' : ChainCarry} (h : x.Holds L c) (h' : x.Holds L c') :
    c.roots = c'.roots ∨ HashCollision := by
  rcases L.digest_inj (h.1.trans h'.1.symm) (h.2.symm.trans h'.2) with e | e
  · exact Or.inl e
  · exact Or.inr (hH e)

/-! ## 3. The read lemma -/

/-- **The roots read** (Head's duty from r2b; modelled on `partRel_read`). A reader holding root
cells `rts` has the carried roots, or a collision.

Premises:
* `hH` (c, public fact): the log's hash is the statement's (`RootsLog.std` gives it,
  `std_inStatement`).
* `hc` (b, earlier chunk): the carry cut relation, `x` stands for the carry `c` (the roots half of
  `CarryCutH.Holds`, which the chunk's start cut gives).
* `hlen` (a, circuit check): the reader's root count equals the carried count `x.nRoots`.
* `hdig` (a, circuit check): the reader's re-walk of the log over `rts` ends at `x.rootsL`
  (`roots_read_walk` gives it from the per-root step checks). -/
theorem roots_read (L : RootsLog) (hH : L.H.InStatement) {x : RootsCut (F P)} {c : ChainCarry}
    (hc : x.Holds L c) {rts : List (Digest32 (F P))} (hlen : rts.length = x.nRoots.val)
    (hdig : digestOf x.rootsL = L.digest (rts.map digestOf)) :
    rts.map digestOf = c.roots ∨ HashCollision := by
  rcases L.digest_inj (by rw [List.length_map, hlen, hc.1]) (hdig.symm.trans hc.2) with e | e
  · exact Or.inl e
  · exact Or.inr (hH e)

/-- `roots_read` with the statement's disjunct `Blake2bCollision`. -/
theorem roots_read_b2 (L : RootsLog) (hH : L.H.InStatement) {x : RootsCut (F P)} {c : ChainCarry}
    (hc : x.Holds L c) {rts : List (Digest32 (F P))} (hlen : rts.length = x.nRoots.val)
    (hdig : digestOf x.rootsL = L.digest (rts.map digestOf)) :
    rts.map digestOf = c.roots ∨ Blake2bCollision :=
  (roots_read L hH hc hlen hdig).imp_right HashCollision.toBlake2b

/-! ## 4. The re-walk as the circuit checks it -/

/-- **The reader's re-walk**: from digest `d`, each step `(r, d')` is one root cell vector and the
next digest's cells, checked as `d' = step d r`; the walk ends at `e`. -/
def WalkOk (L : RootsLog) : ByteArray → List (Digest32 (F P) × Digest32 (F P)) → ByteArray → Prop
  | d, [], e => e = d
  | d, s :: t, e => digestOf s.2 = L.step d (digestOf s.1) ∧ WalkOk L (digestOf s.2) t e

theorem walkOk_foldl (L : RootsLog) : ∀ (d e : ByteArray) (st : List (Digest32 (F P) × Digest32 (F P))),
    WalkOk L d st e → e = (st.map fun s => digestOf s.1).foldl L.step d
  | _, _, [], h => h
  | d, e, s :: t, h => by
    rw [List.map_cons, List.foldl_cons, ← h.1]
    exact walkOk_foldl L _ e t h.2

/-- **The roots read from the step checks.** As `roots_read`, with `hdig` replaced by:
* `hwalk` (a, circuit checks): the re-walk from the IV over the steps `st` (each step's root cells
  and next digest cells, one hash check per root) ends at the carried `x.rootsL`;
* `hlen` (a, circuit check): the step count is `x.nRoots`. -/
theorem roots_read_walk (L : RootsLog) (hH : L.H.InStatement) {x : RootsCut (F P)} {c : ChainCarry}
    (hc : x.Holds L c) {st : List (Digest32 (F P) × Digest32 (F P))}
    (hlen : st.length = x.nRoots.val) (hwalk : WalkOk L L.iv st (digestOf x.rootsL)) :
    (st.map fun s => digestOf s.1) = c.roots ∨ HashCollision := by
  have h := roots_read L hH hc (rts := st.map Prod.fst) (by rw [List.length_map, hlen])
    (by rw [List.map_map]; exact walkOk_foldl L _ _ st hwalk)
  rwa [List.map_map] at h

/-! ## 5. What the tree reader uses -/

/-- **The reader's own-tree root is the carried one.** Under `roots_read`'s premises, tree `n`'s root
as the reader holds it (`rts[n]`) is `rootOf c taken (.own n)` (RC-1's root of an own tree), or a
collision. Premises as `roots_read`. -/
theorem roots_read_own (L : RootsLog) (hH : L.H.InStatement) {x : RootsCut (F P)} {c : ChainCarry}
    (hc : x.Holds L c) {rts : List (Digest32 (F P))} (hlen : rts.length = x.nRoots.val)
    (hdig : digestOf x.rootsL = L.digest (rts.map digestOf))
    (taken : ℕ → ℕ → Option ByteArray) (n : ℕ) :
    rootOf c taken (.own n) = (rts.map digestOf)[n]? ∨ HashCollision := by
  rcases roots_read L hH hc hlen hdig with e | e
  · left
    show c.roots[n]? = _
    rw [e]
  · exact Or.inr e

/-! ## 6. A trivial instance: no roots yet -/

/-- The cut cells of a carry with no roots: count 0, digest cells all zero. -/
def x0 : RootsCut (F P) := ⟨0, Vector.replicate 32 0⟩

/-- A carry with no roots. -/
def c0 : ChainCarry := ⟨ByteArray.empty, 0, [], true⟩

theorem digestOf_zeros : digestOf (Vector.replicate 32 (0 : F P)) = logIV := by
  apply ByteArray.ext
  apply Array.ext
  · simp [digestOf, FlashVerify.Bytes.toBA, logIV, Fmt.zeroBytes]
  · intro i h1 h2
    simp [digestOf, FlashVerify.Bytes.toBA, logIV, Fmt.zeroBytes, FlashVerify.Bytes.u8]

theorem holds0 : x0.Holds RootsLog.std c0 :=
  ⟨by simp [x0, c0], by rw [std_digest]; exact digestOf_zeros⟩

/-- The read at the trivial instance: a reader with no roots reads the carry's (empty) roots. -/
theorem read0 : ([] : List (Digest32 (F P))).map digestOf = c0.roots ∨ HashCollision :=
  roots_read RootsLog.std std_inStatement holds0 (by simp [x0]) (by rw [std_digest]; exact holds0.2)

end FlashVerify.Lane.Head.RoundChannel.RootsRead
