import FlashVerify.Narrow.FChip

/-!
# Pulling one `blake2b_f` fact (`FPull`)

`FPull.circuit`: inputs `h` (8 words), `m` (16 words), `t0 t1 f0 f1`, all as 32-bit limb words. It
witnesses `out` (8 words) with a straight-line witness-IR program that computes
`(Run.Blake2b.compress (stateW …) (blockW …)).h`, pulls `fChannel` with `⟨h, m, t0, t1, f0, f1,
out⟩` and returns `out`. Soundness is `FOK` (no assumption); completeness needs `Ok` inputs.

The program has 804 `letU` steps (36 for the inputs and the first work vector, then 12 rounds of
8 G blocks of 8 steps); the output is the feed-forward, split into limbs. It is proved
compositionally, so nothing unfolds all 804 steps at once:
* `Has L j x`: local `j` holds the `UInt64` `x`; `Ext L L'`: `L'` keeps every local of `L`.
* `step_add3`, `step_add2`, `step_rot`: one step, given what its inputs hold.
* `g_eval`: the 8 steps of one G (`gSteps`) push FlashProve's `G` of the words they read.
* `round_eval`: the 64 steps of one round (`rSteps`) leave `ROUND` of the words they read at the
  positions `outP`.
* `prog_eval`: the program's value is the limbs of FlashProve's `compress`, by unfolding.
-/

namespace FlashVerify.Narrow
open Witgen
open Run.Blake2b (WorkVector ROUND IV compress State ChainingValue MessageBlock Quad rotr64)

namespace FPull

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
set_option linter.unusedSectionVars false

/-! ## Locals and steps -/

/-- The locals of a witness program. -/
abbrev Loc (p : ℕ) := Array (F p ⊕ UInt64)

/-- Local `j` holds the `UInt64` `x`. -/
def Has (L : Loc p) (j : ℕ) (x : UInt64) : Prop := L[j]? = some (.inr x)

/-- `L'` keeps every local of `L`. -/
def Ext (L L' : Loc p) : Prop := ∀ (j : ℕ) (v : F p ⊕ UInt64), L[j]? = some v → L'[j]? = some v

theorem Ext.refl (L : Loc p) : Ext L L := fun _ _ h => h

theorem Ext.trans {L1 L2 L3 : Loc p} (h1 : Ext L1 L2) (h2 : Ext L2 L3) : Ext L1 L3 :=
  fun j v h => h2 j v (h1 j v h)

theorem Ext.has {L L' : Loc p} {j : ℕ} {x : UInt64} (e : Ext L L') (h : Has L j x) :
    Has L' j x := e j _ h

theorem ext_push (L : Loc p) (y : F p ⊕ UInt64) : Ext L (L.push y) := by
  intro j v h
  rw [Array.getElem?_push]
  split
  · subst_vars
    simp at h
  · exact h

theorem has_push {L : Loc p} {j : ℕ} {x : UInt64} (h : Has L j x) (y : F p ⊕ UInt64) :
    Has (L.push y) j x := (ext_push L y).has h

theorem has_last {L : Loc p} {n : ℕ} (hs : L.size = n) (x : UInt64) :
    Has (L.push (.inr x)) n x := by
  unfold Has
  rw [Array.getElem?_push, if_pos hs.symm]

theorem evalSteps_append (env : ProverEnvironment (F p)) (s1 s2 : List (Step (F p))) (L : Loc p)
    (idx : ℕ) : evalSteps env (s1 ++ s2) L idx = evalSteps env s2 (evalSteps env s1 L idx) idx := by
  induction s1 generalizing L with
  | nil => rfl
  | cons s ss ih => cases s <;> exact ih _

abbrev lv (j : ℕ) : U64Expr (F p) := .localVar j

theorem step_add3 {env : ProverEnvironment (F p)} {L : Loc p} {idx i j k : ℕ} {x y z : UInt64}
    (hi : Has L i x) (hj : Has L j y) (hk : Has L k z) (rest : List (Step (F p))) :
    evalSteps env (.letU (.add (.add (lv i) (lv j)) (lv k)) :: rest) L idx =
      evalSteps env rest (L.push (.inr (x + y + z))) idx := by
  unfold Has at hi hj hk
  simp only [evalSteps, U64Expr.eval, hi, hj, hk]

theorem step_add2 {env : ProverEnvironment (F p)} {L : Loc p} {idx i j : ℕ} {x y : UInt64}
    (hi : Has L i x) (hj : Has L j y) (rest : List (Step (F p))) :
    evalSteps env (.letU (.add (lv i) (lv j)) :: rest) L idx =
      evalSteps env rest (L.push (.inr (x + y))) idx := by
  unfold Has at hi hj
  simp only [evalSteps, U64Expr.eval, hi, hj]

theorem step_rot {env : ProverEnvironment (F p)} {L : Loc p} {idx i j : ℕ} {x y : UInt64}
    (c : UInt64) (hi : Has L i x) (hj : Has L j y) (rest : List (Step (F p))) :
    evalSteps env (.letU (GPull.rotrU (.lxor (lv i) (lv j)) c) :: rest) L idx =
      evalSteps env rest (L.push (.inr (rotr64 (x ^^^ y) c))) idx := by
  unfold Has at hi hj
  simp only [evalSteps, GPull.rotrU, U64Expr.eval, hi, hj]
  rfl

/-! ## One G: eight steps -/

/-- The eight steps of one G, at local positions `base … base + 7`, reading `a b c d s0 s1` from
the locals `ia ib ic id i0 i1`. Outputs: `a` at `base + 4`, `b` at `base + 7`, `c` at `base + 6`,
`d` at `base + 5`. -/
def gSteps (base ia ib ic id i0 i1 : ℕ) : List (Step (F p)) :=
  [.letU (.add (.add (lv ia) (lv ib)) (lv i0)),
    .letU (GPull.rotrU (.lxor (lv id) (lv base)) 32),
    .letU (.add (lv ic) (lv (base + 1))),
    .letU (GPull.rotrU (.lxor (lv ib) (lv (base + 2))) 24),
    .letU (.add (.add (lv base) (lv (base + 3))) (lv i1)),
    .letU (GPull.rotrU (.lxor (lv (base + 1)) (lv (base + 4))) 16),
    .letU (.add (lv (base + 2)) (lv (base + 5))),
    .letU (GPull.rotrU (.lxor (lv (base + 3)) (lv (base + 6))) 63)]

/-- What one G block leaves: eight more locals, the old ones kept, `G`'s four words. -/
def GOut (L L' : Loc p) (base : ℕ) (q : Quad) : Prop :=
  L'.size = base + 8 ∧ Ext L L' ∧ Has L' (base + 4) q.a ∧ Has L' (base + 7) q.b ∧
    Has L' (base + 6) q.c ∧ Has L' (base + 5) q.d

theorem g_eval (env : ProverEnvironment (F p)) (L : Loc p) (idx base ia ib ic id i0 i1 : ℕ)
    {a b c d s0 s1 : UInt64} (hs : L.size = base) (ha : Has L ia a) (hb : Has L ib b)
    (hc : Has L ic c) (hd : Has L id d) (h0 : Has L i0 s0) (h1 : Has L i1 s1) :
    GOut L (evalSteps env (gSteps base ia ib ic id i0 i1) L idx) base
      (Run.Blake2b.G s0 s1 a b c d) := by
  unfold gSteps
  -- the eight intermediate arrays
  have s1' : (L.push (.inr (a + b + s0))).size = base + 1 := by simp [hs]
  rw [step_add3 ha hb h0]
  rw [step_rot 32 (has_push hd _) (has_last hs _)]
  rw [step_add2 (has_push (has_push hc _) _) (has_last s1' _)]
  rw [step_rot 24 (has_push (has_push (has_push hb _) _) _)
    (has_last (by simp [hs]) _)]
  rw [step_add3 (has_push (has_push (has_push (has_last hs _) _) _) _)
    (has_last (by simp [hs]) _) (has_push (has_push (has_push (has_push h1 _) _) _) _)]
  rw [step_rot 16 (has_push (has_push (has_push (has_last s1' _) _) _) _)
    (has_last (by simp [hs]) _)]
  rw [step_add2 (has_push (has_push (has_push
      (has_last (by simp [hs]) _) _) _) _) (has_last (by simp [hs]) _)]
  rw [step_rot 63 (has_push (has_push (has_push
      (has_last (by simp [hs]) _) _) _) _) (has_last (by simp [hs]) _)]
  refine ⟨by simp [hs, evalSteps], ?_, ?_, ?_, ?_, ?_⟩
  · exact ((((((((ext_push _ _).trans (ext_push _ _)).trans (ext_push _ _)).trans
      (ext_push _ _)).trans (ext_push _ _)).trans (ext_push _ _)).trans (ext_push _ _)).trans
      (ext_push _ _))
  · exact has_push (has_push (has_push (has_last (by simp [hs]) _) _) _) _
  · exact has_last (by simp [hs]) _
  · exact has_push (has_last (by simp [hs]) _) _
  · exact has_push (has_push (has_last (by simp [hs]) _) _) _

/-! ## One round: eight G blocks -/

/-- Sixteen local positions (a work vector, or a round's message words in schedule order). -/
structure Pos where
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
  p6 : ℕ
  p7 : ℕ
  p8 : ℕ
  p9 : ℕ
  p10 : ℕ
  p11 : ℕ
  p12 : ℕ
  p13 : ℕ
  p14 : ℕ
  p15 : ℕ

/-- The locals at `P` hold the sixteen words of `v`. -/
def HoldsW (L : Loc p) (P : Pos) (v : WorkVector) : Prop :=
  Has L P.p0 v.v0 ∧ Has L P.p1 v.v1 ∧ Has L P.p2 v.v2 ∧ Has L P.p3 v.v3 ∧
  Has L P.p4 v.v4 ∧ Has L P.p5 v.v5 ∧ Has L P.p6 v.v6 ∧ Has L P.p7 v.v7 ∧
  Has L P.p8 v.v8 ∧ Has L P.p9 v.v9 ∧ Has L P.p10 v.v10 ∧ Has L P.p11 v.v11 ∧
  Has L P.p12 v.v12 ∧ Has L P.p13 v.v13 ∧ Has L P.p14 v.v14 ∧ Has L P.p15 v.v15

theorem HoldsW.ext {L L' : Loc p} {P : Pos} {v : WorkVector} (h : HoldsW L P v) (e : Ext L L') :
    HoldsW L' P v := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨e.has h0, e.has h1, e.has h2, e.has h3, e.has h4, e.has h5, e.has h6, e.has h7,
    e.has h8, e.has h9, e.has h10, e.has h11, e.has h12, e.has h13, e.has h14, e.has h15⟩

/-- Where a round starting at local `b` leaves its work vector (`ROUND`'s output order). -/
def outP (b : ℕ) : Pos :=
  ⟨b + 32 + 4, b + 40 + 4, b + 48 + 4, b + 56 + 4, b + 56 + 7, b + 32 + 7, b + 40 + 7, b + 48 + 7,
    b + 48 + 6, b + 56 + 6, b + 32 + 6, b + 40 + 6, b + 40 + 5, b + 48 + 5, b + 56 + 5, b + 32 + 5⟩

/-- The 64 steps of one round at locals `b … b + 63`: work vector at `P`, message words (in the
round's schedule order) at `S`. Wired as `ROUND`. -/
def rSteps (b : ℕ) (P S : Pos) : List (Step (F p)) :=
  gSteps b P.p0 P.p4 P.p8 P.p12 S.p0 S.p1 ++
  gSteps (b + 8) P.p1 P.p5 P.p9 P.p13 S.p2 S.p3 ++
  gSteps (b + 16) P.p2 P.p6 P.p10 P.p14 S.p4 S.p5 ++
  gSteps (b + 24) P.p3 P.p7 P.p11 P.p15 S.p6 S.p7 ++
  gSteps (b + 32) (b + 4) (b + 8 + 7) (b + 16 + 6) (b + 24 + 5) S.p8 S.p9 ++
  gSteps (b + 40) (b + 8 + 4) (b + 16 + 7) (b + 24 + 6) (b + 5) S.p10 S.p11 ++
  gSteps (b + 48) (b + 16 + 4) (b + 24 + 7) (b + 6) (b + 8 + 5) S.p12 S.p13 ++
  gSteps (b + 56) (b + 24 + 4) (b + 7) (b + 8 + 6) (b + 16 + 5) S.p14 S.p15

/-- What one round leaves: 64 more locals, the old ones kept, the new work vector at `outP b`. -/
def ROut (L L' : Loc p) (b : ℕ) (w : WorkVector) : Prop :=
  L'.size = b + 64 ∧ Ext L L' ∧ HoldsW L' (outP b) w

theorem round_eval (env : ProverEnvironment (F p)) (L : Loc p) (idx b : ℕ) (P S : Pos)
    {v s : WorkVector} (hs : L.size = b) (hv : HoldsW L P v) (hm : HoldsW L S s) :
    ROut L (evalSteps env (rSteps b P S) L idx) b
      (ROUND s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7 s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14
        s.v15 v) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := hv
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ := hm
  unfold rSteps
  simp only [evalSteps_append]
  obtain ⟨z0, e0, a0, b0, c0, d0⟩ := g_eval env L idx b _ _ _ _ _ _ hs v0 v4 v8 v12 m0 m1
  obtain ⟨z1, e1, a1, b1, c1, d1⟩ := g_eval env _ idx (b + 8) _ _ _ _ _ _ z0
    (e0.has v1) (e0.has v5) (e0.has v9) (e0.has v13) (e0.has m2) (e0.has m3)
  have E1 := e0.trans e1
  obtain ⟨z2, e2, a2, b2, c2, d2⟩ := g_eval env _ idx (b + 16) _ _ _ _ _ _ (by rw [z1])
    (E1.has v2) (E1.has v6) (E1.has v10) (E1.has v14) (E1.has m4) (E1.has m5)
  have E2 := E1.trans e2
  obtain ⟨z3, e3, a3, b3, c3, d3⟩ := g_eval env _ idx (b + 24) _ _ _ _ _ _ (by rw [z2])
    (E2.has v3) (E2.has v7) (E2.has v11) (E2.has v15) (E2.has m6) (E2.has m7)
  have E3 := E2.trans e3
  have F1 := e1.trans (e2.trans e3)
  have F2 := e2.trans e3
  obtain ⟨z4, e4, a4, b4, c4, d4⟩ := g_eval env _ idx (b + 32) _ _ _ _ _ _ (by rw [z3])
    (F1.has a0) (F2.has b1) (e3.has c2) d3 (E3.has m8) (E3.has m9)
  have E4 := E3.trans e4
  obtain ⟨z5, e5, a5, b5, c5, d5⟩ := g_eval env _ idx (b + 40) _ _ _ _ _ _ (by rw [z4])
    ((F2.trans e4).has a1) ((e3.trans e4).has b2) (e4.has c3) ((F1.trans e4).has d0)
    (E4.has m10) (E4.has m11)
  have E5 := E4.trans e5
  obtain ⟨z6, e6, a6, b6, c6, d6⟩ := g_eval env _ idx (b + 48) _ _ _ _ _ _ (by rw [z5])
    ((e3.trans (e4.trans e5)).has a2) ((e4.trans e5).has b3)
    ((F1.trans (e4.trans e5)).has c0) ((F2.trans (e4.trans e5)).has d1) (E5.has m12) (E5.has m13)
  have E6 := E5.trans e6
  have G6 := e4.trans (e5.trans e6)
  obtain ⟨z7, e7, a7, b7, c7, d7⟩ := g_eval env _ idx (b + 56) _ _ _ _ _ _ (by rw [z6])
    (G6.has a3) ((F1.trans G6).has b0) ((F2.trans G6).has c1) ((e3.trans G6).has d2)
    (E6.has m14) (E6.has m15)
  refine ⟨by rw [z7], E6.trans e7, ?_⟩
  have H5 := e5.trans (e6.trans e7)
  have H6 := e6.trans e7
  exact ⟨H5.has a4, H6.has a5, e7.has a6, a7, b7, H5.has b4, H6.has b5, e7.has b6,
    e7.has c6, c7, H5.has c4, H6.has c5, H6.has d5, e7.has d6, d7, H5.has d4⟩

/-! ## The program -/

structure Inputs (F : Type) where
  h : Vector (Word F) 8
  m : Vector (Word F) 16
  t0 : Word F
  t1 : Word F
  f0 : Word F
  f1 : Word F
deriving ProvableStruct

open GPull (wordU wE split splitV)

/-- Locals `0 … 35`: `h` (0–7), `m` (8–23), `t0 t1 f0 f1` (24–27), `IV.h0 … IV.h3` (28–31) and the
work vector's last four words `IV.h4 ^^^ t0, …` (32–35). -/
def initSteps (i : Var Inputs (F p)) : List (Step (F p)) :=
  [.letU (wordU i.h[0]), .letU (wordU i.h[1]), .letU (wordU i.h[2]), .letU (wordU i.h[3]),
    .letU (wordU i.h[4]), .letU (wordU i.h[5]), .letU (wordU i.h[6]), .letU (wordU i.h[7]),
    .letU (wordU i.m[0]), .letU (wordU i.m[1]), .letU (wordU i.m[2]), .letU (wordU i.m[3]),
    .letU (wordU i.m[4]), .letU (wordU i.m[5]), .letU (wordU i.m[6]), .letU (wordU i.m[7]),
    .letU (wordU i.m[8]), .letU (wordU i.m[9]), .letU (wordU i.m[10]), .letU (wordU i.m[11]),
    .letU (wordU i.m[12]), .letU (wordU i.m[13]), .letU (wordU i.m[14]), .letU (wordU i.m[15]),
    .letU (wordU i.t0), .letU (wordU i.t1), .letU (wordU i.f0), .letU (wordU i.f1),
    .letU (.const IV.h0), .letU (.const IV.h1), .letU (.const IV.h2), .letU (.const IV.h3),
    .letU (.lxor (.const IV.h4) (lv 24)), .letU (.lxor (.const IV.h5) (lv 25)),
    .letU (.lxor (.const IV.h6) (lv 26)), .letU (.lxor (.const IV.h7) (lv 27))]

/-- The values of locals `0 … 35`. -/
def initVals (e : Environment (F p)) (i : Var Inputs (F p)) : List UInt64 :=
  [wE e i.h[0], wE e i.h[1], wE e i.h[2], wE e i.h[3], wE e i.h[4], wE e i.h[5], wE e i.h[6],
    wE e i.h[7], wE e i.m[0], wE e i.m[1], wE e i.m[2], wE e i.m[3], wE e i.m[4], wE e i.m[5],
    wE e i.m[6], wE e i.m[7], wE e i.m[8], wE e i.m[9], wE e i.m[10], wE e i.m[11], wE e i.m[12],
    wE e i.m[13], wE e i.m[14], wE e i.m[15], wE e i.t0, wE e i.t1, wE e i.f0, wE e i.f1,
    IV.h0, IV.h1, IV.h2, IV.h3, IV.h4 ^^^ wE e i.t0, IV.h5 ^^^ wE e i.t1, IV.h6 ^^^ wE e i.f0,
    IV.h7 ^^^ wE e i.f1]

/-- Pushing a list of words. -/
def pushAll (L : Loc p) : List UInt64 → Loc p
  | [] => L
  | x :: xs => pushAll (L.push (.inr x)) xs

def initLocals (e : Environment (F p)) (i : Var Inputs (F p)) : Loc p := pushAll #[] (initVals e i)

theorem step_word {env : ProverEnvironment (F p)} {L : Loc p} {idx : ℕ}
    (w : Word (Expression (F p))) (rest : List (Step (F p))) :
    evalSteps env (.letU (wordU w) :: rest) L idx =
      evalSteps env rest (L.push (.inr (wE env.toEnvironment w))) idx := rfl

theorem step_const {env : ProverEnvironment (F p)} {L : Loc p} {idx : ℕ} (c : UInt64)
    (rest : List (Step (F p))) :
    evalSteps env (.letU (.const c) :: rest) L idx = evalSteps env rest (L.push (.inr c)) idx := rfl

theorem step_xc {env : ProverEnvironment (F p)} {L : Loc p} {idx : ℕ} (c : UInt64) (i : ℕ)
    (rest : List (Step (F p))) :
    evalSteps env (.letU (.lxor (.const c) (lv i)) :: rest) L idx =
      evalSteps env rest (L.push (.inr (c ^^^ (lv i).eval ⟨env, L, idx⟩))) idx := rfl

theorem init_eval (env : ProverEnvironment (F p)) (i : Var Inputs (F p)) :
    evalSteps env (initSteps i) #[] 0 = initLocals env.toEnvironment i := by
  simp only [initSteps, step_word, step_const, step_xc]
  simp only [U64Expr.eval, Array.getElem?_push, Array.size_push, Array.size_empty,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]
  simp only [evalSteps, initLocals, initVals, pushAll]

/-- The first work vector's positions. -/
def P0 : Pos := ⟨0, 1, 2, 3, 4, 5, 6, 7, 28, 29, 30, 31, 32, 33, 34, 35⟩

/-- A message word by index. -/
def mw (m : MessageBlock) : ℕ → UInt64
  | 0 => m.m0 | 1 => m.m1 | 2 => m.m2 | 3 => m.m3 | 4 => m.m4 | 5 => m.m5 | 6 => m.m6
  | 7 => m.m7 | 8 => m.m8 | 9 => m.m9 | 10 => m.m10 | 11 => m.m11 | 12 => m.m12 | 13 => m.m13
  | 14 => m.m14 | _ => m.m15

/-- The positions of a round's message words, for a schedule row `σ` (message word `k` is local
`8 + k`). -/
def sPos (σ : Pos) : Pos :=
  ⟨8 + σ.p0, 8 + σ.p1, 8 + σ.p2, 8 + σ.p3, 8 + σ.p4, 8 + σ.p5, 8 + σ.p6, 8 + σ.p7, 8 + σ.p8,
    8 + σ.p9, 8 + σ.p10, 8 + σ.p11, 8 + σ.p12, 8 + σ.p13, 8 + σ.p14, 8 + σ.p15⟩

/-- A round's message words, for a schedule row `σ`. -/
def sVal (σ : Pos) (m : MessageBlock) : WorkVector :=
  ⟨mw m σ.p0, mw m σ.p1, mw m σ.p2, mw m σ.p3, mw m σ.p4, mw m σ.p5, mw m σ.p6, mw m σ.p7,
    mw m σ.p8, mw m σ.p9, mw m σ.p10, mw m σ.p11, mw m σ.p12, mw m σ.p13, mw m σ.p14,
    mw m σ.p15⟩

/-- The locals `8 … 23` hold the message words. -/
def MHas (L : Loc p) (m : MessageBlock) : Prop := ∀ k, k < 16 → Has L (8 + k) (mw m k)

theorem MHas.ext {L L' : Loc p} {m : MessageBlock} (h : MHas L m) (e : Ext L L') : MHas L' m :=
  fun k hk => e.has (h k hk)

/-- A schedule row's entries are below 16. -/
def Pos.Lt16 (σ : Pos) : Prop :=
  σ.p0 < 16 ∧ σ.p1 < 16 ∧ σ.p2 < 16 ∧ σ.p3 < 16 ∧ σ.p4 < 16 ∧ σ.p5 < 16 ∧ σ.p6 < 16 ∧
  σ.p7 < 16 ∧ σ.p8 < 16 ∧ σ.p9 < 16 ∧ σ.p10 < 16 ∧ σ.p11 < 16 ∧ σ.p12 < 16 ∧ σ.p13 < 16 ∧
  σ.p14 < 16 ∧ σ.p15 < 16

theorem MHas.holds {L : Loc p} {m : MessageBlock} (h : MHas L m) {σ : Pos} (hσ : σ.Lt16) :
    HoldsW L (sPos σ) (sVal σ m) := by
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := hσ
  exact ⟨h _ k0, h _ k1, h _ k2, h _ k3, h _ k4, h _ k5, h _ k6, h _ k7, h _ k8, h _ k9,
    h _ k10, h _ k11, h _ k12, h _ k13, h _ k14, h _ k15⟩

/-- `blake2b_sigma`'s rows 0 … 9. -/
def σ0 : Pos := ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15⟩
def σ1 : Pos := ⟨14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3⟩
def σ2 : Pos := ⟨11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4⟩
def σ3 : Pos := ⟨7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8⟩
def σ4 : Pos := ⟨9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13⟩
def σ5 : Pos := ⟨2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9⟩
def σ6 : Pos := ⟨12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11⟩
def σ7 : Pos := ⟨13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10⟩
def σ8 : Pos := ⟨6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5⟩
def σ9 : Pos := ⟨10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0⟩

/-- All 804 steps: the inputs, then 12 rounds at locals `36 + 64 r`. -/
def steps (i : Var Inputs (F p)) : List (Step (F p)) :=
  initSteps i ++ rSteps 36 P0 (sPos σ0) ++ rSteps 100 (outP 36) (sPos σ1) ++
    rSteps 164 (outP 100) (sPos σ2) ++ rSteps 228 (outP 164) (sPos σ3) ++
    rSteps 292 (outP 228) (sPos σ4) ++ rSteps 356 (outP 292) (sPos σ5) ++
    rSteps 420 (outP 356) (sPos σ6) ++ rSteps 484 (outP 420) (sPos σ7) ++
    rSteps 548 (outP 484) (sPos σ8) ++ rSteps 612 (outP 548) (sPos σ9) ++
    rSteps 676 (outP 612) (sPos σ0) ++ rSteps 740 (outP 676) (sPos σ1)

/-- The feed-forward of output word `k`: `h_k ^^^ v_k ^^^ v_{k+8}`. -/
def ff (k i j : ℕ) : U64Expr (F p) := .lxor (.lxor (lv k) (lv i)) (lv j)

/-- The program's output: the feed-forward of the last work vector (at `outP 740`), as limbs. -/
def outE : ProvableVector Word 8 (FExpr (F p)) :=
  #v[split (ff 0 (outP 740).p0 (outP 740).p8), split (ff 1 (outP 740).p1 (outP 740).p9),
    split (ff 2 (outP 740).p2 (outP 740).p10), split (ff 3 (outP 740).p3 (outP 740).p11),
    split (ff 4 (outP 740).p4 (outP 740).p12), split (ff 5 (outP 740).p5 (outP 740).p13),
    split (ff 6 (outP 740).p6 (outP 740).p14), split (ff 7 (outP 740).p7 (outP 740).p15)]

/-- The witness program for `out`: its steps are `steps i`, run from no locals. -/
def prog (i : Var Inputs (F p)) : M (F p) (ProvableVector Word 8 (FExpr (F p))) :=
  fun _ => (outE, (steps i).toArray)

/-- The input words as FlashProve's state, read as the witness IR reads them. -/
def stW (e : Environment (F p)) (i : Var Inputs (F p)) : State :=
  ⟨⟨wE e i.h[0], wE e i.h[1], wE e i.h[2], wE e i.h[3], wE e i.h[4], wE e i.h[5], wE e i.h[6],
    wE e i.h[7]⟩, wE e i.t0, wE e i.t1, wE e i.f0, wE e i.f1⟩

def blkW (e : Environment (F p)) (i : Var Inputs (F p)) : MessageBlock :=
  ⟨wE e i.m[0], wE e i.m[1], wE e i.m[2], wE e i.m[3], wE e i.m[4], wE e i.m[5], wE e i.m[6],
    wE e i.m[7], wE e i.m[8], wE e i.m[9], wE e i.m[10], wE e i.m[11], wE e i.m[12],
    wE e i.m[13], wE e i.m[14], wE e i.m[15]⟩

/-- A chaining value as eight limb words. -/
def cvSplit (c : ChainingValue) : Vector (Word (F p)) 8 :=
  #v[splitV c.h0, splitV c.h1, splitV c.h2, splitV c.h3, splitV c.h4, splitV c.h5, splitV c.h6,
    splitV c.h7]

theorem witgen_eval_vector {α : TypeMap} [ProvableType α] {n : ℕ} (ctx : Ctx (F p))
    (x : ProvableVector α n (FExpr (F p))) : Witgen.eval ctx x = x.map (Witgen.eval ctx) := by
  simp only [Witgen.eval, toElements, fromElements]
  rw [Vector.map_flatten, Vector.map_map, Vector.flatten_toChunks, Vector.map_map]
  rfl

theorem eval_split {ctx : Ctx (F p)} {e : U64Expr (F p)} {v : UInt64} (h : e.eval ctx = v) :
    Witgen.eval ctx (split e) = splitV v := by
  rw [GPull.eval_word]
  simp only [split, FExpr.eval, U64Expr.eval, h]
  rfl

theorem eval_ff {env : ProverEnvironment (F p)} {L : Loc p} {idx k i j : ℕ} {x y z : UInt64}
    (hk : Has L k x) (hi : Has L i y) (hj : Has L j z) :
    (ff k i j).eval ⟨env, L, idx⟩ = x ^^^ y ^^^ z := by
  unfold Has at hk hi hj
  simp only [ff, U64Expr.eval, hk, hi, hj]

theorem ext_pushAll (L : Loc p) (xs : List UInt64) : Ext L (pushAll L xs) := by
  induction xs generalizing L with
  | nil => exact Ext.refl L
  | cons x xs ih => exact (ext_push L _).trans (ih _)

theorem has_pushAll (L : Loc p) (xs : List UInt64) (k : ℕ) (x : UInt64) (h : xs[k]? = some x) :
    Has (pushAll L xs) (L.size + k) x := by
  induction xs generalizing L k with
  | nil => simp at h
  | cons y ys ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact (ext_pushAll _ ys).has (has_last rfl _)
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have := ih (L.push (.inr y)) k h
      rw [Array.size_push] at this
      rwa [show L.size + (k + 1) = L.size + 1 + k by omega]

theorem init_has {e : Environment (F p)} {i : Var Inputs (F p)} (k : ℕ) {x : UInt64}
    (h : (initVals e i)[k]? = some x) : Has (initLocals e i) k x := by
  have := has_pushAll (p := p) #[] (initVals e i) k x h
  rwa [Array.size_empty, Nat.zero_add] at this

theorem initLocals_size (e : Environment (F p)) (i : Var Inputs (F p)) :
    (initLocals e i).size = 36 := by
  simp [initLocals, initVals, pushAll]

set_option maxHeartbeats 4000000 in
/-- **The program computes FlashProve's compression**, read on the words as the IR reads them. -/
theorem prog_eval (env : ProverEnvironment (F p)) (i : Var Inputs (F p)) :
    Witgen.eval { env := env, locals := evalSteps env (prog i #[]).2.toList } (prog i #[]).1 =
      cvSplit (compress (stW env.toEnvironment i) (blkW env.toEnvironment i)).h := by
  change Witgen.eval { env := env, locals := evalSteps env (steps i) #[] 0 } outE = _
  simp only [steps, evalSteps_append]
  rw [init_eval]
  have hs0 := initLocals_size env.toEnvironment i
  have hm : MHas (initLocals env.toEnvironment i) (blkW env.toEnvironment i) := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    all_goals exact init_has _ rfl
  have hv : HoldsW (initLocals env.toEnvironment i) P0
      ⟨wE env.toEnvironment i.h[0], wE env.toEnvironment i.h[1], wE env.toEnvironment i.h[2],
        wE env.toEnvironment i.h[3], wE env.toEnvironment i.h[4], wE env.toEnvironment i.h[5],
        wE env.toEnvironment i.h[6], wE env.toEnvironment i.h[7], IV.h0, IV.h1, IV.h2, IV.h3,
        IV.h4 ^^^ wE env.toEnvironment i.t0, IV.h5 ^^^ wE env.toEnvironment i.t1,
        IV.h6 ^^^ wE env.toEnvironment i.f0, IV.h7 ^^^ wE env.toEnvironment i.f1⟩ :=
    ⟨init_has _ rfl, init_has _ rfl, init_has _ rfl, init_has _ rfl, init_has _ rfl,
      init_has _ rfl, init_has _ rfl, init_has _ rfl, init_has _ rfl, init_has _ rfl,
      init_has _ rfl, init_has _ rfl, init_has _ rfl, init_has _ rfl, init_has _ rfl,
      init_has _ rfl⟩
  obtain ⟨z1, e1, w1⟩ := round_eval env _ 0 36 P0 (sPos σ0) hs0 hv (hm.holds (by unfold Pos.Lt16; decide))
  have m1 := hm.ext e1
  obtain ⟨z2, e2, w2⟩ := round_eval env _ 0 100 _ (sPos σ1) (by rw [z1]) w1 (m1.holds (by unfold Pos.Lt16; decide))
  have m2 := m1.ext e2
  obtain ⟨z3, e3, w3⟩ := round_eval env _ 0 164 _ (sPos σ2) (by rw [z2]) w2 (m2.holds (by unfold Pos.Lt16; decide))
  have m3 := m2.ext e3
  obtain ⟨z4, e4, w4⟩ := round_eval env _ 0 228 _ (sPos σ3) (by rw [z3]) w3 (m3.holds (by unfold Pos.Lt16; decide))
  have m4 := m3.ext e4
  obtain ⟨z5, e5, w5⟩ := round_eval env _ 0 292 _ (sPos σ4) (by rw [z4]) w4 (m4.holds (by unfold Pos.Lt16; decide))
  have m5 := m4.ext e5
  obtain ⟨z6, e6, w6⟩ := round_eval env _ 0 356 _ (sPos σ5) (by rw [z5]) w5 (m5.holds (by unfold Pos.Lt16; decide))
  have m6 := m5.ext e6
  obtain ⟨z7, e7, w7⟩ := round_eval env _ 0 420 _ (sPos σ6) (by rw [z6]) w6 (m6.holds (by unfold Pos.Lt16; decide))
  have m7 := m6.ext e7
  obtain ⟨z8, e8, w8⟩ := round_eval env _ 0 484 _ (sPos σ7) (by rw [z7]) w7 (m7.holds (by unfold Pos.Lt16; decide))
  have m8 := m7.ext e8
  obtain ⟨z9, e9, w9⟩ := round_eval env _ 0 548 _ (sPos σ8) (by rw [z8]) w8 (m8.holds (by unfold Pos.Lt16; decide))
  have m9 := m8.ext e9
  obtain ⟨z10, e10, w10⟩ := round_eval env _ 0 612 _ (sPos σ9) (by rw [z9]) w9
    (m9.holds (by unfold Pos.Lt16; decide))
  have m10 := m9.ext e10
  obtain ⟨z11, e11, w11⟩ := round_eval env _ 0 676 _ (sPos σ0) (by rw [z10]) w10
    (m10.holds (by unfold Pos.Lt16; decide))
  have m11 := m10.ext e11
  obtain ⟨-, e12, w12⟩ := round_eval env _ 0 740 _ (sPos σ1) (by rw [z11]) w11
    (m11.holds (by unfold Pos.Lt16; decide))
  have E := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans
    (e9.trans (e10.trans (e11.trans e12))))))))))
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, -⟩ := hv.ext E
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15⟩ := w12
  rw [witgen_eval_vector]
  simp only [outE, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil]
  simp only [eval_split (eval_ff (k := 0) k0 o0 o8), eval_split (eval_ff (k := 1) k1 o1 o9), eval_split (eval_ff (k := 2) k2 o2 o10),
    eval_split (eval_ff (k := 3) k3 o3 o11), eval_split (eval_ff (k := 4) k4 o4 o12), eval_split (eval_ff (k := 5) k5 o5 o13),
    eval_split (eval_ff (k := 6) k6 o6 o14), eval_split (eval_ff (k := 7) k7 o7 o15)]
  rfl

/-! ## The circuit -/

theorem cvSplit_ok (c : ChainingValue) : ∀ j : Fin 8, (cvSplit (p := p) c)[j].Ok := by
  intro j
  fin_cases j <;> exact (GPull.splitV_ok _).1

theorem cvW_cvSplit (c : ChainingValue) : cvW (cvSplit (p := p) c) = c := by
  simp only [cvW, cvSplit, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, iv_toU]

theorem wE_get {n : ℕ} {e : Environment (F p)} {v : Vector (Word (Expression (F p))) n}
    {w : Vector (Word (F p)) n} (he : eval e v = w) (hok : ∀ j : Fin n, w[j].Ok) (k : ℕ)
    (hk : k < n) : wE e v[k] = w[k].toU := by
  have ev : eval e v[k] = w[k] := by rw [getElem_eval_vector, he]
  rw [GPull.wE_eq e _ (by rw [ev]; exact hok ⟨k, hk⟩), ev]

theorem wE_word {e : Environment (F p)} {v : Word (Expression (F p))} {w : Word (F p)}
    (he : eval e v = w) (hok : w.Ok) : wE e v = w.toU := by
  rw [GPull.wE_eq e _ (by rw [he]; exact hok), he]

@[reducible] def Output := ProvableVector Word 8

/-- The pulled message. -/
def msg {α : Type} (i : Inputs α) (o : Vector (Word α) 8) : FMsg α :=
  ⟨i.h, i.m, i.t0, i.t1, i.f0, i.f1, o⟩

def main (i : Var Inputs (F p)) : Circuit (F p) (Var Output (F p)) := do
  let out ← witnessProgram (value := Output) (prog i)
  fChannel.pull (msg i out)
  return out

instance elaborated : ElaboratedCircuit (F p) Inputs Output main := by
  elaborate_circuit

/-- The honest prover's inputs: all limbs below `2^32`. -/
def Assumptions (i : Inputs (F p)) : Prop :=
  (∀ j : Fin 8, i.h[j].Ok) ∧ NRound.AllOk i.m ∧ i.t0.Ok ∧ i.t1.Ok ∧ i.f0.Ok ∧ i.f1.Ok

def Spec (i : Inputs (F p)) (o : Output (F p)) : Prop := FOK (msg i o)

/-- **Pull one `blake2b_f` fact.** Sound for any witness (the spec is the guarantee); the honest
prover computes `out` with the witness-IR compression `prog`. -/
def circuit : GeneralFormalCircuit (F p) Inputs Output where
  main := main
  elaborated := elaborated
  Spec i o _ := Spec i o
  ProverAssumptions i _ _ := Assumptions i
  ProverSpec i o _ := Spec i o
  soundness := by
    circuit_proof_start [main, Spec, msg, fChannel]
    exact h_holds
  completeness := by
    circuit_proof_start [main, Spec, msg, fChannel]
    obtain ⟨eh, em, ⟨et0, et0'⟩, ⟨et1, et1'⟩, ⟨ef0, ef0'⟩, ef1, ef1'⟩ := h_input
    obtain ⟨oh, om, ot0, ot1, of0, of1⟩ := h_assumptions
    rw [prog_eval] at h_env
    have w : ∀ (x y : Expression (F p)) (a b : F p), x.eval env.toEnvironment = a →
        y.eval env.toEnvironment = b → (⟨a, b⟩ : Word (F p)).Ok →
        wE env.toEnvironment ⟨x, y⟩ = (⟨a, b⟩ : Word (F p)).toU := by
      intro x y a b ha hb hok
      exact wE_word (by rw [GPull.eval_wordE, ha, hb]) hok
    change _ = cvSplit _ at h_env
    rw [h_env]
    refine ⟨oh, om, ot0, ot1, of0, of1, cvSplit_ok _, ?_⟩
    rw [cvW_cvSplit]
    simp only [stW, blkW, stateW, blockW, wE_get eh oh, wE_get em om,
      w _ _ _ _ et0 et0' ot0, w _ _ _ _ et1 et1' ot1, w _ _ _ _ ef0 ef0' of0,
      w _ _ _ _ ef1 ef1' of1]

end FPull
end FlashVerify.Narrow
