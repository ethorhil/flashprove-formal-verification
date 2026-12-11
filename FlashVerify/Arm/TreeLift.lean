import FlashVerify.Arm.ForestFrom
import OnBytes.Maker.LessWhole
import OnBytes.Maker.ReadsAt
import OnBytes.Maker.TypingTLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties: the tree-number lift (W-HCHK-3, 13 Nov)

`forestsBX_fromAt` (ForestFrom.lean) says every own check of h3's forests was made at a position
`Q = posAt k j` for the position map `posAt` of ONE component of ONE round of the wire
(`OwnPosAt`), with `k` the tree's number among that round's trees and `j` the check's leaf number.
Here that round-local numbering is lifted to the file's: over the whole file's lesser records
`lessWhole`, the position is the file's own position of the tree want `.tree (n₀ + k) j`, where
`n₀` is the file number of the round's first tree (`ownPosAt_lessWhole`, `forestsBX_whole`).

* Stretch level (`ownPosAt_place`): within a stretch `ds`, round `r`'s tree `k` is the stretch's
  tree `offT ds r + k`, and `placeT' C ds q = (offT ds r + k, j)`. So for a base `base`
  (`0`, `D.t₁`, `D.t₁ + D.t₂` for the three stretches, as `opensT` and `ownPos₁₋₃` count) the file
  tree number is `base + (placeT' C ds q).1 = base + offT ds r + k` and the leaf is
  `(placeT' C ds q).2 = j`. The wire's shape enters through `WireT` (each round's position maps
  number their trees and leaves as `treeIn`/`leafIn` do); at the stored plan it holds by
  `wireT_lessLo` / `wireT_lessSh` (local / shared stretches).
* Generic plumbing: `ownPosAt_skip` (a round without positions, the silent rounds),
  `ownPosAt_app` (records laid behind each other, `WireSL.app`).
* File level (`ownPosAt_lessWhole`): through the three silent rounds and three stretches of
  `lessWhole`, `pa k j = some Q → ownPosOf … (.tree (n₀ + k) j) = some Q`, by upstream's
  `ownPos₁`/`ownPos₂`/`ownPos₃` (`OnBytes/Maker/ReadsAt.lean`).
* `forestsBX_whole`: `forestsBX_fromAt` at `lessWhole` with that position: every own check is
  made at the file's position of the want `.tree n e.2.j` for some file tree number `n`.

Everything here is about the plan's shape (the wire records and the stretch data `ds`), not about a
run: no witness, no hash, no collision. Each theorem is an implication between upstream definitions;
the one hypothesis on the wire, `WireT`, is discharged at the stored plan (`wireT_lessLo`,
`wireT_lessSh`).
-/

namespace FlashVerify.Arm.TreeLift
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open OnBytes.Maker _root_.Run _root_.Run.PQ
open FlashVerify.Arm.ForestOwn

/-! ### Generic: rounds without positions, records behind each other -/

section Generic
variable {lam K : ℕ}

/-- **A round without positions passes the map on.** If both position maps of the first round are
empty, a component map of `r :: s` is empty, or it is a component map of `s` behind `.inr`. -/
theorem ownPosAt_skip (r : Round) (s : Shape) (w : WireRL lam K r) (W : WireSL lam K s)
    (pa : ℕ → ℕ → Option (OPos (r :: s))) (h : OwnPosAt (r :: s) (w, W) pa)
    (h0 : ∀ k j, w.posAt0 k j = none) (hJ : ∀ k j, w.posAtJ k j = none) :
    (∀ k j, pa k j = none) ∨
      ∃ pa' : ℕ → ℕ → Option (OPos s), OwnPosAt s W pa' ∧
        ∀ k j Q, pa k j = some Q → ∃ q, pa' k j = some q ∧ Q = Sum.inr q := by
  rcases h with hp | hp | ⟨pa', hpa', hp⟩
  · left
    intro k j
    subst hp
    simp [h0] <;> rfl
  · left
    intro k j
    subst hp
    simp [hJ] <;> rfl
  · right
    refine ⟨pa', hpa', fun k j Q hQ => ?_⟩
    subst hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hQ
    exact ⟨q, hq, rfl⟩

/-- **Records behind each other.** A component map of `s ++ u` over `WireSL.app V W` is a
component map of `s` behind `OPos.left`, or one of `u` behind `OPos.right`. -/
theorem ownPosAt_app : ∀ (s u : Shape) (V : WireSL lam K s) (W : WireSL lam K u)
    (pa : ℕ → ℕ → Option (OPos (s ++ u))), OwnPosAt (s ++ u) (WireSL.app V W) pa →
    (∃ pa' : ℕ → ℕ → Option (OPos s), OwnPosAt s V pa' ∧
        ∀ k j Q, pa k j = some Q → ∃ q, pa' k j = some q ∧ Q = OPos.left (t := u) q) ∨
      (∃ pa' : ℕ → ℕ → Option (OPos u), OwnPosAt u W pa' ∧
        ∀ k j Q, pa k j = some Q → ∃ q, pa' k j = some q ∧ Q = OPos.right (s := s) q)
  | [], _, _, _, pa, h => Or.inr ⟨pa, h, fun _ _ Q hQ => ⟨Q, hQ, rfl⟩⟩
  | _ :: s, u, (v, V), W, pa, h => by
    rcases h with hp | hp | ⟨pa', hpa', hp⟩
    · refine Or.inl ⟨fun k j => (v.posAt0 k j).map Sum.inl, Or.inl rfl, fun k j Q hQ => ?_⟩
      subst hp
      obtain ⟨p, hvp, rfl⟩ := Option.map_eq_some_iff.1 hQ
      exact ⟨Sum.inl p, by simp [hvp], rfl⟩
    · refine Or.inl ⟨fun k j => (v.posAtJ k j).map Sum.inl, Or.inr (Or.inl rfl),
        fun k j Q hQ => ?_⟩
      subst hp
      obtain ⟨p, hvp, rfl⟩ := Option.map_eq_some_iff.1 hQ
      exact ⟨Sum.inl p, by simp [hvp], rfl⟩
    · rcases ownPosAt_app s u V W pa' hpa' with ⟨pb, hpb, hl⟩ | ⟨pb, hpb, hr⟩
      · refine Or.inl ⟨fun k j => (pb k j).map Sum.inr, Or.inr (Or.inr ⟨pb, hpb, rfl⟩),
          fun k j Q hQ => ?_⟩
        subst hp
        obtain ⟨Q', hQ', rfl⟩ := Option.map_eq_some_iff.1 hQ
        obtain ⟨q, hq, rfl⟩ := hl k j Q' hQ'
        exact ⟨Sum.inr q, by simp [hq], rfl⟩
      · refine Or.inr ⟨pb, hpb, fun k j Q hQ => ?_⟩
        subst hp
        obtain ⟨Q', hQ', rfl⟩ := Option.map_eq_some_iff.1 hQ
        obtain ⟨q, hq, rfl⟩ := hr k j Q' hQ'
        exact ⟨q, hq, rfl⟩

end Generic

/-! ### A stretch: round `r`, tree `k` is the stretch's tree `offT ds r + k` -/

/-- The number within the stretch `ds` of round `r`'s first tree: the trees of the rounds before
it (`((ds.take r).map (·.trees.length)).sum`). -/
def offT : List RDT → ℕ → ℕ
  | d :: ds, r + 1 => d.trees.length + offT ds r
  | _, _ => 0

/-- A position map of one round numbers its trees and leaves as `treeIn`/`leafIn` do. -/
abbrev PosAtOK (d : RDT) (pa : ℕ → ℕ → Option (OnBytes.Maker.PosT d.trees)) : Prop :=
  ∀ k j p, pa k j = some p → OnBytes.Maker.treeIn d.trees p = k ∧ OnBytes.Maker.leafIn d.trees p = j

/-- Both position maps of every round of the stretch's records number as `treeIn`/`leafIn`.
(c) at the stored plan, by `wireT_lessLo` / `wireT_lessSh`; a named hypothesis at an abstract one. -/
def WireT (C : CK) (K : ℕ) : (ds : List RDT) → WireSL 256 K (uLT C ds) → Prop
  | [], _ => True
  | d :: ds, (w, W) => PosAtOK d w.posAt0 ∧ PosAtOK d w.posAtJ ∧ WireT C K ds W

theorem posAtOK_posAtT (d : RDT) : PosAtOK d (OnBytes.Maker.posAtT d.trees) :=
  fun k j p h => OnBytes.Maker.in_posAtT d.trees k j p h

theorem posAtOK_none (d : RDT) : PosAtOK d (fun _ _ => none) :=
  fun _ _ _ h => by cases h

section Stored
variable (C : CK) (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)

/-- **`WireT` at the stored plan, local stretches** (`lessLo`: no `posAt0`, `posAtJ = posAtT`). -/
theorem wireT_lessLo : ∀ ds : List RDT, WireT C (K + 1) ds (lessLo C K chal ds)
  | [] => trivial
  | d :: ds => And.intro (posAtOK_none d) (And.intro (posAtOK_posAtT d) (wireT_lessLo ds))

/-- **`WireT` at the stored plan, shared stretches** (`lessSh`: `posAt0 = posAtT`, no `posAtJ`). -/
theorem wireT_lessSh : ∀ ds : List RDT, WireT C (K + 1) ds (lessSh C K chal ds)
  | [] => trivial
  | d :: ds => And.intro (posAtOK_posAtT d) (And.intro (posAtOK_none d) (wireT_lessSh ds))

end Stored

/-- **The lift within a stretch.** A component map of the stretch's records (`OwnPosAt`) is that
of one round `r < ds.length`, and every position it gives at (tree `k`, leaf `j`) has the stretch
place `(offT ds r + k, j)`: tree `offT ds r + k` within the stretch, leaf `j`. -/
theorem ownPosAt_place (C : CK) {K : ℕ} : ∀ (ds : List RDT) (W : WireSL 256 K (uLT C ds))
    (pa : ℕ → ℕ → Option (OPos (uLT C ds))), WireT C K ds W → OwnPosAt (uLT C ds) W pa →
    ∃ r < ds.length, ∀ k j q, pa k j = some q → placeT' C ds q = (offT ds r + k, j)
  | [], _, _, _, h => False.elim h
  | d :: ds, (w, W), pa, hT, h => by
    obtain ⟨h0, hJ, hW⟩ := hT
    rcases h with hp | hp | ⟨pa', hpa', hp⟩
    · refine ⟨0, Nat.succ_pos _, fun k j q hq => ?_⟩
      subst hp
      obtain ⟨p, hvp, rfl⟩ := Option.map_eq_some_iff.1 hq
      obtain ⟨e1, e2⟩ := h0 k j p hvp
      show (OnBytes.Maker.treeIn d.trees p, OnBytes.Maker.leafIn d.trees p) = (0 + k, j)
      rw [e1, e2, Nat.zero_add]
    · refine ⟨0, Nat.succ_pos _, fun k j q hq => ?_⟩
      subst hp
      obtain ⟨p, hvp, rfl⟩ := Option.map_eq_some_iff.1 hq
      obtain ⟨e1, e2⟩ := hJ k j p hvp
      show (OnBytes.Maker.treeIn d.trees p, OnBytes.Maker.leafIn d.trees p) = (0 + k, j)
      rw [e1, e2, Nat.zero_add]
    · obtain ⟨r, hr, hl⟩ := ownPosAt_place C ds W pa' hW hpa'
      refine ⟨r + 1, Nat.succ_lt_succ hr, fun k j q hq => ?_⟩
      subst hp
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.1 hq
      have e := hl k j q' hq'
      have e1 : OnBytes.Maker.treeAt C ds q' = offT ds r + k := congrArg Prod.fst e
      have e2 : OnBytes.Maker.leafAt C ds q' = j := congrArg Prod.snd e
      show (d.trees.length + OnBytes.Maker.treeAt C ds q', OnBytes.Maker.leafAt C ds q') =
        (d.trees.length + offT ds r + k, j)
      rw [e1, e2, Nat.add_assoc]

/-! ### The file: three silent rounds and three stretches -/

section Whole
variable {K : ℕ} (C : CK) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (D : WholeD)
  {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3)

/-- **The tree-number lift over the whole file.** A component map of `lessWhole` (one component of
one round, `OwnPosAt`) has an offset `n₀` (the file number of that round's first tree) such that
every position it gives at (tree `k` of the round, leaf `j`) is the file's own position of the
tree want `.tree (n₀ + k) j` (`ownPosOf`). The offsets are `offT D.ds₁ r`,
`D.t₁ + offT D.ds₂ r` and `D.t₁ + D.t₂ + offT D.ds₃ r` for round `r` of stretch 1, 2, 3. -/
theorem ownPosAt_lessWhole (pa : ℕ → ℕ → Option (OPos (chainsOf C D tF tJ t3).sh))
    (h : OwnPosAt (chainsOf C D tF tJ t3).sh (lessWhole C K chal D tF tJ t3) pa) :
    ∃ n₀ : ℕ, ∀ k j Q, pa k j = some Q →
      ownPosOf C D tF tJ t3 (.tree (n₀ + k) j) = some Q := by
  rcases ownPosAt_skip (chainsOf C D tF tJ t3).rF
      ((chainsOf C D tF tJ t3).s₁ ++ (chainsOf C D tF tJ t3).shJ) (lessSilent (K + 1) TF tF)
      (WireSL.app (lessLo C K chal D.ds₁) (lessJ C K chal D tF tJ t3)) pa h
      (fun _ _ => rfl) (fun _ _ => rfl) with hn | ⟨pa₁, hpa₁, hs₁⟩
  · exact ⟨0, fun k j Q hQ => by rw [hn k j] at hQ; cases hQ⟩
  rcases ownPosAt_app _ _ (lessLo C K chal D.ds₁) (lessJ C K chal D tF tJ t3) pa₁ hpa₁ with
    ⟨pb, hpb, hl⟩ | ⟨pc, hpc, hr⟩
  · -- stretch 1, base 0
    obtain ⟨r, -, hpl⟩ :=
      ownPosAt_place C D.ds₁ (lessLo C K chal D.ds₁) pb (wireT_lessLo C K chal D.ds₁) hpb
    refine ⟨offT D.ds₁ r, fun k j Q hQ => ?_⟩
    obtain ⟨Q₁, hQ₁, rfl⟩ := hs₁ k j Q hQ
    obtain ⟨q, hq, rfl⟩ := hl k j Q₁ hQ₁
    have e := hpl k j q hq
    have e1 : OnBytes.Maker.treeAt C D.ds₁ q = offT D.ds₁ r + k := congrArg Prod.fst e
    have e2 : OnBytes.Maker.leafAt C D.ds₁ q = j := congrArg Prod.snd e
    exact (ownPos₁ C D tF tJ t3 (offT D.ds₁ r + k) j q).2 ⟨e1.symm, e2.symm⟩
  rcases ownPosAt_skip (chainsOf C D tF tJ t3).rJ
      ((chainsOf C D tF tJ t3).s₂ ++ (chainsOf C D tF tJ t3).sh₃) (lessSilent (K + 1) TJ tJ)
      (WireSL.app (lessSh C K chal D.ds₂) (less₃ C K chal D tF tJ t3)) pc hpc
      (fun _ _ => rfl) (fun _ _ => rfl) with hn | ⟨pd, hpd, hs₂⟩
  · refine ⟨0, fun k j Q hQ => ?_⟩
    obtain ⟨Q₁, hQ₁, -⟩ := hs₁ k j Q hQ
    obtain ⟨Q₂, hQ₂, -⟩ := hr k j Q₁ hQ₁
    rw [hn k j] at hQ₂
    cases hQ₂
  rcases ownPosAt_app _ _ (lessSh C K chal D.ds₂) (less₃ C K chal D tF tJ t3) pd hpd with
    ⟨pe, hpe, hl₂⟩ | ⟨pf, hpf, hr₂⟩
  · -- stretch 2, base D.t₁
    obtain ⟨r, -, hpl⟩ :=
      ownPosAt_place C D.ds₂ (lessSh C K chal D.ds₂) pe (wireT_lessSh C K chal D.ds₂) hpe
    refine ⟨D.t₁ + offT D.ds₂ r, fun k j Q hQ => ?_⟩
    obtain ⟨Q₁, hQ₁, rfl⟩ := hs₁ k j Q hQ
    obtain ⟨Q₂, hQ₂, rfl⟩ := hr k j Q₁ hQ₁
    obtain ⟨Q₃, hQ₃, rfl⟩ := hs₂ k j Q₂ hQ₂
    obtain ⟨q, hq, rfl⟩ := hl₂ k j Q₃ hQ₃
    have e := hpl k j q hq
    have e1 : OnBytes.Maker.treeAt C D.ds₂ q = offT D.ds₂ r + k := congrArg Prod.fst e
    have e2 : OnBytes.Maker.leafAt C D.ds₂ q = j := congrArg Prod.snd e
    exact (ownPos₂ C D tF tJ t3 (D.t₁ + offT D.ds₂ r + k) j q).2 ⟨by omega, e2.symm⟩
  rcases ownPosAt_skip (chainsOf C D tF tJ t3).r3 (chainsOf C D tF tJ t3).s₃
      (lessSilent (K + 1) T3 t3) (lessLo C K chal D.ds₃) pf hpf
      (fun _ _ => rfl) (fun _ _ => rfl) with hn | ⟨pg, hpg, hs₃⟩
  · refine ⟨0, fun k j Q hQ => ?_⟩
    obtain ⟨Q₁, hQ₁, -⟩ := hs₁ k j Q hQ
    obtain ⟨Q₂, hQ₂, -⟩ := hr k j Q₁ hQ₁
    obtain ⟨Q₃, hQ₃, -⟩ := hs₂ k j Q₂ hQ₂
    obtain ⟨Q₄, hQ₄, -⟩ := hr₂ k j Q₃ hQ₃
    rw [hn k j] at hQ₄
    cases hQ₄
  -- stretch 3, base D.t₁ + D.t₂
  obtain ⟨r, -, hpl⟩ :=
    ownPosAt_place C D.ds₃ (lessLo C K chal D.ds₃) pg (wireT_lessLo C K chal D.ds₃) hpg
  refine ⟨D.t₁ + D.t₂ + offT D.ds₃ r, fun k j Q hQ => ?_⟩
  obtain ⟨Q₁, hQ₁, rfl⟩ := hs₁ k j Q hQ
  obtain ⟨Q₂, hQ₂, rfl⟩ := hr k j Q₁ hQ₁
  obtain ⟨Q₃, hQ₃, rfl⟩ := hs₂ k j Q₂ hQ₂
  obtain ⟨Q₄, hQ₄, rfl⟩ := hr₂ k j Q₃ hQ₃
  obtain ⟨q, hq, rfl⟩ := hs₃ k j Q₄ hQ₄
  have e := hpl k j q hq
  have e1 : OnBytes.Maker.treeAt C D.ds₃ q = offT D.ds₃ r + k := congrArg Prod.fst e
  have e2 : OnBytes.Maker.leafAt C D.ds₃ q = j := congrArg Prod.snd e
  exact (ownPos₃ C D tF tJ t3 (D.t₁ + D.t₂ + offT D.ds₃ r + k) j q).2 ⟨by omega, e2.symm⟩

/-- **Every own check of the whole file's forests, at its file tree number.** For `forestsBX` over
`lessWhole` (h3's own part, `forestsOfX_split`): every check `e` of every forest `F` has tree
number `0`, and for some file tree number `n` it is made from the opening `f Q = some op` at the
file's own position `Q` of the tree want `.tree n e.2.j`, with `op`'s path and leaf input and the
forest's root and depth. -/
theorem forestsBX_whole {I X : Type} {L : BatchProtocolWithLeafBody I X}
    (emb : (p : OPos (chainsOf C D tF tJ t3).sh) → OSym (chainsOf C D tF tJ t3).sh p → Body L)
    (rts : RootsOfChain 256 (chainsOf C D tF tJ t3).sh)
    (f : (p : OPos (chainsOf C D tF tJ t3).sh) →
      Option (Opening 256 (OSym (chainsOf C D tF tJ t3).sh p)))
    (rd : Leaves) (A : List (Forest 256 L))
    (h : forestsBX (chainsOf C D tF tJ t3).sh (lessWhole C K chal D tF tJ t3) emb rts f rd =
      some A) :
    ∀ F ∈ A, ∀ e ∈ F.cs, e.1 = 0 ∧ ∃ (n : ℕ) (Q : OPos (chainsOf C D tF tJ t3).sh)
      (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q)),
      ownPosOf C D tF tJ t3 (.tree n e.2.j) = some Q ∧ f Q = some op ∧ e.2.path = op.path ∧
        e.2.inp = ⟨emb Q op.sym, op.salt⟩ ∧ e.2.root = F.treeRoot 0 ∧ e.2.depth = F.depth := by
  intro F hF e he
  obtain ⟨pa, hpa, h0, k, Q, op, h1, h2, h3, h4, h5, h6⟩ :=
    forestsBX_fromAt _ (lessWhole C K chal D tF tJ t3) emb rts f rd A h F hF e he
  obtain ⟨n₀, hn⟩ := ownPosAt_lessWhole C chal D tF tJ t3 pa hpa
  exact ⟨h0, n₀ + k, Q, op, hn k e.2.j Q h1, h2, h3, h4, h5, h6⟩

end Whole

end FlashVerify.Arm.TreeLift

