import FlashVerify.Arm.ForestOpens

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties: h3's stored half `OpensE`

`forestsOfX_some` (ForestOwn.lean) needs, besides `OpensB`, that every read stored position has an
opening: `∀ q ∈ rdE, (π.ext q).isSome`. On the carrier route `rdE = rdEWhole … ρ` and `π.ext` is the
`ext` handed to `toBPrfW` (the arm step's `w.ext D = extOf D.a w.cfg w.stored`), or, at
`File.toBPrfAt`, the look-up in the carrier's stored rows.

The read stored positions are made from the wants alone (`rdEWhole` = the table wants' places below
`2 ^ D.a`, `place_of_mem_rdEWhole`), and both `ext`s are a look-up (`atT`) in a table of rows keyed by
place, which has an opening wherever a row stands at that place (`atT_isSome`). So `OpensE` reduces to
**`StoredRows`**: every table want's place below `2 ^ D.a` has a stored leaf at that place.

`StoredRows` is not given by the step's existing fields: `WantHolds (.table _ x)` (View.lean) speaks of
the stored string `y`, not of the witness's stored leaves, and `hEr` is the converse direction (an
opened listed leaf is read). It is a check the arm step makes (kind (a)): refuse a file in which a
stored want has no stored leaf at its place.
-/

namespace FlashVerify.Arm.ForestOwn
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom TypedOracleCompiler.Joined
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open OnBytes.Maker _root_.Run _root_.Run.PQ

/-! ### Generic: a look-up hits where a row stands -/

theorem lookup_isSome_of_mem {β : Type} :
    ∀ (l : List (ℕ × β)) (x : ℕ) (b : β), (x, b) ∈ l → (l.lookup x).isSome
  | [], _, _, h => by cases h
  | (k, v) :: l, x, b, h => by
    by_cases hk : x = k
    · subst hk
      simp
    · have e : (x == k) = false := by simpa using hk
      simp only [List.lookup_cons, e]
      rcases List.mem_cons.1 h with h | h
      · exact absurd (Prod.mk.inj h).1 hk
      · exact lookup_isSome_of_mem l x b h

/-- **A row at a place is an opening** (`atT` with a total symbol map). -/
theorem atT_isSome {σ : Type} (f : List UInt64 → σ) (tab : List (ℕ × Row3)) (x : ℕ) (b : Row3)
    (hm : (x, b) ∈ tab) : (atT (fun c => some (f c)) tab x).isSome := by
  obtain ⟨⟨c, s, pt⟩, hr⟩ := Option.isSome_iff_exists.1 (lookup_isSome_of_mem tab x b hm)
  unfold atT
  simp only [hr, Option.map_some]
  rfl

/-! ### The read stored positions are the table wants' places -/

section
variable (C : CK) (D : WholeD) {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3)

theorem place_of_mem_rdEWhole (ρ : Rho (chainsOf C D tF tJ t3).sh)
    (q : (oneExternalString (2 ^ D.a) SgX).Pos) (hq : q ∈ rdEWhole C D tF tJ t3 ρ) :
    q.val ∈ placeWants (wantsAll C D tF tJ t3 ρ) := by
  unfold rdEWhole at hq
  obtain ⟨x, hx, hxq⟩ := List.mem_filterMap.1 hq
  split at hxq
  · simp only [Option.some.injEq] at hxq
    subst hxq
    exact mem_risingOf hx
  · cases hxq

/-- **Every table want's place below `2 ^ a` has a stored leaf there** (the arm step's check, kind
(a)). -/
def StoredRows (a : ℕ) (st : List FlashVerify.Contract.OpenedLeaf) (wl : List Want) : Prop :=
  ∀ x ∈ placeWants wl, x < 2 ^ a → ∃ l ∈ st, l.pos = x

/-- **`OpensE` for the stored openings made from the witness leaves** (`extOf`, the arm step's
`w.ext D`). -/
theorem opensE_extOf (ρ : Rho (chainsOf C D tF tJ t3).sh) (cfg : ByteArray)
    (st : List FlashVerify.Contract.OpenedLeaf)
    (hS : StoredRows D.a st (wantsAll C D tF tJ t3 ρ)) :
    ∀ q ∈ rdEWhole C D tF tJ t3 ρ, (FlashVerify.Arm.extOf D.a cfg st q).isSome := by
  intro q hq
  obtain ⟨l, hl, hp⟩ := hS q.val (place_of_mem_rdEWhole C D tF tJ t3 ρ q hq) q.isLt
  have hm : (q.val, (FlashVerify.Arm.rowOfLeaf cfg l).2) ∈
      st.map (FlashVerify.Arm.rowOfLeaf cfg) :=
    List.mem_map.2 ⟨l, hl, by rw [← hp]; rfl⟩
  exact atT_isSome (fun c => (q.val, c)) _ q.val _ hm

variable {Xi : Type} (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)

theorem toBPrfW_ext (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π) :
    π.ext = ext := by
  unfold toBPrfW at hπ
  split at hπ
  · cases hπ; rfl
  · cases hπ

/-- **h3's stored half at `toBPrfW`'s proof**, with the arm step's stored openings
`extOf D.a cfg st` (= `w.ext D`): every read stored position has an opening, given `StoredRows`. -/
theorem opensE_of_toBPrfW (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (cfg : ByteArray) (st : List FlashVerify.Contract.OpenedLeaf) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs (FlashVerify.Arm.extOf D.a cfg st) salt
      path r = some π)
    (ρ : Rho (chainsOf C D tF tJ t3).sh)
    (hS : StoredRows D.a st (wantsAll C D tF tJ t3 ρ)) :
    ∀ q ∈ rdEWhole C D tF tJ t3 ρ, (π.ext q).isSome := by
  rw [toBPrfW_ext C D tF tJ t3 silent run pF pJ p3 tabs _ salt path r π hπ]
  exact opensE_extOf C D tF tJ t3 ρ cfg st hS

/-- **h3's stored half at the carrier's proof** (`File.toBPrfAt`): every read stored position has an
opening, where every table want's place below `2 ^ D.a` has a stored row of the carrier there. -/
theorem opensE_of_toBPrfAt (k : Carrier.File) (cfg : ByteArray) (s : OnBytes.Params.LinBindingShape)
    (pF : TF) (pJ : TJ) (p3 : T3)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : Carrier.File.toBPrfAt C D tF tJ t3 silent run k cfg s pF pJ p3 = some π)
    (ρ : Rho (chainsOf C D tF tJ t3).sh)
    (hS : ∀ x ∈ placeWants (wantsAll C D tF tJ t3 ρ), x < 2 ^ D.a → ∃ w ∈ k.stored, w.leaf = x) :
    ∀ q ∈ rdEWhole C D tF tJ t3 ρ, (π.ext q).isSome := by
  intro q hq
  obtain ⟨w, hw, hp⟩ := hS q.val (place_of_mem_rdEWhole C D tF tJ t3 ρ q hq) q.isLt
  have hm : (q.val, (Carrier.Row.row3 cfg w).2) ∈ k.stored.map (Carrier.Row.row3 cfg) :=
    List.mem_map.2 ⟨w, hw, by rw [← hp]; rfl⟩
  unfold Carrier.File.toBPrfAt at hπ
  split at hπ
  · unfold Carrier.File.toBPrf at hπ
    split at hπ
    · cases hπ
      exact atT_isSome (fun c => (q.val, c)) _ q.val _ hm
    · cases hπ
  · cases hπ

end

end FlashVerify.Arm.ForestOwn

