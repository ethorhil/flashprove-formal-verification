import FlashVerify.Arm.ForestOwn
import FlashVerify.Arm.View
import OnBytes.Maker.ListedWhole
import OnBytes.Maker.LessWhole
import OnBytes.Maker.TypingTr
import OnBytes.Maker.TypingTLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties: h3's premise (b) `OpensB` on the carrier route

`forestsOfX_some` (ForestOwn.lean) gives h3 from `OpensB`: every read own leaf at which a position
stands has an opening in `πB.opens`. Here `OpensB` is derived for the whole file's records
(`lessWhole`) and read lists (`rdWhole`), at openings laid out as `toBPrfW`/`File.toBPrf` lay them
(`opensA` of `str₁₋₃`, each stretch `opensT C dsᵢ baseᵢ tabs`).

The read lists are made from the wants alone (`rdChain` over `leafWants (wantsAll … ρ)`), so a
read position `p` of stretch `i` is exactly a tree want `Want.tree (baseᵢ + treeAt p) (leafAt p)`
(`opensB_lo`/`opensB_sh`, `mem_leafWants`). So `OpensB` reduces to **`StretchRows`**: every tree
want at a position of the stretch has a table row of its tree's width. That is the same content
as View.lean's `WantHolds … (.tree j x) c` (`shapeAt`, `TabRow`) for the wants of `wantsAll`, which
`wantHolds_of` gives for the tables `tabsOf f (treesOf T ps)` from the witness leaves.
-/

namespace FlashVerify.Arm.ForestOwn
open FlashVerify.Merkle Octopus
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom TypedOracleCompiler.Joined
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open OnBytes.Maker _root_.Run _root_.Run.PQ

/-! ### Generic: appending, silent rounds, rising read lists -/

section Generic
variable {lam K : ℕ}

theorem opensB_app : ∀ (s u : Shape) (W : WireSL lam K s) (V : WireSL lam K u)
    (f : (p : OPos s) → Option (Opening lam (OSym s p)))
    (g : (p : OPos u) → Option (Opening lam (OSym u p))) (rd₁ rd₂ : Leaves),
    rd₁.length = s.length → OpensB s W f rd₁ → OpensB u V g rd₂ →
    OpensB (s ++ u) (WireSL.app W V) (opensApp f g) (rd₁ ++ rd₂)
  | [], _, _, _, _, _, [], _, _, _, h => h
  | _ :: s, u, (_, W), V, f, g, _ :: rd₁, rd₂, hl, ⟨h0, hJ, hW⟩, h =>
    ⟨h0, hJ, opensB_app s u W V (fun p => f (.inr p)) g rd₁ rd₂ (by simpa using hl) hW h⟩
  | [], _, _, _, _, _, _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, _, _, _, _, _, [], _, hl, _, _ => by simp at hl

theorem opensB_silent (T : Type) (t : T) (s : Shape) (W : WireSL 256 K s)
    (f : (p : OPos (_root_.Compile.Joined.plainRound T t :: s)) → Option (Opening 256 (OSym (_root_.Compile.Joined.plainRound T t :: s) p)))
    (x : List (List ℕ) × List (List ℕ)) (rd : Leaves)
    (h : OpensB s W (fun p => f (.inr p)) rd) :
    OpensB (_root_.Compile.Joined.plainRound T t :: s) (lessSilent K T t, W) f (x :: rd) :=
  ⟨(fun _ _ _ _ hq => by cases hq), (fun _ _ _ _ hq => by cases hq), h⟩

theorem mem_risingOf {l : List ℕ} {j : ℕ} (h : j ∈ risingOf l) : j ∈ l := by
  unfold risingOf at h
  exact List.mem_dedup.1 (List.mem_mergeSort.1 h)

/-- A round's rising read lists (`rdChain`'s `ls`) are opened where every read pair is. -/
theorem opensT_rising {r : Round} (posAt : ℕ → ℕ → Option r.Pos)
    (g : (p : r.Pos) → Option (Opening lam (r.Sym p))) (b n : ℕ) (ws : List (ℕ × ℕ))
    (h : ∀ i j q, posAt i j = some q → (b + i, j) ∈ ws → (g q).isSome) :
    OpensT posAt g 0 ((List.range n).map fun k =>
      risingOf ((ws.filter fun w => w.1 == b + k).map (·.2))) := by
  intro i j hj q hq
  rw [Nat.zero_add] at hq
  by_cases hi : i < n
  · have e : ((List.range n).map fun k =>
        risingOf ((ws.filter fun w => w.1 == b + k).map (·.2))).getD i [] =
        risingOf ((ws.filter fun w => w.1 == b + i).map (·.2)) := by
      simp [hi]
    rw [e] at hj
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (mem_risingOf hj)
    obtain ⟨hw, he⟩ := List.mem_filter.1 hw
    have e2 : w = (b + i, w.2) := by
      have : w.1 = b + i := by simpa using he
      rw [← this]
    exact h i w.2 q hq (e2 ▸ hw)
  · simp [hi] at hj

end Generic

/-! ### A stretch's records along its read lists -/

section Stretch
variable {K : ℕ} (C : CK) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (ws : List (ℕ × ℕ))

theorem rdChain_length (sh : Bool) : ∀ (b : ℕ) (ds : List RDT), (rdChain sh ws b ds).length = ds.length
  | _, [] => rfl
  | b, _ :: ds => by
    simp only [rdChain, List.length_cons]
    rw [rdChain_length sh _ ds]

theorem uLT_length : ∀ ds : List RDT, (uLT C ds).length = ds.length
  | [] => rfl
  | _ :: ds => by
    show (uLT C ds).length + 1 = ds.length + 1
    rw [uLT_length ds]

/-- **A local stretch's records give `OpensB`** where every read pair (tree over the file, leaf)
of a position is opened. -/
theorem opensB_lo : ∀ (ds : List RDT) (b : ℕ)
    (f : (p : OPos (uLT C ds)) → Option (Opening 256 (OSym (uLT C ds) p))),
    (∀ p, (b + treeAt C ds p, leafAt C ds p) ∈ ws → (f p).isSome) →
    OpensB (uLT C ds) (lessLo C K chal ds) f (rdChain false ws b ds)
  | [], _, _, _ => trivial
  | d :: ds, b, f, h =>
    ⟨(fun _ _ _ _ hq => by cases hq),
     opensT_rising _ _ b _ ws fun i j q hq hw => by
       obtain ⟨e1, e2⟩ := in_posAtT _ _ _ _ hq
       exact h (.inl q) (by
         show (b + treeIn d.trees q, leafIn d.trees q) ∈ ws
         rw [e1, e2]; exact hw),
     opensB_lo ds (b + d.trees.length) (fun p => f (.inr p)) fun p hp => h (.inr p) (by
       show (b + (d.trees.length + treeAt C ds p), leafAt C ds p) ∈ ws
       rw [← Nat.add_assoc]; exact hp)⟩

/-- **A shared stretch's records give `OpensB`**, likewise. -/
theorem opensB_sh : ∀ (ds : List RDT) (b : ℕ)
    (f : (p : OPos (uLT C ds)) → Option (Opening 256 (OSym (uLT C ds) p))),
    (∀ p, (b + treeAt C ds p, leafAt C ds p) ∈ ws → (f p).isSome) →
    OpensB (uLT C ds) (lessSh C K chal ds) f (rdChain true ws b ds)
  | [], _, _, _ => trivial
  | d :: ds, b, f, h =>
    ⟨opensT_rising _ _ b _ ws fun i j q hq hw => by
       obtain ⟨e1, e2⟩ := in_posAtT _ _ _ _ hq
       exact h (.inl q) (by
         show (b + treeIn d.trees q, leafIn d.trees q) ∈ ws
         rw [e1, e2]; exact hw),
     (fun _ _ _ _ hq => by cases hq),
     opensB_sh ds (b + d.trees.length) (fun p => f (.inr p)) fun p hp => h (.inr p) (by
       show (b + (d.trees.length + treeAt C ds p), leafAt C ds p) ∈ ws
       rw [← Nat.add_assoc]; exact hp)⟩

end Stretch

/-! ### The tables -/

theorem mem_leafWants {n x : ℕ} : ∀ {wl : List Want}, (n, x) ∈ leafWants wl → Want.tree n x ∈ wl
  | [], h => by cases h
  | .tree j y :: wl, h => by
    rcases List.mem_cons.1 h with e | h
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_leafWants h)
  | .table _ _ :: wl, h => List.mem_cons_of_mem _ (mem_leafWants h)

/-- **Every tree want at a position of the stretch has a table row of its tree's width**: the tree
`base + treeAt p` of the tables holds, at the leaf `leafAt p`, a column of the width of `p`'s
tree. -/
def StretchRows (C : CK) (ds : List RDT) (base : ℕ) (tabs : List (ℕ × List (ℕ × Row3)))
    (wl : List Want) : Prop :=
  ∀ p : OPos (uLT C ds), Want.tree (base + treeAt C ds p) (leafAt C ds p) ∈ wl →
    ∃ sh tab c s pt, treeShT ds (treeAt C ds p) = some sh ∧ c.length = sh.W ∧
      tabs.lookup (base + treeAt C ds p) = some tab ∧ tab.lookup (leafAt C ds p) = some (c, s, pt)

/-- **A table row of the tree's width is an opening** (`opensT`). -/
theorem opensT_isSome (C : CK) (ds : List RDT) (base : ℕ) (tabs : List (ℕ × List (ℕ × Row3)))
    (p : OPos (uLT C ds)) (sh : Fmt.Shape) (tab : List (ℕ × Row3)) (c : List UInt64)
    (s : Bits) (pt : List (Dig 256))
    (hsh : treeShT ds (treeAt C ds p) = some sh) (hc : c.length = sh.W)
    (ht : tabs.lookup (base + treeAt C ds p) = some tab)
    (hl : tab.lookup (leafAt C ds p) = some (c, s, pt)) :
    (opensT C ds base tabs p).isSome := by
  obtain ⟨y, hy⟩ := symT'_some C ds p sh c hsh hc
  have : opensT C ds base tabs p = some ⟨y, s, pt⟩ := by
    unfold opensT atTT placeT'
    simp only [ht]
    unfold atT
    simp only [hl, hy, Option.map_some]
  rw [this]; rfl

/-- **h3's premise (b) `OpensB`, on the carrier's layout**: at openings laid out as
`toBPrfW`/`File.toBPrf` lay them (`opensA` of `str₁₋₃` over the tables `tabs`), the whole file's
records and read lists satisfy `OpensB` as soon as each stretch's tree wants have rows
(`StretchRows`). -/
theorem opensB_whole {K : ℕ} (C : CK) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (D : WholeD)
    {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (pF : TF) (pJ : TJ) (p3 : T3) (pl₁ : Plains (uLT C D.ds₁)) (pl₂ : Plains (uLT C D.ds₂))
    (pl₃ : Plains (uLT C D.ds₃)) (os₁ os₂ os₃ : List Fmt.RoundOut)
    (ρ : Rho (chainsOf C D tF tJ t3).sh)
    (h₁ : StretchRows C D.ds₁ 0 tabs (wantsAll C D tF tJ t3 ρ))
    (h₂ : StretchRows C D.ds₂ D.t₁ tabs (wantsAll C D tF tJ t3 ρ))
    (h₃ : StretchRows C D.ds₃ (D.t₁ + D.t₂) tabs (wantsAll C D tF tJ t3 ρ)) :
    OpensB (chainsOf C D tF tJ t3).sh (lessWhole C K chal D tF tJ t3)
      (opensA _ (str₁ C D tF tJ t3 pF pl₁ tabs os₁) (str₂ C D tF tJ t3 pJ pl₂ tabs os₂)
        (str₃ C D tF tJ t3 p3 pl₃ tabs os₃)) (rdWhole C D tF tJ t3 ρ) := by
  have hS : ∀ (ds : List RDT) (base : ℕ), StretchRows C ds base tabs (wantsAll C D tF tJ t3 ρ) →
      ∀ p, (base + treeAt C ds p, leafAt C ds p) ∈ leafWants (wantsAll C D tF tJ t3 ρ) →
        (opensT C ds base tabs p).isSome := by
    intro ds base h p hp
    obtain ⟨sh, tab, c, s, pt, hsh, hc, ht, hl⟩ := h p (mem_leafWants hp)
    exact opensT_isSome C ds base tabs p sh tab c s pt hsh hc ht hl
  refine opensB_silent TF tF _ _ _ _ _ ?_
  refine opensB_app _ _ _ _ (fun q => opensT C D.ds₁ 0 tabs q) _ _ _
    ((rdChain_length _ _ _ _).trans (uLT_length C _).symm)
    (opensB_lo C chal _ D.ds₁ 0 _ (hS D.ds₁ 0 h₁)) ?_
  refine opensB_silent TJ tJ _ _ _ _ _ ?_
  refine opensB_app _ _ _ _ (fun q => opensT C D.ds₂ D.t₁ tabs q) _ _ _
    ((rdChain_length _ _ _ _).trans (uLT_length C _).symm)
    (opensB_sh C chal _ D.ds₂ D.t₁ _ (hS D.ds₂ D.t₁ h₂)) ?_
  refine opensB_silent T3 t3 _ _ _ _ _ ?_
  exact opensB_lo C chal _ D.ds₃ (D.t₁ + D.t₂) _ (hS D.ds₃ (D.t₁ + D.t₂) h₃)

/-- **`OpensB` at `toBPrfW`'s proof** (the typed proof from the tables `tabs`). -/
theorem opensB_of_toBPrfW {K : ℕ} (C : CK) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)
    (D : WholeD) {TF TJ T3 Xi : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    (ρ : Rho (chainsOf C D tF tJ t3).sh)
    (h₁ : StretchRows C D.ds₁ 0 tabs (wantsAll C D tF tJ t3 ρ))
    (h₂ : StretchRows C D.ds₂ D.t₁ tabs (wantsAll C D tF tJ t3 ρ))
    (h₃ : StretchRows C D.ds₃ (D.t₁ + D.t₂) tabs (wantsAll C D tF tJ t3 ρ)) :
    OpensB (chainsOf C D tF tJ t3).sh (lessWhole C K chal D tF tJ t3) π.opens
      (rdWhole C D tF tJ t3 ρ) := by
  obtain ⟨pl₁, pl₂, pl₃, -, -, -, -, hpo⟩ :=
    toBPrfW_parts C D tF tJ t3 pF pJ p3 tabs silent run ext salt path r π hπ
  rw [hpo]
  exact opensB_whole C chal D tF tJ t3 tabs pF pJ p3 pl₁ pl₂ pl₃ _ _ _ ρ h₁ h₂ h₃

/-- **`OpensB` at the carrier's proof** (`File.toBPrfAt`, `piBE`'s route: the tables `k.tabs D` of
the file's rows). -/
theorem opensB_of_toBPrfAt {K : ℕ} (C : CK) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)
    (D : WholeD) {TF TJ T3 Xi : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)
    (k : Carrier.File) (cfg : ByteArray) (s : OnBytes.Params.LinBindingShape) (pF : TF) (pJ : TJ) (p3 : T3)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : Carrier.File.toBPrfAt C D tF tJ t3 silent run k cfg s pF pJ p3 = some π)
    (ρ : Rho (chainsOf C D tF tJ t3).sh)
    (h₁ : StretchRows C D.ds₁ 0 (k.tabs D) (wantsAll C D tF tJ t3 ρ))
    (h₂ : StretchRows C D.ds₂ D.t₁ (k.tabs D) (wantsAll C D tF tJ t3 ρ))
    (h₃ : StretchRows C D.ds₃ (D.t₁ + D.t₂) (k.tabs D) (wantsAll C D tF tJ t3 ρ)) :
    OpensB (chainsOf C D tF tJ t3).sh (lessWhole C K chal D tF tJ t3) π.opens
      (rdWhole C D tF tJ t3 ρ) := by
  unfold Carrier.File.toBPrfAt at hπ
  split at hπ
  · unfold Carrier.File.toBPrf at hπ
    split at hπ
    · cases hπ
      exact opensB_whole C chal D tF tJ t3 _ pF pJ p3 _ _ _ _ _ _ ρ h₁ h₂ h₃
    · cases hπ
  · cases hπ

/-! ### `StretchRows` from the wants' columns (View.lean's `WantHolds`) -/

theorem shapeAt_one (D : WholeD) (C : CK) (p : OPos (uLT C D.ds₁)) :
    FlashVerify.Arm.shapeAt D (0 + treeAt C D.ds₁ p) = treeShT D.ds₁ (treeAt C D.ds₁ p) := by
  have := FlashVerify.Arm.treeAt_lt C D.ds₁ p
  have e1 : D.t₁ = (D.ds₁.map (·.trees.length)).sum := rfl
  unfold FlashVerify.Arm.shapeAt
  rw [if_pos (by omega), Nat.zero_add]

theorem shapeAt_two (D : WholeD) (C : CK) (p : OPos (uLT C D.ds₂)) :
    FlashVerify.Arm.shapeAt D (D.t₁ + treeAt C D.ds₂ p) = treeShT D.ds₂ (treeAt C D.ds₂ p) := by
  have := FlashVerify.Arm.treeAt_lt C D.ds₂ p
  have e2 : D.t₂ = (D.ds₂.map (·.trees.length)).sum := rfl
  unfold FlashVerify.Arm.shapeAt
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem shapeAt_three (D : WholeD) (C : CK) (p : OPos (uLT C D.ds₃)) :
    FlashVerify.Arm.shapeAt D (D.t₁ + D.t₂ + treeAt C D.ds₃ p) = treeShT D.ds₃ (treeAt C D.ds₃ p) := by
  unfold FlashVerify.Arm.shapeAt
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1; omega

/-- **`StretchRows` from `WantHolds`**: where every want of `wl` holds some column (View.lean:
the tree's shape, the place below its size, the column its width, a table row there), and the
stretch's trees have the file's shapes (`hsh`: `shapeAt_one/two/three`). -/
theorem stretchRows_of (C : CK) (D : WholeD) (ds : List RDT) (base : ℕ)
    (tabs : List (ℕ × List (ℕ × Row3))) (wl : List Want)
    (y : (oneExternalString (2 ^ D.a) SgX).Str)
    (hsh : ∀ p : OPos (uLT C ds), FlashVerify.Arm.shapeAt D (base + treeAt C ds p) =
      treeShT ds (treeAt C ds p))
    (hW : ∀ w ∈ wl, ∃ c, FlashVerify.Arm.WantHolds D y tabs w c) :
    StretchRows C ds base tabs wl := by
  intro p hp
  obtain ⟨c, sh, h1, -, h3, tab, s, pt, ht, hl⟩ := hW _ hp
  exact ⟨sh, tab, c, s, pt, (hsh p) ▸ h1, h3, ht, hl⟩

theorem exists_of_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hr hl, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, hr⟩
    · exact exists_of_forall₂ hl a h

/-- **h3's (b) premise `OpensB` at the carrier's proof, from the wants' columns**: where every
want of `wantsAll … ρ` holds its column in the file's tables (`WantHolds`, as `colsAt_of` takes it). -/
theorem opensB_of_wants {K : ℕ} (C : CK) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)
    (D : WholeD) {TF TJ T3 Xi : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)
    (k : Carrier.File) (cfg : ByteArray) (s : OnBytes.Params.LinBindingShape) (pF : TF) (pJ : TJ) (p3 : T3)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : Carrier.File.toBPrfAt C D tF tJ t3 silent run k cfg s pF pJ p3 = some π)
    (ρ : Rho (chainsOf C D tF tJ t3).sh) (y : (oneExternalString (2 ^ D.a) SgX).Str)
    (cs : List VerifiableInference.Desc.OpenedColumn)
    (hW : List.Forall₂ (fun w (c : VerifiableInference.Desc.OpenedColumn) =>
      FlashVerify.Arm.WantHolds D y (k.tabs D) w c.2.2) (wantsAll C D tF tJ t3 ρ) cs) :
    OpensB (chainsOf C D tF tJ t3).sh (lessWhole C K chal D tF tJ t3) π.opens
      (rdWhole C D tF tJ t3 ρ) := by
  have hw : ∀ w ∈ wantsAll C D tF tJ t3 ρ, ∃ c, FlashVerify.Arm.WantHolds D y (k.tabs D) w c :=
    fun w hw => by
      obtain ⟨c, hc⟩ := exists_of_forall₂ hW w hw
      exact ⟨_, hc⟩
  exact opensB_of_toBPrfAt C chal D tF tJ t3 silent run k cfg s pF pJ p3 π hπ ρ
    (stretchRows_of C D _ _ _ _ y (shapeAt_one D C) hw)
    (stretchRows_of C D _ _ _ _ y (shapeAt_two D C) hw)
    (stretchRows_of C D _ _ _ _ y (shapeAt_three D C) hw)

end FlashVerify.Arm.ForestOwn
