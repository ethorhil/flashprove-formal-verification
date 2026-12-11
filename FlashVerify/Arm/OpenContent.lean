import FlashVerify.Arm.PiFile
import OnBytes.Maker.TypingTLaws

/-!
# Arm ties, W-HCHK-1: what an opening of the witnesses' file contains

The proof file `π` is `toBPrfW … (tabsOf f trees) (extOf D.a cfg st) …` (`pi_of_file`). Its own
tables are `tabsOf f trees` (rows `rowOfLeaf (f n)` of the leaves of tree `n`), its stored table is
`extOf D.a cfg st` (rows `rowOfLeaf cfg` of the stored leaves `st`). Here:

* `opensT_tabsOf`: an opening typed from `tabsOf f trees` at a stretch position `p` is the row of a
  leaf `l` of tree `base + treeAt p`, at `l.pos = leafAt p`: its symbol is `l.column`
  (`symT' … l.column = some op.sym`, so `colOfSym … op.sym = l.column`), its salt
  `leafSalt (f n) l.salt`, its path `l.path.map bytesToDig`.
* `ops_tabsOf`: the same for the three chains' openings `op₁/op₂/op₃ π` of the file.
* `opens_tabsOf`: every opening `π.opens q = some op` of the whole file has the salt and path of a
  leaf row (`RowSP`).
* `extOf_row` / `ext_tabsOf`: the stored twin: `π.ext p = some op` is the row of a stored leaf `l`
  at `l.pos = p.val`, symbol `(p.val, l.column)`, salt `leafSalt cfg l.salt`, path
  `l.path.map bytesToDig`.

Premises: only the file equation `toBPrfW … = some π` (**(b)**, `pi_of_file`'s output, DutyTop's
`hπw`). No witness-format refusal is needed: the content holds by construction of the tables.
-/

set_option autoImplicit false

namespace FlashVerify.Arm

open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Joined.K
  TypedOracleCompiler.Compile.Batch
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ _root_.Compile.Joined
open OnBytes.Maker OnBytes.Maker.Page

/-! ## The rows of the tables made from the leaves -/

/-- **A row of `tabsOf f trees`** at (tree `n`, leaf `x`) is `rowOfLeaf (f n)` of a leaf of tree
`n` at place `x`. -/
theorem row_of_tabsOf (f : ℕ → ByteArray) (trees : List (ℕ × List FlashVerify.Contract.OpenedLeaf))
    (n x : ℕ) (tab : List (ℕ × Row3)) (v : Row3)
    (ht : (tabsOf f trees).lookup n = some tab) (hv : tab.lookup x = some v) :
    ∃ t ∈ trees, t.1 = n ∧ ∃ l ∈ t.2, l.pos = x ∧
      v = (l.column, leafSalt (f n) l.salt, l.path.map bytesToDig) := by
  obtain ⟨t, ht', heq⟩ := List.mem_map.1 (mem_of_lookup' _ n tab ht)
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  obtain ⟨l, hl, hl'⟩ := List.mem_map.1 (mem_of_lookup' _ x v hv)
  exact ⟨t, ht', rfl, l, hl, congrArg Prod.fst hl', (congrArg Prod.snd hl').symm⟩

/-- The content of an own opening at stretch position `p`: the row of a leaf `l` of tree
`base + treeAt p` of `trees`, at place `leafAt p`, with `l`'s column, salt and path. -/
def OpenRow (C : CK) (ds : List RDT) (base : ℕ) (f : ℕ → ByteArray)
    (trees : List (ℕ × List FlashVerify.Contract.OpenedLeaf)) (p : OPos (uLT C ds))
    (op : Opening 256 (OSym (uLT C ds) p)) : Prop :=
  ∃ t ∈ trees, t.1 = base + treeAt C ds p ∧ ∃ l ∈ t.2, l.pos = leafAt C ds p ∧
    symT' C ds p l.column = some op.sym ∧ colOfSym C ds p op.sym = l.column ∧
    op.salt = leafSalt (f t.1) l.salt ∧ op.path = l.path.map bytesToDig

/-- **An opening typed from `tabsOf f trees` is a leaf's row** (`OpenRow`). -/
theorem opensT_tabsOf (C : CK) (ds : List RDT) (base : ℕ) (f : ℕ → ByteArray)
    (trees : List (ℕ × List FlashVerify.Contract.OpenedLeaf)) (p : OPos (uLT C ds))
    (op : Opening 256 (OSym (uLT C ds) p)) (h : opensT C ds base (tabsOf f trees) p = some op) :
    OpenRow C ds base f trees p op := by
  unfold opensT atTT at h
  split at h
  · cases h
  · rename_i tab ht
    unfold atT at h
    split at h
    · cases h
    · rename_i c sl pa hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨t, htm, h1, l, hl, h2, hv⟩ := row_of_tabsOf f trees _ _ tab _ ht hx
      simp only [Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      exact ⟨t, htm, h1, l, hl, h2, hy, colOfSym_symT' C ds p _ _ hy,
        congrArg (fun z => leafSalt (f z) l.salt) h1.symm, rfl⟩

/-! ## The whole file's openings: salt and path -/

/-- A salt and a path are those of a leaf row of `tabsOf f trees`. -/
def RowSP (f : ℕ → ByteArray) (trees : List (ℕ × List FlashVerify.Contract.OpenedLeaf))
    (s : Bits) (pa : List (Dig 256)) : Prop :=
  ∃ t ∈ trees, ∃ l ∈ t.2, s = leafSalt (f t.1) l.salt ∧ pa = l.path.map bytesToDig

theorem opensApp_sp {lam : ℕ} (P : Bits → List (Dig lam) → Prop) :
    ∀ {s u : Shape} (f : (p : OPos s) → Option (Opening lam (OSym s p)))
      (g : (p : OPos u) → Option (Opening lam (OSym u p))),
      (∀ p op, f p = some op → P op.salt op.path) →
      (∀ p op, g p = some op → P op.salt op.path) →
      ∀ p op, opensApp f g p = some op → P op.salt op.path
  | [], _, _, g, _, hg, p, op, h => hg p op h
  | _ :: _, _, f, _, hf, _, .inl p, op, h => hf (.inl p) op h
  | _ :: _, _, f, g, hf, hg, .inr p, op, h =>
      opensApp_sp P (fun q => f (.inr q)) g (fun q op h => hf (.inr q) op h) hg p op h

theorem behind_sp {T : Type} (t : T) {s : Shape} (f : (p : OPos s) → Option (Opening 256 (OSym s p)))
    (P : Bits → List (Dig 256) → Prop) (hf : ∀ p op, f p = some op → P op.salt op.path) :
    ∀ p op, behind t f p = some op → P op.salt op.path
  | .inl e, _, _ => e.elim
  | .inr q, op, h => hf q op h

section
variable {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ) (t3 : T3)
  (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)

/-- **Every own opening of the witnesses' file carries a leaf row's salt and path.** -/
theorem opens_tabsOf (pF : TF) (pJ : TJ) (p3 : T3) (f : ℕ → ByteArray)
    (trees : List (ℕ × List FlashVerify.Contract.OpenedLeaf))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 (tabsOf f trees) ext salt path r = some π) :
    ∀ q op, π.opens q = some op → RowSP f trees op.salt op.path := by
  obtain ⟨pl₁, pl₂, pl₃, -, -, -, -, hpo⟩ :=
    toBPrfW_parts C D tF tJ t3 pF pJ p3 (tabsOf f trees) silent run ext salt path r π hπ
  have hT : ∀ (ds : List RDT) (base : ℕ) (p : OPos (uLT C ds)) (op : Opening 256 (OSym (uLT C ds) p)),
      opensT C ds base (tabsOf f trees) p = some op → RowSP f trees op.salt op.path := by
    intro ds base p op h
    obtain ⟨t, ht, -, l, hl, -, -, -, h1, h2⟩ := opensT_tabsOf C ds base f trees p op h
    exact ⟨t, ht, l, hl, h1, h2⟩
  rw [hpo]
  exact opensApp_sp _ _ _ (behind_sp _ _ _ (hT _ _)) (opensApp_sp _ _ _
    (behind_sp _ _ _ (hT _ _)) (behind_sp _ _ _ (hT _ _)))

end

section
open OnBytes.Prover.Print (op₁ op₂ op₃)
variable (C : CK) (D : WholeD) (tF : FrontMsg (List OnBytes.E))
  (tJ : JoinMsg (List OnBytes.E) ByteArray) (t3 : ByteArray) {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)

/-- **The three chains' openings of the witnesses' file are leaf rows** (`OpenRow`): chain `i`'s
opening at stretch position `q` is the row of a leaf of tree `baseᵢ + treeAt q` at place
`leafAt q`, with that leaf's column (as the symbol), salt and path. -/
theorem ops_tabsOf (pF : FrontMsg (List OnBytes.E)) (pJ : JoinMsg (List OnBytes.E) ByteArray)
    (p3 : ByteArray) (f : ℕ → ByteArray) (trees : List (ℕ × List FlashVerify.Contract.OpenedLeaf))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 (tabsOf f trees) ext salt path r = some π) :
    (∀ q op, op₁ C D tF tJ t3 silent run π q = some op → OpenRow C D.ds₁ 0 f trees q op) ∧
    (∀ q op, op₂ C D tF tJ t3 silent run π q = some op → OpenRow C D.ds₂ D.t₁ f trees q op) ∧
    (∀ q op, op₃ C D tF tJ t3 silent run π q = some op →
      OpenRow C D.ds₃ (D.t₁ + D.t₂) f trees q op) := by
  obtain ⟨pl₁, pl₂, pl₃, -, -, -, -, hpo⟩ :=
    toBPrfW_parts C D tF tJ t3 pF pJ p3 (tabsOf f trees) silent run ext salt path r π hπ
  refine ⟨fun q op h => ?_, fun q op h => ?_, fun q op h => ?_⟩
  · unfold OnBytes.Prover.Print.op₁ at h
    rw [hpo, OnBytes.Maker.opensA, TypedOracleCompiler.Joined.opensL_app] at h
    exact opensT_tabsOf C D.ds₁ 0 f trees q op h
  · unfold OnBytes.Prover.Print.op₂ at h
    rw [hpo, OnBytes.Maker.opensA, TypedOracleCompiler.Joined.opensR_app,
      TypedOracleCompiler.Joined.opensL_app] at h
    exact opensT_tabsOf C D.ds₂ D.t₁ f trees q op h
  · unfold OnBytes.Prover.Print.op₃ at h
    rw [hpo, OnBytes.Maker.opensA, TypedOracleCompiler.Joined.opensR_app,
      TypedOracleCompiler.Joined.opensR_app] at h
    exact opensT_tabsOf C D.ds₃ (D.t₁ + D.t₂) f trees q op h

end

/-! ## The stored twin -/

/-- **A stored opening made from the leaves is a stored leaf's row**: at position `p`, a leaf
`l ∈ st` at place `p.val`, the symbol `(p.val, l.column)`, salt `leafSalt cfg l.salt`, path
`l.path.map bytesToDig`. -/
theorem extOf_row (a : ℕ) (cfg : ByteArray) (st : List FlashVerify.Contract.OpenedLeaf)
    (p : (oneExternalString (2 ^ a) SgX).Pos) (op : Opening 256 SgX)
    (h : extOf a cfg st p = some op) :
    ∃ l ∈ st, l.pos = p.val ∧ op.sym = (p.val, l.column) ∧ op.salt = leafSalt cfg l.salt ∧
      op.path = l.path.map bytesToDig := by
  unfold extOf atT at h
  split at h
  · cases h
  · rename_i c sl pa hx
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨l, hl, hl'⟩ := List.mem_map.1 (mem_of_lookup' _ _ _ hx)
    have hv : ((c, sl, pa) : Row3) = (rowOfLeaf cfg l).2 := by rw [hl']
    simp only [rowOfLeaf, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    exact ⟨l, hl, congrArg Prod.fst hl', rfl, rfl, rfl⟩

section
variable {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ) (t3 : T3)
  (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)

/-- **Every stored opening of the witnesses' file is a stored leaf's row** (`extOf_row` at
`π.ext`, by the file equation). -/
theorem ext_tabsOf (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (cfg : ByteArray) (st : List FlashVerify.Contract.OpenedLeaf) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs (extOf D.a cfg st) salt path r = some π) :
    ∀ p op, π.ext p = some op →
      ∃ l ∈ st, l.pos = p.val ∧ op.sym = (p.val, l.column) ∧ op.salt = leafSalt cfg l.salt ∧
        op.path = l.path.map bytesToDig := by
  have he : π.ext = extOf D.a cfg st := by
    unfold toBPrfW at hπ
    split at hπ
    · cases hπ; rfl
    · cases hπ
  intro p op h
  rw [he] at h
  exact extOf_row D.a cfg st p op h

end

end FlashVerify.Arm
