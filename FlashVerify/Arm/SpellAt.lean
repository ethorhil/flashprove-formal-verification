import FlashVerify.Arm.OpenAt
import FlashVerify.Leaf.Oracle
import OnBytes.Maker.Page.BodiesAt
import OnBytes.Maker.OkOfLeft
import OnBytes.TypedOracleCompiler.StringsStoredAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties, W-HCHK-4c: the checks' leaf inputs spell the arm's leaves (`SpellsAt`, `LeafDom`)

`CheckAligned` (Checks.lean) asks, per check of h3's forests, besides the opening/slot/root/depth
facts of pieces 1-3, for `LeafDom p l` (the hash bridge's domain) and `SpellsAt salt c p l body qsalt`
(the check's leaf input is the format's spelling of `l` under the slot `p`). This file gives both.

**(a) The own side** (`checks_spell`). An own check's body is `emb Q op.sym` with
`emb = SCode.emb _ (scWhole sb …)`. Down the three chains (`embW_i₁/₂/₃`, through the `OSym` casts:
`emb_left`, `emb_right`) it is the stretch code `scT` at the stretch position, which upstream's
`bodyIs_scT` + `emb1_fit` spell as `spell2 164 (leafPlace sh.tree W (sb/8), 2^a + x, col ++ fill)`
for the typed tree shape `sh = shapeAt D n` and the row's column (`spell_of_row`,
`spell_of_openAt`). The bound `emb1_fit` needs (`2^a + 2^a ≤ 2^64`) comes from `LeafDom`'s index
clause. What is NOT free: the slot `slotFor (.tree n x)` that `slotOK` checks has its own shape
(the declared `Fmt.Shape` of `srcSlot`), tied to the typed shape only by depth in `RoundSlots`. So:

* `TreeSlotShape D slotFor` — **(c)**: the tree want's slot has the typed tree's number and depth,
  and is not stored. Plan-decidable: (c) at the stored plan, decidable from `RoundSlots`' `srcSlot`
  shapes against `treeShT` (no theorem written yet; the depth half is `RoundSlots`' `dep j`); a named
  hypothesis at an abstract plan.
* `hstart : (slotFor (.tree n x)).start = f n` — **(b)**: the file's run value `f n` of tree `n`
  (`tabsOf f`, the file equation `pi_of_file`; at `ArmWit.tabs`, `f = runOfTree …`) is the slot's
  start (the chain context's run value).

**`LeafDom` from named clauses** (`leafDom_of_clauses`, by `FlashVerify.Leaf.hDom_leaf`): number
(164/174, automatic), `tree < treeBound` and `idxOK` and the byte size and the fill-zero part of
`leafOK` all FOLLOW from the clauses of `LeafClauses` — each a **(a)** witness-format refusal:
32-byte start (own: `ArmDuties.z₁/z₂/z₃`; stored: `zc`), tree below `2^16`, stored ⇒ tree 0, column
of `1 ≤ W < 2^24` words, `saltLenOK` of the salt, index `2^a + pos < 2^63`.

**(b) The stored side** (`checksE_spell`). A stored check's body is `EmbE op.sym` at
`op = π.ext p` = the row of a stored leaf `l ∈ st` (`ext_tabsOf`), symbol `(p.val, l.column)`;
`embX_stored` spells it as `storedStr` = `spell2 174 (…)` under `storedOK`, and `storedOK` follows
from `LeafClauses` + `LeafDom` (`storedOK_of_clauses`). What is NOT free here, and has no analogue
in the existing machinery:

* `hst : ∀ l ∈ st, ∃ i, (Want.table i l.pos, l) ∈ wants.zip ls` — a free premise here: this
  lemma takes the stored list `st` as an arbitrary argument. For the arm step it is not left open:
  `ArmWit.ext` builds the file's stored list as `storedOf (wants.zip w.leaves)` from the zipped
  opened leaves that `opensOK` checks against slots (`ArmStepDuty.hL`, (a)), so `hst` holds by
  construction (`StoredZip.hst_of_storedOf`); use `StoredZip.checksE_spell_storedOf`.
* `TableSlotShape D.a cfg slotFor` — **(c)/(b)**: the table want's slot is stored, tree 0, depth
  `D.a`, start `cfg`. `RoundSlots` gives the slot `⟨s.sh, X.cfg, itemRoot, s.salt⟩` and
  `s.sh.a = a`; stored/tree 0 of the declared stored shapes is (c) at the stored plan (no theorem
  written); `cfg = X.cfg` is (b).
* `hsb : (slotFor (.table i x)).saltB = sb` — **(c)**: the stored slot's salt bytes are the plan's
  `sb` (`storedOK` is stated at `sb`).
* `hcfg : cfg = c` — **(b)**: the file's configuration digest is the chain's `c`.
-/

namespace FlashVerify.Arm
open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Joined.K
  TypedOracleCompiler.Compile.Batch
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ _root_.Compile.Joined
open OnBytes.Maker OnBytes.Maker.Page
open OnBytes.Prover.Print (op₁ op₂ op₃)
open FlashVerify.Contract (OpenedLeaf)
open FlashVerify.Arm.Checks (LeafDom SpellsAt leafDom_bounds)

namespace SpellAt

/-! ## 1. The code of a concatenation, pointwise -/

/-- The code of `s ++ t` at a left position is `s`'s code at the position, its symbol read back. -/
theorem emb_left {Bd : Type} : ∀ (s t : Shape) (cs : OnBytes.Flat.SCode Bd s)
    (ct : OnBytes.Flat.SCode Bd t) (p : OPos s) (a : OSym (s ++ t) (OPos.left (t := t) p)),
    OnBytes.Flat.SCode.emb (s ++ t) (OnBytes.Flat.SCode.app s t cs ct) (OPos.left p) a =
      OnBytes.Flat.SCode.emb s cs p (OSym.ofLeft p a)
  | [], _, _, _, p, _ => nomatch p
  | _ :: _, _, (_, _), _, .inl _, _ => rfl
  | _ :: s, t, (_, cs), ct, .inr p, a => emb_left s t cs ct p a

/-- The code of `s ++ t` at a right position is `t`'s code at the position, its symbol read back. -/
theorem emb_right {Bd : Type} : ∀ (s t : Shape) (cs : OnBytes.Flat.SCode Bd s)
    (ct : OnBytes.Flat.SCode Bd t) (p : OPos t) (a : OSym (s ++ t) (OPos.right (s := s) p)),
    OnBytes.Flat.SCode.emb (s ++ t) (OnBytes.Flat.SCode.app s t cs ct) (OPos.right p) a =
      OnBytes.Flat.SCode.emb t ct p (OSym.ofRight (s := s) p a)
  | [], _, _, _, _, _ => rfl
  | _ :: s, t, (_, cs), ct, p, a => emb_right s t cs ct p a

section Whole
variable (sb : ℕ) (C : CK) (D : WholeD) {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3)

/-- **Chain 1.** The whole file's code at `i₁ q` is chain 1's stretch code `scT` at `q`. -/
theorem embW_i₁ (q : OPos (uLT C D.ds₁))
    (a : OSym (chainsOf C D tF tJ t3).sh ((chainsOf C D tF tJ t3).i₁ q)) :
    OnBytes.Flat.SCode.emb _ (OnBytes.Flat.scWhole sb C D tF tJ t3) ((chainsOf C D tF tJ t3).i₁ q) a =
      OnBytes.Flat.SCode.emb (uLT C D.ds₁) (OnBytes.Flat.scT sb C D.ds₁) q
        (OSym.ofLeft (s := (chainsOf C D tF tJ t3).c₁)
          (t := (chainsOf C D tF tJ t3).c₂ ++ (chainsOf C D tF tJ t3).c₃) (.inr q) a) :=
  emb_left (uLT C D.ds₁) (chainsOf C D tF tJ t3).shJ (OnBytes.Flat.scT sb C D.ds₁)
    (OnBytes.Flat.RCode.none _ _ fun p => p, OnBytes.Flat.SCode.app _ _ (OnBytes.Flat.scT sb C D.ds₂)
      (OnBytes.Flat.RCode.none _ _ fun p => p, OnBytes.Flat.scT sb C D.ds₃)) q a

/-- **Chain 2.** -/
theorem embW_i₂ (q : OPos (uLT C D.ds₂))
    (a : OSym (chainsOf C D tF tJ t3).sh ((chainsOf C D tF tJ t3).i₂ q)) :
    OnBytes.Flat.SCode.emb _ (OnBytes.Flat.scWhole sb C D tF tJ t3) ((chainsOf C D tF tJ t3).i₂ q) a =
      OnBytes.Flat.SCode.emb (uLT C D.ds₂) (OnBytes.Flat.scT sb C D.ds₂) q
        (OSym.ofLeft (s := (chainsOf C D tF tJ t3).c₂) (t := (chainsOf C D tF tJ t3).c₃) (.inr q)
          (OSym.ofRight (s := (chainsOf C D tF tJ t3).c₁)
            (t := (chainsOf C D tF tJ t3).c₂ ++ (chainsOf C D tF tJ t3).c₃)
            (OPos.left (s := (chainsOf C D tF tJ t3).c₂) (t := (chainsOf C D tF tJ t3).c₃) (.inr q))
            a)) :=
  (emb_right (uLT C D.ds₁) (chainsOf C D tF tJ t3).shJ (OnBytes.Flat.scT sb C D.ds₁)
    (OnBytes.Flat.RCode.none _ _ fun p => p, OnBytes.Flat.SCode.app _ _ (OnBytes.Flat.scT sb C D.ds₂)
      (OnBytes.Flat.RCode.none _ _ fun p => p, OnBytes.Flat.scT sb C D.ds₃)) _ a).trans
  (emb_left (uLT C D.ds₂) (chainsOf C D tF tJ t3).sh₃ (OnBytes.Flat.scT sb C D.ds₂)
    (OnBytes.Flat.RCode.none _ _ fun p => p, OnBytes.Flat.scT sb C D.ds₃) q _)

/-- **Chain 3.** -/
theorem embW_i₃ (q : OPos (uLT C D.ds₃))
    (a : OSym (chainsOf C D tF tJ t3).sh ((chainsOf C D tF tJ t3).i₃ q)) :
    OnBytes.Flat.SCode.emb _ (OnBytes.Flat.scWhole sb C D tF tJ t3) ((chainsOf C D tF tJ t3).i₃ q) a =
      OnBytes.Flat.SCode.emb (uLT C D.ds₃) (OnBytes.Flat.scT sb C D.ds₃) q
        (OSym.ofRight (s := (chainsOf C D tF tJ t3).c₂) (t := (chainsOf C D tF tJ t3).c₃) (.inr q)
          (OSym.ofRight (s := (chainsOf C D tF tJ t3).c₁)
            (t := (chainsOf C D tF tJ t3).c₂ ++ (chainsOf C D tF tJ t3).c₃)
            (OPos.right (s := (chainsOf C D tF tJ t3).c₂) (t := (chainsOf C D tF tJ t3).c₃) (.inr q))
            a)) :=
  (emb_right (uLT C D.ds₁) (chainsOf C D tF tJ t3).shJ (OnBytes.Flat.scT sb C D.ds₁)
    (OnBytes.Flat.RCode.none _ _ fun p => p, OnBytes.Flat.SCode.app _ _ (OnBytes.Flat.scT sb C D.ds₂)
      (OnBytes.Flat.RCode.none _ _ fun p => p, OnBytes.Flat.scT sb C D.ds₃)) _ a).trans
  (emb_right (uLT C D.ds₂) (chainsOf C D tF tJ t3).sh₃ (OnBytes.Flat.scT sb C D.ds₂)
    (OnBytes.Flat.RCode.none _ _ fun p => p, OnBytes.Flat.scT sb C D.ds₃) _ _)

end Whole

/-! ## 2. A stretch position: the body is the spelling of the row's column -/

section Stretch
variable (sb : ℕ) (C : CK)

/-- A position's tree has a shape. -/
theorem treeShT_treeAt (ds : List RDT) (q : OPos (uLT C ds)) :
    ∃ sh, treeShT ds (treeAt C ds q) = some sh := by
  have hlt : treeAt C ds q < (ds.flatMap (·.trees)).length := by
    rw [List.length_flatMap]
    exact treeAt_lt C ds q
  exact ⟨_, (treeShT_flat ds _).trans (List.getElem?_eq_getElem hlt)⟩

/-- **The stretch code at `q` spells the column `col`** whose symbol it is (`symT'`): under the
typed tree shape `sh`, the leaf place, index `2^a + leafAt q`, and padded column; provided
`2^a + 2^a ≤ 2^64` (`emb1_fit`'s side condition, "tree at most 63 deep"). -/
theorem spell_of_row (ds : List RDT) (q : OPos (uLT C ds)) (y : OSym (uLT C ds) q)
    (col : List UInt64) (hy : symT' C ds q col = some y) :
    ∃ sh, treeShT ds (treeAt C ds q) = some sh ∧ leafAt C ds q < 2 ^ sh.a ∧ col.length = sh.W ∧
      (2 ^ sh.a + 2 ^ sh.a ≤ 2 ^ 64 →
        OnBytes.Flat.SCode.emb (uLT C ds) (OnBytes.Flat.scT sb C ds) q y =
          TypedOracleCompiler.Strings.spell2 164
            (_root_.Fmt.leafPlace sh.tree col.length (sb / 8), 2 ^ sh.a + leafAt C ds q,
              _root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length sb))) := by
  obtain ⟨sh, hsh⟩ := treeShT_treeAt C ds q
  obtain ⟨x, colF, hx, hc, he⟩ := bodyIs_scT sb C ds q sh col y hsh hy
  subst hc
  refine ⟨sh, hsh, by rw [← hx]; exact x.isLt, List.length_ofFn, fun ha => ?_⟩
  rw [show OnBytes.Flat.SCode.emb (uLT C ds) (OnBytes.Flat.scT sb C ds) q y =
      OnBytes.Flat.emb1 sb (some sh) x colF from he,
    OnBytes.Flat.emb1_fit sb (some sh) ha x colF, ← hx, List.length_ofFn]
  rfl

end Stretch

/-! ## 3. The tree number over the whole file: `shapeAt` at a chain's tree -/

section Shape
variable (C : CK) (D : WholeD)

theorem shapeAt₁ (q : OPos (uLT C D.ds₁)) :
    shapeAt D (treeAt C D.ds₁ q) = treeShT D.ds₁ (treeAt C D.ds₁ q) := by
  have h : treeAt C D.ds₁ q < D.t₁ := treeAt_lt C D.ds₁ q
  unfold shapeAt
  rw [if_pos h]

theorem shapeAt₂ (q : OPos (uLT C D.ds₂)) :
    shapeAt D (D.t₁ + treeAt C D.ds₂ q) = treeShT D.ds₂ (treeAt C D.ds₂ q) := by
  have h : treeAt C D.ds₂ q < D.t₂ := treeAt_lt C D.ds₂ q
  unfold shapeAt
  rw [if_neg (by omega), Nat.add_sub_cancel_left, if_pos h]

theorem shapeAt₃ (q : OPos (uLT C D.ds₃)) :
    shapeAt D (D.t₁ + D.t₂ + treeAt C D.ds₃ q) = treeShT D.ds₃ (treeAt C D.ds₃ q) := by
  unfold shapeAt
  rw [if_neg (by omega), if_neg (by omega),
    show D.t₁ + D.t₂ + treeAt C D.ds₃ q - D.t₁ - D.t₂ = treeAt C D.ds₃ q by omega]

end Shape

/-! ## 4. A whole-file own opening at a tree want: its body spells its row's leaf -/

section Open
variable (sb : ℕ) (C : CK) (D : WholeD) (tF : FrontMsg (List OnBytes.E))
  (tJ : JoinMsg (List OnBytes.E) ByteArray) (t3 : ByteArray) {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)
  (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)

/-- One chain's case: the stretch row `OpenRow` at `q` gives the leaf, its shape and spelling. -/
theorem close_case (ds : List RDT) (base : ℕ) (f : ℕ → ByteArray)
    (trees : List (ℕ × List OpenedLeaf)) (q : OPos (uLT C ds))
    (op' : Opening 256 (OSym (uLT C ds) q)) (hr : OpenRow C ds base f trees q op') (n j : ℕ)
    (hn : n = base + treeAt C ds q) (hj : j = leafAt C ds q)
    (hsh : shapeAt D n = treeShT ds (treeAt C ds q)) (body : List Bool)
    (hbody : body = OnBytes.Flat.SCode.emb (uLT C ds) (OnBytes.Flat.scT sb C ds) q op'.sym)
    (salt : List Bool) (path : List (Dig 256)) (hs : op'.salt = salt) (hp : op'.path = path) :
    ∃ t ∈ trees, t.1 = n ∧ ∃ l ∈ t.2, l.pos = j ∧ salt = leafSalt (f n) l.salt ∧
      path = l.path.map bytesToDig ∧ ∃ sh, shapeAt D n = some sh ∧ l.pos < 2 ^ sh.a ∧
        l.column.length = sh.W ∧
        (2 ^ sh.a + 2 ^ sh.a ≤ 2 ^ 64 →
          body = TypedOracleCompiler.Strings.spell2 164
            (_root_.Fmt.leafPlace sh.tree l.column.length (sb / 8), 2 ^ sh.a + l.pos,
              _root_.Fmt.colBytes l.column ++
                _root_.Fmt.zeroBytes (_root_.Fmt.fillLen l.column.length sb))) := by
  obtain ⟨t, ht, ht1, l, hl, hlp, hsy, -, hsl, hpa⟩ := hr
  obtain ⟨sh, hs', hlt, hw, hsp⟩ := spell_of_row sb C ds q op'.sym l.column hsy
  refine ⟨t, ht, ht1.trans hn.symm, l, hl, hlp.trans hj.symm, ?_, ?_, sh, hsh.trans hs', ?_, hw,
    fun ha => ?_⟩
  · rw [← hs, hsl, ht1, hn]
  · rw [← hp, hpa]
  · rw [hlp]; exact hlt
  · rw [hbody, hsp ha, hlp]

/-- **The body of a whole-file own opening at a tree want spells its row's leaf.** Where `OpenAt`
holds (piece 1) at `π.opens Q = some op`, the row's leaf `l` of tree `n` (`l.pos = j`, salt and
path as there) has the typed shape `sh = shapeAt D n`, and `emb Q op.sym` (the whole file's code
`scWhole sb`) is `spell2 164 (leafPlace sh.tree W (sb/8), 2^a + l.pos, colBytes l.column ++ fill)`
when `2^a + 2^a ≤ 2^64`. -/
theorem spell_of_openAt (f : ℕ → ByteArray) (trees : List (ℕ × List OpenedLeaf)) (n j : ℕ)
    (Q : OPos (chainsOf C D tF tJ t3).sh) (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q))
    (ho : π.opens Q = some op) (h : OpenAt.OpenAt C D tF tJ t3 silent run π f trees n j Q op) :
    ∃ t ∈ trees, t.1 = n ∧ ∃ l ∈ t.2, l.pos = j ∧ op.salt = leafSalt (f n) l.salt ∧
      op.path = l.path.map bytesToDig ∧ ∃ sh, shapeAt D n = some sh ∧ l.pos < 2 ^ sh.a ∧
        l.column.length = sh.W ∧
        (2 ^ sh.a + 2 ^ sh.a ≤ 2 ^ 64 →
          OnBytes.Flat.SCode.emb _ (OnBytes.Flat.scWhole sb C D tF tJ t3) Q op.sym =
            TypedOracleCompiler.Strings.spell2 164
              (_root_.Fmt.leafPlace sh.tree l.column.length (sb / 8), 2 ^ sh.a + l.pos,
                _root_.Fmt.colBytes l.column ++
                  _root_.Fmt.zeroBytes (_root_.Fmt.fillLen l.column.length sb))) := by
  rcases h with ⟨q, rfl, hn, hj, op', h1, hs, hp, hr⟩ | ⟨q, rfl, hn, hj, op', h1, hs, hp, hr⟩ |
    ⟨q, rfl, hn, hj, op', h1, hs, hp, hr⟩
  · have e := OpenAt.op₁_of_opens C D tF tJ t3 silent run π q op ho
    rw [h1] at e
    have hsym := congrArg Opening.sym (Option.some.inj e)
    refine close_case sb C D D.ds₁ 0 f trees q op' hr n j (by rw [hn, Nat.zero_add]) hj
      (by rw [hn]; exact shapeAt₁ C D q) _ ?_ _ _ hs hp
    rw [hsym]
    exact embW_i₁ sb C D tF tJ t3 q op.sym
  · have e := OpenAt.op₂_of_opens C D tF tJ t3 silent run π q op ho
    rw [h1] at e
    have hsym := congrArg Opening.sym (Option.some.inj e)
    refine close_case sb C D D.ds₂ D.t₁ f trees q op' hr n j hn hj
      (by rw [hn]; exact shapeAt₂ C D q) _ ?_ _ _ hs hp
    rw [hsym]
    exact embW_i₂ sb C D tF tJ t3 q op.sym
  · have e := OpenAt.op₃_of_opens C D tF tJ t3 silent run π q op ho
    rw [h1] at e
    have hsym := congrArg Opening.sym (Option.some.inj e)
    refine close_case sb C D D.ds₃ (D.t₁ + D.t₂) f trees q op' hr n j hn hj
      (by rw [hn]; exact shapeAt₃ C D q) _ ?_ _ _ hs hp
    rw [hsym]
    exact embW_i₃ sb C D tF tJ t3 q op.sym

end Open

/-! ## 5. `LeafDom` from named witness-format clauses -/

/-- **The leaf hash's domain, as named clauses (each kind (a), a witness-format refusal):**
the slot's start is 32 bytes; the slot's tree number is below `2^16`, and `0` for a stored slot;
the leaf's column has `1 ≤ W < 2^24` words; its salt has `saltLenOK` length (5 to 8 words); its
index `2^a + pos` is below `2^63`. -/
def LeafClauses (p : Slot) (l : OpenedLeaf) : Prop :=
  p.start.size = 32 ∧ p.sh.tree < 2 ^ 16 ∧ (p.sh.stored = true → p.sh.tree = 0) ∧
    1 ≤ l.column.length ∧ l.column.length < 2 ^ 24 ∧ _root_.Fmt.saltLenOK l.salt.size = true ∧
    2 ^ p.sh.a + l.pos < 2 ^ 63

/-- **`LeafDom` from the clauses.** Number (`leafNo`: 164/174), `tree < treeBound`, `idxOK`, byte
size and `leafOK` (fill zero) all follow (`FlashVerify.Leaf.hDom_leaf`). -/
theorem leafDom_of_clauses {p : Slot} {l : OpenedLeaf} (h : LeafClauses p l) : LeafDom p l := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact FlashVerify.Leaf.hDom_leaf p.sh p.start l.pos l.column l.salt h1 h2 h3 h4 h5 h6 h7

theorem two_pow_add_le {a x : ℕ} (h : 2 ^ a + x < 2 ^ 63) : 2 ^ a + 2 ^ a ≤ 2 ^ 64 := by
  have e : (2 : ℕ) ^ 64 = 2 * 2 ^ 63 := by decide
  omega

/-- `slotOK` checks the salt's size. -/
theorem salt_of_slotOK {X : BCtx} {p : Slot} {l : OpenedLeaf} (h : slotOK X p l = true) :
    l.salt.size = p.saltB := by
  unfold slotOK at h
  split at h
  · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

/-! ## 6. The own side, at h3's checks -/

/-- **The tree want's slot has the typed tree's number and depth, and is not stored** — kind (c):
at the stored plan decidable from `RoundSlots`' `srcSlot` shapes against `treeShT` (no theorem
written; the depth half is `RoundSlots`' `dep j = some o.1.a`); a named hypothesis at an abstract
plan. -/
def TreeSlotShape (D : WholeD) (slotFor : Want → Slot) : Prop :=
  ∀ n x sh, shapeAt D n = some sh →
    (slotFor (.tree n x)).sh.stored = false ∧ (slotFor (.tree n x)).sh.tree = sh.tree ∧
      (slotFor (.tree n x)).sh.a = sh.a

section Checks
variable {K : ℕ} (sb : ℕ) (c : ByteArray) (C : CK) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)
  (D : WholeD) (tF : FrontMsg (List OnBytes.E)) (tJ : JoinMsg (List OnBytes.E) ByteArray)
  (t3 : ByteArray) {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)
  (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)

/-- **Every own check of h3's forests spells an arm leaf that passed its slot.** For the forests
`forestsBX` builds from the witnesses' file `π` with an embedding `emb` whose bits are the whole
file's code `scWhole sb` (`hemb`; at h3's `EmbS`, `bits = id` and `hemb` is `rfl`): every check `e`
has tree number `0`, and an arm leaf `l` answering a tree want `.tree n x` of the zip passes that
want's slot `p`, satisfies `LeafDom p l`, and the check's leaf input spells `l` under `p`
(`SpellsAt sb c p l`), with `l.pos = e.2.j`, the check's path `l`'s path, and `D.depth n = p`'s
depth. Premises: `h` (b) h3's value; `hπ` (b) the file equation; `hW` (c) at the stored plan by
`wants_slots`, a named hypothesis at an abstract plan; `hL` (a) `opensOK`; `hshape` (c)
`TreeSlotShape`; `hstart` (b) the file's run values are the slots' starts; `hcl` (a) the
witness-format clauses `LeafClauses`. -/
theorem checks_spell {I X' : Type} {L : BatchProtocolWithLeafBody I X'}
    (bits : Body L → List Bool)
    (emb : (p : OPos (chainsOf C D tF tJ t3).sh) → OSym (chainsOf C D tF tJ t3).sh p → Body L)
    (hemb : ∀ p a, bits (emb p a) = OnBytes.Flat.SCode.emb _ (OnBytes.Flat.scWhole sb C D tF tJ t3) p a)
    (rts : RootsOfChain 256 (chainsOf C D tF tJ t3).sh) (rd : Leaves) (A : List (Forest 256 L))
    (h : forestsBX (chainsOf C D tF tJ t3).sh (lessWhole C K chal D tF tJ t3) emb rts π.opens rd =
      some A)
    (pF : FrontMsg (List OnBytes.E)) (pJ : JoinMsg (List OnBytes.E) ByteArray)
    (p3 : ByteArray) (f : ℕ → ByteArray) (T : ℕ) (X : BCtx) (slotFor : Want → Slot)
    (wants : List Want) (plan : List Slot) (ls : List OpenedLeaf)
    (hW : List.Forall₂ (SlotTo X slotFor) wants plan)
    (hL : List.Forall₂ (fun p l => slotOK X p l = true) plan ls)
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3
      (tabsOf f (FlashVerify.Arm.treesOf T (wants.zip ls))) ext salt path r = some π)
    (hshape : TreeSlotShape D slotFor) (hstart : ∀ n x, (slotFor (.tree n x)).start = f n)
    (hcl : ∀ n x l, (Want.tree n x, l) ∈ wants.zip ls → LeafClauses (slotFor (.tree n x)) l) :
    ∀ F ∈ A, ∀ e ∈ F.cs, e.1 = 0 ∧ ∃ n x l, (Want.tree n x, l) ∈ wants.zip ls ∧
      slotOK X (slotFor (.tree n x)) l = true ∧ LeafDom (slotFor (.tree n x)) l ∧
      SpellsAt sb c (slotFor (.tree n x)) l (bits e.2.inp.body) e.2.inp.salt ∧
      l.pos = e.2.j ∧ e.2.path = l.path.map bytesToDig ∧ e.2.root = F.treeRoot 0 ∧
      e.2.depth = F.depth ∧ D.depth n = some (slotFor (.tree n x)).sh.a := by
  intro F hF e he
  obtain ⟨h0, n, Q, op, hQ, ho, hpa, hin, hrt, hd⟩ :=
    TreeLift.forestsBX_whole C chal D tF tJ t3 emb rts π.opens rd A h F hF e he
  have hAt := OpenAt.openAt_of_opens C D tF tJ t3 silent run π pF pJ p3 f _ ext salt path r hπ n
    e.2.j Q op hQ ho
  obtain ⟨t, ht, htn, l, hl, hlj, hsl, hpl, sh, hsh, -, -, hsp⟩ :=
    spell_of_openAt sb C D tF tJ t3 silent run π f _ n e.2.j Q op ho hAt
  obtain ⟨x, hx⟩ := OpenAt.want_of_treesOf T (wants.zip ls) t n l ht htn hl
  have hC := hcl n x l hx
  obtain ⟨hst, htr, ha⟩ := hshape n x sh hsh
  have h64 : 2 ^ sh.a + 2 ^ sh.a ≤ 2 ^ 64 := by
    have := hC.2.2.2.2.2.2
    rw [ha] at this
    exact two_pow_add_le this
  have hb : e.2.inp.body = emb Q op.sym := by rw [hin]
  have hs : e.2.inp.salt = op.salt := by rw [hin]
  refine ⟨h0, n, x, l, hx, Checks.slotOK_of_zip hW hL _ hx, leafDom_of_clauses hC,
    ⟨?_, ?_, ?_⟩, hlj, hpa.trans hpl, hrt, hd, ?_⟩
  · rw [hb, hemb, hsp h64, hst, htr, ha]
    rfl
  · rw [hs, hsl, hstart n x]
  · intro h1
    rw [hst] at h1
    cases h1
  · rw [depth_eq D n, hsh, ha]
    rfl

end Checks

/-! ## 7. The stored side, at h3's stored checks -/

/-- **`storedOK` from the clauses.** At a stored slot of tree `0` and depth `a` whose salt bytes
are `sb`, a leaf that passed the slot and meets `LeafClauses` meets `embX_stored`'s `storedOK`. -/
theorem storedOK_of_clauses {X : BCtx} {p : Slot} {l : OpenedLeaf} (a sb : ℕ)
    (hok : slotOK X p l = true) (hC : LeafClauses p l) (ht : p.sh.tree = 0) (ha : p.sh.a = a)
    (hsb : p.saltB = sb) :
    TypedOracleCompiler.Run.storedOK a sb (l.pos, l.column) := by
  have hD := leafDom_of_clauses hC
  obtain ⟨hpl, -, -⟩ := leafDom_bounds hD
  rw [ht, salt_of_slotOK hok, hsb] at hpl
  obtain ⟨-, -, -, -, hW, -, hx⟩ := hC
  rw [ha] at hx
  have e48 : (2 : ℕ) ^ 48 = 281474976710656 := by decide
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by decide
  have e63 : (2 : ℕ) ^ 63 = 9223372036854775808 := by decide
  refine ⟨hW, ?_, ?_⟩
  · show 174 + 65536 * _root_.Fmt.leafPlace 0 l.column.length (sb / 8) < 2 ^ 64
    omega
  · show 2 ^ a + l.pos < 2 ^ 64
    omega

/-- **The table want's slot is stored, of tree `0`, depth `a`, start `cfg`** — `RoundSlots` gives
`⟨s.sh, X.cfg, itemRoot, s.salt⟩` and `s.sh.a = a`; stored / tree 0 of the declared stored shapes:
(c) at the stored plan (no theorem written), a named hypothesis at an abstract plan;
`cfg = X.cfg`: (b). -/
def TableSlotShape (a : ℕ) (cfg : ByteArray) (slotFor : Want → Slot) : Prop :=
  ∀ i x, (slotFor (.table i x)).sh.stored = true ∧ (slotFor (.table i x)).sh.tree = 0 ∧
    (slotFor (.table i x)).sh.a = a ∧ (slotFor (.table i x)).start = cfg

section Stored
variable (sb : ℕ) (c : ByteArray) {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ)
  (t3 : T3) (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)
  (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)

/-- **Every stored check of h3's forests spells a stored leaf that passed its slot.** For the
stored forests `forestExtL (wlOne D.a)` builds from `π.ext` with an embedding whose bits are
`embX D.a sb cd` (`hemb`; at h3's `EmbE = (bodyS a sb).embE`, `cd = cX`, `bits = id`): every
forest has depth `D.a`, and every check `e` has tree number `0`, root `cms.getD 0 default`, and a
stored leaf `l` that is the zip's leaf of a table want `.table i l.pos`, passes that want's slot `p`,
satisfies `LeafDom p l`, and the check's leaf input spells `l` under `p` (`SpellsAt sb c p l`), with
`l.pos = e.2.j` and the check's path `l`'s. Premises: `hB` (b) h3's stored value; `hπ` (b) the file
equation (`ext = extOf D.a cfg st`); `hW` (c)/`hL` (a) as for the own side; `hst` (a) NEW, every
stored leaf is a zip leaf of a table want; `hshape` (c)/(b) `TableSlotShape`; `hsb` (c) the stored
slots' salt bytes are `sb`; `hcfg` (b) `cfg = c`; `hcl` (a) `LeafClauses`. -/
theorem checksE_spell {I X' : Type} {L : BatchProtocolWithLeafBody I X'}
    (bits : Body L → List Bool) (cd : StrCode (ℕ × List UInt64)) (emb : SgX → Body L)
    (hemb : ∀ y, bits (emb y) = TypedOracleCompiler.Strings.embX D.a sb cd y)
    (cms : List (Dig 256)) (rd : List (oneExternalString (2 ^ D.a) SgX).Pos)
    (B : List (Forest 256 L))
    (hB : forestExtL (wlOne D.a) emb cms π.ext rd = some B)
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3))) (cfg : ByteArray)
    (st : List OpenedLeaf) (salt : ByteArray) (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs (extOf D.a cfg st) salt path r = some π)
    (X : BCtx) (slotFor : Want → Slot) (wants : List Want) (plan : List Slot)
    (ls : List OpenedLeaf)
    (hW : List.Forall₂ (SlotTo X slotFor) wants plan)
    (hL : List.Forall₂ (fun p l => slotOK X p l = true) plan ls)
    (hst : ∀ l ∈ st, ∃ i, (Want.table i l.pos, l) ∈ wants.zip ls)
    (hshape : TableSlotShape D.a cfg slotFor) (hsb : ∀ i x, (slotFor (.table i x)).saltB = sb)
    (hcfg : cfg = c)
    (hcl : ∀ i x l, (Want.table i x, l) ∈ wants.zip ls → LeafClauses (slotFor (.table i x)) l) :
    ∀ F ∈ B, F.depth = D.a ∧ ∀ e ∈ F.cs, e.1 = 0 ∧ e.2.root = cms.getD 0 default ∧
      e.2.depth = F.depth ∧ ∃ i l, (Want.table i l.pos, l) ∈ wants.zip ls ∧
      slotOK X (slotFor (.table i l.pos)) l = true ∧ LeafDom (slotFor (.table i l.pos)) l ∧
      SpellsAt sb c (slotFor (.table i l.pos)) l (bits e.2.inp.body) e.2.inp.salt ∧
      l.pos = e.2.j ∧ e.2.path = l.path.map bytesToDig := by
  intro F hF
  obtain ⟨hdep, -, hcs⟩ := ForestOwn.forestExtL_from (wlOne D.a) emb cms π.ext rd B hB F hF
  refine ⟨hdep, fun e he => ?_⟩
  obtain ⟨⟨p, -, op, hop, h1, hpa, hin, hj, hrt, -⟩, -, hd⟩ := hcs e he
  obtain ⟨l, hl, hlp, hsym, hsl, hpl⟩ :=
    ext_tabsOf C D tF tJ t3 silent run pF pJ p3 tabs cfg st salt path r π hπ p op hop
  obtain ⟨i, hi⟩ := hst l hl
  have hok := Checks.slotOK_of_zip hW hL _ hi
  have hC := hcl i l.pos l hi
  obtain ⟨hs1, ht0, ha, hstart⟩ := hshape i l.pos
  have hSO := storedOK_of_clauses D.a sb hok hC ht0 ha (hsb i l.pos)
  have hb : e.2.inp.body = emb op.sym := by rw [hin]
  have hs : e.2.inp.salt = op.salt := by rw [hin]
  refine ⟨h1, hrt, hd, i, l, hi, hok, leafDom_of_clauses hC, ⟨?_, ?_, ?_⟩, hlp.trans hj.symm,
    hpa.trans hpl⟩
  · rw [hb, hemb, hsym, ← hlp, 
      TypedOracleCompiler.Strings.embX_stored D.a sb cd _ hSO, hs1, ht0, ha]
    rfl
  · rw [hs, hsl, hstart]
  · intro _
    exact hstart.trans hcfg

end Stored

end SpellAt

end FlashVerify.Arm
