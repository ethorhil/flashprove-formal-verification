import Johnson.Top.Fire.Code.Vals.EncId
import OnBytes.Tie.IdKeySeed
import OnBytes.K.IdSeedSpell
import Fmt.Rules23Laws
import Run.CodingPage160

/-!
# The identity bytes as words

The verifier's identity test hashes the bytes `OnBytes.Tie.idBytesS` of one key with call
number 179. This file writes those bytes as a flat list of 64-bit words, each spelled little-endian
by `Fmt.u64`. The words are the configuration digest's four words, the length word 112 of the
table's name, the name's fourteen words (root digest, configuration digest, six shape constants),
the seed list (its length word, then three words per element), the answer list (the same), and
the word 0 of the empty closing list.

`seed_triples` and `ans_triples` show that the seed and answer elements are the record's
field-extension elements, each written as the words of its coordinates' `ZMod.val`.
`oracle_oStr` and `hDom_key` show that the oracle call on these bytes is the format's hash.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 40000

namespace FlashVerify.Front.IdWords

open OnBytes.Slice (GE NZ vtx frS writeE)

/-- The verifier's identity key (the term of `FlashVerify.Front.idKeyF`). -/
def keyOf (c cm : Iop.Dig 256) (rcd : OnBytes.Flat.RecFull) : OnBytes.Tie.IdKeyS :=
  ⟨(PV.EncId.shapeF, _root_.Run.digToBytes c,
      ⟨_root_.Run.digToBytes cm, OnBytes.K.IdTable.spellAns OnBytes.Slice.frS.P.v 1 rcd.2⟩),
    OnBytes.K.IdTable.spellSeed 29 1 rcd.1, []⟩

/-! ## Words -/

/-- The four little-endian words of a 32-byte digest. -/
def digWords (b : ByteArray) : List UInt64 :=
  [Fmt.wordAt b 0, Fmt.wordAt b 8, Fmt.wordAt b 16, Fmt.wordAt b 24]

/-- The three words of an extension element. -/
def tripleWords (t : UInt64 × UInt64 × UInt64) : List UInt64 := [t.1, t.2.1, t.2.2]

/-- The words of the identity bytes: the configuration's words, the name's length word and the
name (root, configuration, six shape constants), the seed list and the answer list (length word,
then three words per element), and the word 0 of the empty closing list. -/
def idWords (cfgW rootW : List UInt64) (seed answers : List (UInt64 × UInt64 × UInt64)) :
    List UInt64 :=
  cfgW ++ [112] ++ rootW ++ cfgW ++ [32, 402653184, 44040191, 11, 1, 40] ++
    [UInt64.ofNat seed.length] ++ seed.flatMap tripleWords ++
    [UInt64.ofNat answers.length] ++ answers.flatMap tripleWords ++ [0]

theorem cat_append (a b : List ByteArray) : Fmt.cat (a ++ b) = Fmt.cat a ++ Fmt.cat b := by
  induction a with
  | nil => rw [List.nil_append, Fmt.cat_nil, ByteArray.empty_append]
  | cons x a ih => rw [List.cons_append, Fmt.cat_cons, Fmt.cat_cons, ih, ByteArray.append_assoc]

theorem size_cat_u64 (l : List UInt64) : (Fmt.cat (l.map Fmt.u64)).size = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, Fmt.cat_cons, ByteArray.size_append, ih, Fmt.size_u64, List.length_cons]
    omega

/-- A 32-byte string is the spelling of its four words. -/
theorem digest_words (b : ByteArray) (h : b.size = 32) :
    Fmt.cat ((digWords b).map Fmt.u64) = b := by
  unfold digWords
  simp only [List.map_cons, List.map_nil, Fmt.cat_cons, Fmt.cat_nil, ByteArray.append_empty]
  rw [Fmt.u64_wordAt b 0 (by omega), Fmt.u64_wordAt b 8 (by omega),
    Fmt.u64_wordAt b 16 (by omega), Fmt.u64_wordAt b 24 (by omega)]
  have e : b.extract 0 32 = b := by
    rw [← h]
    exact ByteArray.extract_zero_size
  simp [e]

theorem ext_words (t : UInt64 × UInt64 × UInt64) :
    Fmt.ext t = Fmt.cat ((tripleWords t).map Fmt.u64) := by
  unfold Fmt.ext tripleWords
  simp only [List.map_cons, List.map_nil, Fmt.cat_cons, Fmt.cat_nil, ByteArray.append_empty,
    ByteArray.append_assoc]

theorem catExt_words (l : List (UInt64 × UInt64 × UInt64)) :
    Fmt.cat (l.map Fmt.ext) = Fmt.cat ((l.flatMap tripleWords).map Fmt.u64) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons, Fmt.cat_cons, ih, List.flatMap_cons, List.map_append, cat_append,
      ext_words]

theorem length_flatMap_triple (l : List (UInt64 × UInt64 × UInt64)) :
    (l.flatMap tripleWords).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [tripleWords, List.length_cons, List.length_nil]
    omega

/-- **The published bytes with an empty closing list, as words**, at 32-byte digests and the
six constants of the full-size table shape. -/
theorem published_words (cfg root : ByteArray) (hc : cfg.size = 32) (hr : root.size = 32)
    (seed answers : List (UInt64 × UInt64 × UInt64)) :
    OnBytes.Tie.publishedBytesS cfg (Fmt.tableName root cfg 32 402653184 44040191 11 1 40)
        seed answers [] =
      Fmt.cat ((idWords (digWords cfg) (digWords root) seed answers).map Fmt.u64) := by
  have hn : (Fmt.tableName root cfg 32 402653184 44040191 11 1 40).size = 112 := by
    rw [OnBytes.Tie.size_tableName, hc, hr]
  rw [OnBytes.Tie.publishedBytesS_eq]
  unfold Fmt.text Fmt.list
  rw [hn]
  unfold idWords Fmt.tableName
  simp only [List.map_append, cat_append, ← catExt_words, digest_words cfg hc,
    digest_words root hr, List.map_cons, List.map_nil, Fmt.cat_cons, Fmt.cat_nil,
    ByteArray.append_empty, ByteArray.append_assoc, List.length_nil]
  rfl

/-- The identity bytes of a key with an empty closing list, unfolded. -/
theorem idBytesS_mk (sh : OnBytes.Params.IndexShape) (cfg root : ByteArray)
    (ans seed : List OnBytes.E) :
    OnBytes.Tie.idBytesS ⟨(sh, cfg, ⟨root, ans⟩), seed, []⟩ =
      OnBytes.Tie.publishedBytesS cfg
        (Fmt.tableName root cfg sh.code.logN sh.code.ell sh.code.r sh.v sh.answers sh.saltBytes)
        (seed.map OnBytes.E.triple) (ans.map OnBytes.E.triple) [] := rfl

/-- The six shape constants of `PV.EncId.shapeF`. -/
theorem shapeF_consts :
    PV.EncId.shapeF.code.logN = 32 ∧ PV.EncId.shapeF.code.ell = 402653184 ∧
      PV.EncId.shapeF.code.r = 44040191 ∧ PV.EncId.shapeF.v = 11 ∧
      PV.EncId.shapeF.answers = 1 ∧ PV.EncId.shapeF.saltBytes = 40 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem idBytesS_key (c cm : Iop.Dig 256) (rcd : OnBytes.Flat.RecFull) :
    OnBytes.Tie.idBytesS (keyOf c cm rcd) =
      OnBytes.Tie.publishedBytesS (_root_.Run.digToBytes c)
        (Fmt.tableName (_root_.Run.digToBytes cm) (_root_.Run.digToBytes c)
          32 402653184 44040191 11 1 40)
        ((OnBytes.K.IdTable.spellSeed 29 1 rcd.1).map OnBytes.E.triple)
        ((OnBytes.K.IdTable.spellAns frS.P.v 1 rcd.2).map OnBytes.E.triple) [] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := shapeF_consts
  unfold keyOf
  rw [idBytesS_mk, h1, h2, h3, h4, h5, h6]

/-- **Lemma 1: the identity bytes are the spelling of `idWords`.** The digests' words are
`Fmt.wordAt` at 0, 8, 16, 24 of `Run.digToBytes` (32 bytes, `Run.size_digToBytes`). -/
theorem idBytesS_words (c cm : Iop.Dig 256) (rcd : OnBytes.Flat.RecFull) :
    OnBytes.Tie.idBytesS (keyOf c cm rcd) =
      Fmt.cat ((idWords (digWords (_root_.Run.digToBytes c)) (digWords (_root_.Run.digToBytes cm))
        ((OnBytes.K.IdTable.spellSeed 29 1 rcd.1).map OnBytes.E.triple)
        ((OnBytes.K.IdTable.spellAns frS.P.v 1 rcd.2).map OnBytes.E.triple)).map Fmt.u64) := by
  rw [idBytesS_key]
  exact published_words _ _ (_root_.Run.size_digToBytes c) (_root_.Run.size_digToBytes cm) _ _

/-! ## Seeds and answers as cell words -/

/-- An extension element's word triple: each coordinate's `ZMod.val`, as a word. -/
def geTriple (x : GE) : UInt64 × UInt64 × UInt64 :=
  (UInt64.ofNat x.c0.val, UInt64.ofNat x.c1.val, UInt64.ofNat x.c2.val)

theorem triple_writeE (x : GE) : (writeE x).triple = geTriple x := rfl

/-- The words of `geTriple x` are the coordinates' `ZMod.val`, without reduction. -/
theorem geTriple_toNat (x : GE) :
    (geTriple x).1.toNat = x.c0.val ∧ (geTriple x).2.1.toNat = x.c1.val ∧
      (geTriple x).2.2.toNat = x.c2.val := by
  have hp : Code.pGold < 2 ^ 64 := OnBytes.Slice.two_p ▸ Fmt.Fld.two.p_lt
  refine ⟨?_, ?_, ?_⟩
  · exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (ZMod.val_lt x.c0) hp)
  · exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (ZMod.val_lt x.c1) hp)
  · exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (ZMod.val_lt x.c2) hp)

/-- The seed's cells: its 29 coordinates in order, then its factor. -/
def seedCells (ρ : Fin 1 → (Fin 29 → GE) × NZ) : List (UInt64 × UInt64 × UInt64) :=
  List.ofFn (fun t : Fin 29 => geTriple ((ρ 0).1 t)) ++ [geTriple (ρ 0).2.val]

/-- The answers' cells: entry n is the answer of row n (`vtx`), under the one seed. -/
def ansCells (a : (Fin frS.P.v → Bool) × Fin 1 → GE) : List (UInt64 × UInt64 × UInt64) :=
  (List.range (2 ^ frS.P.v)).map fun n => geTriple (a (vtx frS.P.v n, 0))

/-- **Lemma 2a: the seed's triples.** -/
theorem seed_triples (ρ : Fin 1 → (Fin 29 → GE) × NZ) :
    (OnBytes.K.IdTable.spellSeed 29 1 ρ).map OnBytes.E.triple = seedCells ρ := by
  unfold OnBytes.K.IdTable.spellSeed OnBytes.K.IdTable.spellSeedL OnBytes.K.IdTable.spellSeed1
    seedCells
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.map_cons, List.map_nil]
  rfl

/-- **Lemma 2b: the answers' triples.** -/
theorem ans_triples (a : (Fin frS.P.v → Bool) × Fin 1 → GE) :
    (OnBytes.K.IdTable.spellAns frS.P.v 1 a).map OnBytes.E.triple = ansCells a := by
  unfold ansCells
  apply List.ext_getElem
  · simp [OnBytes.K.IdTable.spellAns_length]
  · intro n h1 h2
    have hp : ∀ i : Fin 1, (writeE (a (vtx frS.P.v (n / 1), i))).triple =
        geTriple (a (vtx frS.P.v n, 0)) := by
      intro i
      rw [Subsingleton.elim i 0, Nat.div_one]
      rfl
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    unfold OnBytes.K.IdTable.spellAns
    rw [List.getElem_ofFn]
    exact hp _

theorem frS_v : frS.P.v = 11 := rfl

theorem length_seedCells (ρ : Fin 1 → (Fin 29 → GE) × NZ) : (seedCells ρ).length = 30 := by
  simp [seedCells]

theorem length_ansCells (a : (Fin frS.P.v → Bool) × Fin 1 → GE) :
    (ansCells a).length = 2048 := by
  simp [ansCells, frS_v]

/-- **Lemmas 1 and 2 together: the identity bytes in the record's cells.** -/
theorem idBytesS_cells (c cm : Iop.Dig 256) (rcd : OnBytes.Flat.RecFull) :
    OnBytes.Tie.idBytesS (keyOf c cm rcd) =
      Fmt.cat ((idWords (digWords (_root_.Run.digToBytes c)) (digWords (_root_.Run.digToBytes cm))
        (seedCells rcd.1) (ansCells rcd.2)).map Fmt.u64) := by
  rw [idBytesS_words, seed_triples, ans_triples]

/-! ## The oracle call is the format's hash -/

theorem length_idWords (cfgW rootW : List UInt64) (seed answers : List (UInt64 × UInt64 × UInt64)) :
    (idWords cfgW rootW seed answers).length =
      2 * cfgW.length + rootW.length + 10 + 3 * seed.length + 3 * answers.length := by
  unfold idWords
  simp only [List.length_append, length_flatMap_triple, List.length_cons, List.length_nil]
  omega

/-- The identity bytes have 50,048 bytes (6,256 words). -/
theorem size_idBytes (c cm : Iop.Dig 256) (rcd : OnBytes.Flat.RecFull) :
    (OnBytes.Tie.idBytesS (keyOf c cm rcd)).size = 50048 := by
  rw [idBytesS_cells, size_cat_u64, length_idWords, length_seedCells, length_ansCells]
  simp [digWords]

/-- Call 179 at tree 0, index 0, zero start is in `formatHash`'s domain below the size bound. -/
theorem hDom_179 (b : ByteArray) (h : b.size ≤ 2 ^ 32 - 144) :
    Fmt.hDom 179 0 0 Fmt.zero32 b = true :=
  _root_.Run.dom0 179 0 b (by decide) (by decide) (by decide) h

/-- **Lemma 3a: on the domain, the oracle at the string of call 179 is the format's hash.** -/
theorem oracle_oStr (b : ByteArray) (hd : Fmt.hDom 179 0 0 Fmt.zero32 b = true) :
    Fmt.oracle (Fmt.oStr 0 179 0 0 Fmt.zero32 b) = Fmt.formatHash 179 0 0 Fmt.zero32 b := by
  have h := Fmt.HO_oracle 179 0 0 Fmt.zero32 b hd
  unfold Fmt.HO at h
  rw [if_neg (by decide)] at h
  exact h

/-- **Lemma 3b: the identity bytes are in the domain.** -/
theorem hDom_key (c cm : Iop.Dig 256) (rcd : OnBytes.Flat.RecFull) :
    Fmt.hDom 179 0 0 Fmt.zero32 (OnBytes.Tie.idBytesS (keyOf c cm rcd)) = true :=
  hDom_179 _ (by rw [size_idBytes]; decide)

/-- **The identity test's digest, in words.** -/
theorem idDig_words (c cm : Iop.Dig 256) (rcd : OnBytes.Flat.RecFull) :
    _root_.Run.bytesToDig
        (Fmt.oracle (Fmt.oStr 0 179 0 0 Fmt.zero32 (OnBytes.Tie.idBytesS (keyOf c cm rcd)))) =
      _root_.Run.bytesToDig (Fmt.formatHash 179 0 0 Fmt.zero32
        (Fmt.cat ((idWords (digWords (_root_.Run.digToBytes c))
          (digWords (_root_.Run.digToBytes cm)) (seedCells rcd.1) (ansCells rcd.2)).map
            Fmt.u64))) := by
  rw [oracle_oStr _ (hDom_key c cm rcd), idBytesS_cells]

end FlashVerify.Front.IdWords
