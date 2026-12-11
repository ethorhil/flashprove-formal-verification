import FlashVerify.Merkle.ForestMatch
import OnBytes.TypedOracleCompiler.Compile.Batch.LessWire
import OnBytes.TypedOracleCompiler.Compile.Batch.ListedExt
import OnBytes.Maker.CarrierTyping

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties: h3 of `armBAt_of_six` (the forests of the per-chain openings)

h3 is `forestsOfX … πB … = some Fs`. Two parts.

**Existence** (`forestsOfX_some`): `forestsOfX` gives forests as soon as every read leaf at which a
position stands has an opening (`OpensB` for the own openings `πB.opens`, tree by tree along the
read lists `rd`; `OpensE` for the stored ones `πB.ext` along `rdE`). The strict format's test
(`strictSBX`, h2) does not give this (a missing opening passes it), so `OpensB`/`OpensE` are named
premises: (b) the file opens every read leaf (its `OpenB.idx` per tree are the read lists).

**Paths at `piBE`** (`forestsBX_from` + `opensT_tabs_path`): every own check carries the path and
leaf input of one opening `πB.opens q = some op`, and on `piBE`'s carrier route (`File.toBPrfAt` →
`File.toBPrf` → `opensT` over `File.tabs`, `Row.row3`) `op.path` is a file row's **whole** path
(`x.path.map bytesToDig`, Carrier.lean:155 "the whole path"). So for `piBE` there is no pruning:
`slotsFor_of_checks`'s `hpath` holds with `pb` = that row's byte path, and `hok` (`PathOKA`) is the
arm step's (a) check on those rows. The pruned route below is for the `ParseBS` parser only.

**Pruned paths** (`forestMatch_of_fill`, `ParseBS` route only): the file's Merkle openings are pruned (`Run.OpenB.given`,
`ParseBS.lean:58,72`) and the checks' paths are `Octopus.fill a idx given` (`OpenB.paths`). `fill`
puts `default` at the levels the verification does not read (both children of a pair of opened
siblings), so a check's path is in general **not** a full Merkle path, and `slotsFor_of_checks`'s
premise `hpath` + `hok` (`PathOKA` on the check's own path) cannot hold for an honest file with two
opened siblings. The fix: run Head's `ForestSide` on the forest with the true full paths
(`Forest.withPaths Fo P`, where `PathOKA` holds), and carry its `ForestMatch` back to the parsed forest
(`ForestMatch.congr`): `ForestMatch` reads the paths only through `Forest.reads`, and both forests
read `given` (`reads_of_fill` for the parsed one; for the true one the premise
`Octopus.reads d (idx.zip P) = given`, (b): the file's pruned set is the pruning of the full paths).
-/

namespace FlashVerify.Merkle.GridRowT
open FlashVerify.Merkle FlashVerify.Merkle.GridRow FlashVerify.Bytes Octopus
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

section
variable {I X : Type} {L : BatchProtocolWithLeafBody I X} {p N a T : ℕ} [Fact p.Prime]

/-- The checks' data other than the path: tree number, leaf input, leaf number. -/
def ckey (e : ℕ × Check 256 L) : ℕ × LeafIn L × ℕ := (e.1, e.2.inp, e.2.j)

/-- **`ForestMatch` sees paths only through `reads`.** Two forests with the same depth, roots and
checks up to the paths, and the same reads, match the same message. -/
theorem ForestMatch.congr {Leaf : LeafIn L → ByteArray → Prop} {Fo Fo' : Forest 256 L} {d : ℕ}
    {m : OMsgFT N a T (F p)} {V : ℕ → ℕ → ByteArray}
    (hd : Fo'.depth = Fo.depth) (hr : Fo'.treeRoot = Fo.treeRoot)
    (hcs : Fo'.cs.map ckey = Fo.cs.map ckey) (hreads : Fo.reads = Fo'.reads)
    (h : ForestMatch Leaf Fo' d m V) : ForestMatch Leaf Fo d m V := by
  have hidx : Fo'.idx = Fo.idx := by
    have h1 : ∀ G : Forest 256 L, G.idx =
        (G.cs.map ckey).map (fun t => t.1 * 2 ^ G.depth + t.2.2) := fun G => by
      unfold Forest.idx; rw [List.map_map]; rfl
    rw [h1, h1, hcs, hd]
  refine ⟨?_, fun x hx => ?_, ?_, fun x => ?_, fun e he j hj => ?_, ?_⟩
  · rw [← hd]; exact h.depth
  · rw [← hr]; exact h.roots x hx
  · rw [← hidx]; exact h.idx_lt
  · rw [← hidx]; exact h.idx_mem x
  · have hm : ckey e ∈ Fo'.cs.map ckey := hcs ▸ List.mem_map_of_mem he
    obtain ⟨e', he', hk⟩ := List.mem_map.1 hm
    simp only [ckey, Prod.mk.injEq] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have := h.leaf e' he' j (by rw [hj, hd, h1, h3])
    rwa [h2] at this
  · rw [hreads, h.reads, hidx]

end
end FlashVerify.Merkle.GridRowT

namespace FlashVerify.Arm.ForestOwn
open FlashVerify.Merkle FlashVerify.Merkle.GridRowT Octopus
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

section
variable {I X : Type} {L : BatchProtocolWithLeafBody I X}

/-- The forest with other paths (one per check, in order): the true full paths of the opened
leaves, where the parsed forest holds the filled pruned ones. -/
def Forest.withPaths (Fo : Forest 256 L) (P : List (List (Dig 256))) : Forest 256 L :=
  ⟨Fo.depth, Fo.treeRoot, (Fo.cs.zip P).map fun z => (z.1.1, z.1.2.withPath z.2)⟩

theorem withPaths_ckey (Fo : Forest 256 L) (P : List (List (Dig 256)))
    (hP : Fo.cs.length ≤ P.length) :
    (Forest.withPaths Fo P).cs.map ckey = Fo.cs.map ckey := by
  unfold Forest.withPaths
  simp only [List.map_map]
  have : (ckey ∘ fun z : (ℕ × Check 256 L) × List (Dig 256) => (z.1.1, z.1.2.withPath z.2)) =
      ckey ∘ Prod.fst := by
    funext z; rfl
  rw [this, ← List.map_map, List.map_fst_zip hP]

theorem withPaths_idx (Fo : Forest 256 L) (P : List (List (Dig 256)))
    (hP : Fo.cs.length ≤ P.length) : (Forest.withPaths Fo P).idx = Fo.idx := by
  have h1 : ∀ G : Forest 256 L, G.idx =
      (G.cs.map ckey).map (fun t => t.1 * 2 ^ G.depth + t.2.2) := fun G => by
    unfold Forest.idx; rw [List.map_map]; rfl
  rw [h1, h1, withPaths_ckey Fo P hP]; rfl

/-- The true forest's whole paths: the opened leaves with `P`. -/
theorem leafPathsF_withPaths (Fo : Forest 256 L) (P : List (List (Dig 256))) :
    leafPathsF (Forest.withPaths Fo P) = Fo.idx.zip P := by
  unfold leafPathsF Forest.idx Forest.withPaths
  simp only [List.map_map]
  rw [List.zip_map_left]
  refine List.map_congr_left fun z _ => ?_
  rfl

/-- **One own forest's `ForestMatch` from the true paths.** The parsed forest `Fo` holds the filled
pruned paths (`fill Fo.depth Fo.idx s`, `s` the file's given digests, as many as the walk takes).
If the forest with the true full paths `P` matches (Head's `ForestSide` on its slots), and the
file's pruned set is the pruning of `P` (`reads Fo.depth (idx.zip P) = s`), the parsed forest
matches too. -/
theorem forestMatch_of_fill {p N a T : ℕ} [Fact p.Prime] {Leaf : LeafIn L → ByteArray → Prop}
    (Fo : Forest 256 L) (s : List (Dig 256)) (P : List (List (Dig 256))) {d : ℕ}
    {m : OMsgFT N a T (F p)} {V : ℕ → ℕ → ByteArray}
    (hf : leafPathsF Fo = Fo.idx.zip (fill Fo.depth Fo.idx s)) (hs : s.length = Fo.need)
    (hP : Fo.cs.length = P.length) (hgiv : Octopus.reads Fo.depth (Fo.idx.zip P) = s)
    (h : ForestMatch Leaf (Forest.withPaths Fo P) d m V) : ForestMatch Leaf Fo d m V := by
  refine ForestMatch.congr (Fo' := Forest.withPaths Fo P) rfl rfl (withPaths_ckey Fo P hP.le) ?_ h
  rw [reads_of_fill Fo s hf hs,
    show (Forest.withPaths Fo P).reads =
      Octopus.reads Fo.depth (leafPathsF (Forest.withPaths Fo P)) from rfl,
    leafPathsF_withPaths Fo P, hgiv]

end

/-! ### h3: the forests exist -/

section
variable {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}

/-- One component's trees from number k on: every listed leaf at which a position stands has an
opening. -/
def OpensT {r : Round} (posAt : ℕ → ℕ → Option r.Pos)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) (k : ℕ) (jss : List (List ℕ)) : Prop :=
  ∀ i, ∀ j ∈ jss.getD i [], ∀ q, posAt (k + i) j = some q → (f q).isSome

theorem checksCompL_some {r : Round} (posAt : ℕ → Option r.Pos) (depth : ℕ)
    (emb : (p : r.Pos) → r.Sym p → Body L) (rt : Dig lam)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ js : List ℕ, (∀ j ∈ js, ∀ q, posAt j = some q → (f q).isSome) →
      ∃ cs, checksCompL posAt depth emb rt f js = some cs
  | [], _ => ⟨[], rfl⟩
  | j :: js, h => by
    obtain ⟨cs, hcs⟩ := checksCompL_some posAt depth emb rt f js
      fun j' hj' => h j' (List.mem_cons_of_mem _ hj')
    unfold checksCompL
    cases hp : posAt j with
    | none => exact ⟨cs, hcs⟩
    | some q =>
      obtain ⟨op, hop⟩ := Option.isSome_iff_exists.1 (h j List.mem_cons_self q hp)
      exact ⟨⟨⟨emb q op.sym, op.salt⟩, j, op.path, rt, depth⟩ :: cs, by simp only [hop, hcs]⟩

theorem checksTreesL_some {r : Round} (posAt : ℕ → ℕ → Option r.Pos)
    (emb : (p : r.Pos) → r.Sym p → Body L)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ (k : ℕ) (ds : List ℕ) (cs : List (Dig lam)) (jss : List (List ℕ)), OpensT posAt f k jss →
      ∃ a, checksTreesL posAt emb f k ds cs jss = some a
  | k, d :: ds, c :: cs, jss, h => by
    obtain ⟨a, ha⟩ := checksCompL_some (posAt k) d emb c f (jss.headD [])
      fun j hj q hq => h 0 j (by cases jss <;> simp at hj ⊢ <;> exact hj) q (by simpa using hq)
    obtain ⟨b, hb⟩ := checksTreesL_some posAt emb f (k + 1) ds cs jss.tail
      fun i j hj q hq => h (i + 1) j (by cases jss <;> simp at hj ⊢ <;> exact hj)
        q (by rw [← hq]; congr 1; omega)
    unfold checksTreesL
    simp only [ha, hb]
    exact ⟨_, rfl⟩
  | _, [], _, _, _ => ⟨[], by unfold checksTreesL; rfl⟩
  | _, _ :: _, [], _, _ => ⟨[], by unfold checksTreesL; rfl⟩

/-- Every round, both components: every read leaf at which a position stands has an opening. -/
def OpensB : (s : Shape) → WireSL lam K s →
    ((p : OPos s) → Option (Opening lam (OSym s p))) → Leaves → Prop
  | [], _, _, _ => True
  | _ :: s, (w, W), f, rd =>
      OpensT w.posAt0 (fun p => f (.inl p)) 0 (rd.headD ([], [])).1 ∧
      OpensT w.posAtJ (fun p => f (.inl p)) 0 (rd.headD ([], [])).2 ∧
      OpensB s W (fun p => f (.inr p)) rd.tail

theorem forestsBX_some :
    ∀ (s : Shape) (sl : WireSL lam K s) (emb : (p : OPos s) → OSym s p → Body L)
      (rts : RootsOfChain lam s) (f : (p : OPos s) → Option (Opening lam (OSym s p)))
      (rd : Leaves), OpensB s sl f rd → ∃ A, forestsBX s sl emb rts f rd = some A
  | [], _, _, _, _, _, _ => ⟨[], rfl⟩
  | _ :: s, (w, W), emb, (rt, rts), f, rd, ⟨h0, hJ, hW⟩ => by
    obtain ⟨a, ha⟩ := checksTreesL_some w.posAt0 (fun p => emb (.inl p)) (fun p => f (.inl p)) 0
      w.depth0 (rt.1.getD []) (rd.headD ([], [])).1 h0
    obtain ⟨b, hb⟩ := checksTreesL_some w.posAtJ (fun p => emb (.inl p)) (fun p => f (.inl p)) 0
      w.depthJ (rt.2.getD []) (rd.headD ([], [])).2 hJ
    obtain ⟨c, hc⟩ := forestsBX_some s W (fun p => emb (.inr p)) rts (fun p => f (.inr p))
      rd.tail hW
    unfold forestsBX
    simp only [ha, hb, hc]
    exact ⟨_, rfl⟩

theorem checksExtL_some {E : ExtSpec} (wl : WireELess E) (emb : E.Sym → Body L)
    (cms : List (Dig lam)) (g : E.Pos → Option (Opening lam E.Sym)) :
    ∀ rd : List E.Pos, (∀ q ∈ rd, (g q).isSome) → ∃ cs, checksExtL wl emb cms g rd = some cs
  | [], _ => ⟨[], rfl⟩
  | q :: rd, h => by
    obtain ⟨cs, hcs⟩ := checksExtL_some wl emb cms g rd fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    obtain ⟨op, hop⟩ := Option.isSome_iff_exists.1 (h q List.mem_cons_self)
    unfold checksExtL
    simp only [hop, hcs]
    exact ⟨_, rfl⟩

/-- **h3 exists.** `forestsOfX` gives forests when every read own leaf (`OpensB`) and every read
stored position (`hE`) has an opening. -/
theorem forestsOfX_some {Y : Type} {E : ExtSpec} (Q : BatchInteractiveOracleProof Y E)
    (sl : WireSL lam K Q.loc.shape) (wl : WireELess E)
    (embS : (p : OPos Q.loc.shape) → OSym Q.loc.shape p → Body L)
    (embE : E.Sym → Body L) (cms : List (Dig lam)) (π : OneProtocolProof lam Q) (rd : Leaves)
    (rdE : List E.Pos) (rts : RootsOfChain lam Q.loc.shape)
    (hB : OpensB Q.loc.shape sl π.opens rd) (hE : ∀ q ∈ rdE, (π.ext q).isSome) :
    ∃ Fs, forestsOfX Q sl wl embS embE cms π rd rdE rts = some Fs := by
  obtain ⟨A, hA⟩ := forestsBX_some Q.loc.shape sl embS rts π.opens rd hB
  obtain ⟨cs, hcs⟩ := checksExtL_some wl embE cms π.ext rdE hE
  unfold forestsOfX forestExtL
  simp only [hA, hcs, Option.map_some]
  exact ⟨_, rfl⟩

/-! ### Every own check reads one opening -/

/-- A check made from the opening `op` at position `q`. -/
def FromOpen {Pos : Type} {Sym : Pos → Type} (emb : (p : Pos) → Sym p → Body L)
    (f : (p : Pos) → Option (Opening lam (Sym p))) (c : Check lam L) : Prop :=
  ∃ q op, f q = some op ∧ c.path = op.path ∧ c.inp = ⟨emb q op.sym, op.salt⟩

theorem checksCompL_from {r : Round} (posAt : ℕ → Option r.Pos) (depth : ℕ)
    (emb : (p : r.Pos) → r.Sym p → Body L) (rt : Dig lam)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ (js : List ℕ) (cs : List (Check lam L)), checksCompL posAt depth emb rt f js = some cs →
      ∀ c ∈ cs, FromOpen emb f c
  | [], cs, h, c, hc => by
    simp only [checksCompL, Option.some.injEq] at h; subst h; cases hc
  | j :: js, cs, h, c, hc => by
    unfold checksCompL at h
    split at h
    · rename_i q hq
      split at h
      · rename_i op cs' hop hcs'
        simp only [Option.some.injEq] at h; subst h
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨q, op, hop, rfl, rfl⟩
        · exact checksCompL_from posAt depth emb rt f js cs' hcs' c hc
      · cases h
    · exact checksCompL_from posAt depth emb rt f js cs h c hc

theorem checksTreesL_from {r : Round} (posAt : ℕ → ℕ → Option r.Pos)
    (emb : (p : r.Pos) → r.Sym p → Body L)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ (k : ℕ) (ds : List ℕ) (cs : List (Dig lam)) (jss : List (List ℕ)) a,
      checksTreesL posAt emb f k ds cs jss = some a → ∀ z ∈ a, ∀ c ∈ z.2.2, FromOpen emb f c
  | k, d :: ds, c :: cs, jss, a, h, z, hz, x, hx => by
    unfold checksTreesL at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h; subst h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact checksCompL_from (posAt k) d emb c f _ _ ha x hx
      · exact checksTreesL_from posAt emb f (k + 1) ds cs jss.tail b' hb z hz x hx
    · cases h
  | _, [], _, _, a, h, z, hz, _, _ => by
    simp only [checksTreesL, Option.some.injEq] at h; subst h; cases hz
  | _, _ :: _, [], _, a, h, z, hz, _, _ => by
    simp only [checksTreesL, Option.some.injEq] at h; subst h; cases hz

theorem forestsT_from {Pos : Type} {Sym : Pos → Type} (emb : (p : Pos) → Sym p → Body L)
    (f : (p : Pos) → Option (Opening lam (Sym p))) (pr : Bool)
    (l : List (ℕ × Dig lam × List (Check lam L))) (hl : ∀ z ∈ l, ∀ c ∈ z.2.2, FromOpen emb f c) :
    ∀ F ∈ forestsT pr l, ∀ e ∈ F.cs, FromOpen emb f e.2 := by
  intro F hF e he
  unfold forestsT at hF
  obtain ⟨z, hz, hF⟩ := List.mem_flatMap.1 hF
  unfold Forest.split at hF
  split at hF
  · rw [List.mem_singleton.1 hF] at he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact hl z hz c hc
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 hF
    rw [List.mem_singleton.1 he] at *
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he'
    exact hl z hz c hc

/-- **Every own check reads one opening** (the per-tree grouping, paths part): every check of
every forest of `forestsBX` has the path and leaf input of an opening `f q = some op`. With the
carrier's `piBE`, `op.path` is the file row's whole path (`Row.row3`, `x.path.map bytesToDig`),
so `slotsFor_of_checks`'s `hpath` holds with `pb` = that row's byte path. -/
theorem forestsBX_from :
    ∀ (s : Shape) (sl : WireSL lam K s) (emb : (p : OPos s) → OSym s p → Body L)
      (rts : RootsOfChain lam s) (f : (p : OPos s) → Option (Opening lam (OSym s p)))
      (rd : Leaves) (A : List (Forest lam L)), forestsBX s sl emb rts f rd = some A →
      ∀ F ∈ A, ∀ e ∈ F.cs, FromOpen emb f e.2
  | [], _, _, _, _, _, A, h, F, hF, _, _ => by
    simp only [forestsBX, Option.some.injEq] at h; subst h; cases hF
  | _ :: s, (w, W), emb, (rt, rts), f, rd, A, h, F, hF, e, he => by
    unfold forestsBX at h
    split at h
    · rename_i a b c ha hb hc
      simp only [Option.some.injEq] at h; subst h
      have lift : ∀ x : Check lam L, FromOpen (fun p => emb (.inl p)) (fun p => f (.inl p)) x →
          FromOpen emb f x := fun x ⟨q, op, h1, h2, h3⟩ => ⟨.inl q, op, h1, h2, h3⟩
      rcases List.mem_append.1 hF with hF | hF
      · exact lift _ (forestsT_from _ _ _ a
          (checksTreesL_from _ _ _ 0 w.depth0 (rt.1.getD []) _ a ha) F hF e he)
      rcases List.mem_append.1 hF with hF | hF
      · exact lift _ (forestsT_from _ _ _ b
          (checksTreesL_from _ _ _ 0 w.depthJ (rt.2.getD []) _ b hb) F hF e he)
      · obtain ⟨q, op, h1, h2, h3⟩ := forestsBX_from s W (fun p => emb (.inr p)) rts
          (fun p => f (.inr p)) rd.tail c hc F hF e he
        exact ⟨.inr q, op, h1, h2, h3⟩
    · cases h

end

/-! ### The carrier's openings hold the file's whole paths -/

section
open OnBytes.Maker

theorem lookup_mem {β : Type} (x : ℕ) (v : β) :
    ∀ tab : List (ℕ × β), tab.lookup x = some v → (x, v) ∈ tab
  | [], h => by cases h
  | (a, b) :: tab, h => by
    by_cases hx : x = a
    · subst hx
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have hb : (x == a) = false := beq_false_of_ne hx
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (lookup_mem x v tab h)

theorem atTT_path {σ : Type} (sym : List UInt64 → Option σ)
    (tabs : List (ℕ × List (ℕ × _root_.Run.Row3))) (t x : ℕ) (op : Opening 256 σ)
    (h : _root_.Run.atTT sym tabs t x = some op) :
    ∃ tab r, (t, tab) ∈ tabs ∧ r ∈ tab ∧ op.path = r.2.2.2 := by
  unfold _root_.Run.atTT at h
  cases htab : tabs.lookup t with
  | none => simp only [htab] at h; cases h
  | some tab =>
    simp only [htab] at h
    unfold _root_.Run.atT at h
    cases hr : tab.lookup x with
    | none => simp only [hr] at h; cases h
    | some v =>
      obtain ⟨c, s, pt⟩ := v
      simp only [hr] at h
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨tab, (x, c, s, pt), lookup_mem t tab tabs htab, lookup_mem x _ tab hr, rfl⟩

/-- **An own opening of the carrier's proof holds a file row's whole path** (`File.toBPrf`'s
`opensT` over `File.tabs`, `Row.row3`): no pruning on `piBE`'s route. -/
theorem opensT_tabs_path (C : _root_.Run.PQ.CK) (ds : List RDT) (base : ℕ) (D : WholeD) (k : Carrier.File)
    (q : OPos (uLT C ds)) (op : Opening 256 (OSym (uLT C ds) q))
    (h : opensT C ds base (k.tabs D) q = some op) :
    ∃ t ∈ k.trees, ∃ x ∈ t.rows, op.path = x.path.map _root_.Run.bytesToDig := by
  unfold opensT at h
  obtain ⟨tab, r, ht, hr, hp⟩ := atTT_path _ _ _ _ op h
  unfold Carrier.File.tabs at ht
  obtain ⟨t, htk, hteq⟩ := List.mem_map.1 ht
  simp only [Prod.mk.injEq] at hteq
  rw [← hteq.2] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  exact ⟨t, htk, x, hx, hp⟩

end

end FlashVerify.Arm.ForestOwn
