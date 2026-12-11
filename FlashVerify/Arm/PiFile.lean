import FlashVerify.Arm.Stretch
import OnBytes.Maker.TypingTr
import OnBytes.Prover.Print.Whole
import FlashVerify.Arm.AtFull

/-!
# Arm ties, `pi_of_file` (review run 2, hard lemma 1): the typed proof string of the file made from
the witnesses

Route (lane note `docs/lanes/arm-ties.md`, 10 Nov):

1. The witnesses give three chains' rounds as read (`outsOf`, A5a), laid as a `Proof.TailRead` `r`
   (the first chain with its bare sealing round behind).
2. `π := toBPrfW C D … r` (OnBytes/Maker/TypingW.lean): upstream's typing of a whole file at the
   chains as read. **`pi_of_tail`** (this file): from `toBPrfW … r = some π`, the roots and plain
   parts that `whole_line_whole` (A5b) asks: `π.roots = rootsD ros₁ ++ (rootsD ros₂ ++
   (rootsD ros₃ ++ []))` and `plainsSL C (toRDs D.dsᵢ) rosᵢ = some (plsᵢ … π).2`. These are the lines
   of upstream `readL_of`'s `roots`/`plains₁₂₃` fields without the strict reader.
3. The parsed file: `fileOf := carrierOf root π` (OnBytes/Prover/Print/Carrier.lean); upstream
   `toBPrfAt_carrierOf` (Print/Whole.lean) gives `File.toBPrfAt … (carrierOf root π) … = some π` under
   `Printable … π` and the public `RootsFit D`. That is `piBE fileOf = some π` (next piece).
-/

set_option autoImplicit false

namespace FlashVerify.Arm

open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Joined.K
  TypedOracleCompiler.Compile.Batch
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ _root_.Compile.Joined
open OnBytes.Maker OnBytes.Maker.Page

section
variable {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ) (t3 : T3)
  (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)

/-- **`pi_of_tail`: the roots and plain parts of the typed string of three chains as read.** The
first chain as read is `ros₁` and a sealing round with no items; the other two are `ros₂`, `ros₃`. -/
theorem pi_of_tail (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    (ros₁ ros₂ ros₃ : List Fmt.RoundOut) (sO : Fmt.RoundOut)
    (h₁ : r.first.out.rounds.toList = ros₁ ++ [sO]) (hs : sO.vals = [])
    (h₂ : r.shared.out.rounds.toList = ros₂) (h₃ : r.second.out.rounds.toList = ros₃) :
    π.roots = TypedOracleCompiler.Run.PQ.rootsD ros₁ ++
        (TypedOracleCompiler.Run.PQ.rootsD ros₂ ++ (TypedOracleCompiler.Run.PQ.rootsD ros₃ ++ [])) ∧
      TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₁) ros₁ =
        some (pls₁ (wholeDesc C D tF tJ t3 silent run) π).2 ∧
      TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₂) ros₂ =
        some (pls₂ (wholeDesc C D tF tJ t3 silent run) π).2 ∧
      TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₃) ros₃ =
        some (pls₃ (wholeDesc C D tF tJ t3 silent run) π).2 := by
  obtain ⟨pl₁, pl₂, pl₃, e1, e2, e3, hp, -⟩ :=
    toBPrfW_parts C D tF tJ t3 pF pJ p3 tabs silent run ext salt path r π hπ
  have hr := toBPrfW_roots C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r π hπ
  rw [h₁, List.dropLast_concat] at e1
  rw [h₂] at e2
  rw [h₃] at e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr, h₁, h₂, h₃, List.append_nil]
    unfold rootsT TypedOracleCompiler.Run.PQ.rootsD
    rw [List.flatMap_append, List.flatMap_singleton, hs]
    simp [Fmt.rootsOf]
  · rw [pls₁_A _ π _ _ _ hp, ← plainsT_line]
    exact e1
  · rw [pls₂_A _ π _ _ _ hp, ← plainsT_line]
    exact e2
  · rw [pls₃_A _ π _ _ _ hp, ← plainsT_line]
    exact e3

/-! ## The plain parts type: `plainsSL = some` -/

open VerifiableInference.Desc (itemOf) in
/-- Values of the declared kinds type as a plain part. -/
theorem ofGots_some : ∀ (l : List Fmt.Item) (vals : List Fmt.ItemValue),
    vals.map itemOf = l → ∃ p, PlainOf.ofGots l vals = some p
  | [], [], _ => ⟨(), rfl⟩
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | i :: l, v :: vals, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hi, hl⟩ := h
    obtain ⟨p, hp⟩ := ofGots_some l vals hl
    subst hi
    cases v with
    | f x => exact ⟨(x, p), by simp only [itemOf, PlainOf.ofGots, hp, Option.map_some]⟩
    | e x => exact ⟨(x, p), by simp only [itemOf, PlainOf.ofGots, hp, Option.map_some]⟩
    | word x => exact ⟨(x, p), by simp only [itemOf, PlainOf.ofGots, hp, Option.map_some]⟩
    | root x => exact ⟨p, by simp only [itemOf, PlainOf.ofGots, hp]; rfl⟩
    | answer x => exact ⟨(x, p), by simp only [itemOf, PlainOf.ofGots, hp, Option.map_some]⟩

open VerifiableInference.Desc (itemOf) in
/-- **A stretch's plain parts type** where every round's values have the round's item kinds. -/
theorem plainsSL_some (C : CK) : ∀ (ds : List TypedOracleCompiler.Run.PQ.RD) (os : List Fmt.RoundOut),
    List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) ds os →
    ∃ pl, TypedOracleCompiler.Run.PQ.plainsSL C ds os = some pl
  | [], [], _ => ⟨(), rfl⟩
  | d :: ds, o :: os, .cons h hs => by
    obtain ⟨p, hp⟩ := ofGots_some d.items o.vals h
    obtain ⟨r, hr⟩ := plainsSL_some C ds os hs
    exact ⟨(GPlain.mk d.entry.work p o.nonce, r), by
      simp only [TypedOracleCompiler.Run.PQ.plainsSL, hp, hr]⟩

end

section
variable {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ) (t3 : T3)
  (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)

/-- **The typing returns a string** where the first chain has a run value and the three stretches'
plain parts type (`plainsSL`, as `plainsSL_some` gives them). -/
theorem toBPrfW_some (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead) (run₁ : ByteArray)
    (hrun : r.first.out.run = some run₁)
    (h₁ : ∃ pl, TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₁)
      r.first.out.rounds.toList.dropLast = some pl)
    (h₂ : ∃ pl, TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₂) r.shared.out.rounds.toList = some pl)
    (h₃ : ∃ pl, TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₃) r.second.out.rounds.toList = some pl) :
    ∃ π, toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π := by
  obtain ⟨pl₁, e1⟩ := h₁
  obtain ⟨pl₂, e2⟩ := h₂
  obtain ⟨pl₃, e3⟩ := h₃
  rw [← plainsT_line] at e1 e2 e3
  unfold toBPrfW
  rw [hrun, e1, e2, e3]
  exact ⟨_, rfl⟩

end

/-! ## The three chains as read, from the witnesses' rounds -/

/-- One chain as read: its run value and its rounds (the other fields are not read by `toBPrfW`). -/
def chainReadOf (run : Option ByteArray) (ros : List Fmt.RoundOut) : OnBytes.ChainRead where
  out := { pd := ByteArray.empty, run := run, rho0 := ByteArray.empty, rho := ByteArray.empty,
           seen := [], rounds := ros.toArray }
  view := ⟨[], []⟩
  next := 0

/-- **The three chains as read**, made of the witnesses' rounds: the first chain is `ros₁` and its
sealing round `sO`; the binding tree's place `pl`. -/
def tailOf (run₁ : ByteArray) (ros₁ ros₂ ros₃ : List Fmt.RoundOut) (sO : Fmt.RoundOut)
    (pl : OnBytes.Proof.Place) : OnBytes.Proof.TailRead where
  first := chainReadOf (some run₁) (ros₁ ++ [sO])
  place := pl
  key := default
  shared := chainReadOf none ros₂
  second := chainReadOf none ros₃

section
variable {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ) (t3 : T3)
  (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)

open VerifiableInference.Desc (itemOf) in
/-- **`pi_of_file` at the chains as read from the witnesses**: the typing returns a string `π`, whose
roots are the rounds' roots and whose plain parts are the rounds' (the forms `whole_line_whole`
takes), where every round's values have the declared item kinds and the seal has none. -/
theorem pi_of_reads (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (run₁ : ByteArray) (ros₁ ros₂ ros₃ : List Fmt.RoundOut)
    (sO : Fmt.RoundOut) (pl : OnBytes.Proof.Place) (hs : sO.vals = [])
    (k₁ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) (toRDs D.ds₁) ros₁)
    (k₂ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) (toRDs D.ds₂) ros₂)
    (k₃ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) (toRDs D.ds₃) ros₃) :
    ∃ π, toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path
        (tailOf run₁ ros₁ ros₂ ros₃ sO pl) = some π ∧
      π.roots = TypedOracleCompiler.Run.PQ.rootsD ros₁ ++
        (TypedOracleCompiler.Run.PQ.rootsD ros₂ ++ (TypedOracleCompiler.Run.PQ.rootsD ros₃ ++ [])) ∧
      TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₁) ros₁ =
        some (pls₁ (wholeDesc C D tF tJ t3 silent run) π).2 ∧
      TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₂) ros₂ =
        some (pls₂ (wholeDesc C D tF tJ t3 silent run) π).2 ∧
      TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₃) ros₃ =
        some (pls₃ (wholeDesc C D tF tJ t3 silent run) π).2 := by
  have e₁ : (tailOf run₁ ros₁ ros₂ ros₃ sO pl).first.out.rounds.toList = ros₁ ++ [sO] := by
    simp [tailOf, chainReadOf]
  have e₂ : (tailOf run₁ ros₁ ros₂ ros₃ sO pl).shared.out.rounds.toList = ros₂ := by
    simp [tailOf, chainReadOf]
  have e₃ : (tailOf run₁ ros₁ ros₂ ros₃ sO pl).second.out.rounds.toList = ros₃ := by
    simp [tailOf, chainReadOf]
  obtain ⟨π, hπ⟩ := toBPrfW_some C D tF tJ t3 silent run pF pJ p3 tabs ext salt path
    (tailOf run₁ ros₁ ros₂ ros₃ sO pl) run₁ rfl
    (by rw [e₁, List.dropLast_concat]; exact plainsSL_some C _ _ k₁)
    (by rw [e₂]; exact plainsSL_some C _ _ k₂) (by rw [e₃]; exact plainsSL_some C _ _ k₃)
  exact ⟨π, hπ, pi_of_tail C D tF tJ t3 silent run pF pJ p3 tabs ext salt path _ π hπ
    ros₁ ros₂ ros₃ sO e₁ hs e₂ e₃⟩

end

section
variable {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ) (t3 : T3)
  (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)

/-- The typed string's fields that the chains as read do not type: salt, stored openings, binding
tree, and the three silent rounds' plain parts. -/
theorem toBPrfW_fields (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead) (run₁ : ByteArray)
    (hrun : r.first.out.run = some run₁)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (h : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π) :
    π.salt = bytesToBits run₁ ∧ π.ext = ext ∧ π.slot = r.place.place ∧
      π.path = path.map bytesToDig ∧ π.rsalt = rsOf (r.place.places + r.place.place) salt ∧
      (pls₁ (wholeDesc C D tF tJ t3 silent run) π).1 = pF ∧
      (pls₂ (wholeDesc C D tF tJ t3 silent run) π).1 = pJ ∧
      (pls₃ (wholeDesc C D tF tJ t3 silent run) π).1 = p3 := by
  obtain ⟨pl₁, pl₂, pl₃, -, -, -, hp, -⟩ :=
    toBPrfW_parts C D tF tJ t3 pF pJ p3 tabs silent run ext salt path r π h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold toBPrfW at h; rw [hrun] at h; split at h <;> (try cases h) <;> simp_all
  · unfold toBPrfW at h; split at h <;> (try cases h) <;> rfl
  · unfold toBPrfW at h; split at h <;> (try cases h) <;> rfl
  · unfold toBPrfW at h; split at h <;> (try cases h) <;> rfl
  · unfold toBPrfW at h; split at h <;> (try cases h) <;> rfl
  · rw [pls₁_A _ π _ _ _ hp]; rfl
  · rw [pls₂_A _ π _ _ _ hp]; rfl
  · rw [pls₃_A _ π _ _ _ hp]; rfl

end

section
open OnBytes.Prover.Print (Printable SaltFrom op₁ op₂ op₃)
variable (C : CK) (D : WholeD) (tF : FrontMsg (List OnBytes.E))
  (tJ : JoinMsg (List OnBytes.E) ByteArray) (t3 : ByteArray) {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)

/-- **`Printable` of the string typed from the chains as read**, from witness-format facts: the run
values are 32 bytes, the joining round repeats the front's answers, the binding tree's place, depth
and salt fit the shape. Taken as they stand (to be discharged with the opening tables and the root
count): the number of roots, the leaf salts, the stored openings. -/
theorem printable_of_reads (cfg : ByteArray) (s : OnBytes.Params.LinBindingShape)
    (pF : FrontMsg (List OnBytes.E)) (pJ : JoinMsg (List OnBytes.E) ByteArray) (p3 : ByteArray)
    (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (run₁ : ByteArray) (ros₁ ros₂ ros₃ : List Fmt.RoundOut)
    (sO : Fmt.RoundOut) (pl : OnBytes.Proof.Place)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path
      (tailOf run₁ ros₁ ros₂ ros₃ sO pl) = some π)
    (z₁ : run₁.size = 32) (z₂ : pJ.run.size = 32) (z₃ : p3.size = 32)
    (hans : pJ.answers = pF.answers)
    (hslot : pl.place < 2 ^ s.logLeaves) (hpath : path.length = s.logLeaves)
    (hplaces : pl.places = 2 ^ s.logLeaves) (hsalt : salt.size = s.saltBytes)
    (hroots : π.roots.length = OnBytes.Maker.Carrier.treesIn D)
    (own₁ : ∀ q op, op₁ C D tF tJ t3 silent run π q = some op → SaltFrom run₁ op.salt)
    (own₂ : ∀ q op, op₂ C D tF tJ t3 silent run π q = some op → SaltFrom pJ.run op.salt)
    (own₃ : ∀ q op, op₃ C D tF tJ t3 silent run π q = some op → SaltFrom p3 op.salt)
    (hext : ∀ p op, ext p = some op → SaltFrom cfg op.salt ∧ op.sym.1 = p.val) :
    Printable C D tF tJ t3 silent run cfg s π := by
  obtain ⟨e1, e2, e3, e4, e5, f1, f2, f3⟩ := toBPrfW_fields C D tF tJ t3 silent run pF pJ p3 tabs
    ext salt path _ run₁ rfl π hπ
  have hb : bitsToBytes π.salt = run₁ := by rw [e1, bitsToBytes_bytesToBits]
  exact
    { salt := by rw [e1, length_bytesToBits, z₁]
      run2 := by rw [f2]; exact z₂
      run3 := by rw [f3]; exact z₃
      answers := by rw [f1, f2]; exact hans
      roots := hroots
      own₁ := fun q op h => by rw [hb]; exact own₁ q op h
      own₂ := fun q op h => by rw [f2]; exact own₂ q op h
      own₃ := fun q op h => by rw [f3]; exact own₃ q op h
      ext := fun p op h => hext p op (by rw [← e2]; exact h)
      slot := by rw [e3]; exact hslot
      path := by rw [e4, List.length_map]; exact hpath
      rsalt := ⟨salt, hsalt, by rw [e5, e3]; simp [tailOf, hplaces]⟩ }

end

/-! ## The number of roots -/

open VerifiableInference.Desc (itemOf) in
theorem rootsOf_length : ∀ vals : List Fmt.ItemValue,
    (Fmt.rootsOf vals).length = (vals.map itemOf).countP (· == .root)
  | [] => rfl
  | .root _ :: l => by simp [Fmt.rootsOf, itemOf, rootsOf_length l]
  | .f _ :: l => by simp [Fmt.rootsOf, itemOf, rootsOf_length l]
  | .e _ :: l => by simp [Fmt.rootsOf, itemOf, rootsOf_length l]
  | .word _ :: l => by simp [Fmt.rootsOf, itemOf, rootsOf_length l]
  | .answer _ :: l => by simp [Fmt.rootsOf, itemOf, rootsOf_length l]

open VerifiableInference.Desc (itemOf) in
/-- **A stretch sends as many roots as its rounds' trees**, where every round's values have the
declared kinds and each round has as many items "root" as trees (`RootsFit`). -/
theorem rootsD_length : ∀ (ds : List RDT) (ros : List Fmt.RoundOut),
    List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) (toRDs ds) ros →
    (∀ d ∈ ds, d.items.countP (· == .root) = d.trees.length) →
    (TypedOracleCompiler.Run.PQ.rootsD ros).length = (ds.map (·.trees.length)).sum
  | [], [], _, _ => rfl
  | d :: ds, o :: ros, .cons h hs, hf => by
    have ih := rootsD_length ds ros hs fun d' hd' => hf d' (List.mem_cons_of_mem _ hd')
    unfold TypedOracleCompiler.Run.PQ.rootsD at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.length_append, ih, List.map_cons, List.sum_cons,
      List.length_map, rootsOf_length, h]
    congr 1
    exact hf d (List.mem_cons_self ..)

open VerifiableInference.Desc (itemOf) in
/-- **`Printable.roots`** for the chains as read. -/
theorem roots_count (D : WholeD) (hR : OnBytes.Prover.Print.RootsFit D)
    (ros₁ ros₂ ros₃ : List Fmt.RoundOut)
    (k₁ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) (toRDs D.ds₁) ros₁)
    (k₂ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) (toRDs D.ds₂) ros₂)
    (k₃ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) (toRDs D.ds₃) ros₃) :
    (TypedOracleCompiler.Run.PQ.rootsD ros₁ ++ (TypedOracleCompiler.Run.PQ.rootsD ros₂ ++
      (TypedOracleCompiler.Run.PQ.rootsD ros₃ ++ []))).length = OnBytes.Maker.Carrier.treesIn D := by
  have f : ∀ d ∈ D.ds₁ ++ (D.ds₂ ++ D.ds₃), d.items.countP (· == .root) = d.trees.length := hR
  rw [List.append_nil, List.length_append, List.length_append,
    rootsD_length D.ds₁ ros₁ k₁ fun d hd => f d (List.mem_append_left _ hd),
    rootsD_length D.ds₂ ros₂ k₂ fun d hd => f d (List.mem_append_right _ (List.mem_append_left _ hd)),
    rootsD_length D.ds₃ ros₃ k₃ fun d hd => f d (List.mem_append_right _ (List.mem_append_right _ hd))]
  unfold OnBytes.Maker.Carrier.treesIn WholeD.t₁ WholeD.t₂
  omega

/-! ## Leaf salts: the opening tables' rows bear their chain's run value -/

section
open OnBytes.Prover.Print (SaltFrom)

theorem saltFrom_leafSalt' (a b : ByteArray) (h : a.size = 32) : SaltFrom a (leafSalt a b) := by
  have hl : (bytesToBits a).length = 256 := by rw [length_bytesToBits, h]
  unfold SaltFrom leafSalt
  rw [List.take_left' hl, List.drop_left' hl]
  exact ⟨rfl, whole_bytesToBits b⟩

/-- Every row of tree `n`'s table has the typed salt `leafSalt (f n) s` for some salt `s`. -/
def TabSalts (tabs : List (ℕ × List (ℕ × Row3))) (f : ℕ → ByteArray) : Prop :=
  ∀ n tab, tabs.lookup n = some tab → ∀ x v, tab.lookup x = some v → ∃ s, v.2.1 = leafSalt (f n) s

theorem treeAt_lt (C : CK) : ∀ (ds : List RDT) (p : OPos (uLT C ds)),
    treeAt C ds p < (ds.map (·.trees.length)).sum
  | d :: _, .inl p => by
    have := treeIn_lt d.trees p
    simp only [OnBytes.Maker.treeAt, List.map_cons, List.sum_cons]
    omega
  | d :: ds, .inr q => by
    have := treeAt_lt C ds q
    simp only [OnBytes.Maker.treeAt, List.map_cons, List.sum_cons]
    omega

/-- **An opening typed from such tables bears its tree's run value.** -/
theorem opensT_salt (C : CK) (ds : List RDT) (base : ℕ) (tabs : List (ℕ × List (ℕ × Row3)))
    (f : ℕ → ByteArray) (hT : TabSalts tabs f) (p : OPos (uLT C ds))
    (op : Opening 256 (OSym (uLT C ds) p)) (h : opensT C ds base tabs p = some op) :
    ∃ s, op.salt = leafSalt (f (base + treeAt C ds p)) s := by
  unfold opensT atTT at h
  split at h
  · cases h
  · rename_i tab ht
    unfold atT at h
    split at h
    · cases h
    · rename_i c sl pa hx
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨y, -, rfl⟩ := h
      exact hT _ tab ht _ (c, sl, pa) hx
end


/-- The run value of the chain that sent tree `n` (the trees are numbered chain by chain). -/
def runOfTree (D : WholeD) (r₁ r₂ r₃ : ByteArray) (n : ℕ) : ByteArray :=
  if n < D.t₁ then r₁ else if n < D.t₁ + D.t₂ then r₂ else r₃

section
open OnBytes.Prover.Print (SaltFrom op₁ op₂ op₃)
variable (C : CK) (D : WholeD) (tF : FrontMsg (List OnBytes.E))
  (tJ : JoinMsg (List OnBytes.E) ByteArray) (t3 : ByteArray) {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)

/-- **`Printable.own₁₋₃`** for the string typed from tables whose rows bear their tree's chain's
run value (`TabSalts tabs (runOfTree D run₁ pJ.run p3)`), the run values being 32 bytes. -/
theorem own_of_tabs (pF : FrontMsg (List OnBytes.E)) (pJ : JoinMsg (List OnBytes.E) ByteArray)
    (p3 : ByteArray) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead) (run₁ : ByteArray)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    (hT : TabSalts tabs (runOfTree D run₁ pJ.run p3))
    (z₁ : run₁.size = 32) (z₂ : pJ.run.size = 32) (z₃ : p3.size = 32) :
    (∀ q op, op₁ C D tF tJ t3 silent run π q = some op → SaltFrom run₁ op.salt) ∧
    (∀ q op, op₂ C D tF tJ t3 silent run π q = some op → SaltFrom pJ.run op.salt) ∧
    (∀ q op, op₃ C D tF tJ t3 silent run π q = some op → SaltFrom p3 op.salt) := by
  obtain ⟨pl₁, pl₂, pl₃, -, -, -, -, hpo⟩ :=
    toBPrfW_parts C D tF tJ t3 pF pJ p3 tabs silent run ext salt path r π hπ
  refine ⟨fun q op h => ?_, fun q op h => ?_, fun q op h => ?_⟩
  · have h' : opensT C D.ds₁ 0 tabs q = some op := by
      unfold OnBytes.Prover.Print.op₁ at h
      rw [hpo, OnBytes.Maker.opensA, TypedOracleCompiler.Joined.opensL_app] at h; exact h
    obtain ⟨s, hs⟩ := opensT_salt C D.ds₁ 0 tabs _ hT q op h'
    have hl := treeAt_lt C D.ds₁ q
    have : runOfTree D run₁ pJ.run p3 (0 + OnBytes.Maker.treeAt C D.ds₁ q) = run₁ := by
      unfold runOfTree WholeD.t₁; rw [if_pos (by omega)]
    rw [hs, this]; exact saltFrom_leafSalt' _ _ z₁
  · have h' : opensT C D.ds₂ D.t₁ tabs q = some op := by
      unfold OnBytes.Prover.Print.op₂ at h
      rw [hpo, OnBytes.Maker.opensA, TypedOracleCompiler.Joined.opensR_app, TypedOracleCompiler.Joined.opensL_app] at h; exact h
    obtain ⟨s, hs⟩ := opensT_salt C D.ds₂ D.t₁ tabs _ hT q op h'
    have hl := treeAt_lt C D.ds₂ q
    have : runOfTree D run₁ pJ.run p3 (D.t₁ + OnBytes.Maker.treeAt C D.ds₂ q) = pJ.run := by
      have e2 : D.t₂ = (D.ds₂.map (·.trees.length)).sum := rfl
      unfold runOfTree
      rw [if_neg (by omega), if_pos (by omega)]
    rw [hs, this]; exact saltFrom_leafSalt' _ _ z₂
  · have h' : opensT C D.ds₃ (D.t₁ + D.t₂) tabs q = some op := by
      unfold OnBytes.Prover.Print.op₃ at h
      rw [hpo, OnBytes.Maker.opensA, TypedOracleCompiler.Joined.opensR_app, TypedOracleCompiler.Joined.opensR_app] at h; exact h
    obtain ⟨s, hs⟩ := opensT_salt C D.ds₃ (D.t₁ + D.t₂) tabs _ hT q op h'
    have : runOfTree D run₁ pJ.run p3 (D.t₁ + D.t₂ + OnBytes.Maker.treeAt C D.ds₃ q) = p3 := by
      unfold runOfTree; rw [if_neg (by omega), if_neg (by omega)]
    rw [hs, this]; exact saltFrom_leafSalt' _ _ z₃
end


/-! ## The opening tables from the witness leaves -/

theorem mem_of_lookup' {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (k', v') :: l, k, v, h => by
    by_cases hk : k = k'
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have : (k == k') = false := by simpa using hk
      rw [List.lookup_cons, this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup' l k v h)

/-- One opened leaf as a table row: its place, its column, its typed salt behind the run value
`run` of its tree's chain, its path. -/
def rowOfLeaf (run : ByteArray) (l : FlashVerify.Contract.OpenedLeaf) : ℕ × Row3 :=
  (l.pos, l.column, leafSalt run l.salt, l.path.map bytesToDig)

/-- **The opening tables from the witness leaves**, tree by tree (the tree's number over the file,
its leaves); each row's salt is behind the run value `f n` of tree `n`'s chain. -/
def tabsOf (f : ℕ → ByteArray) (trees : List (ℕ × List FlashVerify.Contract.OpenedLeaf)) :
    List (ℕ × List (ℕ × Row3)) :=
  trees.map fun t => (t.1, t.2.map (rowOfLeaf (f t.1)))

/-- **The tables made from the leaves bear their chains' run values**, by construction. -/
theorem tabSalts_tabsOf (f : ℕ → ByteArray) (trees : List (ℕ × List FlashVerify.Contract.OpenedLeaf)) :
    TabSalts (tabsOf f trees) f := by
  intro n tab hn x v hv
  obtain ⟨t, -, ht⟩ := List.mem_map.1 (mem_of_lookup' _ n tab hn)
  simp only [Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  obtain ⟨l, -, hl⟩ := List.mem_map.1 (mem_of_lookup' _ x v hv)
  have hv2 : v = (rowOfLeaf (f t.1) l).2 := by rw [hl]
  exact ⟨l.salt, by rw [hv2]; rfl⟩


/-- **The stored table's openings from the witness leaves**, as the carrier typing lays them
(`File.toBPrf`'s `ext`): at a position, the row at that place, its salt behind the configuration
digest `cfg`, the symbol (place, column). -/
def extOf (a : ℕ) (cfg : ByteArray) (st : List FlashVerify.Contract.OpenedLeaf) :
    (oneExternalString (2 ^ a) SgX).Pos → Option (Opening 256 SgX) :=
  fun p => atT (fun c => some (p.val, c)) (st.map (rowOfLeaf cfg)) p.val

/-- **`Printable.ext`** for the stored openings made from the leaves, `cfg` being 32 bytes. -/
theorem ext_of_leaves (a : ℕ) (cfg : ByteArray) (st : List FlashVerify.Contract.OpenedLeaf)
    (hcfg : cfg.size = 32) :
    ∀ p op, extOf a cfg st p = some op →
      OnBytes.Prover.Print.SaltFrom cfg op.salt ∧ op.sym.1 = p.val := by
  intro p op h
  unfold extOf atT at h
  split at h
  · cases h
  · rename_i c sl pa hx
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨l, -, hl⟩ := List.mem_map.1 (mem_of_lookup' _ _ _ hx)
    have hv : ((c, sl, pa) : Row3) = (rowOfLeaf cfg l).2 := by rw [hl]
    refine ⟨?_, rfl⟩
    have : sl = leafSalt cfg l.salt := congrArg (fun r : Row3 => r.2.1) hv
    rw [this]
    exact saltFrom_leafSalt' _ _ hcfg


section
open OnBytes.Prover.Print (Printable RootsFit)
open VerifiableInference.Desc (itemOf)
variable (C : CK) (D : WholeD) (tF : FrontMsg (List OnBytes.E))
  (tJ : JoinMsg (List OnBytes.E) ByteArray) (t3 : ByteArray) {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)

/-- **`pi_of_file`.** The typed proof string made from the witnesses: the three chains' rounds as
read (`tailOf`), the opening tables from the leaves (`tabsOf`, salts behind each tree's chain's run
value), the stored openings from the stored leaves (`extOf`), the binding tree's place, salt and
path. Where every round's values have the declared item kinds, the seal has none, the run values
and `cfg` are 32 bytes, the joining round repeats the front's answers, and the binding tree fits
`s`: the typing returns `π`; its roots and plain parts are the rounds' (as `whole_line_whole` takes
them); and `π` is `Printable`, so the printed file reads back as `π` (`piBE_fileOf`). -/
theorem pi_of_file (hR : RootsFit D) (cfg : ByteArray) (s : OnBytes.Params.LinBindingShape)
    (pF : FrontMsg (List OnBytes.E)) (pJ : JoinMsg (List OnBytes.E) ByteArray) (p3 : ByteArray)
    (trees : List (ℕ × List FlashVerify.Contract.OpenedLeaf))
    (stored : List FlashVerify.Contract.OpenedLeaf) (salt : ByteArray) (path : List ByteArray)
    (run₁ : ByteArray) (ros₁ ros₂ ros₃ : List Fmt.RoundOut) (sO : Fmt.RoundOut)
    (pl : OnBytes.Proof.Place) (hs : sO.vals = [])
    (k₁ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) (toRDs D.ds₁) ros₁)
    (k₂ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) (toRDs D.ds₂) ros₂)
    (k₃ : List.Forall₂ (fun (d : TypedOracleCompiler.Run.PQ.RD) (o : Fmt.RoundOut) =>
      o.vals.map itemOf = d.items) (toRDs D.ds₃) ros₃)
    (z₁ : run₁.size = 32) (z₂ : pJ.run.size = 32) (z₃ : p3.size = 32) (zc : cfg.size = 32)
    (hans : pJ.answers = pF.answers)
    (hslot : pl.place < 2 ^ s.logLeaves) (hpath : path.length = s.logLeaves)
    (hplaces : pl.places = 2 ^ s.logLeaves) (hsalt : salt.size = s.saltBytes) :
    ∃ π, toBPrfW C D tF tJ t3 silent run pF pJ p3 (tabsOf (runOfTree D run₁ pJ.run p3) trees)
        (extOf D.a cfg stored) salt path (tailOf run₁ ros₁ ros₂ ros₃ sO pl) = some π ∧
      π.roots = TypedOracleCompiler.Run.PQ.rootsD ros₁ ++
        (TypedOracleCompiler.Run.PQ.rootsD ros₂ ++ (TypedOracleCompiler.Run.PQ.rootsD ros₃ ++ [])) ∧
      TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₁) ros₁ =
        some (pls₁ (wholeDesc C D tF tJ t3 silent run) π).2 ∧
      TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₂) ros₂ =
        some (pls₂ (wholeDesc C D tF tJ t3 silent run) π).2 ∧
      TypedOracleCompiler.Run.PQ.plainsSL C (toRDs D.ds₃) ros₃ =
        some (pls₃ (wholeDesc C D tF tJ t3 silent run) π).2 ∧
      Printable C D tF tJ t3 silent run cfg s π := by
  obtain ⟨π, hπ, hr, e1, e2, e3⟩ := pi_of_reads C D tF tJ t3 silent run pF pJ p3
    (tabsOf (runOfTree D run₁ pJ.run p3) trees) (extOf D.a cfg stored) salt path run₁
    ros₁ ros₂ ros₃ sO pl hs k₁ k₂ k₃
  obtain ⟨o₁, o₂, o₃⟩ := own_of_tabs C D tF tJ t3 silent run pF pJ p3 _ _ salt path _ run₁ π hπ
    (tabSalts_tabsOf _ trees) z₁ z₂ z₃
  refine ⟨π, hπ, hr, e1, e2, e3, ?_⟩
  exact printable_of_reads C D tF tJ t3 silent run cfg s pF pJ p3 _ _ salt path run₁ ros₁ ros₂ ros₃
    sO pl π hπ z₁ z₂ z₃ hans hslot hpath hplaces hsalt
    (by rw [hr]; exact roots_count D hR ros₁ ros₂ ros₃ k₁ k₂ k₃) o₁ o₂ o₃
    (ext_of_leaves D.a cfg stored zc)

end

end FlashVerify.Arm

/-! ## The parsed proof file: `piBE (fileOf …) = some π` -/

namespace LPFD.Full
open VerifiableInference VerifiableInference.OnPublicFiles VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open PV.EntryFive
open OnBytes.Prover.Print (carrierOf Printable RootsFit toBPrfAt_carrierOf)
open TypedOracleCompiler.Joined (pls₁ pls₂ pls₃)

section Pi
variable (G : FilesParameters XF RecFull) (DK DP : WholeD)
  (runK : RecFull → _root_.Fmt.View → _root_.Fmt.View → _root_.Fmt.View → Bool)
  (runP : XF × RecFull → _root_.Fmt.View → _root_.Fmt.View → _root_.Fmt.View → Bool)
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → _root_.Fmt.View → Bool)

/-- **`pi_of_file` (2): the parsed proof file printed from a typed string reads back as it.** The
file `⟨carrierOf root π, cfg, π's three silent plain parts⟩` (upstream's printing,
OnBytes/Prover/Print/Carrier.lean) is laid by the executable's `piBE` as `π` itself, where `π` is
`Printable` (salt and run values 32 bytes, the joining round repeats the front's answers, as many
roots as trees, leaf salts behind their chain's run value, the binding tree's fields fit `sB`) and
the data's rounds have as many root items as trees (`RootsFit`, public). -/
theorem piBE_fileOf (root cfg : ByteArray)
    (π : OneProtocolProof 256 (wholeDesc (ckP _root_.Fmt.Fld.two) (DP.at frS.P.T.a)
      (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP runP).batch)
    (hR : RootsFit (DP.at frS.P.T.a))
    (P : Printable (ckP _root_.Fmt.Fld.two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
      ByteArray.empty silP runP cfg (sBG G) π) :
    piBE DK DP runK runP G.rec₀ G.z₀.2 (sBG G) G.early ds xs dec
      ⟨carrierOf (ckP _root_.Fmt.Fld.two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
          ByteArray.empty silP runP root π, cfg,
        (pls₁ (wholeDesc (ckP _root_.Fmt.Fld.two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
          ByteArray.empty silP runP) π).1,
        (pls₂ (wholeDesc (ckP _root_.Fmt.Fld.two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
          ByteArray.empty silP runP) π).1,
        (pls₃ (wholeDesc (ckP _root_.Fmt.Fld.two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
          ByteArray.empty silP runP) π).1⟩ = some π :=
  toBPrfAt_carrierOf (ckP _root_.Fmt.Fld.two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
    ByteArray.empty silP runP cfg root (sBG G) π hR P

end Pi

end LPFD.Full
