import FlashVerify.Arm.PiFile
import OnBytes.TypedOracleCompiler.Joined.K.Request

/-!
# Arm ties: h5 (`reqPart`) of `armBAt_of_six`

`reqPart depthReq π ph` is the request (binding) tree check: once the chain has joined
(`ph.slotVal = some c`), the leaf `rleaf (c ++ π.rsalt)` climbs along `π.path` from `π.slot` to
`π.rtreq`. Upstream's `climb_of_rootOf` (Joined/K/Request.lean) gives that climb from the byte-level
root `rootOf cfg (bindLeaf d place cfg closing salt) place path`, under the family laws `NodeCoded`
and `LeafCoded`.

`reqPart_of_climb`: generic, from the proof's four request fields as bytes.
`reqPart_of_file`: at the proof typed from the witnesses (`toBPrfW`), whose request fields are the
binding tree's place, root, path and salt (`toBPrfW_fields`, `toBPrfW_rtreq`).

Premises left (kinds): `hroot` the root is the climb from the seal's leaf (a: the arm step computes
the binding root); `hseal` the joined slot value is the first chain's seal (b: chain replay, h1's
phase); `hN`/`hL` the family's two request-tree laws (c: upstream `nodeCoded_proof`/`leafCoded_proof`
pattern, at `famFQ`); sizes and `place < 2^d`, `path.length = d` (a: witness-format refusals,
"binding tree fits sB").

`strictBBX_of`, `strictBBX_of_file` (h2 split): salt length and slot from the file; left: roots
count (`roots_count` + public `RootsFit`), `strictSBX` (strict openings), `strictExtL` (strict
stored openings), and the chain has joined (`ph.slotVal.isSome`, b: chain replay).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Arm
open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Joined
open TypedOracleCompiler.Joined.K
open _root_.Run (bytesToDig)
open _root_.Iop (Dig ExtSpec BatchInteractiveOracleProof)
open OnBytes.TieK (rootOf)

/-- **h5, generic**: the request check holds when the proof's request fields are the bytes of a
binding tree whose root is the climb from the leaf holding the seal, and the joined slot value is
that seal. -/
theorem reqPart_of_climb {I X : Type} {K : ℕ} {L : BatchProtocolWithLeafBody I X}
    {Y : Type} {E : ExtSpec} {Q : BatchInteractiveOracleProof Y E}
    (g : Fam (typedOracleFamily 256 K L)) {cfg closing salt root : ByteArray}
    {path : List ByteArray} {d n place : ℕ} {rs : ℕ → ByteArray → Bits}
    (hN : NodeCoded g cfg) (hL : LeafCoded g d cfg n rs)
    (π : OneProtocolProof 256 Q) (ph : Phase 256)
    (hrt : π.rtreq = bytesToDig root) (hsl : π.slot = place)
    (hpa : π.path = path.map bytesToDig) (hrs : π.rsalt = rs place salt)
    (hcl : closing.size = 32) (hs : salt.size = n) (hp : ∀ s ∈ path, s.size = 32)
    (hlt : place < 2 ^ d) (hlen : path.length = d)
    (hroot : root = rootOf cfg (Fmt.bindLeaf d place cfg closing salt) place path)
    (hseal : ∀ c, ph.slotVal = some c → c = bytesToDig closing) :
    (reqPart (K := K) (L := L) d π ph).det g = true := by
  unfold reqPart
  cases hv : ph.slotVal with
  | none => rfl
  | some c =>
    simp only
    rw [hseal c hv, hrt, hsl, hpa, hrs]
    exact det_reqCheck g (by rw [List.length_map]; exact hlen) hlt
      (climb_of_rootOf hN hL hcl hs hp hlt hroot)

/-- **h2 split**: `strictBBX` from its two strict-opening parts (`strictSBX`, `strictExtL`) and
the file-level conjuncts: salt length, roots count, slot below `2 ^ depthReq`, and the chain has
joined (so the empty-path/rsalt tests pass). -/
theorem strictBBX_of {lam K : ℕ} (sMT sFS : ℕ)
    {Y : Type} {E : ExtSpec} (Q : BatchInteractiveOracleProof Y E)
    (sl : WireSL lam K Q.loc.shape) (wl : WireELess E) (depthReq : ℕ) (π : OneProtocolProof lam Q)
    (own : Leaves) (listed : List E.Pos) (rd : Leaves) (rdE : List E.Pos)
    (rts : RootsOfChain lam Q.loc.shape) (ph : Phase lam)
    (hsalt : π.salt.length = sFS) (hroots : π.roots.length ≤ RootsOfChain.count Q.loc.shape rts)
    (hS : strictSBX sMT Q.loc.shape sl rts π.opens own rd = true)
    (hE : (haveI := wl.dec; strictExtL sMT (fun p => rdE.contains p) π.ext listed) = true)
    (hslot : π.slot < 2 ^ depthReq) (hph : ph.slotVal.isSome = true) :
    strictBBX sMT sFS Q sl wl depthReq π own listed rd rdE rts ph = true := by
  unfold strictBBX
  simp only [Bool.and_eq_true, decide_eq_true_eq, hph, Bool.true_or, and_true]
  exact ⟨⟨⟨⟨hsalt, hroots⟩, hS⟩, hE⟩, hslot⟩

section
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-! ## h2's strict openings, split into three per-opening laws

`strictSBX` asks, at every listed leaf `j < 2 ^ depth` of every tree that has an opening `op`:
the tree has a root (`rt[k]?.isSome`), `j` is a read leaf, and `op.salt.length = sMT`. The salt
law is global (`OpenSalts`), the other two are per round (`SBXRR`). -/

/-- Every opening of the string has a salt of `sMT` bits. -/
def OpenSalts {lam : ℕ} {s : Shape} (sMT : ℕ) (f : (p : OPos s) → Option (Opening lam (OSym s p))) :
    Prop :=
  ∀ p op, f p = some op → op.salt.length = sMT

/-- One component: at a listed leaf below `2 ^ depth` with an opening, the tree has a root and the
leaf is read. -/
def TreesRR {lam : ℕ} {r : Round} (posAt : ℕ → ℕ → Option r.Pos) (depth : List ℕ)
    (rt : List (Dig lam)) (f : (p : r.Pos) → Option (Opening lam (r.Sym p)))
    (rdss jss : List (List ℕ)) : Prop :=
  ∀ k, k < depth.length → ∀ j ∈ jss.getD k [], j < 2 ^ depth.getD k 0 → ∀ p, posAt k j = some p →
    f p ≠ none → (rt[k]?).isSome = true ∧ j ∈ rdss.getD k []

/-- Both components of every round. -/
def SBXRR {lam K : ℕ} :
    (s : Shape) → WireSL lam K s → RootsOfChain lam s →
    ((p : OPos s) → Option (Opening lam (OSym s p))) → Leaves → Leaves → Prop
  | [], _, _, _, _, _ => True
  | _ :: s, (w, W), (rt, rts), f, own, rd =>
      TreesRR w.posAt0 w.depth0 (rt.1.getD []) (fun p => f (.inl p))
        (rd.headD ([], [])).1 (own.headD ([], [])).1 ∧
      TreesRR w.posAtJ w.depthJ (rt.2.getD []) (fun p => f (.inl p))
        (rd.headD ([], [])).2 (own.headD ([], [])).2 ∧
      SBXRR s W rts (fun p => f (.inr p)) own.tail rd.tail

theorem strictTreesL_of_rr {lam : ℕ} (sMT : ℕ) {r : Round} (posAt : ℕ → ℕ → Option r.Pos)
    (depth : List ℕ) (rt : List (Dig lam)) (f : (p : r.Pos) → Option (Opening lam (r.Sym p)))
    (rdss jss : List (List ℕ)) (hs : ∀ p op, f p = some op → op.salt.length = sMT)
    (h : TreesRR posAt depth rt f rdss jss) :
    strictTreesL sMT posAt depth rt f rdss jss = true := by
  unfold strictTreesL
  rw [List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.1 hk
  unfold strictCompL
  rw [List.all_eq_true]
  intro j hj
  by_cases hlt : j < 2 ^ depth.getD k 0
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_or]
    split
    · rfl
    · rename_i p hp
      split
      · rfl
      · rename_i op hf
        obtain ⟨hr, hrd⟩ := h k hk' j hj hlt p hp (by rw [hf]; exact Option.some_ne_none _)
        have hc : (rdss.getD k []).contains j = true := by simpa using hrd
        simp only [hr, hc, hs p op hf, decide_true, Bool.and_self]
  · simp only [hlt, decide_false, Bool.not_false, Bool.true_or]

/-- **`strictSBX` from the salt law and the roots-and-reads law.** -/
theorem strictSBX_of_rr {lam K : ℕ} (sMT : ℕ) :
    ∀ (s : Shape) (sl : WireSL lam K s) (rts : RootsOfChain lam s)
      (f : (p : OPos s) → Option (Opening lam (OSym s p))) (own rd : Leaves),
      OpenSalts sMT f → SBXRR s sl rts f own rd → strictSBX sMT s sl rts f own rd = true
  | [], _, _, _, _, _, _, _ => rfl
  | _ :: s, (w, W), (rt, rts), f, own, rd, hs, ⟨h0, hJ, hr⟩ => by
    unfold strictSBX
    rw [strictTreesL_of_rr sMT _ _ _ _ _ _ (fun p op h => hs (.inl p) op h) h0,
      strictTreesL_of_rr sMT _ _ _ _ _ _ (fun p op h => hs (.inl p) op h) hJ,
      strictSBX_of_rr sMT s W rts (fun p => f (.inr p)) own.tail rd.tail
        (fun p op h => hs (.inr p) op h) hr]
    rfl

/-- **`strictExtL` from the salt law of the stored openings and their reads.** -/
theorem strictExtL_of {lam : ℕ} (sMT : ℕ) {E : ExtSpec} (isRead : E.Pos → Bool)
    (g : E.Pos → Option (Opening lam E.Sym)) (listed : List E.Pos)
    (hs : ∀ p op, g p = some op → op.salt.length = sMT)
    (hr : ∀ p ∈ listed, g p ≠ none → isRead p = true) :
    strictExtL sMT isRead g listed = true := by
  unfold strictExtL
  rw [List.all_eq_true]
  intro p hp
  cases hg : g p with
  | none => rfl
  | some op =>
    simp only [hr p hp (by rw [hg]; exact Option.some_ne_none _), hs p op hg, decide_true,
      Bool.and_self]

/-! ## `SBXRR` split: roots (per round) and reads (`own` ⊆ `rd`, leaf by leaf) -/

/-- One component: at a listed leaf below `2 ^ depth` with an opening, the tree has a root. -/
def TreesRoots {lam : ℕ} {r : Round} (posAt : ℕ → ℕ → Option r.Pos) (depth : List ℕ)
    (rt : List (Dig lam)) (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) (jss : List (List ℕ)) :
    Prop :=
  ∀ k, k < depth.length → ∀ j ∈ jss.getD k [], j < 2 ^ depth.getD k 0 → ∀ p, posAt k j = some p →
    f p ≠ none → (rt[k]?).isSome = true

/-- The roots part of `SBXRR`, both components of every round. -/
def SBXRoots {lam K : ℕ} :
    (s : Shape) → WireSL lam K s → RootsOfChain lam s →
    ((p : OPos s) → Option (Opening lam (OSym s p))) → Leaves → Prop
  | [], _, _, _, _ => True
  | _ :: s, (w, W), (rt, rts), f, own =>
      TreesRoots w.posAt0 w.depth0 (rt.1.getD []) (fun p => f (.inl p)) (own.headD ([], [])).1 ∧
      TreesRoots w.posAtJ w.depthJ (rt.2.getD []) (fun p => f (.inl p)) (own.headD ([], [])).2 ∧
      SBXRoots s W rts (fun p => f (.inr p)) own.tail

/-- One round's lists: every listed leaf of a tree is a read leaf of it. -/
def PairSub (a b : List (List ℕ) × List (List ℕ)) : Prop :=
  ∀ k j, (j ∈ a.1.getD k [] → j ∈ b.1.getD k []) ∧ (j ∈ a.2.getD k [] → j ∈ b.2.getD k [])

/-- **`SBXRR` from the roots law and `own` ⊆ `rd`, round by round.** -/
theorem sbxrr_of {lam K : ℕ} :
    ∀ (s : Shape) (sl : WireSL lam K s) (rts : RootsOfChain lam s)
      (f : (p : OPos s) → Option (Opening lam (OSym s p))) (own rd : Leaves),
      SBXRoots s sl rts f own → List.Forall₂ PairSub own rd → SBXRR s sl rts f own rd
  | [], _, _, _, _, _, _, _ => trivial
  | _ :: s, (w, W), (rt, rts), f, own, rd, ⟨h0, hJ, hr⟩, hsub => by
    have hhead : PairSub (own.headD ([], [])) (rd.headD ([], [])) := by
      cases hsub with
      | nil => intro k j; exact ⟨id, id⟩
      | cons h _ => exact h
    have htail : List.Forall₂ PairSub own.tail rd.tail := by
      cases hsub with
      | nil => exact List.Forall₂.nil
      | cons _ h => exact h
    refine ⟨fun k hk j hj hlt p hp hf => ⟨h0 k hk j hj hlt p hp hf, (hhead k j).1 hj⟩,
      fun k hk j hj hlt p hp hf => ⟨hJ k hk j hj hlt p hp hf, (hhead k j).2 hj⟩,
      sbxrr_of s W rts (fun p => f (.inr p)) own.tail rd.tail hr htail⟩

/-! ## The roots law from h1's chain replay -/

/-- Every root list the chain took has its component's number of trees. -/
def RtsFit {lam K : ℕ} : (s : Shape) → WireSL lam K s → RootsOfChain lam s → Prop
  | [], _, _ => True
  | _ :: s, (w, W), (rt, rts) =>
      (∀ l, rt.1 = some l → l.length = w.depth0.length) ∧
      (∀ l, rt.2 = some l → l.length = w.depthJ.length) ∧ RtsFit s W rts

/-- Where a component lists a leaf, the chain took that component's roots. -/
def RootsSent {lam : ℕ} : (s : Shape) → RootsOfChain lam s → Leaves → Prop
  | [], _, _ => True
  | _ :: s, (rt, rts), own =>
      ((∃ k j, j ∈ (own.headD ([], [])).1.getD k []) → rt.1.isSome = true) ∧
      ((∃ k j, j ∈ (own.headD ([], [])).2.getD k []) → rt.2.isSome = true) ∧
      RootsSent s rts own.tail

theorem treesRoots_of {lam : ℕ} {r : Round} (posAt : ℕ → ℕ → Option r.Pos) (depth : List ℕ)
    (rt : Option (List (Dig lam))) (f : (p : r.Pos) → Option (Opening lam (r.Sym p)))
    (jss : List (List ℕ)) (hl : ∀ l, rt = some l → l.length = depth.length)
    (hs : (∃ k j, j ∈ jss.getD k []) → rt.isSome = true) :
    TreesRoots posAt depth (rt.getD []) f jss := by
  intro k hk j hj _ _ _ _
  obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.1 (hs ⟨k, j, hj⟩)
  rw [hl', Option.getD_some, List.getElem?_eq_getElem (by rw [hl l hl']; exact hk)]
  rfl

/-- **The roots law from `RtsFit` (h1) and `RootsSent`.** -/
theorem sbxRoots_of {lam K : ℕ} :
    ∀ (s : Shape) (sl : WireSL lam K s) (rts : RootsOfChain lam s)
      (f : (p : OPos s) → Option (Opening lam (OSym s p))) (own : Leaves),
      RtsFit s sl rts → RootsSent s rts own → SBXRoots s sl rts f own
  | [], _, _, _, _, _, _ => trivial
  | _ :: s, (w, W), (rt, rts), f, own, ⟨h0, hJ, hr⟩, ⟨s0, sJ, sr⟩ =>
    ⟨treesRoots_of _ _ _ _ _ h0 s0, treesRoots_of _ _ _ _ _ hJ sJ,
      sbxRoots_of s W rts (fun p => f (.inr p)) own.tail hr sr⟩

theorem det_bindX {S : Rom.OSpec} {α β : Type} (g : Rom.Fam S) (c : Rom.OComp S α)
    (k : α → Rom.OComp S β) : (c >>= k).det g = (k (c.det g)).det g :=
  Rom.OComp.det_bind g c k

theorem det_pureX {S : Rom.OSpec} {α : Type} (g : Rom.Fam S) (a : α) :
    (pure a : Rom.OComp S α).det g = a := rfl

theorem takeRt_length {lam : ℕ} {n : ℕ} {rts rt rts' : List (Dig lam)}
    (h : takeRt n rts = some (rt, rts')) : rt.length = n := by
  unfold takeRt at h
  split_ifs at h with hc
  cases h
  rw [List.length_take]
  omega

/-- **h1 gives `RtsFit`**: the chain replay takes each component's roots as one list of that
component's number of trees (`takeRt`). -/
theorem rtsFit_of_chainBX {I X : Type} {L : BatchProtocolWithLeafBody I X} {lam K : ℕ}
    (g : Rom.Fam (typedOracleFamily lam K L)) (t : Tag) (cms : List (Dig lam)) (x : Option X)
    (salt : Bits) (rtreq : Dig lam) :
    ∀ (s : Shape) (A : RoundSplits s) (W : WireSL lam K s)
      (embP : PlainPart s A → PlainPart (shapeOf L t) (annOf L t)) (i : ℕ) (ph : Phase lam)
      (rts : List (Dig lam)) (pls : Plains s) (ρ : Rho s) (rs : RootsOfChain lam s)
      (ph' : Phase lam),
      (chainBX t cms x salt rtreq s A W embP i ph rts pls).det g = some (ρ, rs, ph') →
      RtsFit s W rs
  | [], _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ :: s, (a, A), (w, W), embP, i, ph, rts, (pl, pls), ρ, rs, ph', h => by
    unfold chainBX at h
    split at h
    · split at h
      · rename_i rt rts₂ htk
        simp only [det_bindX, det_pureX] at h
        obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 h
        have e := congrArg (fun q => q.2.1) hz'
        simp only at e
        subst e
        exact ⟨(fun l hl => by cases hl), (fun l hl => by cases hl; exact takeRt_length htk),
          rtsFit_of_chainBX g t cms x salt rtreq s A W _ _ _ _ pls z.1 z.2.1 z.2.2 (by rw [hz])⟩
      · exact absurd (h.symm.trans (det_pureX g none)) (by simp)
    · split at h
      · rename_i rt rts₂ htk
        simp only [det_bindX, det_pureX] at h
        obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 h
        have e := congrArg (fun q => q.2.1) hz'
        simp only at e
        subst e
        exact ⟨(fun l hl => by cases hl; exact takeRt_length htk), (fun l hl => by cases hl),
          rtsFit_of_chainBX g t cms x salt rtreq s A W _ _ _ _ pls z.1 z.2.1 z.2.2 (by rw [hz])⟩
      · exact absurd (h.symm.trans (det_pureX g none)) (by simp)
    · split at h
      · rename_i rtj rts₁ htj
        split at h
        · rename_i rt0 rts₂ ht0
          simp only [det_bindX, det_pureX] at h
          obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 h
          have e := congrArg (fun q => q.2.1) hz'
          simp only at e
          subst e
          exact ⟨(fun l hl => by cases hl; exact takeRt_length ht0),
            (fun l hl => by cases hl; exact takeRt_length htj),
            rtsFit_of_chainBX g t cms x salt rtreq s A W _ _ _ _ pls z.1 z.2.1 z.2.2 (by rw [hz])⟩
        · exact absurd (h.symm.trans (det_pureX g none)) (by simp)
      · exact absurd (h.symm.trans (det_pureX g none)) (by simp)
    · exact absurd (h.symm.trans (det_pureX g none)) (by simp)

/-- **`SBXRR` from h1, `RootsSent` and `own` ⊆ `rd`** (`own_sub_rd` gives the last at the carrier's
lists). -/
theorem sbxrr_of_chain {I X : Type} {L : BatchProtocolWithLeafBody I X} {lam K : ℕ}
    (g : Rom.Fam (typedOracleFamily lam K L)) (t : Tag) (cms : List (Dig lam)) (x : Option X)
    (salt : Bits) (rtreq : Dig lam) (s : Shape) (A : RoundSplits s) (W : WireSL lam K s)
    (embP : PlainPart s A → PlainPart (shapeOf L t) (annOf L t)) (i : ℕ) (ph : Phase lam)
    (rts : List (Dig lam)) (pls : Plains s) (ρ : Rho s) (rs : RootsOfChain lam s) (ph' : Phase lam)
    (h1 : (chainBX t cms x salt rtreq s A W embP i ph rts pls).det g = some (ρ, rs, ph'))
    (f : (p : OPos s) → Option (Opening lam (OSym s p))) (own rd : Leaves)
    (hS : RootsSent s rs own) (hsub : List.Forall₂ PairSub own rd) : SBXRR s W rs f own rd :=
  sbxrr_of s W rs f own rd
    (sbxRoots_of s W rs f own
      (rtsFit_of_chainBX g t cms x salt rtreq s A W embP i ph rts pls ρ rs ph' h1) hS) hsub

/-! ## `RootsSent` from h1 and the plan's round kinds -/

/-- **Public plan fact (c) for `RootsSent`**: a round whose shared component lists a leaf has kind
`.sh`; a round whose slot's component lists a leaf has kind `.lo`. At `ownWhole` this says the
second chain's rounds are `.sh` and the first and third chains' rounds are `.lo`. -/
def KindsFit : (s : Shape) → RoundSplits s → Leaves → Prop
  | [], _, _ => True
  | _ :: s, (a, A), own =>
      ((∃ k j, j ∈ (own.headD ([], [])).1.getD k []) → a.kind = .sh) ∧
      ((∃ k j, j ∈ (own.headD ([], [])).2.getD k []) → a.kind = .lo) ∧
      KindsFit s A own.tail

/-- **h1 and `KindsFit` give `RootsSent`**: `actOf` answers kind `.lo` only with `.one _ true _`
(the slot's roots) and kind `.sh` only with `.join` (both) or `.one _ false _` (the shared
roots), and the chain takes those roots (`chainBX`). -/
theorem rootsSent_of_chainBX {I X : Type} {L : BatchProtocolWithLeafBody I X} {lam K : ℕ}
    (g : Rom.Fam (typedOracleFamily lam K L)) (t : Tag) (cms : List (Dig lam)) (x : Option X)
    (salt : Bits) (rtreq : Dig lam) :
    ∀ (s : Shape) (A : RoundSplits s) (W : WireSL lam K s)
      (embP : PlainPart s A → PlainPart (shapeOf L t) (annOf L t)) (i : ℕ) (ph : Phase lam)
      (rts : List (Dig lam)) (pls : Plains s) (ρ : Rho s) (rs : RootsOfChain lam s)
      (ph' : Phase lam) (own : Leaves),
      (chainBX t cms x salt rtreq s A W embP i ph rts pls).det g = some (ρ, rs, ph') →
      KindsFit s A own → RootsSent s rs own
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ :: s, (a, A), (w, W), embP, i, ph, rts, (pl, pls), ρ, rs, ph', own, h, ⟨k0, kJ, kr⟩ => by
    unfold chainBX at h
    split at h
    · rename_i hd nx hact
      split at h
      · rename_i rt rts₂ htk
        simp only [det_bindX, det_pureX] at h
        obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 h
        have e := congrArg (fun q => q.2.1) hz'
        simp only at e
        subst e
        refine ⟨fun hl => ?_, fun _ => rfl,
          rootsSent_of_chainBX g t cms x salt rtreq s A W _ _ _ _ pls z.1 z.2.1 z.2.2 own.tail
            (by rw [hz]) kr⟩
        rw [k0 hl] at hact
        cases ph <;> simp [actOf] at hact
      · exact absurd (h.symm.trans (det_pureX g none)) (by simp)
    · rename_i hd nx hact
      split at h
      · rename_i rt rts₂ htk
        simp only [det_bindX, det_pureX] at h
        obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 h
        have e := congrArg (fun q => q.2.1) hz'
        simp only at e
        subst e
        refine ⟨fun _ => rfl, fun hl => ?_,
          rootsSent_of_chainBX g t cms x salt rtreq s A W _ _ _ _ pls z.1 z.2.1 z.2.2 own.tail
            (by rw [hz]) kr⟩
        rw [kJ hl] at hact
        cases ph <;> simp [actOf] at hact
      · exact absurd (h.symm.trans (det_pureX g none)) (by simp)
    · split at h
      · rename_i rtj rts₁ htj
        split at h
        · rename_i rt0 rts₂ ht0
          simp only [det_bindX, det_pureX] at h
          obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 h
          have e := congrArg (fun q => q.2.1) hz'
          simp only at e
          subst e
          exact ⟨fun _ => rfl, fun _ => rfl,
            rootsSent_of_chainBX g t cms x salt rtreq s A W _ _ _ _ pls z.1 z.2.1 z.2.2 own.tail
              (by rw [hz]) kr⟩
        · exact absurd (h.symm.trans (det_pureX g none)) (by simp)
      · exact absurd (h.symm.trans (det_pureX g none)) (by simp)
    · exact absurd (h.symm.trans (det_pureX g none)) (by simp)

/-- **`SBXRR` from h1, the plan's round kinds (c) and `own` ⊆ `rd`.** -/
theorem sbxrr_of_chain_kinds {I X : Type} {L : BatchProtocolWithLeafBody I X} {lam K : ℕ}
    (g : Rom.Fam (typedOracleFamily lam K L)) (t : Tag) (cms : List (Dig lam)) (x : Option X)
    (salt : Bits) (rtreq : Dig lam) (s : Shape) (A : RoundSplits s) (W : WireSL lam K s)
    (embP : PlainPart s A → PlainPart (shapeOf L t) (annOf L t)) (i : ℕ) (ph : Phase lam)
    (rts : List (Dig lam)) (pls : Plains s) (ρ : Rho s) (rs : RootsOfChain lam s) (ph' : Phase lam)
    (h1 : (chainBX t cms x salt rtreq s A W embP i ph rts pls).det g = some (ρ, rs, ph'))
    (f : (p : OPos s) → Option (Opening lam (OSym s p))) (own rd : Leaves)
    (hK : KindsFit s A own) (hsub : List.Forall₂ PairSub own rd) : SBXRR s W rs f own rd :=
  sbxrr_of_chain g t cms x salt rtreq s A W embP i ph rts pls ρ rs ph' h1 f own rd
    (rootsSent_of_chainBX g t cms x salt rtreq s A W embP i ph rts pls ρ rs ph' own h1 hK) hsub

end

section
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ _root_.Compile.Joined
open OnBytes.Maker
variable {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ) (t3 : T3)
  (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)

/-- **h5 at the proof typed from the witnesses**: `toBPrfW`'s request fields are the binding tree's
place, root (`r.place.root`), path and `rsOf (places + place) salt`. -/
theorem reqPart_of_file {I X : Type} {K : ℕ} {L : BatchProtocolWithLeafBody I X}
    (g : Fam (typedOracleFamily 256 K L))
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead) (run₁ : ByteArray)
    (hrun : r.first.out.run = some run₁)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (h : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    {cfg closing : ByteArray} {d n : ℕ} (ph : Phase 256)
    (hN : NodeCoded g cfg)
    (hL : LeafCoded g d cfg n (fun place s => OnBytes.Maker.rsOf (2 ^ d + place) s))
    (hplaces : r.place.places = 2 ^ d) (hcl : closing.size = 32) (hs : salt.size = n)
    (hp : ∀ s ∈ path, s.size = 32) (hlt : r.place.place < 2 ^ d) (hlen : path.length = d)
    (hroot : r.place.root =
      rootOf cfg (Fmt.bindLeaf d r.place.place cfg closing salt) r.place.place path)
    (hseal : ∀ c, ph.slotVal = some c → c = bytesToDig closing) :
    (reqPart (K := K) (L := L) d π ph).det g = true := by
  obtain ⟨-, -, hsl, hpa, hrs, -, -, -⟩ :=
    toBPrfW_fields C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r run₁ hrun π h
  have hrt := toBPrfW_rtreq C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r π h
  exact reqPart_of_climb g hN hL π ph hrt hsl hpa (by rw [hrs, hplaces]) hcl hs hp hlt hlen
    hroot hseal

/-- **h2 at the proof typed from the witnesses**: salt length and slot come from the file
(`π.salt = bytesToBits run₁`, `π.slot = r.place.place`); left: roots count, the strict openings,
the strict stored openings, and that the chain has joined. -/
theorem strictBBX_of_file {K : ℕ} (sMT sFS : ℕ)
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead) (run₁ : ByteArray)
    (hrun : r.first.out.run = some run₁)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (h : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    (sl : WireSL 256 K (wholeDesc C D tF tJ t3 silent run).batch.loc.shape)
    (wl : WireELess (oneExternalString (2 ^ D.a) SgX)) (d : ℕ) (own : Leaves)
    (listed : List (oneExternalString (2 ^ D.a) SgX).Pos) (rd : Leaves)
    (rdE : List (oneExternalString (2 ^ D.a) SgX).Pos)
    (rts : RootsOfChain 256 (wholeDesc C D tF tJ t3 silent run).batch.loc.shape) (ph : Phase 256)
    (hsz : 8 * run₁.size = sFS)
    (hroots : π.roots.length ≤
      RootsOfChain.count (wholeDesc C D tF tJ t3 silent run).batch.loc.shape rts)
    (hS : strictSBX sMT _ sl rts π.opens own rd = true)
    (hE : (haveI := wl.dec; strictExtL sMT (fun p => rdE.contains p) π.ext listed) = true)
    (hlt : r.place.place < 2 ^ d) (hph : ph.slotVal.isSome = true) :
    strictBBX sMT sFS _ sl wl d π own listed rd rdE rts ph = true := by
  obtain ⟨hsa, -, hsl, -⟩ :=
    toBPrfW_fields C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r run₁ hrun π h
  exact strictBBX_of sMT sFS _ sl wl d π own listed rd rdE rts ph
    (by rw [hsa, _root_.Run.length_bytesToBits, hsz]) hroots hS hE (by rw [hsl]; exact hlt) hph

/-! ## The salt law at the file -/

theorem openSalts_app {lam : ℕ} (sMT : ℕ) : ∀ {s u : Shape}
    (f : (p : OPos s) → Option (Opening lam (OSym s p)))
    (g : (p : OPos u) → Option (Opening lam (OSym u p))),
    OpenSalts sMT f → OpenSalts sMT g → OpenSalts sMT (opensApp f g)
  | [], _, _, _, _, hg => hg
  | _ :: _, _, f, g, hf, hg => by
    intro p op h
    cases p with
    | inl p => exact hf (.inl p) op h
    | inr p =>
      exact openSalts_app sMT (fun q => f (.inr q)) g (fun q op h => hf (.inr q) op h) hg p op h

theorem openSalts_behind (sMT : ℕ) {T : Type} (t : T) {s : Shape}
    (f : (p : OPos s) → Option (Opening 256 (OSym s p))) (hf : OpenSalts sMT f) :
    OpenSalts sMT (behind t f) := by
  intro p op h
  cases p with
  | inl e => exact e.elim
  | inr q => exact hf q op h

/-- Every row of the file's opening tables has a salt of `n` bits (`Row3`'s middle part). -/
def TabSaltLen (n : ℕ) (tabs : List (ℕ × List (ℕ × Row3))) : Prop :=
  ∀ t tab, tabs.lookup t = some tab → ∀ x (row : Row3), tab.lookup x = some row → row.2.1.length = n

theorem openSalts_opensT (sMT : ℕ) (ds : List RDT) (base : ℕ) (tabs : List (ℕ × List (ℕ × Row3)))
    (hT : TabSaltLen sMT tabs) : OpenSalts sMT (opensT C ds base tabs) := by
  intro p op h
  unfold opensT atTT at h
  split at h
  · cases h
  · rename_i tab htab
    unfold atT at h
    split at h
    · cases h
    · rename_i c sl q hrow
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact hT _ tab htab _ (c, sl, q) hrow

/-- **The salt law at the typed string**: every opening of `toBPrfW`'s string comes from a table
row, so `TabSaltLen` gives it. -/
theorem openSalts_of_file (sMT : ℕ)
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (h : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    (hT : TabSaltLen sMT tabs) : OpenSalts sMT π.opens := by
  unfold toBPrfW at h
  split at h
  · cases h
    exact openSalts_app sMT _ _
      (openSalts_behind sMT _ _ (openSalts_opensT C sMT _ _ tabs hT))
      (openSalts_app sMT _ _ (openSalts_behind sMT _ _ (openSalts_opensT C sMT _ _ tabs hT))
        (openSalts_behind sMT _ _ (openSalts_opensT C sMT _ _ tabs hT)))
  · cases h

/-- **h2 at the file, from per-opening laws**: `strictBBX_of_file` with `strictSBX` from the table
salts (`TabSaltLen`) and the roots-and-reads law (`SBXRR`), and `strictExtL` from the stored
openings' salts and reads. -/
theorem strictBBX_of_laws {K : ℕ} (sMT sFS : ℕ)
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead) (run₁ : ByteArray)
    (hrun : r.first.out.run = some run₁)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (h : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    (sl : WireSL 256 K (wholeDesc C D tF tJ t3 silent run).batch.loc.shape)
    (wl : WireELess (oneExternalString (2 ^ D.a) SgX)) (d : ℕ) (own : Leaves)
    (listed : List (oneExternalString (2 ^ D.a) SgX).Pos) (rd : Leaves)
    (rdE : List (oneExternalString (2 ^ D.a) SgX).Pos)
    (rts : RootsOfChain 256 (wholeDesc C D tF tJ t3 silent run).batch.loc.shape) (ph : Phase 256)
    (hsz : 8 * run₁.size = sFS)
    (hroots : π.roots.length ≤
      RootsOfChain.count (wholeDesc C D tF tJ t3 silent run).batch.loc.shape rts)
    (hT : TabSaltLen sMT tabs)
    (hRR : SBXRR _ sl rts π.opens own rd)
    (hEs : ∀ p op, ext p = some op → op.salt.length = sMT)
    (hEr : ∀ p ∈ listed, ext p ≠ none → (haveI := wl.dec; rdE.contains p) = true)
    (hlt : r.place.place < 2 ^ d) (hph : ph.slotVal.isSome = true) :
    strictBBX sMT sFS _ sl wl d π own listed rd rdE rts ph = true := by
  have hext := (toBPrfW_fields C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r run₁ hrun
    π h).2.1
  refine strictBBX_of_file C D tF tJ t3 silent run sMT sFS pF pJ p3 tabs ext salt path r run₁
    hrun π h sl wl d own listed rd rdE rts ph hsz hroots
    (strictSBX_of_rr sMT _ sl rts π.opens own rd
      (openSalts_of_file C D tF tJ t3 silent run sMT pF pJ p3 tabs ext salt path r π h hT) hRR)
    ?_ hlt hph
  rw [hext]
  exact strictExtL_of sMT _ ext listed hEs hEr

/-! ## `own` ⊆ `rd` at the whole file -/

theorem forall₂_app {α β : Type} {R : α → β → Prop} :
    ∀ {a : List α} {b : List β} {c : List α} {d : List β},
      List.Forall₂ R a b → List.Forall₂ R c d → List.Forall₂ R (a ++ c) (b ++ d)
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons h hs, h' => .cons h (forall₂_app hs h')

theorem pairSub_nil : PairSub ([], []) ([], []) := fun _ _ => ⟨id, id⟩

theorem ownChain_sub (keys : ℕ → List ℕ) (ws : List (ℕ × ℕ))
    (hw : ∀ n j, j ∈ keys n → (n, j) ∈ ws) (shared : Bool) :
    ∀ (b : ℕ) (ds : List RDT),
      List.Forall₂ PairSub (ownChain shared keys b ds) (rdChain shared ws b ds)
  | _, [] => .nil
  | b, d :: ds => by
    have hl : ∀ k j, j ∈ ((List.range d.trees.length).map fun k => keys (b + k)).getD k [] →
        j ∈ ((List.range d.trees.length).map fun k =>
          risingOf ((ws.filter fun w => w.1 == b + k).map (·.2))).getD k [] := by
      intro k j hj
      by_cases hk : k < d.trees.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk] at hj ⊢
        simp only [Option.map_some, Option.getD_some] at hj ⊢
        unfold risingOf
        rw [List.mem_mergeSort, List.mem_dedup, List.mem_map]
        exact ⟨(b + k, j), List.mem_filter.2 ⟨hw _ _ hj, by simp⟩, rfl⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_none (by simpa using hk)] at hj
        simp at hj
    refine .cons ?_ (ownChain_sub keys ws hw shared _ ds)
    intro k j
    cases shared
    · exact ⟨id, hl k j⟩
    · exact ⟨hl k j, id⟩

/-- **The carrier's listed leaves are read leaves** when every leaf the carrier lists for a tree is
one the reads want (`hw`). -/
theorem own_sub_rd (keys : ℕ → List ℕ) (ρ : Rho (chainsOf C D tF tJ t3).sh)
    (hw : ∀ n j, j ∈ keys n → (n, j) ∈ leafWants (wantsAll C D tF tJ t3 ρ)) :
    List.Forall₂ PairSub (ownWhole D keys) (rdWhole C D tF tJ t3 ρ) := by
  unfold ownWhole rdWhole
  exact .cons pairSub_nil (forall₂_app (ownChain_sub _ _ hw false _ _)
    (.cons pairSub_nil (forall₂_app (ownChain_sub _ _ hw true _ _)
      (.cons pairSub_nil (ownChain_sub _ _ hw false _ _)))))


/-! ## `KindsFit` at the file: from the plan's annotation (`chainsOf … .ann`) -/

theorem kindsFit_nil_head {r : Round} {s : Shape} (a : RAnn r) (A : RoundSplits s) (o : Leaves)
    (h : KindsFit s A o) : KindsFit (r :: s) (a, A) (([], []) :: o) :=
  ⟨fun ⟨_, _, hj⟩ => by simp at hj, fun ⟨_, _, hj⟩ => by simp at hj, h⟩

theorem kindsFit_app : ∀ (s : Shape) (A : RoundSplits s) {u : Shape} (B : RoundSplits u)
    (o o' : Leaves), o.length = s.length → KindsFit s A o → KindsFit u B o' →
    KindsFit (s ++ u) (RoundSplits.app A B) (o ++ o')
  | [], _, _, _, [], _, _, _, h => h
  | [], _, _, _, _ :: _, _, hl, _, _ => absurd hl (by simp)
  | _ :: _, _, _, _, [], _, hl, _, _ => absurd hl (by simp)
  | _ :: s, (_, A), _, B, _ :: o, o', hl, ⟨h0, hJ, hr⟩, h' =>
    ⟨h0, hJ, kindsFit_app s A B o o' (by simpa using hl) hr h'⟩

/-- The first and third chains: local rounds, leaves listed in the slot's component only. -/
theorem kindsFit_lo (keys : ℕ → List ℕ) : ∀ (ds : List RDT) (b : ℕ),
    KindsFit (uLT C ds) (RoundSplits.allLocal (uLT C ds)) (ownChain false keys b ds)
  | [], _ => trivial
  | _ :: ds, _ => ⟨fun ⟨_, _, hj⟩ => by simp [ownChain] at hj, fun _ => rfl, kindsFit_lo keys ds _⟩

/-- The second chain: shared rounds, leaves listed in the shared component only. -/
theorem kindsFit_sh (keys : ℕ → List ℕ) : ∀ (ds : List RDT) (b : ℕ),
    KindsFit (uLT C ds) (RoundSplits.const (RAnn.ofShared .sh) (uLT C ds)) (ownChain true keys b ds)
  | [], _ => trivial
  | _ :: ds, _ => ⟨fun _ => rfl, fun ⟨_, _, hj⟩ => by simp [ownChain] at hj, kindsFit_sh keys ds _⟩

/-- **`KindsFit` holds at the file**, from the plan's annotation alone: the front, chain 1, the seam
and chain 3 are `.lo` (`RoundSplits.allLocal`), chain 2 is `.sh` (`RAnn.ofShared .sh`), and the
front, joining round and seam list no leaf (`ownWhole`'s `([], [])`). -/
theorem kindsFit_whole (keys : ℕ → List ℕ) :
    KindsFit (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann (ownWhole D keys) :=
  kindsFit_nil_head _ _ _
    (kindsFit_app _ _ _ _ _ (length_ownChain C false keys D.ds₁ 0) (kindsFit_lo C keys D.ds₁ 0)
      (kindsFit_nil_head _ _ _
        (kindsFit_app _ _ _ _ _ (length_ownChain C true keys D.ds₂ D.t₁)
          (kindsFit_sh C keys D.ds₂ D.t₁)
          (kindsFit_nil_head _ _ _ (kindsFit_lo C keys D.ds₃ _)))))

end

end FlashVerify.Arm
