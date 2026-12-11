import FlashVerify.Lane.Head.K6Wire
import FlashVerify.Lane.Head.K6Hear
import FlashVerify.Lane.Head.K11WireTape
import OnBytes.Slice.ProgField

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K6-W (2): the reader rows' views are K6's tape (value level)

`TSpec6 rd tr` is what the link row (`K6WireLink.lean`) proves of the reader cells `rd` and K6's
transcript cells `tr`: every sent element's three words spell the transcript cell (`ElsSpec`, words
`3j, 3j+1, 3j+2` for element `j`), every drawn element cell is the transcript cell, and the four
betas are not 0 (`NzInv`).

**`tape6_of`**: under `TSpec6`, `First.Tape.tapeT` (BAT-sigma may batch rows) of the rows' views
(digests dropped) under K6's entries is a tape whose (sent, drawn) pairs are `tape6 (trOf tr)`.
That is `TapeLink6`'s `sound`.
-/

namespace FlashVerify.Lane.Head.K6Wire

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext toE)
open FlashVerify.Round (tw)
open FlashVerify.Log (eOfExt)
open FlashVerify.Pilot.K3Cells (tw_eOfExt)
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.HaLocal (RndC)
open FlashVerify.Lane.Head.K11Wire (RCd vOf el0 vec0 vec1 ofTriple_ext)
open FlashVerify.Lane.Head.K6Hear (TrC trOf SumC sumOf Tr6 tape6 SumTr)
open VerifiableInference.Desc (noDigest)
open VerifiableInference.Desc.First.Tape (TapeRule roundT tapeT elemsOf kindAsked)
open VerifiableInference.Desc.Kinds (Round)
open OnBytes.Model (RoundName)

/-! ## 1. Words to elements -/

/-- Words `3j, 3j+1, 3j+2` of a message spell element cell `j` (as `extWordsOf`). -/
def ElsSpec {n k : ℕ} (w : Vector (Word (F P)) n) (xs : Vector (Ext (F P)) k) : Prop :=
  ∀ j (hj : j < k), extWordsOf xs[j] =
    ((w.toList.map wordOf).getD (3 * j) 0, (w.toList.map wordOf).getD (3 * j + 1) 0,
      (w.toList.map wordOf).getD (3 * j + 2) 0)

theorem dec_list : ∀ (xs : List (Ext (F P))) (ws : List UInt64),
    (∀ j (hj : j < xs.length), extWordsOf xs[j] =
      (ws.getD (3 * j) 0, ws.getD (3 * j + 1) 0, ws.getD (3 * j + 2) 0)) →
    decodeItems (List.replicate xs.length .e) ws = xs.map (fun t => .e (extWordsOf t))
  | [], _, _ => rfl
  | t :: xs, ws, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add] at h0
    have ih := dec_list xs (ws.drop 3) (fun j hj => by
      have hj1 := h (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hj1
      rw [hj1]
      have e0 : 3 * (j + 1) = 3 + 3 * j := by omega
      rw [e0]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc])
    simp only [List.length_cons, List.replicate_succ, decodeItems, List.map_cons]
    rw [show itemW .e = 3 from rfl, ih, h0]
    simp [decodeItem, List.getD_eq_getElem?_getD, List.getElem?_take]

theorem dec_els {n k : ℕ} (w : Vector (Word (F P)) n) (xs : Vector (Ext (F P)) k)
    (h : ElsSpec w xs) :
    decodeItems (List.replicate k .e) (w.toList.map wordOf) =
      xs.toList.map (fun t => .e (extWordsOf t)) := by
  have hl := dec_list xs.toList (w.toList.map wordOf) (fun j hj => by
    simp only [Vector.getElem_toList]
    exact h j (by simpa using hj))
  rw [Vector.length_toList] at hl
  exact hl

theorem elemsOf_map (xs : List (Ext (F P))) :
    elemsOf (xs.map (fun t => Fmt.ItemValue.e (extWordsOf t))) = some (xs.map eOfExt) := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, elemsOf, ih]
    rfl

/-! ## 2. A row's view -/

theorem rv_e (l : List (Ext (F P))) (d : Fmt.Drawn) :
    roundViewOf (l.map (fun t => .e (extWordsOf t))) d = ⟨l.map (fun t => .e (extWordsOf t)), d⟩ := by
  unfold roundViewOf
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.filter_cons, ih]

variable {w : ℕ}

/-- **A row's view** (digest dropped): its message's elements and its drawn elements. -/
theorem nd_v {r : Round} {k : ℕ} (x : RCd (dR w r) (F P))
    (hit : (dR w r).items = List.replicate k .e) (xs : Vector (Ext (F P)) k)
    (hs : ElsSpec x.msg xs) :
    noDigest (vOf x) = ⟨xs.toList.map (fun t => .e (extWordsOf t)),
      ⟨x.drawn.elems.toList.map extWordsOf, [], [], none⟩⟩ := by
  show noDigest (roundViewOf (decodeItems (dR w r).items (x.msg.toList.map wordOf))
    (drawnOf x.drawn)) = _
  rw [hit, dec_els x.msg xs hs, rv_e]
  simp only [noDigest, drawnOf]
  rw [vec0 x.drawn.poss rfl, vec0 x.drawn.trits rfl]
  rfl

theorem itZ (n : ℕ) : (dR w (rZ n)).items = List.replicate 0 .e := by
  simp [dR, rZ, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem itB9 : (dR w (rB 9)).items = List.replicate 9 .e := by
  simp [dR, rB, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem itB7 : (dR w (rB 7)).items = List.replicate 7 .e := by
  simp [dR, rB, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem itE1 : (dR w (rE 1)).items = List.replicate 1 .e := by
  simp [dR, rE, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem itE2 : (dR w (rE 2)).items = List.replicate 2 .e := by
  simp [dR, rE, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem itP : (dR w rP).items = List.replicate 2 .e := by
  simp [dR, rP, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem itY : (dR w rY).items = List.replicate 2 .e := by
  simp [dR, rY, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem itV2 : (dR w (rV 2)).items = List.replicate 2 .e := by
  simp [dR, rV, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem itV4 : (dR w (rV 4)).items = List.replicate 4 .e := by
  simp [dR, rV, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem itL : (dR w rL).items = List.replicate 0 .e := by
  simp [dR, rL, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]

/-! ## 3. A round of the tape -/

/-- K6's tape rule (`TapeLink6`): BAT-sigma may batch rows. -/
def rule6 : TapeRule := { rows := fun e => e.name == "BAT-sigma" }

/-- A value read non-zero passes upstream's test (`HA.isZeroE_of_tw`). -/
theorem isZ_of_tw (a : OnBytes.E) (h : tw a ≠ 0) : OnBytes.isZeroE a = false := by
  cases hz : OnBytes.isZeroE a
  · rfl
  · exact absurd (OnBytes.Slice.readE_of_isZeroE a hz) h

theorem rT {e : Fmt.Entry} {xs ds : List (Ext (F P))}
    (hd : ds.length = e.drawE) (hp : e.poss = 0) (ht : e.trits = 0)
    (hrows : ((e.rows == 0 && e.name != RoundName.batSigma.name) || rule6.rows e) = true)
    (hkind : (OnBytes.Params.kindOf e.name == some (rule6.kind e.name)) = true)
    (hmsg : e.msg = 24 * xs.length) (hroots : e.roots = 0) (hans : e.answers = 0)
    (hcount : e.count = 1)
    (hnz : e.drawNZ = 0 ∨ ∀ x ∈ ds, OnBytes.isZeroE (eOfExt x) = false) :
    ∃ x, roundT rule6 ⟨xs.map (fun t => .e (extWordsOf t)), ⟨ds.map extWordsOf, [], [], none⟩⟩ e =
      some x ∧ (x.sent, x.drawn) = (xs.map eOfExt, ds.map eOfExt) := by
  have hz : ((ds.map extWordsOf).drop (e.drawE - e.drawNZ)).all
      (fun x => !OnBytes.isZeroE (OnBytes.E.ofTriple x)) = true := by
    rw [List.all_eq_true]
    intro y hy
    rcases hnz with h0 | hall
    · have hnil : (ds.map extWordsOf).drop e.drawE = [] := List.drop_eq_nil_of_le (by simp [hd])
      rw [h0, Nat.sub_zero, hnil] at hy
      simp at hy
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hy)
      rw [ofTriple_ext, hall x hx]
      rfl
  unfold roundT
  simp only [elemsOf_map]
  rw [if_pos]
  · exact ⟨_, rfl, by simp only [List.map_map]; rfl⟩
  · rw [List.length_map, hd, hp, ht, hrows, hkind, List.length_map, hmsg, hroots, hans, hcount, hz]
    all_goals first
      | (simp only [beq_self_eq_true, List.isEmpty_nil, Bool.and_self, Bool.true_and, Bool.and_true]; done)
      | (simp; done)
      | (simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_nil, and_self, and_true, true_and]; done)

/-- **A table row's round of the tape.** -/
theorem rT6 (r : Round) (xs ds : List (Ext (F P)))
    (hd : ds.length = r.drawn) (hs : xs.length = r.sent)
    (hrows : ((r.rows == 0 && r.name != RoundName.batSigma.name) || r.name == "BAT-sigma") = true)
    (hkind : (OnBytes.Params.kindOf r.name == some (kindAsked r.name)) = true)
    (hnz : r.notZero = false ∨ ∀ x ∈ ds, OnBytes.isZeroE (eOfExt x) = false) :
    ∃ x, roundT rule6 ⟨xs.map (fun t => .e (extWordsOf t)), ⟨ds.map extWordsOf, [], [], none⟩⟩
      (r.entry w) = some x ∧ (x.sent, x.drawn) = (xs.map eOfExt, ds.map eOfExt) :=
  rT hd rfl rfl hrows hkind (by show 24 * r.sent = _; rw [hs]) rfl rfl rfl
    (by
      rcases hnz with h0 | hall
      · left; show (if r.notZero then 1 else 0) = 0; rw [h0]; rfl
      · exact Or.inr hall)

/-! The per-shape clauses of `roundT` (closed facts). -/

theorem hrZ (n : ℕ) : (((rZ n).rows == 0 && (rZ n).name != RoundName.batSigma.name) || (rZ n).name == "BAT-sigma") = true := by
  show ((0 == 0 && "ZERO" != RoundName.batSigma.name) || "ZERO" == "BAT-sigma") = true; decide
theorem hkZ (n : ℕ) : (OnBytes.Params.kindOf (rZ n).name == some (kindAsked (rZ n).name)) = true := by
  show (OnBytes.Params.kindOf "ZERO" == some (kindAsked "ZERO")) = true; decide
theorem hrB9 : (((rB 9).rows == 0 && (rB 9).name != RoundName.batSigma.name) || (rB 9).name == "BAT-sigma") = true := by
  show ((9 == 0 && "BAT-sigma" != RoundName.batSigma.name) || "BAT-sigma" == "BAT-sigma") = true; decide
theorem hkB9 : (OnBytes.Params.kindOf (rB 9).name == some (kindAsked (rB 9).name)) = true := by
  show (OnBytes.Params.kindOf "BAT-sigma" == some (kindAsked "BAT-sigma")) = true; decide
theorem hrB7 : (((rB 7).rows == 0 && (rB 7).name != RoundName.batSigma.name) || (rB 7).name == "BAT-sigma") = true := by
  show ((7 == 0 && "BAT-sigma" != RoundName.batSigma.name) || "BAT-sigma" == "BAT-sigma") = true; decide
theorem hkB7 : (OnBytes.Params.kindOf (rB 7).name == some (kindAsked (rB 7).name)) = true := by
  show (OnBytes.Params.kindOf "BAT-sigma" == some (kindAsked "BAT-sigma")) = true; decide
theorem hrE (s : ℕ) : (((rE s).rows == 0 && (rE s).name != RoundName.batSigma.name) || (rE s).name == "BAT-sigma") = true := by
  show ((0 == 0 && "PSC epsilon" != RoundName.batSigma.name) || "PSC epsilon" == "BAT-sigma") = true; decide
theorem hkE (s : ℕ) : (OnBytes.Params.kindOf (rE s).name == some (kindAsked (rE s).name)) = true := by
  show (OnBytes.Params.kindOf "PSC epsilon" == some (kindAsked "PSC epsilon")) = true; decide
theorem hrP : ((rP.rows == 0 && rP.name != RoundName.batSigma.name) || rP.name == "BAT-sigma") = true := by
  show ((0 == 0 && "PSC round" != RoundName.batSigma.name) || "PSC round" == "BAT-sigma") = true; decide
theorem hkP : (OnBytes.Params.kindOf rP.name == some (kindAsked rP.name)) = true := by
  show (OnBytes.Params.kindOf "PSC round" == some (kindAsked "PSC round")) = true; decide
theorem hrY : ((rY.rows == 0 && rY.name != RoundName.batSigma.name) || rY.name == "BAT-sigma") = true := by
  show ((0 == 0 && "PSC Y" != RoundName.batSigma.name) || "PSC Y" == "BAT-sigma") = true; decide
theorem hkY : (OnBytes.Params.kindOf rY.name == some (kindAsked rY.name)) = true := by
  show (OnBytes.Params.kindOf "PSC Y" == some (kindAsked "PSC Y")) = true; decide
theorem hrV (m : ℕ) : (((rV m).rows == 0 && (rV m).name != RoundName.batSigma.name) || (rV m).name == "BAT-sigma") = true := by
  show ((0 == 0 && "PSC values" != RoundName.batSigma.name) || "PSC values" == "BAT-sigma") = true; decide
theorem hkV (m : ℕ) : (OnBytes.Params.kindOf (rV m).name == some (kindAsked (rV m).name)) = true := by
  show (OnBytes.Params.kindOf "PSC values" == some (kindAsked "PSC values")) = true; decide
theorem hrL : ((rL.rows == 0 && rL.name != RoundName.batSigma.name) || rL.name == "BAT-sigma") = true := by
  show ((0 == 0 && "LINE" != RoundName.batSigma.name) || "LINE" == "BAT-sigma") = true; decide
theorem hkL : (OnBytes.Params.kindOf rL.name == some (kindAsked rL.name)) = true := by
  show (OnBytes.Params.kindOf "LINE" == some (kindAsked "LINE")) = true; decide

/-! ## 4. The tape as (sent, drawn) pairs -/

/-- `rs` read under `es` is a tape with (sent, drawn) pairs `qs`. -/
def TT (rs : List Fmt.RoundView) (es : List Fmt.Entry) (qs : List (List OnBytes.E × List OnBytes.E)) :
    Prop :=
  ∃ t, tapeT rule6 rs es = some t ∧ t.map (fun x => (x.sent, x.drawn)) = qs

theorem TT_nil : TT [] [] [] := ⟨[], rfl, rfl⟩

theorem TT_cons {r : Fmt.RoundView} {e : Fmt.Entry} {q : List OnBytes.E × List OnBytes.E}
    {rs : List Fmt.RoundView} {es : List Fmt.Entry} {qs : List (List OnBytes.E × List OnBytes.E)}
    (h1 : ∃ x, roundT rule6 r e = some x ∧ (x.sent, x.drawn) = q) (h2 : TT rs es qs) :
    TT (r :: rs) (e :: es) (q :: qs) := by
  obtain ⟨x, hx, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨x :: t, by simp only [tapeT, hx, ht], rfl⟩

/-- One row as a round of the tape, its pair rewritten. -/
theorem TT_row {r : Round} {k : ℕ} (x : RCd (dR w r) (F P))
    (hit : (dR w r).items = List.replicate k .e) (xs : Vector (Ext (F P)) k)
    (hs : ElsSpec x.msg xs) (hk : k = r.sent)
    (hrows : ((r.rows == 0 && r.name != RoundName.batSigma.name) || r.name == "BAT-sigma") = true)
    (hkind : (OnBytes.Params.kindOf r.name == some (kindAsked r.name)) = true)
    (hnz : r.notZero = false ∨ ∀ y ∈ x.drawn.elems.toList, OnBytes.isZeroE (eOfExt y) = false)
    {q : List OnBytes.E × List OnBytes.E}
    (hq : (xs.toList.map eOfExt, x.drawn.elems.toList.map eOfExt) = q)
    {rs : List Fmt.RoundView} {es : List Fmt.Entry} {qs : List (List OnBytes.E × List OnBytes.E)}
    (h2 : TT rs es qs) :
    TT (noDigest (vOf x) :: rs) ((dR w r).entry :: es) (q :: qs) := by
  refine TT_cons ?_ h2
  obtain ⟨y, hy, hyq⟩ := rT6 (w := w) r xs.toList x.drawn.elems.toList
    (by rw [Vector.length_toList]; rfl) (by rw [Vector.length_toList, hk]) hrows hkind hnz
  rw [nd_v x hit xs hs]
  exact ⟨y, hy, hyq.trans hq⟩

/-- **The plain rounds' views make the plain rounds of the tape.** -/
theorem TT_plain : ∀ (ps : List (RCd (dR w rP) (F P))) (qs : List (RndC (F P))),
    ps.length = qs.length →
    (∀ j (h1 : j < ps.length) (h2 : j < qs.length),
      ElsSpec ps[j].msg qs[j].sent ∧ el0 ps[j].drawn.elems = qs[j].r) →
    ∀ {R : List Fmt.RoundView} {E : List Fmt.Entry} {Q : List (List OnBytes.E × List OnBytes.E)},
    TT R E Q →
    TT ((ps.map vOf).map noDigest ++ R) (List.replicate ps.length (dR w rP).entry ++ E)
      (qs.map (fun y => (y.sent.toList.map eOfExt, [eOfExt y.r])) ++ Q)
  | [], [], _, _, _, _, _, hT => by simpa using hT
  | x :: ps, q :: qs, hl, hs, R, E, Q, hT => by
    have h0 := hs 0 (by simp) (by simp)
    have ih := TT_plain ps qs (by simpa using hl)
      (fun j h1 h2 => hs (j + 1) (by simpa using h1) (by simpa using h2)) hT
    simp only [List.map_cons, List.cons_append, List.length_cons, List.replicate_succ]
    exact TT_row x itP q.sent h0.1 rfl hrP hkP (.inl rfl)
      (by rw [vec1 x.drawn.elems rfl]
          exact congrArg (fun z => (q.sent.toList.map eOfExt, [eOfExt z])) h0.2) ih
  | [], _ :: _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _, _ => by simp at hl

/-! ## 5. What the link row proves, and the tape -/

/-- **What the link row proves of one masked sumcheck** (`xe`: the elements sent at eps). -/
structure SumL {s n m : ℕ} (h : SumRd w s n m (F P)) (x : SumC n m (F P))
    (xe : Vector (Ext (F P)) s) : Prop where
  e : ElsSpec h.e.msg xe
  eps : el0 h.e.drawn.elems = x.eps
  p : ∀ k (hk : k < n), ElsSpec h.p[k].msg x.rs[k].sent ∧ el0 h.p[k].drawn.elems = x.rs[k].r
  y : ElsSpec h.y.msg x.y
  beta : el0 h.y.drawn.elems = x.beta
  nz : toE x.beta ≠ 0
  v : ElsSpec h.v.msg x.vals

/-- **One masked sumcheck's rows make its rounds of the tape.** -/
theorem TT_sum {s n m : ℕ} (b : Bool) (h : SumRd w s n m (F P)) (x : SumC n m (F P))
    (xe : Vector (Ext (F P)) s) (hl : SumL h x xe)
    (hitE : (dR w (rE s)).items = List.replicate s .e)
    (hitV : (dR w (rV m)).items = List.replicate m .e)
    (hxe : xe.toList.map eOfExt = (sumOf b x).lead ++ [(sumOf b x).mu])
    {R : List Fmt.RoundView} {E : List Fmt.Entry} {Q : List (List OnBytes.E × List OnBytes.E)}
    (hT : TT R E Q) :
    TT ((sumVs h).map noDigest ++ R) ((sumR w s n m).map (·.entry) ++ E)
      ((sumOf b x).tape ++ Q) := by
  have e1 : (sumVs h).map noDigest ++ R = noDigest (vOf h.e) :: ((h.p.toList.map vOf).map noDigest ++
      (noDigest (vOf h.y) :: noDigest (vOf h.v) :: R)) := by
    simp [sumVs]
  have e2 : (sumR w s n m).map (·.entry) ++ E = (dR w (rE s)).entry ::
      (List.replicate h.p.toList.length (dR w rP).entry ++
        ((dR w rY).entry :: (dR w (rV m)).entry :: E)) := by
    simp [sumR, List.map_replicate]
  have e3 : (sumOf b x).tape ++ Q = ((sumOf b x).lead ++ [(sumOf b x).mu], [(sumOf b x).eps]) ::
      (x.rs.toList.map (fun y => (y.sent.toList.map eOfExt, [eOfExt y.r])) ++
        (((sumOf b x).y, [(sumOf b x).beta]) :: ((sumOf b x).vals, []) :: Q)) := by
    simp [SumTr.tape, sumOf, List.map_map, Function.comp_def]
  rw [e1, e2, e3]
  have hV : TT (noDigest (vOf h.v) :: R) ((dR w (rV m)).entry :: E) (((sumOf b x).vals, []) :: Q) :=
    TT_row h.v hitV x.vals hl.v rfl (hrV m) (hkV m) (.inl rfl)
      (by rw [vec0 h.v.drawn.elems rfl] <;> rfl) hT
  have hY : TT (noDigest (vOf h.y) :: noDigest (vOf h.v) :: R)
      ((dR w rY).entry :: (dR w (rV m)).entry :: E)
      (((sumOf b x).y, [(sumOf b x).beta]) :: ((sumOf b x).vals, []) :: Q) :=
    TT_row h.y itY x.y hl.y rfl hrY hkY
      (.inr (by
        rw [vec1 h.y.drawn.elems rfl]
        intro y hy
        rw [List.mem_singleton.mp hy]
        exact (show OnBytes.isZeroE (eOfExt (el0 h.y.drawn.elems)) = false by
          rw [hl.beta]; exact isZ_of_tw _ (by rw [tw_eOfExt]; exact hl.nz))))
      (by rw [vec1 h.y.drawn.elems rfl]
          exact congrArg (fun z => (x.y.toList.map eOfExt, [eOfExt z])) hl.beta) hV
  have hP := TT_plain h.p.toList x.rs.toList (by simp)
    (fun j h1 h2 => by simpa using hl.p j (by simpa using h1)) hY
  refine TT_row h.e hitE xe hl.e rfl (hrE s) (hkE s) (.inl rfl) ?_ hP
  rw [hxe, vec1 h.e.drawn.elems rfl]
  exact congrArg (fun z => ((sumOf b x).lead ++ [(sumOf b x).mu], [eOfExt z])) hl.eps

variable {lt lPd : ℕ}

/-- **What the link row proves** of the reader cells `rd` and K6's transcript cells `tr`. -/
structure TSpec6 (rd : RdC6 w lt lPd (F P)) (tr : TrC lt (lPd + lt) (lt + lPd) (F P)) : Prop where
  pV : rd.z.drawn.elems = tr.pV
  W : ElsSpec rd.b9.msg tr.W
  gam : el0 rd.b9.drawn.elems = tr.gam
  sq : SumL rd.sq tr.sq #v[tr.sq.mu]
  down : el0 rd.ln.drawn.elems = tr.down
  Pv : ElsSpec rd.b7.msg tr.Pv
  om : el0 rd.b7.drawn.elems = tr.om
  pr : SumL rd.pr tr.pr #v[tr.pr.cl, tr.pr.mu]
  nm : SumL rd.nm tr.nm #v[tr.nm.cl, tr.nm.mu]
  lg : SumL rd.lg tr.lg #v[tr.lg.cl, tr.lg.mu]

theorem els0 {n : ℕ} (v : Vector (Word (F P)) n) : ElsSpec v (#v[] : Vector (Ext (F P)) 0) :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

/-- **`TapeLink6`'s `sound`, at the value level.** -/
theorem tape6_of (rd : RdC6 w lt lPd (F P)) (tr : TrC lt (lPd + lt) (lt + lPd) (F P))
    (h : TSpec6 rd tr) :
    ∃ t, tapeT rule6 ((viewsOf6 rd).map noDigest) ((rds6 w lt lPd).map (·.entry)) = some t ∧
      t.map (fun x => (x.sent, x.drawn)) = tape6 (trOf tr) := by
  have e1 : (viewsOf6 rd).map noDigest = noDigest (vOf rd.z) :: noDigest (vOf rd.b9) ::
      ((sumVs rd.sq).map noDigest ++ (noDigest (vOf rd.ln) :: noDigest (vOf rd.b7) ::
        ((sumVs rd.pr).map noDigest ++ ((sumVs rd.nm).map noDigest ++
          ((sumVs rd.lg).map noDigest ++ []))))) := by
    simp only [viewsOf6, List.map_cons, List.map_append, List.append_nil]
  have e2 : (rds6 w lt lPd).map (·.entry) = (dR w (rZ lt)).entry :: (dR w (rB 9)).entry ::
      ((sumR w 1 (lPd + lt) 2).map (·.entry) ++ ((dR w rL).entry :: (dR w (rB 7)).entry ::
        ((sumR w 2 lt 4).map (·.entry) ++ ((sumR w 2 lt 2).map (·.entry) ++
          ((sumR w 2 (lt + lPd) 2).map (·.entry) ++ []))))) := by
    simp only [rds6, List.map_cons, List.map_append, List.append_nil]
  have e3 : tape6 (trOf tr) = ([], tr.pV.toList.map eOfExt) ::
      (tr.W.toList.map eOfExt, [eOfExt tr.gam]) :: ((sumOf false tr.sq).tape ++
        (([], [eOfExt tr.down]) :: (tr.Pv.toList.map eOfExt, [eOfExt tr.om]) ::
          ((sumOf true tr.pr).tape ++ ((sumOf true tr.nm).tape ++
            ((sumOf true tr.lg).tape ++ []))))) := by
    simp only [tape6, trOf, List.append_nil]
  rw [e1, e2, e3]
  have hlg := TT_sum true rd.lg tr.lg _ h.lg itE2 itV2 (by simp [sumOf]) TT_nil
  have hnm := TT_sum true rd.nm tr.nm _ h.nm itE2 itV2 (by simp [sumOf]) hlg
  have hpr := TT_sum true rd.pr tr.pr _ h.pr itE2 itV4 (by simp [sumOf]) hnm
  have hb7 := TT_row (q := (tr.Pv.toList.map eOfExt, [eOfExt tr.om])) rd.b7 itB7 tr.Pv h.Pv rfl
    hrB7 hkB7 (.inl rfl)
    (by rw [vec1 rd.b7.drawn.elems rfl]
        exact congrArg (fun z => (tr.Pv.toList.map eOfExt, [eOfExt z])) h.om) hpr
  have hln := TT_row (q := ([], [eOfExt tr.down])) rd.ln itL (#v[] : Vector (Ext (F P)) 0)
    (els0 _) rfl hrL hkL (.inl rfl)
    (by rw [vec1 rd.ln.drawn.elems rfl]
        exact congrArg (fun z => (([] : List OnBytes.E), [eOfExt z])) h.down) hb7
  have hsq := TT_sum false rd.sq tr.sq _ h.sq itE1 itV2 (by simp [sumOf]) hln
  have hb9 := TT_row (q := (tr.W.toList.map eOfExt, [eOfExt tr.gam])) rd.b9 itB9 tr.W h.W rfl
    hrB9 hkB9 (.inl rfl)
    (by rw [vec1 rd.b9.drawn.elems rfl]
        exact congrArg (fun z => (tr.W.toList.map eOfExt, [eOfExt z])) h.gam) hsq
  exact TT_row rd.z (itZ lt) (#v[] : Vector (Ext (F P)) 0) (els0 _) rfl (hrZ lt) (hkZ lt)
    (.inl rfl) (by rw [h.pV]; try rfl) hb9

end FlashVerify.Lane.Head.K6Wire
