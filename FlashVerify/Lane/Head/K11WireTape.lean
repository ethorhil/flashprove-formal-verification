import FlashVerify.Lane.Head.K11Wire

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11-W (2): the reader rows' views are the merge's tape (value level)

The item cells of K11's reader rows are message words; the merge's transcript cells (`TrC`) are
field cells. `TSpec rd tr` is what the link gadget (`K11WireLink.lean`) proves of them: each sent
element's three words are canonical and spell the transcript cell (`ElSpec`: `extWordsOf x` is the
words), and each drawn element cell is the transcript cell (eps, the challenges, beta).

**`tape_of`**: under `TSpec`, `mergeTapeE` of the rows' views (digests dropped) under K11's entries
is `tape (trOf rho tr)`, with `rho` the batching round's drawn element. That is `TapeLink`'s
`sound`.
-/

namespace FlashVerify.Lane.Head.K11Wire

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.K11Chunk (rounds)
open FlashVerify.Lane.Head.K11Merge (TrC trOf tape rnd tail)
open FlashVerify.Lane.Head.HaLocal (RndC)
open FlashVerify.Log (eOfExt)
open Johnson.Desc.First.ForkMerge (HeadMergeP mergeEntries mergeTapeE)
open VerifiableInference.Desc (noDigest named need)
open VerifiableInference.Desc.First.Look (tapeS roundS elemsOf kindAsked)
open VerifiableInference.Desc.First.Door (batchEntryB batchRoundB)
open OnBytes.K.Kc (FlatRound flatOf leading)
open OnBytes.Model (RoundName)

/-! ## 1. Small vector and item facts -/

theorem vec0 {α : Type} {n : ℕ} (v : Vector α n) (h : n = 0) : v.toList = [] := by
  subst h
  rcases v with ⟨⟨l⟩, h⟩
  match l, h with
  | [], _ => rfl

theorem vec1 {α : Type} {n : ℕ} (v : Vector α n) (h : n = 1) : v.toList = [v[0]'(by omega)] := by
  subst h
  rcases v with ⟨⟨l⟩, h⟩
  match l, h with
  | [_], _ => rfl

theorem dec3 {n : ℕ} (v : Vector (Word (F P)) n) (h : 3 ≤ n) :
    decodeItems [.e] (v.toList.map wordOf) = [.e (wordOf v[0], wordOf v[1], wordOf v[2])] := by
  rcases v with ⟨⟨l⟩, hl⟩
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  all_goals first | rfl | (simp at hl; omega)

theorem dec6 {n : ℕ} (v : Vector (Word (F P)) n) (h : 6 ≤ n) :
    decodeItems [.e, .e] (v.toList.map wordOf) =
      [.e (wordOf v[0], wordOf v[1], wordOf v[2]), .e (wordOf v[3], wordOf v[4], wordOf v[5])] := by
  rcases v with ⟨⟨l⟩, hl⟩
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩
  all_goals first | rfl | (simp at hl; omega)

/-- The one drawn element of a round that draws one. -/
def el0 {α : Type} (v : Vector α 1) : α := v[0]

theorem ofTriple_ext (x : Ext (F P)) : OnBytes.E.ofTriple (extWordsOf x) = eOfExt x := rfl

/-! ## 2. What the link gadget says -/

/-- Words `j, j+1, j+2` of a message are canonical and spell the element cell `x`. -/
def ElSpec {n : ℕ} (j : ℕ) (hj : j + 3 ≤ n) (w : Vector (Word (F P)) n) (x : Ext (F P)) : Prop :=
  extWordsOf x = (w[j].toU, w[j + 1].toU, w[j + 2].toU)

/-- A plain round: the two sent coefficients and the drawn challenge. -/
def PlSpec {n : ℕ} (hn : 6 ≤ n) (w : Vector (Word (F P)) n) (dr : Ext (F P)) (r : RndC (F P)) :
    Prop :=
  ElSpec 0 (by omega) w r.sent[0] ∧ ElSpec 3 (by omega) w r.sent[1] ∧ dr = r.r

theorem dec3E {n : ℕ} (v : Vector (Word (F P)) n) (h : 0 + 3 ≤ n) (t : Ext (F P))
    (ht : ElSpec 0 h v t) : decodeItems [.e] (v.toList.map wordOf) = [.e (extWordsOf t)] := by
  rw [dec3 v (by omega), ht]
  rfl

theorem dec6E {n : ℕ} (v : Vector (Word (F P)) n) (h : 6 ≤ n) (dr : Ext (F P)) (r : RndC (F P))
    (ht : PlSpec h v dr r) :
    decodeItems [.e, .e] (v.toList.map wordOf) = [.e (extWordsOf r.sent[0]), .e (extWordsOf r.sent[1])] := by
  rw [dec6 v h, ht.1, ht.2.1]
  rfl

variable {mp : HeadMergeP}

theorem hmE (mp : HeadMergeP) : 0 + 3 ≤ msgWords (dE mp) := by simp [msgWords, dE]
theorem hmP (mp : HeadMergeP) : 6 ≤ msgWords (dP mp) := by simp [msgWords, dP]
theorem hmY (mp : HeadMergeP) : 0 + 3 ≤ msgWords (dY mp) := by simp [msgWords, dY]
theorem hmV : 0 + 3 ≤ msgWords dV := by simp [msgWords, dV]

/-- **What the link gadget proves** of the reader cells `rd` and the transcript cells `tr`. -/
structure TSpec (rd : RdC mp (F P)) (tr : TrC mp.lay.lk (F P)) : Prop where
  mu : ElSpec 0 (hmE mp) rd.e.msg tr.mu
  eps : el0 rd.e.drawn.elems = tr.eps
  plain : ∀ k (hk : k < mp.lay.lk), PlSpec (hmP mp) rd.p[k].msg (el0 rd.p[k].drawn.elems) tr.rs[k]
  sY : ElSpec 0 (hmY mp) rd.y.msg tr.sY
  beta : el0 rd.y.drawn.elems = tr.beta
  vEnd : ElSpec 0 hmV rd.v.msg tr.vEnd

/-! ## 3. The rows' views under `TSpec` -/

theorem vec2 {α : Type} (v : Vector α 2) : v.toList = [v[0], v[1]] := by
  rcases v with ⟨⟨l⟩, h⟩
  match l, h with
  | [_, _], _ => rfl

theorem items_B : (dB mp).items = [] := by simp [dB, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem items_E : (dE mp).items = [.e] := by simp [dE, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem items_P : (dP mp).items = [.e, .e] := by simp [dP, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem items_Y : (dY mp).items = [.e] := by simp [dY, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem items_V : dV.items = [.e] := by simp [dV, Fmt.DeclaredRound.items, Fmt.Entry.cut]

theorem nd_vB (x : RCd (dB mp) (F P)) :
    noDigest (vOf x) = ⟨[], ⟨[extWordsOf (el0 x.drawn.elems)], [], [], none⟩⟩ := by
  simp only [noDigest, vOf, roundViewOf, drawnOf, items_B, decodeItems, List.filter_nil]
  rw [vec1 x.drawn.elems rfl, vec0 x.drawn.poss rfl, vec0 x.drawn.trits rfl]
  rfl

theorem nd_vE (x : RCd (dE mp) (F P)) (t : Ext (F P)) (ht : ElSpec 0 (hmE mp) x.msg t) :
    noDigest (vOf x) = ⟨[.e (extWordsOf t)], ⟨[extWordsOf (el0 x.drawn.elems)], [], [], none⟩⟩ := by
  simp only [noDigest, vOf, roundViewOf, drawnOf, items_E]
  rw [dec3E x.msg (hmE mp) t ht, vec1 x.drawn.elems rfl, vec0 x.drawn.poss rfl,
    vec0 x.drawn.trits rfl]
  rfl

theorem nd_vY (x : RCd (dY mp) (F P)) (t : Ext (F P)) (ht : ElSpec 0 (hmY mp) x.msg t) :
    noDigest (vOf x) = ⟨[.e (extWordsOf t)], ⟨[extWordsOf (el0 x.drawn.elems)], [], [], none⟩⟩ := by
  simp only [noDigest, vOf, roundViewOf, drawnOf, items_Y]
  rw [dec3E x.msg (hmY mp) t ht, vec1 x.drawn.elems rfl, vec0 x.drawn.poss rfl,
    vec0 x.drawn.trits rfl]
  rfl

theorem nd_vV (x : RCd dV (F P)) (t : Ext (F P)) (ht : ElSpec 0 hmV x.msg t) :
    noDigest (vOf x) = ⟨[.e (extWordsOf t)], ⟨[], [], [], none⟩⟩ := by
  simp only [noDigest, vOf, roundViewOf, drawnOf, items_V]
  rw [dec3E x.msg hmV t ht, vec0 x.drawn.elems rfl, vec0 x.drawn.poss rfl, vec0 x.drawn.trits rfl]
  rfl

theorem nd_vP (x : RCd (dP mp) (F P)) (r : RndC (F P))
    (h : PlSpec (hmP mp) x.msg (el0 x.drawn.elems) r) :
    noDigest (vOf x) = ⟨[.e (extWordsOf r.sent[0]), .e (extWordsOf r.sent[1])],
      ⟨[extWordsOf r.r], [], [], none⟩⟩ := by
  simp only [noDigest, vOf, roundViewOf, drawnOf, items_P]
  rw [dec6E x.msg (hmP mp) _ r h, vec1 x.drawn.elems rfl, vec0 x.drawn.poss rfl,
    vec0 x.drawn.trits rfl, ← h.2.2]
  rfl

/-! ## 4. The tape -/

theorem rS_E (a b : Fmt.Ext) :
    roundS ⟨[.e a], ⟨[b], [], [], none⟩⟩ (dE mp).entry =
      some ⟨some RoundName.pscEpsilon.name, 0, 0, [OnBytes.E.ofTriple a], [OnBytes.E.ofTriple b]⟩ := by
  simp [roundS, elemsOf, dE, kindAsked] <;> try decide

theorem rS_P (a a' b : Fmt.Ext) :
    roundS ⟨[.e a, .e a'], ⟨[b], [], [], none⟩⟩ (dP mp).entry =
      some ⟨some RoundName.pscRound.name, 0, 0, [OnBytes.E.ofTriple a, OnBytes.E.ofTriple a'],
        [OnBytes.E.ofTriple b]⟩ := by
  simp [roundS, elemsOf, dP, kindAsked] <;> try decide

theorem rS_Y (a b : Fmt.Ext) :
    roundS ⟨[.e a], ⟨[b], [], [], none⟩⟩ (dY mp).entry =
      some ⟨some RoundName.pscY.name, 1, 0, [OnBytes.E.ofTriple a], [OnBytes.E.ofTriple b]⟩ := by
  simp [roundS, elemsOf, dY, kindAsked] <;> try decide

theorem rS_V (a : Fmt.Ext) :
    roundS ⟨[.e a], ⟨[], [], [], none⟩⟩ dV.entry =
      some ⟨some RoundName.pscValues.name, 0, 0, [OnBytes.E.ofTriple a], []⟩ := by
  simp [roundS, elemsOf, dV, kindAsked] <;> try decide

theorem mergeTapeE_cons {r : Fmt.RoundView} {rs : List Fmt.RoundView} {e : Fmt.Entry}
    {es : List Fmt.Entry} {t : OnBytes.K.Kc.Tape}
    (h1 : batchEntryB e = true) (h2 : batchRoundB e r = true) (h3 : tapeS rs es = some t) :
    mergeTapeE (r :: rs) (e :: es) = .ok (flatOf r (some e) :: t) := by
  simp [mergeTapeE, h1, h2, h3, need, named, bind, Except.bind, pure, Except.pure]

theorem tapeS_cons' {r : Fmt.RoundView} {rs : List Fmt.RoundView} {e : Fmt.Entry}
    {es : List Fmt.Entry} {x : FlatRound} {t : OnBytes.K.Kc.Tape}
    (h1 : roundS r e = some x) (h2 : tapeS rs es = some t) :
    tapeS (r :: rs) (e :: es) = some (x :: t) := by
  simp [tapeS, h1, h2]

/-- **The plain rounds' views make the plain rounds of the tape.** -/
theorem tapeS_plain : ∀ (ps : List (RCd (dP mp) (F P))) (qs : List (RndC (F P))),
    ps.length = qs.length →
    (∀ j (h1 : j < ps.length) (h2 : j < qs.length), PlSpec (hmP mp) ps[j].msg (el0 ps[j].drawn.elems) qs[j]) →
    ∀ {R : List Fmt.RoundView} {E : List Fmt.Entry} {T : OnBytes.K.Kc.Tape}, tapeS R E = some T →
    tapeS ((ps.map vOf).map noDigest ++ R) (List.replicate ps.length (dP mp).entry ++ E) =
      some (qs.map (fun y => rnd (y.sent.toList.map eOfExt, eOfExt y.r)) ++ T)
  | [], [], _, _, _, _, _, hT => by simpa using hT
  | x :: ps, q :: qs, hl, hs, R, E, T, hT => by
    have h0 := hs 0 (by simp) (by simp)
    have ih := tapeS_plain ps qs (by simpa using hl)
      (fun j h1 h2 => hs (j + 1) (by simpa using h1) (by simpa using h2)) hT
    simp only [List.map_cons, List.cons_append, List.length_cons, List.replicate_succ]
    rw [tapeS_cons' (by rw [nd_vP x q h0]; exact rS_P _ _ _) ih]
    simp only [rnd]
    rw [vec2 q.sent]
    rfl
  | [], _ :: _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _, _ => by simp at hl

/-- **`TapeLink`'s `sound`, at the value level**: under `TSpec`, the rows' views (digests dropped)
under K11's entries are the tape of the transcript cells, `rho` the batching round's draw. -/
theorem tape_of (rd : RdC mp (F P)) (tr : TrC mp.lay.lk (F P)) (h : TSpec rd tr) :
    mergeTapeE ((viewsOf mp rd).map noDigest) (mergeEntries mp.lay.lk 1 mp.work) =
      .ok (tape (trOf (eOfExt (el0 rd.b.drawn.elems)) tr)) := by
  have hEnt : mergeEntries mp.lay.lk 1 mp.work = (dB mp).entry :: (dE mp).entry ::
      (List.replicate mp.lay.lk (dP mp).entry ++ [(dY mp).entry, dV.entry]) := rfl
  have hT : tapeS [noDigest (vOf rd.y), noDigest (vOf rd.v)] [(dY mp).entry, dV.entry] =
      some (tail (trOf (eOfExt (el0 rd.b.drawn.elems)) tr)) := by
    rw [nd_vY _ _ h.sY, nd_vV _ _ h.vEnd, tapeS_cons' (rS_Y _ _) (tapeS_cons' (rS_V _) rfl)]
    simp only [tail, trOf, ← h.beta]
    rfl
  have hP := tapeS_plain rd.p.toList tr.rs.toList (by simp)
    (fun j h1 h2 => by simpa using h.plain j (by simpa using h1)) hT
  rw [show rd.p.toList.length = mp.lay.lk by simp] at hP
  rw [hEnt]
  simp only [viewsOf, List.map_cons, List.map_append, List.map_nil]
  rw [mergeTapeE_cons (by simp only [batchEntryB, dB] <;> try decide) (by rw [nd_vB]; rfl)
    (tapeS_cons' (by rw [nd_vE _ _ h.mu]; exact rS_E _ _) hP), nd_vB]
  simp only [tape, trOf, flatOf, List.map_map, ← h.eps]
  rfl

end FlashVerify.Lane.Head.K11Wire
