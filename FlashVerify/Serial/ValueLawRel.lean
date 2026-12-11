import FlashVerify.Serial.ValueLaw
import FlashVerify.Contract.BlobW

/-!
# The value law's `Rel` (value law r2/r2b §3, generic cells; 4.4, draft)

r2's generic form for a lane's own cells (`docs/lane-notes/value-law-r2.md` §3), with the hist behind
**one handle** (r2b §4, `StateRelR.withWitH`, `Contract/BlobW.lean`):

* **`firstPartingE`**: the first chain's parting on the erased view (`firstCore ∘ eraseForms`,
  `firstRest`), strict up to `ErasedEq` (`erasedEq_firstParting`).
* **`FirstRelW`**: `wholeRelE CC absCore firstPartingE (InvF …)` beside one hist handle, the hist
  `Allows`ed by the tie `FormTie`. The recipe parts (`Parts`: `recipeV`, `openRowV`, `sampleRowV`),
  the hist split `ws : WitSplit (Hist NL StageH) k Unit`, `ShapeOk`/`RowsValid` and the cells
  (`CC`/`absCore`, `HC`/`absH`) are parameters.
* **`firstRelW_unique`** (`ErasedEq s s' ∨ HashCollision`); **`firstRelW_hist`** (one hist ties both
  states); **`firstRelW_vals`** (equal form values at every position); **`firstRelW_read`** (a
  consumer holding the blob handles gets a tied hist they pin); `firstRelW_core`, `firstRelW_inv`.
  The hist's cell part is any `Wc` with injective bytes `cb` (`Unit` with empty bytes is r2b's form).
* **Steps** (§9): `firstRelW_step` (rest kept, new core, `InvF s'`, tie moved to a new hist behind new
  hist cells), `firstRelW_step_id`, and `firstRelW_step_open` (a move changing only blobs `T`; the new
  handle from the opened `hd`), with `WitSplit.handleC_move`.
* **`histWit en : WitSplit (Hist NL StageH) (NL + 2) HistCell`**: blob `i < NL` is closed link `i`
  (`none` the empty blob), blob `NL` the door, blob `NL + 1` the stages (Prox's; added so that `inj`
  holds), cell part `(cur.pos, cur.seeds)`; encoders in `HistEnc`. The moves `close n l`,
  `Hist.setCur` (K2), `Hist.setDoor`, and `firstRelW_step_close/_setCur/_setDoor`.
* **Transport** (§9): `formTie_mono` (untouched steps, frame copies), `formTie_same`,
  `formTie_mono_new` (new forms tied by the lane's move, a hypothesis), `orderAll_mono`,
  `shapeOkAll_mono` (`ShapeOkAll`), `invF_iff`, `invF_same`. `carriedOf_linear` is not stated yet.

Checked 12 Nov: single-file `lean` on scratch oleans; axioms standard. Listed in
`FlashVerify/Axioms/State.lean`; no full `lake build` yet.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.ValueLaw

open FlashVerify.Pilot
open FlashVerify.Contract
open FlashVerify.Serial
open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Batch.K10Delta (DeltaRaw)

/-- **The strict cut on the erased view**: the erased core and the rest (`firstRest` ignores the
forms, `firstRest_eraseForms`), one to one up to `ErasedEq`. -/
def firstPartingE : Parting S FirstCore FirstRest ErasedEq where
  get s := firstCore (eraseForms s)
  other := firstRest
  inj _ _ hc hr := erasedEq_firstParting hc hr

/-- The view reads the erased state only. -/
theorem firstPartingE_view_erase (s : S) :
    firstPartingE.view (eraseForms s) = firstPartingE.view s := by
  simp only [Parting.view, firstPartingE, eraseForms_idem, firstRest_eraseForms]

/-- **A moved witness's one handle**: if `w'` changes only the blobs in `T` from a witness pinned
by `hd`, its handle is `hd` with those handles replaced. -/
theorem WitSplit.handleC_move {W Wc : Type} {k : Nat} (H : CutHashI) (ws : WitSplit W k Wc)
    (cb : Wc → ByteArray) {w w' : W} {hd : Fin k → ByteArray} {wc : Wc} (hp : ws.Pins H hd wc w)
    (T : Fin k → Prop) [DecidablePred T] (hT : ∀ i, ¬ T i → ws.blob w' i = ws.blob w i) :
    ws.handleC H cb w' =
      H.hash (Fmt.cat (List.ofFn fun i => if T i then H.hash (ws.blob w' i) else hd i) ++
        cb (ws.cell w')) := by
  have e : (fun i => H.hash (ws.blob w' i)) = fun i => if T i then H.hash (ws.blob w' i) else hd i := by
    funext i
    by_cases hi : T i
    · rw [if_pos hi]
    · rw [if_neg hi, hT i hi, hp.2 i]
  show H.hash (Fmt.cat (List.ofFn fun i => H.hash (ws.blob w' i)) ++ cb (ws.cell w')) = _
  rw [e]

section Rel

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → FirstCore)
  (ShapeOk : S → FPos → OnBytes.Form → Prop) (RowsValid : S → Prop)
  (H : CutHashI) (hH : H.InStatement)
  (formVals : OnBytes.Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl)
  {k : Nat} {Wc : Type} (ws : WitSplit (Hist NL StageH) k Wc) (cb : Wc → ByteArray)
  (HC : TypeMap) [ProvableType HC] (absH : HC (F P) → ByteArray)

/-- **The value law's `Rel` (generic cells)**: the core cells and the rest's log cells represent
the erased view (`wholeRelE` on `firstPartingE`), the state satisfies `InvF`, and one hist handle
pins a hist that ties every stored form's values (`FormTie`). -/
def FirstRelW : StateRelR S ErasedEq :=
  (wholeRelE CC absCore firstPartingE (InvF ShapeOk RowsValid)).withWitH H hH ws
    cb HC absH (fun s hi => FormTie formVals Pt pl hi s)

/-- `FirstRelW` unfolded. -/
theorem firstRelW_rel_iff {x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Cells (F P)} {s : S} :
    (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s ↔
      (wholeRelE CC absCore firstPartingE (InvF ShapeOk RowsValid)).Rel x.1 s ∧
        ∃ h, FormTie formVals Pt pl h s ∧ absH x.2 = ws.handleC H cb h :=
  Iff.rfl

/-- **`firstRelW_unique`**: two states behind the same cells are equal after erasing, or a
`HashCollision`. -/
theorem firstRelW_unique
    (x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Cells (F P))
    {s s' : S}
    (h : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s)
    (h' : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s') :
    ErasedEq s s' ∨ HashCollision :=
  (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).unique x s s' h h'

/-- The core cells read the erased core. -/
theorem firstRelW_core
    {x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Cells (F P)}
    {s : S} (h : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s) :
    absCore x.1.1 = firstCore (eraseForms s) :=
  wholeRelE_core CC absCore firstPartingE (InvF ShapeOk RowsValid) h.1

/-- The represented state satisfies `InvF`. -/
theorem firstRelW_inv
    {x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Cells (F P)}
    {s : S} (h : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s) :
    InvF ShapeOk RowsValid s :=
  h.1.2

/-- **One hist ties both states**: two states behind the same cells are equal after erasing and
tied by one hist, or a `HashCollision`. -/
theorem firstRelW_hist (hcb : Function.Injective cb)
    (x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Cells (F P))
    {s s' : S}
    (h : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s)
    (h' : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s') :
    (ErasedEq s s' ∧ ∃ hi, FormTie formVals Pt pl hi s ∧ FormTie formVals Pt pl hi s') ∨
      HashCollision := by
  rcases firstRelW_unique CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH x h h'
    with he | c
  · obtain ⟨-, w, hw, hx⟩ := h
    obtain ⟨-, w', hw', hx'⟩ := h'
    rcases StateRelR.withWitH_wit_unique _ H hH ws cb hcb
        HC absH (fun s hi => FormTie formVals Pt pl hi s) (x := x) hx hx' with rfl | c
    · exact Or.inl ⟨he, w, hw, hw'⟩
    · exact Or.inr c
  · exact Or.inr c

/-- **`firstRelW_vals`**: two states behind the same cells are equal after erasing and their stored
forms have equal values at every position, or a `HashCollision`. -/
theorem firstRelW_vals (hcb : Function.Injective cb)
    (x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Cells (F P))
    {s s' : S}
    (h : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s)
    (h' : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s') :
    (ErasedEq s s' ∧ ∀ p c c', formAt s p = some c → formAt s' p = some c' →
        formVals c = formVals c') ∨ HashCollision := by
  rcases firstRelW_hist CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH hcb x h h'
    with ⟨he, hi, t, t'⟩ | c
  · refine Or.inl ⟨he, fun p c c' hc hc' => ?_⟩
    rw [t p c hc, t' p c' hc']
    have he' : eraseForms s = eraseForms s' := he
    rw [he']
  · exact Or.inr c

/-- **`firstRelW_read`**: a consumer holding blob handles `hd` (32 bytes each) that hash to the hist
handle gets a hist that ties the state and that they pin, or a `HashCollision`. -/
theorem firstRelW_read (hcb : Function.Injective cb)
    {x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Cells (F P)}
    {s : S} (h : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s)
    {hd : Fin k → ByteArray} (hsz : ∀ i, (hd i).size = 32)
    {wc : Wc} (hx : absH x.2 = H.hash (Fmt.cat (List.ofFn hd) ++ cb wc)) :
    (∃ hi, FormTie formVals Pt pl hi s ∧ ws.Pins H hd wc hi) ∨ HashCollision :=
  StateRelR.withWitH_read _ H hH ws cb hcb HC absH
    (fun s hi => FormTie formVals Pt pl hi s) h hsz hx

/-- **`firstRelW_step`**: a step that keeps the rest, writes new core cells `c'` that read the new
erased core, re-establishes `InvF`, and moves the tie to a hist `w` behind new hist cells `y`. -/
theorem firstRelW_step
    {x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Cells (F P)} {s : S} (h : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s) (s' : S) (hrest : firstRest s' = firstRest s)
    (c' : CC (F P)) (hc : absCore c' = firstCore (eraseForms s'))
    (hI : InvF ShapeOk RowsValid s') (w : Hist NL StageH) (ht : FormTie formVals Pt pl w s')
    (y : HC (F P)) (hy : absH y = ws.handleC H cb w) :
    (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel ((c', x.1.2), y) s' :=
  ⟨wholeRelE_frame CC absCore firstPartingE (InvF ShapeOk RowsValid) s' h.1 hrest c' hc hI,
    w, ht, hy⟩

/-- **The step with the hist unchanged** (`f = id`): the hist cells carry over. -/
theorem firstRelW_step_id
    {x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Cells (F P)} {s : S} (h : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s) (s' : S) (hrest : firstRest s' = firstRest s)
    (c' : CC (F P)) (hc : absCore c' = firstCore (eraseForms s'))
    (hI : InvF ShapeOk RowsValid s')
    (hT : ∀ hi, FormTie formVals Pt pl hi s → FormTie formVals Pt pl hi s') :
    (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel ((c', x.1.2), x.2) s' := by
  have h0 := h
  obtain ⟨-, w, ht, hx⟩ := h0
  exact firstRelW_step CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH h s' hrest
    c' hc hI w (hT w ht) x.2 hx

/-- **The step with the hist moved by `f`, opened**: a consumer holding the blob handles `hd` and
the cell part `wc` behind the hist cells, and a move `f` that changes only the blobs in `T` (to
`nb`) and sends cell part `wc` to `wc'`, writes the new hist cells `y` from `hd` with the
changed handles replaced. The tie moves along `f` (`hT`). -/
theorem firstRelW_step_open (hcb : Function.Injective cb)
    {x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Cells (F P)} {s : S} (h : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel x s) {hd : Fin k → ByteArray}
    (hsz : ∀ i, (hd i).size = 32) {wc : Wc} (hx : absH x.2 = H.hash (Fmt.cat (List.ofFn hd) ++ cb wc))
    (s' : S) (hrest : firstRest s' = firstRest s)
    (c' : CC (F P)) (hc : absCore c' = firstCore (eraseForms s'))
    (hI : InvF ShapeOk RowsValid s') (f : Hist NL StageH → Hist NL StageH)
    (hT : ∀ hi, FormTie formVals Pt pl hi s → FormTie formVals Pt pl (f hi) s')
    (T : Fin k → Prop) [DecidablePred T] (nb : Fin k → ByteArray) (wc' : Wc)
    (hmove : ∀ hi, (∀ i, ¬ T i → ws.blob (f hi) i = ws.blob hi i) ∧
      (∀ i, T i → ws.blob (f hi) i = nb i))
    (hcell : ∀ hi, ws.cell hi = wc → ws.cell (f hi) = wc')
    (y : HC (F P))
    (hy : absH y = H.hash (Fmt.cat (List.ofFn fun i => if T i then H.hash (nb i) else hd i) ++ cb wc')) :
    (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH).Rel ((c', x.1.2), y) s' ∨ HashCollision := by
  rcases firstRelW_read CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH hcb h hsz hx
    with ⟨w, ht, hp⟩ | c
  · refine Or.inl (firstRelW_step CC absCore ShapeOk RowsValid H hH formVals Pt pl ws cb HC absH h
      s' hrest c' hc hI (f w) (hT w ht) y ?_)
    rw [hy, WitSplit.handleC_move H ws cb hp T (hmove w).1]
    have e1 : (fun i => if T i then H.hash (ws.blob (f w) i) else hd i) =
        fun i => if T i then H.hash (nb i) else hd i := by
      funext i
      by_cases hi : T i
      · rw [if_pos hi, if_pos hi, (hmove w).2 i hi]
      · rw [if_neg hi, if_neg hi]
    rw [e1, hcell w hp.1]
  · exact Or.inr c

end Rel

/-! ## The hist split `histWit` (r2b §4) -/

/-- **The hist's encoders** (parameters): a closed link's blob (never empty, so `none` is the empty
blob, a public constant), the door blob and the stages blob (Prox's), each one to one. -/
structure HistEnc (StageH : Type) where
  link : LinkH → ByteArray
  link_inj : Function.Injective link
  link_ne : ∀ l, link l ≠ ByteArray.empty
  door : Option (List DeltaRaw) → ByteArray
  door_inj : Function.Injective door
  stages : List StageH → ByteArray
  stages_inj : Function.Injective stages

namespace HistEnc

variable {StageH : Type}

/-- Blob of a closed slot: `none` is the empty blob. -/
def closedB (en : HistEnc StageH) : Option LinkH → ByteArray
  | none => ByteArray.empty
  | some l => en.link l

theorem closedB_inj (en : HistEnc StageH) : Function.Injective en.closedB := by
  intro a b e
  cases a with
  | none => cases b with
    | none => rfl
    | some l' => exact absurd e.symm (en.link_ne l')
  | some l => cases b with
    | none => exact absurd e (en.link_ne l)
    | some l' => exact congrArg some (en.link_inj e)

end HistEnc

/-- The hist's cell part: the open link's positions and seeds. -/
abbrev HistCell := Option OnBytes.Positions × List OnBytes.E

/-- Blob index of closed link `n`. -/
def linkIdx {NL : Nat} (n : Fin NL) : Fin (NL + 2) := ⟨n.val, by omega⟩
/-- Blob index of the door. -/
def doorIdx (NL : Nat) : Fin (NL + 2) := ⟨NL, by omega⟩
/-- Blob index of the stages. -/
def stagesIdx (NL : Nat) : Fin (NL + 2) := ⟨NL + 1, by omega⟩

theorem linkIdx_ne_doorIdx {NL : Nat} (n : Fin NL) : linkIdx n ≠ doorIdx NL :=
  fun e => absurd (congrArg Fin.val e) (Nat.ne_of_lt n.isLt)

section HistWit

variable {NL : Nat} {StageH : Type}

/-- The hist's blobs: `i < NL` closed link `i`, then the door, then the stages. -/
def histBlob (en : HistEnc StageH) (h : Hist NL StageH) (i : Fin (NL + 2)) : ByteArray :=
  if hi : i.val < NL then en.closedB (h.closed ⟨i.val, hi⟩)
  else if i.val = NL then en.door h.cur.door else en.stages h.stages

/-- **`histWit`**: the hist's `NL + 2` blobs and its cell part `(cur.pos, cur.seeds)`. -/
def histWit (en : HistEnc StageH) : WitSplit (Hist NL StageH) (NL + 2) HistCell where
  blob := histBlob en
  cell h := (h.cur.pos, h.cur.seeds)
  inj w w' hb hc := by
    have hcl : w.closed = w'.closed := funext fun n => en.closedB_inj (by
      have e := congrFun hb (linkIdx n)
      simpa [histBlob, linkIdx, n.isLt] using e)
    have hd : w.cur.door = w'.cur.door := en.door_inj (by
      have e := congrFun hb (doorIdx NL)
      simpa [histBlob, doorIdx] using e)
    have hs : w.stages = w'.stages := en.stages_inj (by
      have e := congrFun hb (stagesIdx NL)
      simpa [histBlob, stagesIdx] using e)
    rcases w with ⟨cl, ⟨p, se, d⟩, st⟩
    rcases w' with ⟨cl', ⟨p', se', d'⟩, st'⟩
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only at hcl hd hs
    subst hcl hd hs
    rfl

/-- K2's move: the open link's positions and seeds are drawn, the door not yet written. -/
def Hist.setCur (h : Hist NL StageH) (pos : Option OnBytes.Positions) (seeds : List OnBytes.E) :
    Hist NL StageH :=
  { h with cur := ⟨pos, seeds, none⟩ }

/-- The door's move: the door rows' Δs are written. -/
def Hist.setDoor (h : Hist NL StageH) (D : List DeltaRaw) : Hist NL StageH :=
  { h with cur := { h.cur with door := some D } }

/-- Closing link `n` changes blob `n` and the door blob only. -/
theorem histWit_close_move (en : HistEnc StageH) (n : Fin NL) (l : LinkH) (hi : Hist NL StageH) :
    (∀ i, ¬ (i = linkIdx n ∨ i = doorIdx NL) →
      (histWit en).blob (hi.close n l) i = (histWit en).blob hi i) ∧
    (∀ i, (i = linkIdx n ∨ i = doorIdx NL) →
      (histWit en).blob (hi.close n l) i = if i = doorIdx NL then en.door none else en.link l) := by
  constructor
  · intro i hni
    show histBlob en (hi.close n l) i = histBlob en hi i
    unfold histBlob Hist.close
    dsimp only
    split_ifs with ha hb
    · rw [Function.update_of_ne]
      intro e
      exact hni (Or.inl (Fin.ext (show i.val = n.val from congrArg Fin.val e)))
    · exact absurd (Or.inr (Fin.ext hb)) hni
    · rfl
  · rintro i (rfl | rfl)
    · rw [if_neg (linkIdx_ne_doorIdx n)]
      show histBlob en (hi.close n l) (linkIdx n) = _
      simp [histBlob, linkIdx, Hist.close, HistEnc.closedB]
    · rw [if_pos rfl]
      show histBlob en (hi.close n l) (doorIdx NL) = _
      simp [histBlob, doorIdx, Hist.close]

/-- K2's move changes the door blob only. -/
theorem histWit_setCur_move (en : HistEnc StageH) (pos : Option OnBytes.Positions)
    (seeds : List OnBytes.E) (hi : Hist NL StageH) :
    (∀ i, ¬ (i = doorIdx NL) → (histWit en).blob (hi.setCur pos seeds) i = (histWit en).blob hi i) ∧
    (∀ i, i = doorIdx NL → (histWit en).blob (hi.setCur pos seeds) i = en.door none) := by
  constructor
  · intro i hni
    show histBlob en (hi.setCur pos seeds) i = histBlob en hi i
    unfold histBlob Hist.setCur
    dsimp only
    split_ifs with ha hb
    · rfl
    · exact absurd (Fin.ext hb) hni
    · rfl
  · rintro i rfl
    show histBlob en (hi.setCur pos seeds) (doorIdx NL) = _
    simp [histBlob, doorIdx, Hist.setCur]

/-- The door's move changes the door blob only. -/
theorem histWit_setDoor_move (en : HistEnc StageH) (D : List DeltaRaw) (hi : Hist NL StageH) :
    (∀ i, ¬ (i = doorIdx NL) → (histWit en).blob (hi.setDoor D) i = (histWit en).blob hi i) ∧
    (∀ i, i = doorIdx NL → (histWit en).blob (hi.setDoor D) i = en.door (some D)) := by
  constructor
  · intro i hni
    show histBlob en (hi.setDoor D) i = histBlob en hi i
    unfold histBlob Hist.setDoor
    dsimp only
    split_ifs with ha hb
    · rfl
    · exact absurd (Fin.ext hb) hni
    · rfl
  · rintro i rfl
    show histBlob en (hi.setDoor D) (doorIdx NL) = _
    simp [histBlob, doorIdx, Hist.setDoor]

end HistWit

/-! ## The step for the four hist moves under `histWit` -/

section Moves

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → FirstCore)
  (ShapeOk : S → FPos → OnBytes.Form → Prop) (RowsValid : S → Prop)
  (H : CutHashI) (hH : H.InStatement)
  (formVals : OnBytes.Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl)
  (en : HistEnc StageH) (cellB : HistCell → ByteArray) (hcb : Function.Injective cellB)
  (HC : TypeMap) [ProvableType HC] (absH : HC (F P) → ByteArray)
  {x : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl (histWit en) cellB HC absH).Cells (F P)} {s : S} (h : (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl (histWit en) cellB HC absH).Rel x s) {hd : Fin (NL + 2) → ByteArray}
  (hsz : ∀ i, (hd i).size = 32) {wc : HistCell}
  (hx : absH x.2 = H.hash (Fmt.cat (List.ofFn hd) ++ cellB wc))
  (s' : S) (hrest : firstRest s' = firstRest s)
  (c' : CC (F P)) (hc : absCore c' = firstCore (eraseForms s'))
  (hI : InvF ShapeOk RowsValid s') (y : HC (F P))

include hcb h hsz hx hrest hc hI

/-- **K10's step: closing link `n` with blob `l`.** The new hist cells hash `hd` with blob `n`'s
and the door's handles replaced, and the cell part reset. -/
theorem firstRelW_step_close (n : Fin NL) (l : LinkH)
    (hT : ∀ hi, FormTie formVals Pt pl hi s → FormTie formVals Pt pl (hi.close n l) s')
    (hy : absH y = H.hash (Fmt.cat (List.ofFn fun i =>
      if (i = linkIdx n ∨ i = doorIdx NL) then
        H.hash (if i = doorIdx NL then en.door none else en.link l) else hd i) ++ cellB (none, []))) :
    (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl (histWit en) cellB HC absH).Rel ((c', x.1.2), y) s' ∨ HashCollision :=
  firstRelW_step_open CC absCore ShapeOk RowsValid H hH formVals Pt pl (histWit en) cellB HC absH
    hcb h hsz hx s' hrest c' hc hI (fun hi => hi.close n l) hT _ _ _
    (histWit_close_move en n l) (fun _ _ => rfl) y hy

/-- **K2's step**: the open link's positions and seeds are drawn. -/
theorem firstRelW_step_setCur (pos : Option OnBytes.Positions) (seeds : List OnBytes.E)
    (hT : ∀ hi, FormTie formVals Pt pl hi s → FormTie formVals Pt pl (hi.setCur pos seeds) s')
    (hy : absH y = H.hash (Fmt.cat (List.ofFn fun i =>
      if i = doorIdx NL then H.hash (en.door none) else hd i) ++ cellB (pos, seeds))) :
    (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl (histWit en) cellB HC absH).Rel ((c', x.1.2), y) s' ∨ HashCollision :=
  firstRelW_step_open CC absCore ShapeOk RowsValid H hH formVals Pt pl (histWit en) cellB HC absH
    hcb h hsz hx s' hrest c' hc hI (fun hi => hi.setCur pos seeds) hT (fun i => i = doorIdx NL)
    (fun _ => en.door none) (pos, seeds) (histWit_setCur_move en pos seeds) (fun _ _ => rfl) y hy

/-- **The door's step**: the door rows' Δs are written. -/
theorem firstRelW_step_setDoor (D : List DeltaRaw)
    (hT : ∀ hi, FormTie formVals Pt pl hi s → FormTie formVals Pt pl (hi.setDoor D) s')
    (hy : absH y = H.hash (Fmt.cat (List.ofFn fun i =>
      if i = doorIdx NL then H.hash (en.door (some D)) else hd i) ++ cellB wc)) :
    (FirstRelW CC absCore ShapeOk RowsValid H hH formVals Pt pl (histWit en) cellB HC absH).Rel ((c', x.1.2), y) s' ∨ HashCollision :=
  firstRelW_step_open CC absCore ShapeOk RowsValid H hH formVals Pt pl (histWit en) cellB HC absH
    hcb h hsz hx s' hrest c' hc hI (fun hi => hi.setDoor D) hT (fun i => i = doorIdx NL)
    (fun _ => en.door (some D)) wc (histWit_setDoor_move en D) (fun _ e => e) y hy

end Moves

/-! ## Transport of the tie and the invariant (§9) -/

section Transport

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  (formVals : OnBytes.Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl)

/-- **`formTie_mono`**: every form of `s'` is a form of `s` at a position whose slot has the same
values (under `h` and `h'`): the tie moves from `(h, s)` to `(h', s')`. Covers untouched steps
(`q = p`) and the frame copies (`q` the copied position, same `link`). -/
theorem formTie_mono {h h' : Hist NL StageH} {s s' : S}
    (hmap : ∀ p c, formAt s' p = some c → ∃ q, formAt s q = some c ∧
      valueOf Pt pl (slotOf (eraseForms s) q) h = valueOf Pt pl (slotOf (eraseForms s') p) h')
    (ht : FormTie formVals Pt pl h s) : FormTie formVals Pt pl h' s' := by
  intro p c hc
  obtain ⟨q, hq, hv⟩ := hmap p c hc
  rw [ht q c hq, hv]

/-- **An untouched step**: same forms at the same positions, same slots, same hist. -/
theorem formTie_same {h : Hist NL StageH} {s s' : S}
    (hf : ∀ p, formAt s' p = formAt s p)
    (hs : ∀ p c, formAt s' p = some c → slotOf (eraseForms s') p = slotOf (eraseForms s) p)
    (ht : FormTie formVals Pt pl h s) : FormTie formVals Pt pl h s' :=
  formTie_mono formVals Pt pl (fun p c hc => ⟨p, (hf p) ▸ hc, by rw [hs p c hc]⟩) ht

/-- **A step that adds forms**: forms of `s'` that come from `s` (same slot values) keep their tie;
the new ones are tied by the lane's move `hnew` (`formTie_close`/`_switch`/`_door` shapes). -/
theorem formTie_mono_new {h h' : Hist NL StageH} {s s' : S}
    (hmap : ∀ p c, formAt s' p = some c →
      (∃ q, formAt s q = some c ∧
        valueOf Pt pl (slotOf (eraseForms s) q) h = valueOf Pt pl (slotOf (eraseForms s') p) h') ∨
      formVals c = valueOf Pt pl (slotOf (eraseForms s') p) h')
    (ht : FormTie formVals Pt pl h s) : FormTie formVals Pt pl h' s' := by
  intro p c hc
  rcases hmap p c hc with ⟨q, hq, hv⟩ | hn
  · rw [ht q c hq, hv]
  · exact hn

end Transport

/-- Every stored form passes `ShapeOk` (the middle conjunct of `InvF`). -/
def ShapeOkAll (ShapeOk : S → FPos → OnBytes.Form → Prop) (s : S) : Prop :=
  ∀ p c, formAt s p = some c → ShapeOk s p c

/-- **`orderAll_mono`**: each form of `s'` is a form of `s` or is in order. -/
theorem orderAll_mono {s s' : S}
    (hmap : ∀ p c, formAt s' p = some c →
      (∃ q, formAt s q = some c) ∨ OnBytes.Slice.ProxRun.OrderForm c)
    (ho : OrderAll s) : OrderAll s' := by
  intro p c hc
  rcases hmap p c hc with ⟨q, hq⟩ | hn
  · exact ho q c hq
  · exact hn

/-- **`shapeOkAll_mono`**: each form of `s'` is a form of `s` at a position whose `ShapeOk` carries
over (same width), or passes `ShapeOk` itself. -/
theorem shapeOkAll_mono (ShapeOk : S → FPos → OnBytes.Form → Prop) {s s' : S}
    (hmap : ∀ p c, formAt s' p = some c →
      (∃ q, formAt s q = some c ∧ (ShapeOk s q c → ShapeOk s' p c)) ∨ ShapeOk s' p c)
    (hk : ShapeOkAll ShapeOk s) : ShapeOkAll ShapeOk s' := by
  intro p c hc
  rcases hmap p c hc with ⟨q, hq, hi⟩ | hn
  · exact hi (hk q c hq)
  · exact hn

/-- `InvF` is its three parts. -/
theorem invF_iff (ShapeOk : S → FPos → OnBytes.Form → Prop) (RowsValid : S → Prop) (s : S) :
    InvF ShapeOk RowsValid s ↔ OrderAll s ∧ ShapeOkAll ShapeOk s ∧ RowsValid (eraseForms s) :=
  Iff.rfl

/-- **An untouched step keeps `InvF`**: same forms at the same positions, `ShapeOk` carried
position by position, row validity kept on the erased state. -/
theorem invF_same (ShapeOk : S → FPos → OnBytes.Form → Prop) (RowsValid : S → Prop) {s s' : S}
    (hf : ∀ p, formAt s' p = formAt s p)
    (hsh : ∀ p c, formAt s p = some c → ShapeOk s p c → ShapeOk s' p c)
    (hr : RowsValid (eraseForms s) → RowsValid (eraseForms s'))
    (hI : InvF ShapeOk RowsValid s) : InvF ShapeOk RowsValid s' :=
  ⟨orderAll_mono (fun p _ hc => Or.inl ⟨p, (hf p) ▸ hc⟩) hI.1,
    shapeOkAll_mono ShapeOk (fun p c hc => Or.inl ⟨p, (hf p) ▸ hc, hsh p c ((hf p) ▸ hc)⟩) hI.2.1,
    hr hI.2.2⟩

end FlashVerify.Serial.ValueLaw
