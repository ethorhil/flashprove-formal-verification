import FlashVerify.Contract.Blob

/-!
# Witnessed blob split (value-law r2/r2b, `docs/lane-notes/value-law-r2.md` section 4)

`PartSplit` with the `k` blobs no longer a function of the state: they come from a **witness**
`w : W` (a history behind hash handles) that the state `Allows`. `WitSplit` is the witness's blobs
and its cell part, one to one together; `WitSplit.Pins` says handles and cells pin a witness.

* `PartSplitW`, `partRelW`, **`partRelW_unique`** (`E s s' ∨ HashCollision`), **`partRelW_read`**;
* `StateRelR.ofPartsW`, and `StateRelR.withWit` (a witness pinned beside any relation);
* `PartSplit.toW` (the functional case, `W := Fin k → ByteArray`) and **`partRelW_toW`**.

r2b's one-handle form (section 4): `WitSplit.handleC` (one digest over the `k` blob handles and the
cell part's bytes), `WitSplit.handle` (the `Wc := Unit` case), **`handleC_inj`** / **`handle_inj`**
(equal handles ⇒ equal witness, or a collision), **`handleC_open`** (a consumer holding the `k`
handles and the cell part gets `Pins`), and `StateRelR.withWitH` (the witness pinned by one handle).
-/

namespace FlashVerify.Contract

/-- **A witness's blobs and cell part**, one to one together. -/
structure WitSplit (W : Type) (k : ℕ) (Wc : Type) where
  blob : W → Fin k → ByteArray
  cell : W → Wc
  inj : ∀ w w', blob w = blob w' → cell w = cell w' → w = w'

/-- Handles `hd` and cell part `wc` pin the witness `w`. -/
def WitSplit.Pins {W Wc : Type} {k : ℕ} (H : CutHashI) (ws : WitSplit W k Wc)
    (hd : Fin k → ByteArray) (wc : Wc) (w : W) : Prop :=
  ws.cell w = wc ∧ ∀ i, hd i = H.hash (ws.blob w i)

/-- **Two pinned witnesses are equal, or a collision.** -/
theorem WitSplit.pins_unique {W Wc : Type} {k : ℕ} (H : CutHashI) (hH : H.InStatement)
    (ws : WitSplit W k Wc) {hd : Fin k → ByteArray} {wc : Wc} {w w' : W}
    (h : ws.Pins H hd wc w) (h' : ws.Pins H hd wc w') : w = w' ∨ HashCollision := by
  by_cases hc : HashCollision
  · exact Or.inr hc
  · refine Or.inl (ws.inj w w' (funext fun i => ?_) (h.1.trans h'.1.symm))
    rcases H.eq_or_collision (f := id) Function.injective_id ((h.2 i).symm.trans (h'.2 i)) with
      e | c
    · exact e
    · exact absurd (hH c) hc

/-- **A state split into a core, `m` logs, and a witnessed set of `k` blobs**: one to one up to
`E` given any witness both states allow. -/
structure PartSplitW (S C W Wc : Type) (m k : ℕ) (E : S → S → Prop := Eq) where
  core : S → C
  closed : S → Fin m → List ByteArray
  tail : S → Fin m → List (F P)
  wit : WitSplit W k Wc
  Allows : S → W → Prop
  inj : ∀ s s' w, core s = core s' → closed s = closed s' → tail s = tail s' →
    Allows s w → Allows s' w → E s s'

/-- **Cells represent a state with a witnessed split**: core and logs as `partRel`, and some
allowed witness pinned by the handles and the cell part `absW x`. -/
def partRelW (H : CutHashI) {Cells : TypeMap} {S C W Wc : Type} {m k : ℕ} {E : S → S → Prop}
    (abs : Cells (F P) → C) (view : Cells (F P) → PartView m k) (absW : Cells (F P) → Wc)
    (sp : PartSplitW S C W Wc m k E) (x : Cells (F P)) (s : S) : Prop :=
  sp.core s = abs x ∧ (∀ j,
    (view x).dig j = logDigest (sp.closed s j) ∧ (sp.closed s j).length = (view x).cnt j ∧
    sp.tail s j = (view x).tail j) ∧
  ∃ w, sp.Allows s w ∧ sp.wit.Pins H (view x).handle (absW x) w

theorem partRelW_unique (H : CutHashI) (hH : H.InStatement) {Cells : TypeMap} {S C W Wc : Type}
    {m k : ℕ} {E : S → S → Prop} (abs : Cells (F P) → C) (view : Cells (F P) → PartView m k)
    (absW : Cells (F P) → Wc) (sp : PartSplitW S C W Wc m k E) (x : Cells (F P)) (s s' : S)
    (h : partRelW H abs view absW sp x s) (h' : partRelW H abs view absW sp x s') :
    E s s' ∨ HashCollision := by
  by_cases hc : HashCollision
  · exact Or.inr hc
  · left
    obtain ⟨w, hw, hp⟩ := h.2.2
    obtain ⟨w', hw', hp'⟩ := h'.2.2
    have ew : w = w' := by
      rcases WitSplit.pins_unique H hH sp.wit hp hp' with e | c
      · exact e
      · exact absurd c hc
    subst ew
    refine sp.inj s s' w (h.1.trans h'.1.symm) (funext fun j => ?_) (funext fun j => ?_) hw hw'
    · rcases logDigest_inj_or_collision ((h.2.1 j).2.1.trans (h'.2.1 j).2.1.symm)
        ((h.2.1 j).1.symm.trans (h'.2.1 j).1) with he | hcol
      · exact he
      · exact absurd hcol hc
    · exact (h.2.1 j).2.2.trans (h'.2.1 j).2.2.symm

/-- **The read lemma.** A consumer holding bytes `b i` hashing to the handles `i ∈ I` gets an
allowed witness with that cell part whose blobs are those bytes, or a collision. -/
theorem partRelW_read (H : CutHashI) (hH : H.InStatement) {Cells : TypeMap} {S C W Wc : Type}
    {m k : ℕ} {E : S → S → Prop} (abs : Cells (F P) → C) (view : Cells (F P) → PartView m k)
    (absW : Cells (F P) → Wc) (sp : PartSplitW S C W Wc m k E) {x : Cells (F P)} {s : S}
    (h : partRelW H abs view absW sp x s) (I : Fin k → Prop) {b : Fin k → ByteArray}
    (hb : ∀ i, I i → (view x).handle i = H.hash (b i)) :
    (∃ w, sp.Allows s w ∧ sp.wit.cell w = absW x ∧ ∀ i, I i → sp.wit.blob w i = b i) ∨
      HashCollision := by
  by_cases hc : HashCollision
  · exact Or.inr hc
  · obtain ⟨w, hw, hc1, hc2⟩ := h.2.2
    refine Or.inl ⟨w, hw, hc1, fun i hi => ?_⟩
    rcases H.eq_or_collision (f := id) Function.injective_id ((hc2 i).symm.trans (hb i hi)) with
      e | c
    · exact e
    · exact absurd (hH c) hc

/-- **The state relation with logs and witnessed blobs.** -/
def StateRelR.ofPartsW (Cells : TypeMap) [ProvableType Cells] (H : CutHashI) (hH : H.InStatement)
    {S C W Wc : Type} {m k : ℕ} {E : S → S → Prop} (abs : Cells (F P) → C)
    (view : Cells (F P) → PartView m k) (absW : Cells (F P) → Wc)
    (sp : PartSplitW S C W Wc m k E) : StateRelR S E where
  Cells := Cells
  Rel := partRelW H abs view absW sp
  unique := partRelW_unique H hH abs view absW sp

/-- **A witness pinned beside any relation**: extra cells `HC` carry the handles and cell part;
the law is `B`'s (the witness only adds facts). -/
def StateRelR.withWit {S' : Type} {E : S' → S' → Prop} (B : StateRelR S' E) (H : CutHashI)
    (_hH : H.InStatement) {W Wc : Type} {k : ℕ} (ws : WitSplit W k Wc) (HC : TypeMap)
    [ProvableType HC] (absH : HC (F P) → (Fin k → ByteArray) × Wc) (Allows : S' → W → Prop) :
    StateRelR S' E where
  Cells := ProvablePair B.Cells HC
  Rel x s := B.Rel x.1 s ∧ ∃ w, Allows s w ∧ ws.Pins H (absH x.2).1 (absH x.2).2 w
  unique x s s' h h' := B.unique x.1 s s' h.1 h'.1

/-- **The functional case**: the witness is the state's own blobs. -/
def PartSplit.toW {S C : Type} {m k : ℕ} {E : S → S → Prop} (sp : PartSplit S C m k E) :
    PartSplitW S C (Fin k → ByteArray) Unit m k E where
  core := sp.core
  closed := sp.closed
  tail := sp.tail
  wit := { blob := id, cell := fun _ => (), inj := fun _ _ h _ => h }
  Allows s w := w = sp.blob s
  inj s s' _ hc hcl ht hw hw' := sp.inj s s' hc hcl ht (hw.symm.trans hw')

theorem partRelW_toW (H : CutHashI) {Cells : TypeMap} {S C : Type} {m k : ℕ} {E : S → S → Prop}
    (abs : Cells (F P) → C) (view : Cells (F P) → PartView m k) (sp : PartSplit S C m k E)
    (x : Cells (F P)) (s : S) :
    partRelW H abs view (fun _ => ()) sp.toW x s ↔ partRel H abs view sp x s := by
  show partRelW H abs view (fun _ => ()) sp.toW x s ↔ _
  constructor
  · rintro ⟨h1, h2, w, hw, -, hp⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have hw' : w = sp.blob s := hw
    exact (hp i).trans (by rw [hw']; rfl)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, sp.blob s, rfl, rfl, h3⟩

/-! ## r2b: all blobs behind one handle -/

/-- Equal concatenations with equal-size heads split equally. -/
theorem ba_append_inj' {x y x' y' : ByteArray} (e : x ++ y = x' ++ y') (hs : x.size = x'.size) :
    x = x' ∧ y = y' := by
  have := congrArg ByteArray.data e
  simp only [ByteArray.data_append] at this
  obtain ⟨h1, h2⟩ := Array.append_inj this hs
  exact ⟨ByteArray.ext h1, ByteArray.ext h2⟩

/-- **Fixed-size pieces, one after another, then a tail**: equal bytes give equal pieces and tails
(same number of pieces, each of size `n`). -/
theorem cat_fixed_append_inj (n : ℕ) : ∀ (l l' : List ByteArray) {r r' : ByteArray},
    l.length = l'.length → (∀ b ∈ l, b.size = n) → (∀ b ∈ l', b.size = n) →
    Fmt.cat l ++ r = Fmt.cat l' ++ r' → l = l' ∧ r = r'
  | [], [], _, _, _, _, _, e => by
    rw [Compose.cat_nil, ByteArray.empty_append, ByteArray.empty_append] at e
    exact ⟨rfl, e⟩
  | a :: l, a' :: l', r, r', hl, hs, hs', e => by
    rw [Compose.cat_cons, Compose.cat_cons, ByteArray.append_assoc, ByteArray.append_assoc] at e
    obtain ⟨e1, e2⟩ := ba_append_inj' e (by
      rw [hs a List.mem_cons_self, hs' a' List.mem_cons_self])
    obtain ⟨e3, e4⟩ := cat_fixed_append_inj n l l' (by simpa using hl)
      (fun b hb => hs b (List.mem_cons_of_mem _ hb)) (fun b hb => hs' b (List.mem_cons_of_mem _ hb)) e2
    exact ⟨by rw [e1, e3], e4⟩

/-- The `k` blob handles of a witness, in order. -/
def WitSplit.handles {W Wc : Type} {k : ℕ} (H : CutHashI) (ws : WitSplit W k Wc) (w : W) :
    List ByteArray :=
  List.ofFn fun i => H.hash (ws.blob w i)

/-- **One handle over a witness**: the hash of its `k` blob handles in order (`32·k` bytes), then
its cell part's bytes `cb (cell w)`. -/
def WitSplit.handleC {W Wc : Type} {k : ℕ} (H : CutHashI) (ws : WitSplit W k Wc)
    (cb : Wc → ByteArray) (w : W) : ByteArray :=
  H.hash (Fmt.cat (ws.handles H w) ++ cb (ws.cell w))

/-- **r2b's one handle** (no cell part): the hash of the `k` blob handles in order. -/
def WitSplit.handle {W : Type} {k : ℕ} (H : CutHashI) (ws : WitSplit W k Unit) (w : W) :
    ByteArray :=
  ws.handleC H (fun _ => ByteArray.empty) w

theorem WitSplit.handle_eq {W : Type} {k : ℕ} (H : CutHashI) (ws : WitSplit W k Unit) (w : W) :
    ws.handle H w = H.hash (Fmt.cat (List.ofFn fun i => H.hash (ws.blob w i))) := by
  show H.hash (Fmt.cat (ws.handles H w) ++ ByteArray.empty) = _
  rw [ByteArray.append_empty]; rfl

/-- **Opening the one handle.** Handles `hd` (32 bytes each) and a cell part `wc` hashing to `w`'s
handle pin `w`, or a collision. -/
theorem WitSplit.handleC_open {W Wc : Type} {k : ℕ} (H : CutHashI) (ws : WitSplit W k Wc)
    (cb : Wc → ByteArray) (hcb : Function.Injective cb) {w : W} {hd : Fin k → ByteArray} {wc : Wc}
    (hsz : ∀ i, (hd i).size = 32)
    (h : H.hash (Fmt.cat (List.ofFn hd) ++ cb wc) = ws.handleC H cb w) :
    ws.Pins H hd wc w ∨ H.Collision := by
  by_cases hb : Fmt.cat (List.ofFn hd) ++ cb wc = Fmt.cat (ws.handles H w) ++ cb (ws.cell w)
  · obtain ⟨e1, e2⟩ := cat_fixed_append_inj 32 _ _ (by simp [WitSplit.handles])
      (by simp only [List.mem_ofFn]; rintro b ⟨i, rfl⟩; exact hsz i)
      (by simp only [WitSplit.handles, List.mem_ofFn]; rintro b ⟨i, rfl⟩; exact H.size _) hb
    exact Or.inl ⟨(hcb e2).symm, fun i => congrFun (List.ofFn_inj.mp e1) i⟩
  · exact Or.inr (H.collide _ _ hb h)

/-- **Equal one-handles give equal witnesses, or a collision** (any injective cell bytes). -/
theorem WitSplit.handleC_inj {W Wc : Type} {k : ℕ} (H : CutHashI) (ws : WitSplit W k Wc)
    (cb : Wc → ByteArray) (hcb : Function.Injective cb) {w w' : W}
    (h : ws.handleC H cb w = ws.handleC H cb w') : w = w' ∨ H.Collision := by
  rcases ws.handleC_open H cb hcb (hd := fun i => H.hash (ws.blob w i)) (wc := ws.cell w)
    (fun i => H.size _) h with ⟨hc, hp⟩ | c
  · by_cases hx : ∃ i, ws.blob w i ≠ ws.blob w' i
    · obtain ⟨i, hi⟩ := hx
      exact Or.inr (H.collide _ _ hi (hp i))
    · push Not at hx
      exact Or.inl (ws.inj w w' (funext hx) hc.symm)
  · exact Or.inr c

/-- **r2b's `handle_inj`**: equal one-handles give equal witnesses, or a collision. -/
theorem WitSplit.handle_inj {W : Type} {k : ℕ} (H : CutHashI) (ws : WitSplit W k Unit) {w w' : W}
    (h : ws.handle H w = ws.handle H w') : w = w' ∨ H.Collision :=
  ws.handleC_inj H (fun _ => ByteArray.empty) (fun _ _ _ => rfl) h

/-- At the statement's hash (`InStatement`): equal one-handles give equal witnesses or a
`HashCollision`. -/
theorem WitSplit.handleC_unique {W Wc : Type} {k : ℕ} (H : CutHashI) (hH : H.InStatement)
    (ws : WitSplit W k Wc) (cb : Wc → ByteArray) (hcb : Function.Injective cb) {w w' : W}
    (h : ws.handleC H cb w = ws.handleC H cb w') : w = w' ∨ HashCollision :=
  (ws.handleC_inj H cb hcb h).imp_right hH

/-- **A witness pinned by one handle beside any relation**: extra cells `HC` carry the one
handle `absH`; the law is `B`'s (the witness only adds facts). -/
def StateRelR.withWitH {S' : Type} {E : S' → S' → Prop} (B : StateRelR S' E) (H : CutHashI)
    (_hH : H.InStatement) {W Wc : Type} {k : ℕ} (ws : WitSplit W k Wc) (cb : Wc → ByteArray)
    (HC : TypeMap) [ProvableType HC] (absH : HC (F P) → ByteArray) (Allows : S' → W → Prop) :
    StateRelR S' E where
  Cells := ProvablePair B.Cells HC
  Rel x s := B.Rel x.1 s ∧ ∃ w, Allows s w ∧ absH x.2 = ws.handleC H cb w
  unique x s s' h h' := B.unique x.1 s s' h.1 h'.1

/-- **`withWitH` pins its witness**: two witnesses behind the same cells are equal, or a
`HashCollision`. -/
theorem StateRelR.withWitH_wit_unique {S' : Type} {E : S' → S' → Prop} (B : StateRelR S' E)
    (H : CutHashI) (hH : H.InStatement) {W Wc : Type} {k : ℕ} (ws : WitSplit W k Wc)
    (cb : Wc → ByteArray) (hcb : Function.Injective cb) (HC : TypeMap) [ProvableType HC]
    (absH : HC (F P) → ByteArray) (_Allows : S' → W → Prop) {x : ProvablePair B.Cells HC (F P)}
    {w w' : W} (h : absH x.2 = ws.handleC H cb w) (h' : absH x.2 = ws.handleC H cb w') :
    w = w' ∨ HashCollision :=
  ws.handleC_unique H hH cb hcb (h.symm.trans h')

/-- **The read lemma for `withWitH`.** A consumer holding handles `hd` (32 bytes each) and a cell
part `wc` that hash to the one handle gets an allowed witness that they pin, or a
`HashCollision`. -/
theorem StateRelR.withWitH_read {S' : Type} {E : S' → S' → Prop} (B : StateRelR S' E)
    (H : CutHashI) (hH : H.InStatement) {W Wc : Type} {k : ℕ} (ws : WitSplit W k Wc)
    (cb : Wc → ByteArray) (hcb : Function.Injective cb) (HC : TypeMap) [ProvableType HC]
    (absH : HC (F P) → ByteArray) (Allows : S' → W → Prop) {x : ProvablePair B.Cells HC (F P)}
    {s : S'} (h : (B.withWitH H hH ws cb HC absH Allows).Rel x s) {hd : Fin k → ByteArray} {wc : Wc}
    (hsz : ∀ i, (hd i).size = 32) (hx : absH x.2 = H.hash (Fmt.cat (List.ofFn hd) ++ cb wc)) :
    (∃ w, Allows s w ∧ ws.Pins H hd wc w) ∨ HashCollision := by
  obtain ⟨-, w, hw, he⟩ := h
  rcases ws.handleC_open H cb hcb hsz (hx.symm.trans he) with p | c
  · exact Or.inl ⟨w, hw, p⟩
  · exact Or.inr (hH c)

end FlashVerify.Contract
