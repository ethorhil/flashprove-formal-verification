import FlashVerify.Lane.Batch.Claims
import FlashVerify.Contract.LogSplitR
import FlashVerify.Lane.Batch.K13Batt
import Johnson.Desc.First.Walk.Frame
import Johnson.Desc.First.Pend.Row

/-!
# K13-5: the pile's side log (option (a), lead 8 Nov; docs/lane-notes/K13-0.md, section 4)

The pile `s.out.pending : List TensorRow` gets one row per link at the link's closing
(`clearWith`, `First/Walk/Frame.lean:189-202`, row by `pendingRowO`, laid by `pendingKept`) and is
read once, by K13 at the chain's end. It crosses cuts, so it goes to a hash-chained side log on
CL-1's gadget (`ClaimCut`, `blocksOf`, `withClaimsView`, `holds_unique`), one log for its one
consumer (contract 14.8).

**Payload (lead, 8 Nov): one recipe per link**, written by K10-C at the closing, **as a witness
inside the relation** (no upstream field): `Rel x s := rest ∧ ∃ qs, s.out.pending = qs.map interp ∧
cut cells = digest/count of enc qs`. Logs that are not functions of the state need the relational
split `Contract.LogSplitR` (`FlashVerify/Contract/LogSplitR.lean`, contract 16.6 item 6).

## Exported names

1. **Codecs**: combinators `natC`, `prodC`, `listC`, `isoC`, `arrayC` (laws by construction);
   `slotC`, `tensorC`, `rowC : Codec TensorRow` (the reference, `rowC_length` = INVENTORY's
   `pending` formula); **the recipe**: `Recipe` (`im`, entry `c`, `recs`, `rm`, `beta`, `fvp`),
   `facC`, `recC`, **`recipeC`**, **`recipeC_length`** (`recipeCells`).
2. **Interpretation**: `recipeRow` (`pendingRowO`'s steps, entry given), `interpRow`, `recipeOf`;
   **`pendingRowO_recipe`** (a row `pendingRowO` makes is `recipeRow (recipeOf im c o)`, `c` the
   ledger's entry, `os` the oracles with it taken), `interpRow_of`.
3. **State part**: `ListLens`; **`recipeSplit`** (`LogSplitR`), `recipeState`,
   **`recipeState_rel`**; `firstLens` (`out.pending`), **`pileState lay Sh ls`**. Kept for a
   functional payload: `withLogSplit`, `withLogState`, `withLogState_rel`.
4. **Append** (K10-C at the closing): `PileLedger`, `PileAppend`, `Inv`, `Fact`, **`Fact.ofDec`**,
   `append_step`, `PileSpec`, `holds_push`, `holds_inv`, `pile_chunk_step`, `pile_of_appends`;
   recipes: `InvR`, **`appendR_step`**, `holds_invR`; upstream: **`clearWith_pending`**,
   `leaveLink?_out`, `rowFnOf`, **`clearWith_step`** (the lemma K10-C calls), `closing_recipe`.
5. **Read** (K13): `pileRead`, `pileRead_all`; **`pileRead_state`** (the reader's stream decodes to
   recipes whose interpretation is exactly `s.out.pending`; or `HashCollision`).
6. **Flag cells**: `atS_pile`, `enter_pending`, **`front_pile_cells`**, **`batt_pile_cells`**,
   `pileLen_of_count` (rows = the decoded recipes' interpretation).

## Size

* **Recipe** (`recipeC_length`): `10 + Σ_claims (5 + Σ_groups (3 + 3·(#HV + #pl + #AV))) + 3·#rm`
  cells; `#rm = lk = 18`: 64 + the claims. With the planner's 386 weight claims over the 13
  contributing links (~30 per link) and at most 19 row-factor E3s per claim (2–3 groups): ≤ ~71
  cells per claim, **≤ ~2.2k cells per link, ≤ ~28k for the whole pile** (13·64 + 386·71) ≈ 5.6k
  compressions written and read once (`2·⌈cells/10⌉`), about 0.6 % of the run — the same order as
  contract 16.1's ~22k-cell recipe log. Upper estimate from the planner's shape numbers, not a
  trace.
* Per cut: 21 cells (`ClaimCut`) while the pile is open (from the first closing to K13), about 3
  compressions per cut (INVENTORY `cutCompressions`).
* Reference, not used: a full row (`rowC_length`) is `6 + Σ_t (7 + 6·#pairs + #dense + 3·#values) +
  3·#psi + 5·#masks`; `weightsOnRows` repeats the whole stretch `values` in each dense block, so at
  an even split (n = 236,622 rows, 10 dense blocks) one row is 7,100,208 cells, ≈ 20× the run for
  the pile.
-/

namespace FlashVerify.Lane.Batch.K13Pile

open FlashVerify.Contract
open FlashVerify.Log (chunks10 blockBytes canonE cellsE streamOf_inj)
open FlashVerify.Lane.Batch (Codec rdN rdN_cons rdN_dec ClaimCut blocksOf withClaimsView)
open OnBytes (E Tensor TensorRow Slot)

/-! ## 1. The codec -/

section Codecs
variable {α β : Type}

/-- A number below `P` as one cell. -/
def natC : Codec ℕ where
  enc n := [(n : F P)]
  dec := rdN
  canon n := n < P
  dec_enc := fun _ h r => rdN_cons h r
  dec_canon := fun _ _ _ h => rdN_dec h
  enc_ne := fun _ => List.cons_ne_nil _ _

/-- Two values one after the other. -/
def prodC (a : Codec α) (b : Codec β) : Codec (α × β) where
  enc x := a.enc x.1 ++ b.enc x.2
  dec l := (a.dec l).bind fun p => (b.dec p.2).map fun q => ((p.1, q.1), q.2)
  canon x := a.canon x.1 ∧ b.canon x.2
  dec_enc := fun x h r => by
    rw [List.append_assoc, a.dec_enc x.1 h.1, Option.bind_some]
    dsimp only
    rw [b.dec_enc x.2 h.2, Option.map_some]
  dec_canon := fun l x r h => by
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨u, l1, h1, v, r', h2, he⟩ := h
    obtain ⟨c1, rfl⟩ := a.dec_canon _ _ _ h1
    obtain ⟨c2, rfl⟩ := b.dec_canon _ _ _ h2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨⟨c1, c2⟩, by rw [List.append_assoc]⟩
  enc_ne := fun x h => a.enc_ne x.1 (List.append_eq_nil_iff.1 h).1

/-- A list: its length, then its values. -/
def listC (a : Codec α) : Codec (List α) where
  enc xs := (xs.length : F P) :: a.encL xs
  dec l := (rdN l).bind fun p => a.decL p.1 p.2
  canon xs := xs.length < P ∧ a.canonL xs
  dec_enc := fun xs h r => by
    show (rdN ((xs.length : F P) :: (a.encL xs ++ r))).bind _ = _
    rw [rdN_cons h.1, Option.bind_some]
    exact a.decL_enc h.2 r
  dec_canon := fun l xs r h => by
    simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨n, l1, h1, h2⟩ := h
    obtain ⟨hn, rfl⟩ := rdN_dec h1
    obtain ⟨hc, rfl, hl⟩ := a.decL_dec h2
    subst hl
    exact ⟨⟨hn, hc⟩, rfl⟩
  enc_ne := fun _ => List.cons_ne_nil _ _

/-- A codec carried along a bijection. -/
def isoC (a : Codec α) (f : β → α) (g : α → β) (hgf : ∀ b, g (f b) = b) (hfg : ∀ x, f (g x) = x) :
    Codec β where
  enc b := a.enc (f b)
  dec l := (a.dec l).map fun p => (g p.1, p.2)
  canon b := a.canon (f b)
  dec_enc := fun b h r => by
    show (a.dec (a.enc (f b) ++ r)).map _ = _
    rw [a.dec_enc _ h r, Option.map_some, hgf]
  dec_canon := fun l b r h => by
    obtain ⟨⟨x, r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨c, rfl⟩ := a.dec_canon _ _ _ h1
    refine ⟨?_, ?_⟩
    · show a.canon (f (g x)); rw [hfg]; exact c
    · show _ = a.enc (f (g x)) ++ r'; rw [hfg]
  enc_ne := fun b => a.enc_ne (f b)

/-- An array as its list. -/
def arrayC (a : Codec α) : Codec (Array α) :=
  isoC (listC a) Array.toList Array.mk (fun _ => rfl) (fun _ => rfl)

theorem encL_length (c : Codec α) (xs : List α) :
    (c.encL xs).length = (xs.map fun x => (c.enc x).length).sum := by
  unfold Codec.encL
  rw [List.length_flatMap]

theorem encL_length_const (c : Codec α) {k : ℕ} (h : ∀ x, (c.enc x).length = k) (xs : List α) :
    (c.encL xs).length = k * xs.length := by
  rw [encL_length]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h, ih]
    ring

end Codecs

/-- A mask slot: oracle, index (2 cells). -/
def slotC : Codec Slot :=
  isoC (prodC natC natC) (fun s => (s.oracle, s.index)) (fun x => ⟨x.1, x.2⟩) (fun _ => rfl)
    (fun _ => rfl)

/-- **A tensor**: scalar, pairs, dense variables, values, first. -/
def tensorC : Codec Tensor :=
  isoC (prodC Codec.e (prodC (listC (prodC Codec.e Codec.e))
      (prodC (listC natC) (prodC (arrayC Codec.e) natC))))
    (fun t => (t.scalar, t.pairs, t.denseVars, t.values, t.first))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

/-- **The pile row's codec**: weights, column point, mask form, target. -/
def rowC : Codec TensorRow :=
  isoC (prodC (listC tensorC) (prodC (listC Codec.e) (prodC (listC (prodC slotC Codec.e)) Codec.e)))
    (fun r => (r.g, r.psi, r.masks, r.target)) (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- A tensor's cells. -/
def tensorCells (t : Tensor) : ℕ := 7 + 6 * t.pairs.length + t.denseVars.length + 3 * t.values.size

/-- A row's cells (INVENTORY's reference `pending` formula). -/
def rowCells (r : TensorRow) : ℕ :=
  6 + (r.g.map tensorCells).sum + 3 * r.psi.length + 5 * r.masks.length

theorem e_length (x : E) : (Codec.e.enc x).length = 3 := rfl

theorem tensorC_length (t : Tensor) : (tensorC.enc t).length = tensorCells t := by
  show (Codec.e.enc t.scalar ++ (((t.pairs.length : F P) ::
      (prodC Codec.e Codec.e).encL t.pairs) ++ (((t.denseVars.length : F P) :: natC.encL t.denseVars) ++
      (((t.values.toList.length : F P) :: Codec.e.encL t.values.toList) ++ [(t.first : F P)])))).length = _
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_cons, List.length_cons, List.length_cons,
    encL_length_const (prodC Codec.e Codec.e) (k := 6) (fun _ => rfl),
    encL_length_const natC (k := 1) (fun _ => rfl), encL_length_const Codec.e (k := 3) (fun _ => rfl),
    e_length, Array.length_toList]
  simp only [List.length_singleton, tensorCells]
  ring

/-- **One row's cells.** -/
theorem rowC_length (r : TensorRow) : (rowC.enc r).length = rowCells r := by
  show ((((r.g.length : F P) :: tensorC.encL r.g)) ++ (((r.psi.length : F P) :: Codec.e.encL r.psi) ++
      (((r.masks.length : F P) :: (prodC slotC Codec.e).encL r.masks) ++ Codec.e.enc r.target))).length = _
  rw [List.length_append, List.length_append, List.length_append, List.length_cons, List.length_cons,
    List.length_cons, encL_length tensorC, encL_length_const Codec.e (k := 3) (fun _ => rfl),
    encL_length_const (prodC slotC Codec.e) (k := 5) (fun _ => rfl), e_length]
  simp only [tensorC_length, rowCells]
  ring

/-! ## 1b. The recipe (the payload: what fixes one link's row) -/

section Recipe
open OnBytes.Model (WsLay WsForkOut WsRecClaim WsRowFac)
open OnBytes.Params (LinShape)
open OnBytes (zeroE)
open VerifiableInference.Desc.First.Pend (span addClaim badRows pendingRowO takeEntry)

/-- **One link's recipe**: the index-mask message, the mask entry the closing takes, and the
fields of the sub-proof's `WsForkOut` that the row reads (`recs`, `rm`, `beta`, `fvp`). -/
structure Recipe where
  im : ℕ
  c : ℕ
  recs : List WsRecClaim
  rm : Array E
  beta : E
  fvp : E

/-- A claim's row factor: `HV`, `pl`, `AV`. -/
def facC : Codec WsRowFac :=
  isoC (prodC (arrayC Codec.e) (prodC (arrayC Codec.e) (arrayC Codec.e))) (fun x => (x.HV, x.pl, x.AV))
    (fun y => ⟨y.1, y.2.1, y.2.2⟩) (fun _ => rfl) (fun _ => rfl)

/-- What is left of a claim: unit, scalar, row factors. -/
def recC : Codec WsRecClaim :=
  isoC (prodC natC (prodC Codec.e (listC facC))) (fun x => (x.ui, x.ka, x.f))
    (fun y => ⟨y.1, y.2.1, y.2.2⟩) (fun _ => rfl) (fun _ => rfl)

/-- **The recipe's codec.** -/
def recipeC : Codec Recipe :=
  isoC (prodC natC (prodC natC (prodC (listC recC) (prodC (arrayC Codec.e) (prodC Codec.e Codec.e)))))
    (fun q => (q.im, q.c, q.recs, q.rm, q.beta, q.fvp))
    (fun y => ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

def facCells (x : WsRowFac) : ℕ := 3 + 3 * (x.HV.size + x.pl.size + x.AV.size)

def recCells (x : WsRecClaim) : ℕ := 5 + (x.f.map facCells).sum

/-- A recipe's cells: `10 + Σ_claims recCells + 3·#rm`. -/
def recipeCells (q : Recipe) : ℕ := 10 + (q.recs.map recCells).sum + 3 * q.rm.size

theorem arrayE_length (a : Array E) : ((arrayC Codec.e).enc a).length = 1 + 3 * a.size := by
  show ((a.toList.length : F P) :: Codec.e.encL a.toList).length = _
  rw [List.length_cons, encL_length_const Codec.e (k := 3) (fun _ => rfl), Array.length_toList]
  ring

theorem facC_length (x : WsRowFac) : (facC.enc x).length = facCells x := by
  show ((arrayC Codec.e).enc x.HV ++ ((arrayC Codec.e).enc x.pl ++ (arrayC Codec.e).enc x.AV)).length = _
  rw [List.length_append, List.length_append, arrayE_length, arrayE_length, arrayE_length, facCells]
  ring

theorem recC_length (x : WsRecClaim) : (recC.enc x).length = recCells x := by
  show ([(x.ui : F P)] ++ (Codec.e.enc x.ka ++ ((x.f.length : F P) :: facC.encL x.f))).length = _
  simp only [List.length_append, List.length_cons, List.length_nil, e_length, encL_length facC,
    facC_length, recCells]
  ring

/-- **One recipe's cells.** -/
theorem recipeC_length (q : Recipe) : (recipeC.enc q).length = recipeCells q := by
  show ([(q.im : F P)] ++ ([(q.c : F P)] ++ (((q.recs.length : F P) :: recC.encL q.recs) ++
      ((arrayC Codec.e).enc q.rm ++ (Codec.e.enc q.beta ++ Codec.e.enc q.fvp))))).length = _
  simp only [List.length_append, List.length_cons, List.length_nil, arrayE_length, e_length,
    encL_length recC, recC_length, recipeCells]
  ring

/-- **The row a recipe fixes**: `pendingRowO`'s steps with the ledger's entry `c` given. -/
def recipeRow (lay : WsLay) (S : LinShape) (q : Recipe) : Except String TensorRow := do
  let (first, last) ← span lay q.recs
  let Gamma ← q.recs.foldlM (addClaim lay) (Array.replicate last zeroE)
  let some g := VerifiableInference.Desc.Own.weightsOnRows S first (Gamma.extract first last) | throw badRows
  pure { g := g, psi := q.rm.toList.reverse, masks := [(⟨q.im, q.c⟩, q.beta)], target := q.fvp }

/-- **The interpretation of one recipe** (`default` where `recipeRow` refuses; a written recipe
never does, `pendingRowO_recipe`). `interp rs = rs.map (interpRow lay S)`. -/
def interpRow (lay : WsLay) (S : LinShape) (q : Recipe) : TensorRow :=
  match recipeRow lay S q with
  | .ok r => r
  | .error _ => default

theorem interpRow_of {lay : WsLay} {S : LinShape} {q : Recipe} {r : TensorRow}
    (h : recipeRow lay S q = .ok r) : interpRow lay S q = r := by
  unfold interpRow; rw [h]

/-- The recipe K10-C writes at a closing: the index-mask message, the entry taken, the fork's out. -/
def recipeOf (im c : ℕ) (o : WsForkOut) : Recipe := ⟨im, c, o.recs, o.rm, o.beta, o.fvp⟩

/-- **`interp rs = pendingRowO …` for one link**: a row that `pendingRowO` makes is the recipe's
row, the recipe's entry `c` the one the ledger hands out (and `os` the oracles with it taken). -/
theorem pendingRowO_recipe {lay : WsLay} {im : ℕ} {o : WsForkOut} {claims : ℕ} {S : LinShape}
    {oracles : Array OnBytes.Oracle} {r : TensorRow} {os : Array OnBytes.Oracle}
    (h : pendingRowO lay im o claims S oracles = .ok (r, os)) :
    ∃ c l l', (oracles[im]?).bind (·.ledger) = some l ∧ takeEntry l = some (c, l') ∧
      os = oracles.modify im (fun x => { x with ledger := some l' }) ∧
      recipeRow lay S (recipeOf im c o) = .ok r := by
  unfold pendingRowO at h
  cases hsp : span lay o.recs with
  | error e =>
    simp [hsp, bind, Except.bind, pure, Except.pure] at h
    simp only [apply_ite (fun x => x = Except.ok (r, os)), reduceCtorEq, ite_self] at h
  | ok fl =>
    obtain ⟨first, last⟩ := fl
    cases hG : o.recs.foldlM (addClaim lay) (Array.replicate last zeroE) with
    | error e =>
      simp [hsp, hG, bind, Except.bind, pure, Except.pure] at h
      simp only [apply_ite (fun x => x = Except.ok (r, os)), reduceCtorEq, ite_self] at h
    | ok Gamma =>
      cases hw : VerifiableInference.Desc.Own.weightsOnRows S first (Gamma.extract first last) with
      | none =>
        simp [hsp, hG, hw, bind, Except.bind, pure, Except.pure] at h
        simp only [apply_ite (fun x => x = Except.ok (r, os)), reduceCtorEq, ite_self] at h
      | some g =>
        cases hl : (oracles[im]?).bind (·.ledger) with
        | none =>
          simp [hsp, hG, hw, hl, bind, Except.bind, pure, Except.pure] at h
          simp only [apply_ite (fun x => x = Except.ok (r, os)), reduceCtorEq, ite_self] at h
        | some l =>
          cases ht : takeEntry l with
          | none =>
            simp [hsp, hG, hw, hl, ht, bind, Except.bind, pure, Except.pure] at h
            simp only [apply_ite (fun x => x = Except.ok (r, os)), reduceCtorEq, ite_self] at h
          | some cl' =>
            obtain ⟨c, l'⟩ := cl'
            simp [hsp, hG, hw, hl, ht, bind, Except.bind, pure, Except.pure] at h
            simp only [apply_ite (fun x => x = Except.ok (r, os)), reduceCtorEq,
              Except.ok.injEq, Prod.mk.injEq, if_false_right, if_false_left] at h
            obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩ := h
            refine ⟨c, l, l', rfl, ht, rfl, ?_⟩
            simp [recipeRow, recipeOf, hsp, hG, hw, bind, Except.bind, pure, Except.pure]

end Recipe

/-! ## 2. The state part -/

section State
variable {α S R C : Type} {m : ℕ}

/-- **A record's list field and the rest**, one to one. -/
structure ListLens (S R α : Type) where
  get : S → List α
  rest : S → R
  inj : ∀ s s', get s = get s' → rest s = rest s' → s = s'

open Classical in
/-- **A record split plus the list's log** (log index 0). A non-canonical list keeps the whole
state as core, so the split is one to one on all states. -/
noncomputable def withLogSplit (c : Codec α) (L : ListLens S R α) (sp : LogSplit R C m) :
    LogSplit S ((C × ℕ) ⊕ S) (m + 1) where
  core x := if c.canonL (L.get x) then .inl (sp.core (L.rest x), (L.get x).length) else .inr x
  closed x := Fin.cons (blocksOf (c.encL (L.get x))) (sp.closed (L.rest x))
  tail x := Fin.cons (chunks10 (c.encL (L.get x))).2 (sp.tail (L.rest x))
  inj x x' hc hcl ht := by
    obtain ⟨hcl1, hcl2⟩ := Fin.cons_inj.1 hcl
    obtain ⟨ht1, ht2⟩ := Fin.cons_inj.1 ht
    by_cases h1 : c.canonL (L.get x) <;> by_cases h2 : c.canonL (L.get x')
    · rw [if_pos h1, if_pos h2] at hc
      have hs := sp.inj _ _ (Prod.mk.inj (Sum.inl.inj hc)).1 hcl2 ht2
      exact L.inj x x' (c.encL_inj _ _ h1 h2 (streamOf_inj hcl1 ht1)) hs
    · rw [if_pos h1, if_neg h2] at hc; cases hc
    · rw [if_neg h1, if_pos h2] at hc; cases hc
    · rw [if_neg h1, if_neg h2] at hc; exact Sum.inr.inj hc

/-- **The logged state**: the record's cells and the list's cut cells (`ClaimCut`, 21 cells). -/
noncomputable def withLogState (c : Codec α) (L : ListLens S R α) (ls : Ledger.LogStateFor R C m) :
    Ledger.LogStateFor S ((C × ℕ) ⊕ S) (m + 1) where
  Cells := ProvablePair ls.Cells ClaimCut
  abs x := .inl (ls.abs x.1, x.2.nCl.val)
  view x := withClaimsView (ls.view x.1) x.2
  split := withLogSplit c L ls.split

/-- **What the logged state's relation says**: a canonical list, the rest by its own relation, and
the cut cells standing for the list's stream and length. -/
theorem withLogState_rel (c : Codec α) (L : ListLens S R α) (ls : Ledger.LogStateFor R C m)
    (cs : ls.Cells (F P)) (cc : ClaimCut (F P)) (s : S) :
    (withLogState c L ls).rel.Rel ((cs, cc) : ProvablePair ls.Cells ClaimCut (F P)) s ↔
      c.canonL (L.get s) ∧ ls.rel.Rel cs (L.rest s) ∧ cc.Holds (c.encL (L.get s)) (L.get s).length := by
  simp only [Ledger.LogStateFor.rel, StateRelR.ofLogs]
  unfold logRel
  simp only [withLogState, withLogSplit, withClaimsView, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, ClaimCut.Holds]
  by_cases h : c.canonL (L.get s)
  · simp only [h, if_true, Sum.inl.injEq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h4⟩, h3.1, h3.2.1, h3.2.2, h2⟩
    · rintro ⟨⟨h1, h4⟩, h3a, h3b, h3c, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨h3a, h3b, h3c⟩, h4⟩
  · simp only [h, if_false, reduceCtorEq, false_and]

/-- **The witnessed pile log** (`LogSplitR`, log index 0): the record's list is the interpretation
`qs.map f` of a canonical recipe list `qs`, whose stream is the log; the core is the rest's core and
the list's length. -/
def recipeSplit {Q : Type} (c : Codec Q) (f : Q → α) (L : ListLens S R α) (sp : LogSplitR R C m) :
    LogSplitR S (C × ℕ) (m + 1) where
  core x := (sp.core (L.rest x), (L.get x).length)
  Logs x cl t := sp.Logs (L.rest x) (Fin.tail cl) (Fin.tail t) ∧
    ∃ qs, c.canonL qs ∧ L.get x = qs.map f ∧ cl 0 = blocksOf (c.encL qs) ∧
      t 0 = (chunks10 (c.encL qs)).2
  inj x x' cl t hc h h' := by
    obtain ⟨hr, qs, hq, hg, hcl, ht⟩ := h
    obtain ⟨hr', qs', hq', hg', hcl', ht'⟩ := h'
    have he : qs = qs' :=
      c.encL_inj _ _ hq hq' (streamOf_inj (hcl.symm.trans hcl') (ht.symm.trans ht'))
    exact L.inj x x' (by rw [hg, hg', he]) (sp.inj _ _ _ _ (Prod.mk.inj hc).1 hr hr')

/-- **The state with the pile's recipe log**: the rest's cells and the cut cells (`ClaimCut`). -/
def recipeState {Q : Type} (c : Codec Q) (f : Q → α) (L : ListLens S R α)
    (ls : Ledger.LogStateForR R C m) : Ledger.LogStateForR S (C × ℕ) (m + 1) where
  Cells := ProvablePair ls.Cells ClaimCut
  abs x := (ls.abs x.1, x.2.nCl.val)
  view x := withClaimsView (ls.view x.1) x.2
  split := recipeSplit c f L ls.split

/-- **What the recipe state's relation says**: the rest by its own relation, and some canonical
recipes whose interpretation is the list and whose stream and count the cut cells stand for. -/
theorem recipeState_rel {Q : Type} (c : Codec Q) (f : Q → α) (L : ListLens S R α)
    (ls : Ledger.LogStateForR R C m) (cs : ls.Cells (F P)) (cc : ClaimCut (F P)) (s : S) :
    (recipeState c f L ls).rel.Rel ((cs, cc) : ProvablePair ls.Cells ClaimCut (F P)) s ↔
      ls.rel.Rel cs (L.rest s) ∧
        ∃ qs, c.canonL qs ∧ L.get s = qs.map f ∧ cc.Holds (c.encL qs) qs.length := by
  simp only [Ledger.LogStateForR.rel, StateRelR.ofLogsR]
  unfold logRelR
  simp only [recipeState, recipeSplit, withClaimsView, Prod.mk.injEq, ClaimCut.Holds]
  constructor
  · rintro ⟨⟨h1, h2⟩, cl, t, ⟨hr, qs, hq, hg, hcl, ht⟩, hv⟩
    refine ⟨⟨h1, Fin.tail cl, Fin.tail t, hr, fun j => ?_⟩, qs, hq, hg, ?_⟩
    · have := hv j.succ
      simp only [Fin.cons_succ] at this
      exact this
    · have := hv 0
      simp only [Fin.cons_zero] at this
      rw [hcl, ht] at this
      exact ⟨this.1, this.2.1, this.2.2, by rw [← h2, hg, List.length_map]⟩
  · rintro ⟨⟨h1, cl, t, hr, hv⟩, qs, hq, hg, hd, hn, ht, hl⟩
    refine ⟨⟨h1, by rw [hg, List.length_map, hl]⟩, Fin.cons (blocksOf (c.encL qs)) cl,
      Fin.cons (chunks10 (c.encL qs)).2 t, ⟨?_, qs, hq, hg, rfl, rfl⟩, fun j => ?_⟩
    · simp only [Fin.tail_cons]; exact hr
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero]; exact ⟨hd, hn, ht⟩
      · simp only [Fin.cons_succ]; exact hv i

end State

section First
open VerifiableInference.Desc.First (S)

/-- The first chain's record with its pile put back. -/
def withPile (s : S) (p : List TensorRow) : S := { s with out := { s.out with pending := p } }

/-- **The first chain's pile lens**: `out.pending` and the record with an empty pile. -/
def firstLens : ListLens S S TensorRow where
  get s := s.out.pending
  rest s := withPile s []
  inj s s' h1 h2 :=
    calc s = withPile (withPile s []) s.out.pending := rfl
      _ = withPile (withPile s' []) s'.out.pending := by rw [h1, h2]
      _ = s' := rfl

/-- **The first chain's state with the pile logged as recipes** (`ls`: the rest's logged state;
`LogStateFor.toR` for a functional one). -/
def pileState {C : Type} {m : ℕ} (lay : OnBytes.Model.WsLay) (Sh : OnBytes.Params.LinShape)
    (ls : Ledger.LogStateForR S C m) : Ledger.LogStateForR S (C × ℕ) (m + 1) :=
  recipeState recipeC (interpRow lay Sh) firstLens ls

end First

/-! ## 3. The append side (a link's closing) -/

section Append
variable {α : Type} (c : Codec α)

/-- The log's value: the stream so far and the row count. -/
structure PileLedger where
  log : List (F P)
  n : ℕ

def PileLedger.init : PileLedger := ⟨[], 0⟩

/-- **One closing's message**: its number of rows (0 or 1 at a link) and their cells (witness). -/
structure PileAppend where
  k : ℕ
  items : List (F P)

def PileLedger.push (L : PileLedger) (m : PileAppend) : PileLedger := ⟨L.log ++ m.items, L.n + m.k⟩

/-- The ledger stands for the pile. -/
def PileLedger.Inv (L : PileLedger) (pile : List α) : Prop :=
  c.canonL pile ∧ L.log = c.encL pile ∧ L.n = pile.length

theorem PileLedger.init_inv : PileLedger.init.Inv c ([] : List α) :=
  ⟨fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩

/-- **What the writer proves**: the items are the rows' cells, `k` their number, canonical. -/
def PileAppend.Fact (m : PileAppend) (ys : List α) : Prop :=
  c.canonL ys ∧ m.items = c.encL ys ∧ m.k = ys.length

variable {c}

/-- **The writer's fact by decoding**: items that decode to the rows, nothing left. -/
theorem PileAppend.Fact.ofDec {m : PileAppend} {ys : List α} (h : c.decL m.k m.items = some (ys, [])) :
    m.Fact c ys := by
  obtain ⟨hc, he, hl⟩ := c.decL_dec h
  exact ⟨hc, by rw [he, List.append_nil], hl.symm⟩

/-- **One message**: the pushed ledger stands for the longer pile. -/
theorem append_step {L : PileLedger} {pile ys : List α} {m : PileAppend} (hI : L.Inv c pile)
    (hf : m.Fact c ys) : (L.push m).Inv c (pile ++ ys) := by
  obtain ⟨h1, h2, h3⟩ := hI
  obtain ⟨f1, f2, f3⟩ := hf
  refine ⟨c.canonL_append h1 f1, ?_, ?_⟩
  · show L.log ++ m.items = _
    rw [h2, f2, c.encL_append]
  · show L.n + m.k = _
    rw [h3, f3, List.length_append]

/-- The message's cell (the items are witness cells beside it). -/
structure PileAppendC (F : Type) where
  k : F
deriving ProvableStruct

def PileAppendC.msg (x : PileAppendC (F P)) (items : List (F P)) : PileAppend := ⟨x.k.val, items⟩

/-- **What the log part of a chunk proves** (forward form): whatever ledger the old cut cells stand
for, the new ones stand for it pushed. -/
def PileSpec (x : ClaimCut (F P)) (a : PileAppendC (F P)) (items : List (F P)) (x' : ClaimCut (F P)) :
    Prop :=
  ∀ L : PileLedger, x.Holds L.log L.n → x'.Holds (L.push (a.msg items)).log (L.push (a.msg items)).n

theorem holds_push {x x' : ClaimCut (F P)} {a : PileAppendC (F P)} {items : List (F P)}
    {L : PileLedger} (hs : PileSpec x a items x') (hx : x.Holds L.log L.n) :
    x'.Holds (L.push (a.msg items)).log (L.push (a.msg items)).n :=
  hs L hx

theorem holds_inv {x : ClaimCut (F P)} {L : PileLedger} {pile : List α} (hx : x.Holds L.log L.n)
    (hI : L.Inv c pile) : x.Holds (c.encL pile) pile.length := by
  rw [← hI.2.1, ← hI.2.2]
  exact hx

/-- **One closing inside a chunk, in one step**: the log part's spec, the writer's fact and the
invariant give new cells standing for the longer pile, and the invariant kept. -/
theorem pile_chunk_step {x x' : ClaimCut (F P)} {L : PileLedger} {pile ys : List α}
    {a : PileAppendC (F P)} {items : List (F P)} (hx : x.Holds L.log L.n) (hI : L.Inv c pile)
    (hs : PileSpec x a items x') (hf : (a.msg items).Fact c ys) :
    (L.push (a.msg items)).Inv c (pile ++ ys) ∧ x'.Holds (c.encL (pile ++ ys)) (pile ++ ys).length := by
  have hI' := append_step hI hf
  exact ⟨hI', holds_inv (holds_push hs hx) hI'⟩

/-- **The ledger stands for a pile of interpreted recipes.** -/
def PileLedger.InvR {Q : Type} (c : Codec Q) (f : Q → α) (L : PileLedger) (pile : List α) : Prop :=
  ∃ qs, L.Inv c qs ∧ pile = qs.map f

theorem PileLedger.init_invR {Q : Type} (c : Codec Q) (f : Q → α) :
    PileLedger.init.InvR c f ([] : List α) :=
  ⟨[], PileLedger.init_inv c, rfl⟩

/-- **One recipe message**: the pile grows by the recipes' rows. -/
theorem appendR_step {Q : Type} {c : Codec Q} {f : Q → α} {L : PileLedger} {pile : List α}
    {ys : List Q} {m : PileAppend} (hI : L.InvR c f pile) (hf : m.Fact c ys) :
    (L.push m).InvR c f (pile ++ ys.map f) := by
  obtain ⟨qs, hI, rfl⟩ := hI
  exact ⟨qs ++ ys, append_step hI hf, by rw [List.map_append]⟩

/-- The cut cells behind the invariant: they stand for the recipes' stream and count. -/
theorem holds_invR {Q : Type} {c : Codec Q} {f : Q → α} {x : ClaimCut (F P)} {L : PileLedger}
    {pile : List α} (hx : x.Holds L.log L.n) (hI : L.InvR c f pile) :
    ∃ qs, c.canonL qs ∧ pile = qs.map f ∧ x.Holds (c.encL qs) qs.length := by
  obtain ⟨qs, hI, rfl⟩ := hI
  exact ⟨qs, hI.1, rfl, holds_inv hx hI⟩

/-- The ledger after the first `k` messages. -/
def PileLedger.after (ms : ℕ → PileAppend) : ℕ → PileLedger
  | 0 => PileLedger.init
  | k + 1 => (PileLedger.after ms k).push (ms k)

/-- **The pile from its messages**: records whose piles grow by `ys k` at step `k` from an empty
pile, each step's message with the writer's fact, give a ledger standing for the last pile. -/
theorem pile_of_appends (ms : ℕ → PileAppend) (pile : ℕ → List α) (ys : ℕ → List α)
    (h0 : pile 0 = []) (hp : ∀ k, pile (k + 1) = pile k ++ ys k) (hf : ∀ k, (ms k).Fact c (ys k)) :
    ∀ k, (PileLedger.after ms k).Inv c (pile k)
  | 0 => by rw [h0]; exact PileLedger.init_inv c
  | k + 1 => by rw [hp]; exact append_step (pile_of_appends ms pile ys h0 hp hf k) (hf k)

end Append

section Upstream
open VerifiableInference.Desc.First (S)
open Johnson.Desc.First.Walk (LinkPub clearWith RowFn pendingKept)
open OnBytes.Model (WsForkOut)

theorem leaveLink_out (s : S) : s.leaveLink.out = s.out := by
  unfold S.leaveLink
  split
  · rfl
  · unfold S.mark
    split <;> rfl

theorem leaveLink?_out {s t : S} (h : s.leaveLink? = .ok t) : t.out = s.out := by
  unfold S.leaveLink? at h
  obtain ⟨rfl, -⟩ := (S.unmarked_ok _ _).1 h
  exact leaveLink_out s

/-- **A link's closing and the pile** (`clearWith`, `First/Walk/Frame.lean:189`): it lays no row,
or exactly the row that `row` makes (`pendingRowO` at the layers' and the head's links), at the
end of the pile. -/
theorem clearWith_pending {X : LinkPub} {counts : S → Except String Unit}
    {left : S → Option WsForkOut} {row : RowFn} {s t : S}
    (h : clearWith X counts left row s = .ok t) :
    t.out.pending = s.out.pending ∨
      ∃ w r os, row s.out.indexMasks w X.NCL s.st.oracles = .ok (r, os) ∧
        t.out.pending = s.out.pending ++ [r] := by
  unfold clearWith at h
  cases hC : s.link? <;> cases hF : s.fork? <;> simp only [hC, hF, reduceCtorEq] at h
  rename_i C F
  cases hc : counts s with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u =>
    simp only [hc, bind, Except.bind] at h
    cases hb : Johnson.Desc.First.Walk.back X (left s) C F with
    | error e => simp [hb] at h
    | ok p =>
      obtain ⟨k, r⟩ := p
      simp only [hb] at h
      cases r with
      | none => exact Or.inl (by rw [leaveLink?_out h])
      | some w =>
        simp only at h
        cases hr : row s.out.indexMasks w X.NCL s.st.oracles with
        | error e => simp [hr] at h
        | ok q =>
          obtain ⟨q, os⟩ := q
          simp only [hr] at h
          exact Or.inr ⟨w, q, os, hr, by rw [leaveLink?_out h]; rfl⟩

/-- The row function of the layers' and the head's closings (`tailHead`). -/
def rowFnOf (lay : OnBytes.Model.WsLay) (Sh : OnBytes.Params.LinShape) : RowFn :=
  fun im w n os => VerifiableInference.Desc.First.Pend.pendingRowO lay im w n Sh os

/-- **The append lemma K10-C calls at a closing**: the ledger stands for the pile before (as
interpreted recipes); the closing's message holds no recipe where no row is laid, and where the
row `r` is laid one recipe whose row is `r` (`pendingRowO_recipe`: `recipeOf im c w` with the
ledger's entry `c`); then the pushed ledger stands for the pile after. -/
theorem clearWith_step {X : LinkPub} {counts : S → Except String Unit}
    {left : S → Option WsForkOut} {lay : OnBytes.Model.WsLay} {Sh : OnBytes.Params.LinShape}
    {s t : S} {L : PileLedger} {m : PileAppend}
    (h : clearWith X counts left (rowFnOf lay Sh) s = .ok t)
    (hI : L.InvR recipeC (interpRow lay Sh) s.out.pending)
    (h0 : t.out.pending = s.out.pending → m.Fact recipeC [])
    (h1 : ∀ w r os, VerifiableInference.Desc.First.Pend.pendingRowO lay s.out.indexMasks w X.NCL Sh
        s.st.oracles = .ok (r, os) → t.out.pending = s.out.pending ++ [r] →
      ∃ q, m.Fact recipeC [q] ∧ interpRow lay Sh q = r) :
    (L.push m).InvR recipeC (interpRow lay Sh) t.out.pending := by
  rcases clearWith_pending h with he | ⟨w, r, os, hr, he⟩
  · have := appendR_step hI (h0 he)
    rwa [List.map_nil, List.append_nil, ← he] at this
  · obtain ⟨q, hf, hq⟩ := h1 w r os hr he
    have := appendR_step hI hf
    rwa [List.map_cons, List.map_nil, hq, ← he] at this

/-- **The recipe K10-C writes is the one `h1` asks for**: at the closing's row, `recipeOf` with the
ledger's entry interprets to the row. -/
theorem closing_recipe {lay : OnBytes.Model.WsLay} {Sh : OnBytes.Params.LinShape} {im : ℕ}
    {w : WsForkOut} {n : ℕ} {oracles : Array OnBytes.Oracle} {r : TensorRow}
    {os : Array OnBytes.Oracle}
    (hr : VerifiableInference.Desc.First.Pend.pendingRowO lay im w n Sh oracles = .ok (r, os)) :
    ∃ c, interpRow lay Sh (recipeOf im c w) = r := by
  obtain ⟨c, -, -, -, -, -, h⟩ := pendingRowO_recipe hr
  exact ⟨c, interpRow_of h⟩

end Upstream

/-! ## 4. The read side (K13) -/

section Read
variable {α : Type} {c : Codec α}

/-- **The read**: a reader's stream `w` (its count `n`) behind the writer's cut cells decodes to the
pile, all of it, nothing left; or a collision. -/
theorem pileRead {cc : ClaimCut (F P)} {pile : List α} {w : List (F P)} {n : ℕ} (hx : c.canonL pile)
    (hW : cc.Holds (c.encL pile) pile.length) (hR : cc.Holds w n) :
    (c.decL n w = some (pile, []) ∧ n = pile.length) ∨ HashCollision := by
  rcases ClaimCut.holds_unique hR hW with ⟨rfl, rfl⟩ | hcol
  · left
    refine ⟨?_, rfl⟩
    have := c.decL_enc hx []
    rwa [List.append_nil] at this
  · exact Or.inr hcol

/-- The read with no count: the whole stream decodes to the pile; or a collision. -/
theorem pileRead_all {cc : ClaimCut (F P)} {pile : List α} {w : List (F P)} {n : ℕ}
    (hx : c.canonL pile) (hW : cc.Holds (c.encL pile) pile.length) (hR : cc.Holds w n) :
    (c.decAll w.length w = some pile ∧ n = pile.length) ∨ HashCollision := by
  rcases ClaimCut.holds_unique hR hW with ⟨rfl, rfl⟩ | hcol
  · exact Or.inl ⟨c.decAll_self hx, rfl⟩
  · exact Or.inr hcol

open VerifiableInference.Desc.First (S) in
/-- **The read at the first chain's state**: cells related to `s` by the recipe state's relation,
and a reader's stream behind its cut cells: the stream decodes to recipes whose interpretation is
exactly `s.out.pending`; or a collision. -/
theorem pileRead_state {C : Type} {m : ℕ} (lay : OnBytes.Model.WsLay) (Sh : OnBytes.Params.LinShape)
    (ls : Ledger.LogStateForR S C m) (cs : ls.Cells (F P)) (cc : ClaimCut (F P)) (s : S)
    (hrel : (pileState lay Sh ls).rel.Rel ((cs, cc) : ProvablePair ls.Cells ClaimCut (F P)) s)
    {w : List (F P)} {n : ℕ} (hR : cc.Holds w n) :
    (∃ qs, recipeC.decL n w = some (qs, []) ∧ s.out.pending = qs.map (interpRow lay Sh)) ∨
      HashCollision := by
  obtain ⟨-, qs, hq, hg, hW⟩ := (recipeState_rel recipeC (interpRow lay Sh) firstLens ls cs cc s).1 hrel
  rcases pileRead hq hW hR with ⟨hd, -⟩ | hcol
  · exact Or.inl ⟨qs, hd, hg⟩
  · exact Or.inr hcol

end Read

/-! ## 5. The flag cells of K13's pile rows -/

section Flags
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K13 (atS Where Own.rowOnTable Own.pileForm)
open FlashVerify.Lane.Batch.K13Front (flag FrontIn)
open FlashVerify.Lane.Batch.K13Batt (LocalIn)

/-- The lens's pile is the record's `out.pending`. -/
theorem atS_pile {t : S} {s : VerifiableInference.Desc.K13.Part} (h : atS.get? t = some s) :
    s.pile = t.out.pending ∧ s.indexMasks = t.out.indexMasks := by
  unfold atS at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- Coming to the chain's end does not touch `out`. -/
theorem enter_pending {t t₁ : S} (h : atS.enter t = some t₁) : t₁.out = t.out := by
  unfold atS at h
  dsimp only at h
  split at h
  · cases h
    unfold S.enterMem
    split
    · rfl
    · unfold S.mark; split <;> rfl
  · cases h

/-- **The front's pile cells from the read** (`K13Front.Rep`'s `pileLen` and `rowsOn`): the pile
count cell equal to the log's count, and the "rows on the table" flag computed on the decoded rows
`rows`, which the read made `t.out.pending`. -/
theorem front_pile_cells (p : Where) {x : FrontIn (F P)} {t : S} {rows : List TensorRow}
    (hrows : rows = t.out.pending) (hlen : x.pileLen.val = rows.length)
    (hon : x.rowsOn = flag (rows.all (Own.rowOnTable p.lin t.out.indexMasks))) :
    ∀ t₁ s, atS.enter t = some t₁ → atS.get? t₁ = some s →
      x.pileLen.val = s.pile.length ∧ x.rowsOn = flag (s.pile.all (Own.rowOnTable p.lin s.indexMasks)) := by
  intro t₁ s he hg
  obtain ⟨hp, hi⟩ := atS_pile hg
  have ho := enter_pending he
  rw [hp, hi, ho, ← hrows]
  exact ⟨hlen, hon⟩

/-- **The batching's pile cells from the read** (`K13Batt.LocalRep`'s `formOk` and `pileLen`). -/
theorem batt_pile_cells (p : Where) {x : LocalIn (F P)} {t : S} {rows : List TensorRow}
    (hrows : rows = t.out.pending) (hlen : x.pileLen.val = rows.length)
    (hform : x.formOk = flag (Own.pileForm p.lin.kCol rows).isOk) :
    ∀ s, atS.get? t = some s →
      x.formOk = flag (Own.pileForm p.lin.kCol s.pile).isOk ∧ x.pileLen.val = s.pile.length := by
  intro s hg
  rw [(atS_pile hg).1, ← hrows]
  exact ⟨hform, hlen⟩

/-- The pile count cell from the log's count cell: equal cells, and the read's `n = #pile`. -/
theorem pileLen_of_count {a : F P} {cc : ClaimCut (F P)} {w : List (F P)} {n : ℕ}
    {rows : List TensorRow} (ha : a = cc.nCl) (hR : cc.Holds w n) (hn : n = rows.length) :
    a.val = rows.length := by
  rw [ha, ← hR.2.2.2, hn]

end Flags

end FlashVerify.Lane.Batch.K13Pile
