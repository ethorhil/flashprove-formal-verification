import FlashVerify.Lane.Lookup.K3LayRefine
import FlashVerify.Lane.Lookup.K3Bridge
import FlashVerify.Lane.Lookup.K3Chunk
import FlashVerify.Transcript.Draw

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3-lay piece 2: the finishing step from gadgets, entry facts and a record write

Notes: `docs/lane-notes/K3-lay-finish.md`. `K3LayRefine.finish` (the step at position `n` of
`layQ'`) splits into three parts (lead ruling, 13 Nov: extend K3-C; the four record tests are
entry facts):

1. **Entry facts** (class (b), the block owner): `LayEntry seat p3 s` on the record `s`: the fork is
   open, its slot counter is `p3.first`, nothing is heard at the seat, no rows are owed.
   `K3LayEntry p3 s` is the same on upstream's record `S` at `seatCalls` (`fork?`, `lookHeard?`,
   `rowsOwed`): the words the block owner exports and K3-C consumes (`K3LayEntry.lay`).
   `entry_carry`: the round positions of `layQ'` keep the record, so the entry facts at `j₀` hold at
   the finish.
2. **What the finish still checks**, split by kind:
   * cells: the gadget **`FinishCk`** (`GeneralFormalCircuit`, no cell, 3 constraints): the stage
     counter is 10, the eaten count equals the view count, the end ledger's slot counter is the
     plan constant `p3.first + slots` (the course's last count, HA-1 G14 form). `fin_nat`: the
     same on the numbers the cells carry.
   * plan facts (class (c)): `p3.shape = some h`, `1 < h.NC`, `(faceOf h).ok`, one part,
     `callsOkN h nPt` (`callsOk_congr`: `toHeard`'s count test reads the key point's size only),
     the bound `p3.first + slots < P`.
   * layout (class (a), the cut relation's decoding): the key list is one pair, the key point has
     `nPt` entries, the table point has `mu + d`, the rows `lins`.
3. **The write**: **`PutW seat`**, the interface a record-handle write must meet (no chunk reads or
   writes the record yet: blocker 1). `PutW.ofBlob`: a blob instance (`Contract/Blob.lean`), whose
   write is collision-tolerant through `BlobFor.eq_or_collision`.

**`finish_of_gadgets`**: entry facts ∧ `FinishCk`'s spec ∧ plan and layout facts ⇒
`finish seat p3 h t = some ⟨seat.put t.rcd H t.cw.F13, [], 0, 0, t.cw⟩` with `H` the `toHeard`
record. **`finish_put`**: with a `PutW` write, the exit handle names the finish's record (or a
collision). **`finish_decide_of_gadgets`**: with `Inv`, the decide accepts.
-/

namespace FlashVerify.Lane.Lookup.K3LayFinish

open FlashVerify.Draw (P P_eq)

/-! ## 1. The gadget `FinishCk` -/

section Gadget

/-- **The finish's cells**: the stage counter, the eaten count, the view count, the end ledger's
slot counter, and the plan's end counter (a constant expression `p3.first + slots` at the call). -/
structure FinIn (F : Type) where
  stage : F
  used : F
  len : F
  next13 : F
  nextEnd : F
deriving ProvableStruct

def finMain (i : Var FinIn (F P)) : Circuit (F P) Unit := do
  assertZero (i.stage - 10)
  assertZero (i.used - i.len)
  assertZero (i.next13 - i.nextEnd)

instance finElaborated : ElaboratedCircuit (F P) FinIn unit finMain := by
  elaborate_circuit

/-- **`FinishCk`'s spec**: stage 10, all views eaten, the end counter is the plan's. -/
def FinSpec (i : FinIn (F P)) : Prop :=
  i.stage = 10 ∧ i.used = i.len ∧ i.next13 = i.nextEnd

theorem fin_soundness :
    GeneralFormalCircuit.Soundness (Input := FinIn) (Output := unit) (F P) finMain
      (fun _ _ => True) (fun i _ _ => FinSpec i) := by
  circuit_proof_start [finMain]
  try simp only [FinSpec]
  obtain ⟨h1, h2, h3⟩ := h_holds
  and_intros
  all_goals first
    | trivial
    | linear_combination h1
    | linear_combination h2
    | linear_combination h3

theorem fin_completeness :
    GeneralFormalCircuit.Completeness (Input := FinIn) (Output := unit) (F P) finMain
      (fun i _ _ => FinSpec i) (fun _ _ _ => True) := by
  circuit_proof_start [finMain]
  try simp only [FinSpec] at h_assumptions
  obtain ⟨h1, h2, h3⟩ := h_assumptions
  and_intros
  all_goals first
    | trivial
    | linear_combination h1
    | linear_combination h2
    | linear_combination h3

/-- **`FinishCk`** (no cell, 3 linear constraints). **A test**: soundness has no assumption;
`FinSpec` follows from the constraints alone. -/
def FinishCk : GeneralFormalCircuit (F P) FinIn unit where
  main := finMain
  elaborated := finElaborated
  Assumptions _ _ := True
  Spec i _ _ := FinSpec i
  ProverAssumptions i _ _ := FinSpec i
  ProverSpec _ _ _ := True
  soundness := fin_soundness
  completeness := fin_completeness

theorem finishCk_localLength (i : Var FinIn (F P)) : FinishCk.localLength i = 0 := rfl

theorem val_natCast_lt (k : ℕ) (hk : k < P) : ((k : F P)).val = k := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

/-- **`FinSpec` on the numbers** the cells carry: with the cells read as `stage`, `used`, `len`,
`n13` and the plan constant `e < P`, the spec gives `stage = 10`, `used = len`, `n13 = e`. -/
theorem fin_nat {i : FinIn (F P)} (hs : FinSpec i) {stage used len n13 e : ℕ}
    (hst : i.stage.val = stage) (hu : i.used.val = used) (hl : i.len.val = len)
    (h13 : i.next13.val = n13) (he : i.nextEnd = (e : F P)) (heP : e < P) :
    stage = 10 ∧ used = len ∧ n13 = e := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [← hst, h1]
    have h10 : (10 : F P) = ((10 : ℕ) : F P) := by norm_num
    rw [h10, val_natCast_lt 10 (by rw [P_eq]; norm_num)]
  · rw [← hu, ← hl, h2]
  · rw [← h13, h3, he, val_natCast_lt e heP]

end Gadget

/-! ## 2. The finish from its parts -/

section Finish

open OnBytes (E)
open OnBytes.Model (Aff Fork)
open OnBytes.Model.Forest (Shape Heard)
open VerifiableInference.Desc.K3 (Seat faceOf toHeard toHeardG)
open VerifiableInference.Desc.K3.Law (decideVia)
open FlashVerify.Lane.Lookup.K3LayRefine (LayS' CW Tail gOf finish Inv finish_decide layQ' layStep'
  checks)
open FlashVerify.Lane.Lookup.K3Bridge (callsOk mkHeard toHeard_iff)

/-- **K3-lay's entry facts** on the record before the decide (class (b), the block owner): the
four record tests of `decideVia`, moved out of `finish` (lead ruling, 13 Nov). -/
structure LayEntry {R Cl : Type} (seat : Seat R Cl) (p3 : VerifiableInference.Desc.First.Look.P)
    (s : R) : Prop where
  /-- a sub-proof is open -/
  opened : ∃ F, seat.fork s = some F
  /-- its slot counter is the place's first slot -/
  first : ∀ F, seat.fork s = some F → F.next = p3.first
  /-- nothing is heard at the seat yet -/
  heardNone : (seat.heard s).isNone = true
  /-- no rows are owed in front -/
  noneWaits : (seat.owed s).noneWaits = true

/-- **`K3LayEntry`**: the entry facts in the words of upstream's record `S` (the seat
`seatCalls`): what the block owner's chunk exports at K3's entry `j₀`, and K3-C consumes. -/
structure K3LayEntry (p3 : VerifiableInference.Desc.First.Look.P)
    (s : VerifiableInference.Desc.First.S) : Prop where
  opened : ∃ F, s.fork? = some F
  first : ∀ F, s.fork? = some F → F.next = p3.first
  heardNone : s.lookHeard?.isNone = true
  noneWaits : VerifiableInference.Desc.First.Tape.RowsOwed.noneWaits s.rowsOwed = true

/-- `K3LayEntry` is `LayEntry` at `seatCalls claim`. -/
theorem K3LayEntry.lay {Cl : Type} (claim : Aff → Cl) {p3 : VerifiableInference.Desc.First.Look.P}
    {s : VerifiableInference.Desc.First.S} (e : K3LayEntry p3 s) :
    LayEntry (VerifiableInference.Desc.K3.seatCalls claim) p3 s :=
  ⟨e.opened, e.first, e.heardNone, e.noneWaits⟩

/-! ### The record is kept over the round positions -/

theorem checks_rcd (f : VerifiableInference.Desc.K3.Face) {R : Type} :
    ∀ (cs : List CW) (t t' : LayS' R), checks f t cs = some t' → t'.rcd = t.rcd := by
  intro cs
  induction cs with
  | nil =>
    intro t t' h
    cases h
    rfl
  | cons c cs ih =>
    intro t t' h
    unfold checks at h
    split at h
    · have := ih _ t' h
      exact this
    · cases h

section Carry

variable {R Cl : Type} (seat : Seat R Cl) (p3 : VerifiableInference.Desc.First.Look.P) (h : Shape)
  (n : ℕ)

/-- **Round positions keep the record**: `m` steps of `layQ'` from position `k` with `k + m ≤ n`
(no finish among them) end on the same record. -/
theorem run_rcd (ws : ∀ j, (layQ' seat p3 h n).ω j) :
    ∀ (m k : ℕ) (t t' : LayS' R), k + m ≤ n →
      (layQ' seat p3 h n).runFrom ws k m t = some t' → t'.rcd = t.rcd := by
  intro m
  induction m with
  | zero =>
    intro k t t' _ hr
    have h1 : some t = some t' := hr
    cases h1
    rfl
  | succ m ih =>
    intro k t t' hk hr
    have hlt : k < n := by omega
    have h1 : (layStep' seat p3 h n k t (ws k)).bind
        ((layQ' seat p3 h n).runFrom ws (k + 1) m) = some t' := hr
    unfold layStep' at h1
    rw [if_pos hlt] at h1
    obtain ⟨t2, h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨t1, hc, ha⟩ := Option.bind_eq_some_iff.1 h2
    split at ha
    rotate_left
    · cases ha
    cases ha
    have e1 := checks_rcd (faceOf h) _ t t1 hc
    have e2 := ih (k + 1) _ t' (by omega) h3
    exact e2.trans e1

/-- **The entry facts reach the finish**: from position `k` to `n` the record is unchanged. -/
theorem entry_carry (ws : ∀ j, (layQ' seat p3 h n).ω j) {k : ℕ} (hk : k ≤ n) {t t' : LayS' R}
    (hr : (layQ' seat p3 h n).runFrom ws k (n - k) t = some t') (he : LayEntry seat p3 t.rcd) :
    LayEntry seat p3 t'.rcd := by
  rw [run_rcd seat p3 h n ws (n - k) k t t' (by omega) hr]
  exact he

end Carry

/-! ### `toHeard`'s count test reads the key point's size only -/

/-- `callsOk` at a point of `m` zeros: the plan's form of the count test (decidable on the plan). -/
def callsOkN (h : Shape) (m : ℕ) : Bool := callsOk h (Array.replicate m OnBytes.zeroE)

theorem callsOk_congr (h : Shape) {a b : Array E} (hs : a.size = b.size) :
    callsOk h a = callsOk h b := by
  unfold callsOk
  simp only [Array.size_extract, hs]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  apply forall_congr'
  intro c
  apply imp_congr_right
  intro hc
  first
    | (simp [Array.getD, hc, Array.size_extract, hs]; done)
    | simp [hc, Array.size_extract, hs, Array.getElem?_range]

theorem callsOk_of_size (h : Shape) {a : Array E} {m : ℕ} (hs : a.size = m)
    (hc : callsOkN h m = true) : callsOk h a = true := by
  rw [callsOk_congr h (b := Array.replicate m OnBytes.zeroE) (by rw [hs, Array.size_replicate])]
  exact hc

/-! ### The finish -/

/-- The heard record the finish writes: `toHeard`'s record at the key `(point, form)`. -/
def heardOf (h : Shape) (c : CW) (point : Array E) (form : Aff) : Heard :=
  mkHeard h (toHeardG (gOf (faceOf h) c)) point form

/-- **The finish from its parts.** Premises (class; owner):
* `he` (b): the entry facts at the finish's record (`entry_carry` from `j₀`; block owner);
* `htie` (a): the course's entry ledger is the record's open ledger (K3-C's witness choice for
  `cw.F0`, piece 4);
* `hs`, `hn`, `hok`, `hpart`, `hcalls`, `hb` (c): plan facts at the place's shape (decide on the plan);
* `x`, `hx` (a): `FinishCk`'s cells and spec at the finish row (K3-C's exit row);
* `hst`, `hu`, `hl`, `h13`, `he13` (a): the cells read as the state (cut relation, piece 4;
  `he13`: the call passes the constant `p3.first + slots`);
* `hkey`, `hpt`, `hsz`, `hrows` (a): layout of the decoded course values (piece 3/4). -/
theorem finish_of_gadgets {R Cl : Type} (seat : Seat R Cl)
    (p3 : VerifiableInference.Desc.First.Look.P) (h : Shape) (t : LayS' R)
    (he : LayEntry seat p3 t.rcd)
    (htie : ∀ F, seat.fork t.rcd = some F → t.cw.F0 = F)
    (hs : p3.shape = some h) (hn : 1 < h.NC) (hok : (faceOf h).ok = true)
    (hpart : (faceOf h).parts.length = 1) {nPt : ℕ} (hcalls : callsOkN h nPt = true)
    (hb : p3.first + (faceOf h).slots < P)
    (x : FinIn (F P)) (hx : FinSpec x)
    (hst : x.stage.val = t.stage) (hu : x.used.val = t.used) (hl : x.len.val = t.rs.length)
    (h13 : x.next13.val = t.cw.F13.next)
    (he13 : x.nextEnd = ((p3.first + (faceOf h).slots : ℕ) : F P))
    {point : Array E} {form : Aff} (hkey : t.cw.ks.2 = [(point, form)])
    (hpt : point.size = nPt)
    (hsz : t.cw.table.point.size = (faceOf h).mu + (faceOf h).d)
    (hrows : (t.cw.table.rows.push t.cw.bits.2).size = (faceOf h).lins) :
    finish seat p3 h t =
      some ⟨seat.put t.rcd (heardOf h t.cw point form) t.cw.F13, [], 0, 0, t.cw⟩ := by
  obtain ⟨F, hF⟩ := he.opened
  have hF0 : t.cw.F0 = F := htie F hF
  subst hF0
  have hfirst : t.cw.F0.next = p3.first := he.first _ hF
  obtain ⟨hst', hu', h13'⟩ := fin_nat hx hst hu hl h13 he13 hb
  have ht : Tail (faceOf h) t.cw := by
    refine ⟨?_, hsz, ?_, hrows⟩
    · simp [hkey, hpart]
    · rw [h13', hfirst]
  have hH : toHeard h (toHeardG (gOf (faceOf h) t.cw)) = some (heardOf h t.cw point form) :=
    (toHeard_iff h _ _).2 ⟨point, form, hkey, callsOk_of_size h hpt hcalls, rfl⟩
  unfold finish
  rw [if_pos]
  · first
      | (simp only [hH]; done)
      | (rw [hH]; done)
      | (rw [hH]; rfl)
      | simp [hH]
  · exact ⟨hs, hn, hok, hst', hu', hF, he.heardNone, he.noneWaits, hfirst, ht⟩

/-- **The decide from the gadgets**: with the invariant (`K3LayRefine.Inv`), the same premises give
an accepted `decideVia` on the record, ending in the written record. -/
theorem finish_decide_of_gadgets {R Cl : Type} (seat : Seat R Cl)
    (p3 : VerifiableInference.Desc.First.Look.P) (h : Shape) (t : LayS' R)
    (hI : Inv (faceOf h) t)
    (he : LayEntry seat p3 t.rcd)
    (htie : ∀ F, seat.fork t.rcd = some F → t.cw.F0 = F)
    (hs : p3.shape = some h) (hn : 1 < h.NC) (hok : (faceOf h).ok = true)
    (hpart : (faceOf h).parts.length = 1) {nPt : ℕ} (hcalls : callsOkN h nPt = true)
    (hb : p3.first + (faceOf h).slots < P)
    (x : FinIn (F P)) (hx : FinSpec x)
    (hst : x.stage.val = t.stage) (hu : x.used.val = t.used) (hl : x.len.val = t.rs.length)
    (h13 : x.next13.val = t.cw.F13.next)
    (he13 : x.nextEnd = ((p3.first + (faceOf h).slots : ℕ) : F P))
    {point : Array E} {form : Aff} (hkey : t.cw.ks.2 = [(point, form)])
    (hpt : point.size = nPt)
    (hsz : t.cw.table.point.size = (faceOf h).mu + (faceOf h).d)
    (hrows : (t.cw.table.rows.push t.cw.bits.2).size = (faceOf h).lins) :
    decideVia seat p3 t.rcd t.rs = .ok (seat.put t.rcd (heardOf h t.cw point form) t.cw.F13) :=
  finish_decide seat p3 h t _ hI
    (finish_of_gadgets seat p3 h t he htie hs hn hok hpart hcalls hb x hx hst hu hl h13 he13 hkey
      hpt hsz hrows)

/-! ## 3. The record write `put` needs -/

/-- **The record-handle write the finish needs** (blocker 1: no chunk reads or writes the record
`S` yet; the lead routes it). The record is carried as a handle `Hd`; `Names a s`: handle `a`
names record `s` (the cut relation's reading). `Write a H G b`: the write gadget's spec on the
old handle `a`, the heard record `H` and ledger `G` (as its cells decode) and the new handle `b`.
`write_names`: a write from a handle naming `s` gives a handle naming `seat.put s H G`, or a
collision of the handle's hash. -/
structure PutW {R Cl : Type} (seat : Seat R Cl) where
  Hd : Type
  Names : Hd → R → Prop
  Collision : Prop
  Write : Hd → Heard → Fork → Hd → Prop
  write_names : ∀ {a b : Hd} {s : R} {H : Heard} {G : Fork},
    Names a s → Write a H G b → Names b (seat.put s H G) ∨ Collision

/-- **A blob instance** (`Contract/Blob.lean`): the record as a blob, its handle the hash of its
canonical bytes. The write reads some record behind the old handle and hashes its `put`; equal
handles give equal records or a collision (`BlobFor.eq_or_collision`). -/
def PutW.ofBlob {R Cl : Type} (seat : Seat R Cl) (bf : FlashVerify.Contract.Ledger.BlobFor R)
    (Hh : FlashVerify.Contract.CutHashI) : PutW seat where
  Hd := ByteArray
  Names a s := a = bf.handle Hh s
  Collision := Hh.Collision
  Write a H G b := ∃ s', a = bf.handle Hh s' ∧ b = bf.handle Hh (seat.put s' H G)
  write_names := by
    intro a b s H G ha hw
    obtain ⟨s', ha', hb⟩ := hw
    rcases bf.eq_or_collision Hh (ha.symm.trans ha') with e | c
    · subst e
      exact Or.inl hb
    · exact Or.inr c

/-- **The finish with the write**: under `finish_of_gadgets`' premises and a `PutW` write of the
finish's record from a handle naming `t.rcd`, the finish succeeds and the new handle names its
record, or the hash collides. -/
theorem finish_put {R Cl : Type} (seat : Seat R Cl) (W : PutW seat)
    (p3 : VerifiableInference.Desc.First.Look.P) (h : Shape) (t : LayS' R)
    (he : LayEntry seat p3 t.rcd)
    (htie : ∀ F, seat.fork t.rcd = some F → t.cw.F0 = F)
    (hs : p3.shape = some h) (hn : 1 < h.NC) (hok : (faceOf h).ok = true)
    (hpart : (faceOf h).parts.length = 1) {nPt : ℕ} (hcalls : callsOkN h nPt = true)
    (hb : p3.first + (faceOf h).slots < P)
    (x : FinIn (F P)) (hx : FinSpec x)
    (hst : x.stage.val = t.stage) (hu : x.used.val = t.used) (hl : x.len.val = t.rs.length)
    (h13 : x.next13.val = t.cw.F13.next)
    (he13 : x.nextEnd = ((p3.first + (faceOf h).slots : ℕ) : F P))
    {point : Array E} {form : Aff} (hkey : t.cw.ks.2 = [(point, form)])
    (hpt : point.size = nPt)
    (hsz : t.cw.table.point.size = (faceOf h).mu + (faceOf h).d)
    (hrows : (t.cw.table.rows.push t.cw.bits.2).size = (faceOf h).lins)
    {a b : W.Hd} (ha : W.Names a t.rcd) (hw : W.Write a (heardOf h t.cw point form) t.cw.F13 b) :
    ∃ t', finish seat p3 h t = some t' ∧ (W.Names b t'.rcd ∨ W.Collision) ∧ t'.cw = t.cw ∧
      t'.stage = 0 ∧ t'.used = 0 ∧ t'.rs = [] :=
  ⟨_, finish_of_gadgets seat p3 h t he htie hs hn hok hpart hcalls hb x hx hst hu hl h13 he13 hkey
      hpt hsz hrows, W.write_names ha hw, rfl, rfl, rfl, rfl⟩

end Finish

end FlashVerify.Lane.Lookup.K3LayFinish

