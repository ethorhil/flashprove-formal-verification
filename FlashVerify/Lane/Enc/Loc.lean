import FlashVerify.Lane.Enc.Positions
import Johnson.Top.H0.Tw.K2C.Closed
import Johnson.Desc.Ok.PlanWritten.SizedLit

/-!
# SW-2: the round «LOC» of a switch, checks G1–G7

Upstream `Tw/K2/Switch.lean` `locPositions i logN` closes the round «LOC» and gives its positions;
`K2C/Closed.lean:51` `locOk i logN` is its seven tests as one Bool, and `locPositions_iff` says
`locPositions i logN = .ok pos ↔ locOk i logN ∧ pos = Positions.ofDraws logN i.drawn.poss`.

`circuit e hk m nE nT`: the gadget. Parameters (public, from the plan): the round's entry `e`, and
the layout of its draws: `m` position words, `nE` drawn elements, `nT` drawn trits (no cells for
the last two: the gadget reads only their number). Cells: the `m` words, `settled`, `left` (the
items of the message not taken) and `logN` (the old main code's log-length). Output: the `m`
position cells of SW-1 (`Positions.circuit e.logN`).

| check | upstream test | how |
|---|---|---|
| G1 | `e.name = "LOC"` | static (`staticOk`) |
| G2 | `e.drawNZ = 0` | static |
| G3 | `settled` | constraint `settled = 1` |
| G4 | `itemsLeft = 0` | constraint `left = 0` |
| G5 | `nE = e.drawE`, `m = e.poss`, `nT = e.trits` | static |
| G6 | `e.logN = logN`, `0 < e.poss` | constraint `logN = e.logN`; `0 < e.poss` static |
| G7 | `drawn.elems = []` | static (`nE = 0`) |

Static checks are on plan constants. The circuit asserts the constant `0` when they hold and `1`
(unsatisfiable) when they fail, so nothing is assumed; cost: one constant constraint, no cell. (An
`if` around `assertZero` does not elaborate: `ExplicitCircuit` of a branch.)

* `loc_sound`: the circuit's spec plus `Rep` (the cells are the switch input `i`'s data) give
  `locOk i L` and `locPositions i L = .ok (Positions.ofDraws L (drawsOf ys))`, `L` = the `logN`
  cell's value; with G34 (`loc_g34`).
* `prover_of`: `Rep` and `locOk i L` give the prover assumptions (completeness against upstream).
* `drawRound_loc`, `Rep.ofRound`: at a LOC-shaped entry, upstream's draws of the round's row meet
  `Rep`'s draw fields with `m = e.poss`, `nE = nT = 0`.

**The `logN` cell and the old main code (SW-2b).** Upstream `switchBehind` closes «LOC» at
`code.logN`, where `code = i.st.codes.base[i.old.code]` (G30). `RepCode x i c` ties the cell to that
code; `loc_sound_code` then gives `locOk i c.logN` and `locPositions i c.logN` (no free `L`). The
circuit fixes the cell to the plan constant `e.logN`, so `RepCode` is the fact `c.logN = e.logN`:
* `repCode_of_plan`: from `i.st.codes = cs`, `i.old.code = j` and the decided Bool
  `codeLogOk cs j e.logN` (no cell beyond the constant). At the stored files `codeLog_full`:
  code 0 of `proofSizedFull.codes` has log-length 23 (the first chain's main code; its LOC rounds
  have range 23). K2-2 gets `cs`, `j` from upstream `FrontTies.codes`/`.code`
  (`Zp.first.codes`, `Zp.first.shape.code`; the sending keeps the codes) and `AtWritten.cs`.
* `repCode_of_ok` (completeness): an upstream yes `locOk i c.logN` makes the honest cell
  (`e.logN`) the code's log-length. So the tie costs nothing and loses no honest run.
-/

namespace FlashVerify.Lane.Enc.Loc
open FlashVerify.Narrow
open FlashVerify.Draw (P P_eq)

/-- The cells of the round «LOC». -/
structure LocIn (m : ℕ) (F : Type) where
  /-- the round's position words (`m` limb words of its verifier message's row) -/
  words : ProvableVector Word m F
  /-- the round closed before owes no count (1) -/
  settled : F
  /-- the items of the round's message that the sending left untaken -/
  left : F
  /-- the old main code's log-length -/
  logN : F
deriving ProvableStruct

/-- G1, G2, G5, G6 (`0 < e.poss`), G7: the checks on the plan's entry and the draws' layout. -/
def staticOk (e : Fmt.Entry) (m nE nT : ℕ) : Bool :=
  e.name == "LOC" && e.drawNZ == 0 && nE == e.drawE && m == e.poss && nT == e.trits &&
    decide (0 < e.poss) && nE == 0

def main (e : Fmt.Entry) (hk : e.logN ≤ 32) (m nE nT : ℕ) (x : Var (LocIn m) (F P)) :
    Circuit (F P) (Var (fields m) (F P)) := do
  assertZero (Expression.const (if staticOk e m nE nT then (0 : F P) else 1))
  assertZero (x.settled - 1)
  assertZero x.left
  assertZero (x.logN - Expression.const ((e.logN : ℕ) : F P))
  Positions.circuit e.logN hk m x.words

instance elaborated (e : Fmt.Entry) (hk : e.logN ≤ 32) (m nE nT : ℕ) :
    ElaboratedCircuit (F P) (LocIn m) (fields m) (main e hk m nE nT) := by
  elaborate_circuit

/-- What the constraints say. -/
def Spec (e : Fmt.Entry) (m nE nT : ℕ) (x : LocIn m (F P)) (ys : fields m (F P)) : Prop :=
  staticOk e m nE nT = true ∧ x.settled = 1 ∧ x.left = 0 ∧ x.logN = ((e.logN : ℕ) : F P) ∧
    Positions.Spec e.logN m x.words ys

/-- What the honest prover must have. -/
def ProverReq (e : Fmt.Entry) (m nE nT : ℕ) (x : LocIn m (F P)) : Prop :=
  (∀ j : Fin m, (x.words[j]).Ok) ∧ staticOk e m nE nT = true ∧ x.settled = 1 ∧ x.left = 0 ∧
    x.logN = ((e.logN : ℕ) : F P)

theorem soundness (e : Fmt.Entry) (hk : e.logN ≤ 32) (m nE nT : ℕ) :
    GeneralFormalCircuit.Soundness (Input := LocIn m) (Output := fields m) (F P)
      (main e hk m nE nT) (fun x _ => ∀ j : Fin m, (x.words[j]).Ok)
      (fun x ys _ => Spec e m nE nT x ys) := by
  circuit_proof_start [main, Positions.circuit]
  obtain ⟨hs, h1, h0, hl, hp⟩ := h_holds
  refine ⟨?_, sub_eq_zero.mp h1, h0, sub_eq_zero.mp hl, hp h_assumptions⟩
  by_contra hc
  rw [if_neg hc] at hs
  exact one_ne_zero hs

theorem completeness (e : Fmt.Entry) (hk : e.logN ≤ 32) (m nE nT : ℕ) :
    GeneralFormalCircuit.Completeness (Input := LocIn m) (Output := fields m) (F P)
      (main e hk m nE nT) (fun x _ _ => ProverReq e m nE nT x)
      (fun x ys _ => Spec e m nE nT x ys) := by
  circuit_proof_start [main, Positions.circuit]
  simp only [ProverReq] at h_assumptions
  obtain ⟨hw, hs, h1, h0, hl⟩ := h_assumptions
  have hp := (h_env hw).2
  exact ⟨⟨by rw [if_pos hs], by rw [h1, sub_self], h0, by rw [hl, sub_self], hw⟩, hs, h1, h0, hl,
    hp⟩

/-- **The round «LOC» of a switch**: the checks G1–G7 and the positions (SW-1's gadget). -/
def circuit (e : Fmt.Entry) (hk : e.logN ≤ 32) (m nE nT : ℕ) :
    GeneralFormalCircuit (F P) (LocIn m) (fields m) where
  main := main e hk m nE nT
  elaborated := elaborated e hk m nE nT
  Assumptions x _ := ∀ j : Fin m, (x.words[j]).Ok
  Spec x ys _ := Spec e m nE nT x ys
  ProverAssumptions x _ _ := ProverReq e m nE nT x
  ProverSpec x ys _ := Spec e m nE nT x ys
  soundness := soundness e hk m nE nT
  completeness := completeness e hk m nE nT

/-! ### Against upstream -/

open VerifiableInference.Desc.First.K2 (locOk locPositions_iff)

/-- The cells are the data of the switch input `i` (its round «LOC» drew from the row `r`). -/
structure Rep (e : Fmt.Entry) (m nE nT : ℕ) (r : Fmt.Row) (x : LocIn m (F P))
    (i : _root_.Tw.K2.SwIn) : Prop where
  entry : i.entry = e
  words : ∀ j : Fin m, (x.words[j]).toU = r j
  poss : i.drawn.poss = List.ofFn fun j : Fin m => (r j).toNat % 2 ^ e.logN
  elems : i.drawn.elems.length = nE
  trits : i.drawn.trits.length = nT
  settled : x.settled = if i.settled then 1 else 0
  left : x.left.val = i.itemsLeft

theorem staticOk_iff {e : Fmt.Entry} {m nE nT : ℕ} :
    staticOk e m nE nT = true ↔ e.name = "LOC" ∧ e.drawNZ = 0 ∧ nE = e.drawE ∧ m = e.poss ∧
      nT = e.trits ∧ 0 < e.poss ∧ nE = 0 := by
  simp [staticOk, and_assoc]

/-- The position cells are the round's draws. -/
theorem poss_eq {e : Fmt.Entry} {m nE nT : ℕ} {r : Fmt.Row} {x : LocIn m (F P)}
    {i : _root_.Tw.K2.SwIn} {ys : fields m (F P)} (h : Positions.Spec e.logN m x.words ys)
    (hr : Rep e m nE nT r x i) : i.drawn.poss = Positions.drawsOf ys := by
  rw [hr.poss, Positions.drawsOf]
  congr 1; funext j; rw [h j, hr.words j]

theorem logN_val {e : Fmt.Entry} (hk : e.logN ≤ 32) {a : F P} (h : a = ((e.logN : ℕ) : F P)) :
    a.val = e.logN := by
  rw [h, ZMod.val_natCast_of_lt (show e.logN < P by rw [P_eq]; omega)]

/-- **Soundness against upstream**: the spec and `Rep` give `locOk` (G1–G7) and the positions
that `locPositions` returns, at `L` = the `logN` cell's value. -/
theorem loc_sound {e : Fmt.Entry} (hk : e.logN ≤ 32) {m nE nT : ℕ} {r : Fmt.Row}
    {x : LocIn m (F P)} {i : _root_.Tw.K2.SwIn} {ys : fields m (F P)} {L : ℕ}
    (h : Spec e m nE nT x ys) (hr : Rep e m nE nT r x i) (hL : x.logN.val = L) :
    locOk i L = true ∧
      _root_.Tw.K2.locPositions i L = .ok (OnBytes.Positions.ofDraws L (Positions.drawsOf ys)) := by
  obtain ⟨hs, h1, h0, hl, hp⟩ := h
  obtain ⟨hn, hz, hE, hm, hT, hpos, hE0⟩ := staticOk_iff.1 hs
  have hLe : L = e.logN := by rw [← hL]; exact logN_val hk hl
  have hS : i.settled = true := by
    have := hr.settled; rw [h1] at this
    cases hi : i.settled
    · rw [hi] at this; exact absurd this one_ne_zero
    · rfl
  have hI : i.itemsLeft = 0 := by rw [← hr.left, h0, ZMod.val_zero]
  have hel : i.drawn.elems = [] := List.eq_nil_of_length_eq_zero (hr.elems.trans hE0)
  have hok : locOk i L = true := by
    unfold locOk
    rw [hr.entry, hS, hI, hel, hr.trits, hr.poss, List.length_ofFn, hLe]
    simp [hn, hz, ← hE, hm, hT, hpos, hE0]
  exact ⟨hok, (locPositions_iff i L _).2 ⟨hok, by rw [poss_eq hp hr]⟩⟩

/-- G34 at the same positions. -/
theorem loc_g34 {e : Fmt.Entry} {m nE nT : ℕ} {x : LocIn m (F P)} {ys : fields m (F P)}
    (h : Spec e m nE nT x ys) :
    (Positions.drawsOf ys).all (fun y => decide (y < 2 ^ e.logN)) = true :=
  Positions.g34 h.2.2.2.2

/-- **Completeness against upstream**: `Rep` and upstream's yes give the honest prover's facts. -/
theorem prover_of {e : Fmt.Entry} {m nE nT : ℕ} {r : Fmt.Row}
    {x : LocIn m (F P)} {i : _root_.Tw.K2.SwIn} {L : ℕ}
    (hr : Rep e m nE nT r x i) (hL : x.logN.val = L) (hok : locOk i L = true)
    (hw : ∀ j : Fin m, (x.words[j]).Ok) : ProverReq e m nE nT x := by
  have hok' := hok
  unfold locOk at hok'
  rw [hr.entry, hr.trits, hr.poss, List.length_ofFn] at hok'
  simp at hok'
  obtain ⟨⟨⟨⟨⟨⟨hn, hz⟩, hS⟩, hI⟩, ⟨hE, hm⟩, hT⟩, hLe, hpos⟩, hel⟩ := hok'
  rw [hel] at hE
  have hE0 : nE = 0 := by rw [← hr.elems, hel]; rfl
  refine ⟨hw, staticOk_iff.2 ⟨hn, hz, ?_, hm, hT, hpos, hE0⟩, ?_, ?_, ?_⟩
  · rw [hE0, ← hE]; rfl
  · rw [hr.settled, hS]; rfl
  · rw [← ZMod.val_eq_zero, hr.left, hI]
  · rw [← ZMod.natCast_zmod_val x.logN, hL, hLe]

/-- A round of kind `positions` with no elements, trits or seal: upstream's draws of its row. -/
theorem drawRound_loc (e : Fmt.Entry) (r : Fmt.Row) (ht : e.trits = 0) (hE : e.drawE = 0)
    (hz : e.drawNZ = 0) :
    Fmt.drawRound .two e .positions r =
      ⟨[], List.ofFn (n := e.poss) fun j => (r j).toNat % 2 ^ e.logN, [], none⟩ := by
  rw [FlashVerify.Transcript.Draws.drawRound_eq e .positions r ht (by decide) (by decide)
    (fun j hj => by rw [hE] at hj; omega) (by omega) (fun j h1 h2 => by omega)]
  rw [List.ofFn_eq_nil_iff.2 (by omega : e.drawE - e.drawNZ = 0), List.ofFn_eq_nil_iff.2 hz]
  rfl

/-- `Rep` from upstream's draws of the round's row, at a LOC-shaped entry. -/
theorem Rep.ofRound {e : Fmt.Entry} {r : Fmt.Row} {x : LocIn e.poss (F P)} {i : _root_.Tw.K2.SwIn}
    (ht : e.trits = 0) (hE : e.drawE = 0) (hz : e.drawNZ = 0) (he : i.entry = e)
    (hd : i.drawn = Fmt.drawRound .two e .positions r)
    (hw : ∀ j : Fin e.poss, (x.words[j]).toU = r j)
    (hs : x.settled = if i.settled then 1 else 0) (hl : x.left.val = i.itemsLeft) :
    Rep e e.poss 0 0 r x i := by
  rw [drawRound_loc e r ht hE hz] at hd
  exact ⟨he, hw, by rw [hd], by rw [hd]; rfl, by rw [hd]; rfl, hs, hl⟩

/-! ### The `logN` cell is the old main code's log-length (SW-2b) -/

/-- **The `logN` cell is the old main code's log-length**: the code `c` that upstream's
`switchBehind` reads (`i.st.codes.base[i.old.code]?`, G30) before it closes «LOC» at `c.logN`. -/
structure RepCode {m : ℕ} (x : LocIn m (F P)) (i : _root_.Tw.K2.SwIn) (c : OnBytes.Code) :
    Prop where
  code : i.st.codes.base[i.old.code]? = some c
  logN : x.logN.val = c.logN

/-- **Soundness against upstream at the code's log-length**: the spec, `Rep` and `RepCode` give
`locOk` and the positions at `c.logN`, the log-length `switchBehind` uses (and `c.logN = e.logN`). -/
theorem loc_sound_code {e : Fmt.Entry} (hk : e.logN ≤ 32) {m nE nT : ℕ} {r : Fmt.Row}
    {x : LocIn m (F P)} {i : _root_.Tw.K2.SwIn} {ys : fields m (F P)} {c : OnBytes.Code}
    (h : Spec e m nE nT x ys) (hr : Rep e m nE nT r x i) (hc : RepCode x i c) :
    c.logN = e.logN ∧ locOk i c.logN = true ∧
      _root_.Tw.K2.locPositions i c.logN =
        .ok (OnBytes.Positions.ofDraws c.logN (Positions.drawsOf ys)) :=
  ⟨by rw [← hc.logN]; exact logN_val hk h.2.2.2.1, loc_sound hk h hr hc.logN⟩

/-- The plan's check: code `j` of the list `cs` is there and has log-length `L`. -/
def codeLogOk (cs : OnBytes.Codes) (j L : ℕ) : Bool :=
  match cs.base[j]? with
  | some c => c.logN == L
  | none => false

theorem code_of_plan {i : _root_.Tw.K2.SwIn} {cs : OnBytes.Codes} {j L : ℕ}
    (hcs : i.st.codes = cs) (hj : i.old.code = j) (hd : codeLogOk cs j L = true) :
    ∃ c, i.st.codes.base[i.old.code]? = some c ∧ c.logN = L := by
  rw [hcs, hj]
  unfold codeLogOk at hd
  cases e : cs.base[j]? with
  | none => rw [e] at hd; simp at hd
  | some c =>
    rw [e] at hd
    exact ⟨c, rfl, beq_iff_eq.1 hd⟩

/-- **`RepCode` from the plan** (no cell beyond the constant): under the spec the cell is
`e.logN`; the codes and the old code's number are the plan's, and `codeLogOk` is decided. -/
theorem repCode_of_plan {e : Fmt.Entry} (hk : e.logN ≤ 32) {m nE nT : ℕ} {x : LocIn m (F P)}
    {ys : fields m (F P)} {i : _root_.Tw.K2.SwIn} {cs : OnBytes.Codes} {j : ℕ}
    (h : Spec e m nE nT x ys) (hcs : i.st.codes = cs) (hj : i.old.code = j)
    (hd : codeLogOk cs j e.logN = true) : ∃ c, RepCode x i c := by
  obtain ⟨c, hc, hl⟩ := code_of_plan hcs hj hd
  exact ⟨c, hc, by rw [hl]; exact logN_val hk h.2.2.2.1⟩

/-- **Completeness side**: at an upstream yes `locOk i c.logN` (c the old main code), the honest
cell `e.logN` is the code's log-length. -/
theorem repCode_of_ok {e : Fmt.Entry} (hk : e.logN ≤ 32) {m nE nT : ℕ} {r : Fmt.Row}
    {x : LocIn m (F P)} {i : _root_.Tw.K2.SwIn} {c : OnBytes.Code} (hr : Rep e m nE nT r x i)
    (hcode : i.st.codes.base[i.old.code]? = some c) (hok : locOk i c.logN = true)
    (hx : x.logN = ((e.logN : ℕ) : F P)) : RepCode x i c := by
  have hok' := hok
  unfold locOk at hok'
  rw [hr.entry, hr.trits, hr.poss, List.length_ofFn] at hok'
  simp at hok'
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, ⟨-, -⟩, -⟩, he, -⟩, -⟩ := hok'
  exact ⟨hcode, by rw [← he]; exact logN_val hk hx⟩

/-- At the stored files: code 0 of the proof file's codes (the first chain's main code) has
log-length 23. -/
theorem codeLog_full :
    codeLogOk VerifiableInference.PlanWritten.proofSizedFull.codes 0 23 = true := by decide

end FlashVerify.Lane.Enc.Loc
