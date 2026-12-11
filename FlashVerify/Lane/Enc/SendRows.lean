import FlashVerify.Lane.Enc.SendCircuit

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K1-1f: the sample rows in the send circuit (`Send.circuitRows`)

`circuitRows Pl ms` = `Send.circuit Pl` plus, for every sample row of the sending, one `RowE` on
that row's seed cells and equality rows tying `RowE`'s outputs to the row's cells in the layout.
The messages' row shapes are plan data (`ms : List MsgPlan`, one entry per message to sample:
number, cube, pad places, answers); the rows are a list-recursive chain of assertions over the
plan's slot list (`slotsL`), never unrolled in elaboration (`allA`, the `EqTable` pattern).

Layout (`RowsIn`): `send` (the cells of `Send.circuit`), then `rows`: per message, per answer `i`,
`2 + n` extension cells (`front` main, `front` mask, the `n` pad coefficients), in plan order.
Row `i` of a message reads seed `i` (drawn cells `i (bits + 1) ..`, limbs read as field cells,
`extOf`). Its target is answer cell `a` (the message's first answer number plus `i`): that is
wiring (`loopRows_targets`), so `Target.circuit` costs nothing here and is not called.

The rows stay cells: they are sample rows (a few per sending, `≤ 2k` cells over the run), which
contract 16.2 keeps in the core across a cut (rule 4: "sample rows, roots (core)"; lead, SW-0b/0c:
"sample-0 rows and positions stay cells"); the `BlobFor` rule is for the frozen big vectors
(`d[0]`, the door row, generator rows).
-/

namespace FlashVerify.Lane.Enc.Send
open FlashVerify.E3
open FlashVerify.Narrow

/-! ## Entries at a plan index, no proof at the call site -/

/-- Entry `i` of a vector, `d` beyond the end. -/
def vget {α : Type} {n : ℕ} (v : Vector α n) (i : ℕ) (d : α) : α :=
  if h : i < n then v[i] else d

theorem vget_of_lt {α : Type} {n : ℕ} (v : Vector α n) (i : ℕ) (d : α) (h : i < n) :
    vget v i d = v[i] := by
  simp [vget, h]

theorem eval_vget {M : TypeMap} [ProvableStruct M] {m : ℕ} (env : Environment (F P))
    (v : Var (ProvableVector M m) (F P)) (i : ℕ) (d : Var M (F P)) :
    ProvableStruct.eval env (vget v i d) = vget (eval env v) i (ProvableStruct.eval env d) := by
  unfold vget
  split
  · rename_i h; exact eval_at env v _ rfl i h
  · rfl

/-! ## Limb words as extension cells -/

/-- An element's limb words as one extension cell each coordinate: `lo + 2^32 hi`. -/
def extOf (b : Var BetaC (F P)) : Var Ext (F P) :=
  ⟨b.c0.lo + b.c0.hi * 4294967296, b.c1.lo + b.c1.hi * 4294967296,
    b.c2.lo + b.c2.hi * 4294967296⟩

def extV (b : BetaC (F P)) : Ext (F P) :=
  ⟨b.c0.lo + b.c0.hi * 4294967296, b.c1.lo + b.c1.hi * 4294967296,
    b.c2.lo + b.c2.hi * 4294967296⟩

theorem eval_extOf (env : Environment (F P)) (b : Var BetaC (F P)) :
    ProvableStruct.eval env (extOf b) = extV (ProvableStruct.eval env b) := by
  simp [extOf, extV, circuit_norm, explicit_provable_type]

def zeroBC : Var BetaC (F P) := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def zeroBV : BetaC (F P) := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
def zeroX : Var Ext (F P) := ⟨0, 0, 0⟩
def zeroXV : Ext (F P) := ⟨0, 0, 0⟩

theorem eval_zeroBC (env : Environment (F P)) : ProvableStruct.eval env zeroBC = zeroBV := by
  simp [zeroBC, zeroBV, circuit_norm, explicit_provable_type]

theorem eval_zeroX (env : Environment (F P)) : ProvableStruct.eval env zeroX = zeroXV := by
  simp [zeroX, zeroXV, circuit_norm, explicit_provable_type]

theorem toE_vget_eval {nr : ℕ} (env : Environment (F P)) (v : Var (ProvableVector Ext nr) (F P))
    (x : Vector (Ext (F P)) nr) (h : eval env v = x) (i : ℕ) :
    toE (ProvableStruct.eval env (vget v i zeroX)) = toE (vget x i zeroXV) := by
  rw [eval_vget, eval_zeroX, h]

/-! ## A row's seed cells and row cells -/

/-- Seed `si`'s cells (point and factor) among the drawn cells, at the row plan's point length. -/
def seedVar (R : RowPlan) {sd : ℕ} (si : ℕ) (dr : Vector (Var BetaC (F P)) sd) :
    Var (SeedIn R.B) (F P) :=
  ⟨Vector.ofFn fun j : Fin R.B => extOf (vget dr (si * (R.B + 1) + j.val) zeroBC),
    extOf (vget dr (si * (R.B + 1) + R.B) zeroBC)⟩

def seedV (R : RowPlan) {sd : ℕ} (si : ℕ) (dr : Vector (BetaC (F P)) sd) : SeedIn R.B (F P) :=
  ⟨Vector.ofFn fun j : Fin R.B => extV (vget dr (si * (R.B + 1) + j.val) zeroBV),
    extV (vget dr (si * (R.B + 1) + R.B) zeroBV)⟩

theorem eval_seedVar (R : RowPlan) {sd : ℕ} (si : ℕ) (env : Environment (F P))
    (dr : Var (ProvableVector BetaC sd) (F P)) :
    eval env (seedVar R si dr) = seedV R si (eval env dr) := by
  simp only [seedVar, seedV, circuit_norm]
  refine ⟨?_, by rw [eval_extOf, eval_vget, eval_zeroBC]⟩
  ext j hj
  simp only [eval_vector, Vector.getElem_map, Vector.getElem_ofFn]
  rw [ProvableStruct.eval_eq_eval, eval_extOf, eval_vget, eval_zeroBC]
  exact congrArg (fun v => extV (vget v (si * (R.B + 1) + j) zeroBV)) (eval_vector env dr)

theorem eval_seedVar' (R : RowPlan) {sd : ℕ} (si : ℕ) (env : Environment (F P))
    (dr : Var (ProvableVector BetaC sd) (F P)) :
    ProvableStruct.eval env (seedVar R si dr) = seedV R si (eval env dr) := by
  rw [← ProvableStruct.eval_eq_eval]; exact eval_seedVar R si env dr


/-- A row's cells at offset `off`: `front` main, `front` mask, then the `n` coefficients. -/
def rowV (n : ℕ) {nr : ℕ} (off : ℕ) (rows : Vector (Ext (F P)) nr) : RowOut n (F P) :=
  ⟨vget rows off zeroXV, vget rows (off + 1) zeroXV,
    Vector.ofFn fun j : Fin n => vget rows (off + 2 + j.val) zeroXV⟩

theorem rowV_c (n : ℕ) {nr : ℕ} (off : ℕ) (rows : Vector (Ext (F P)) nr) (j : ℕ) (hj : j < n) :
    (rowV n off rows).c[j] = vget rows (off + 2 + j) zeroXV := by
  simp [rowV]

/-- `rowSpec` reads its outputs only through `toE`. -/
theorem rowSpec_congr (R : RowPlan) (i : SeedIn R.B (F P)) (o o' : RowOut R.n (F P))
    (h1 : toE o.fMain = toE o'.fMain) (h2 : toE o.fMask = toE o'.fMask)
    (h3 : ∀ j (hj : j < R.n), toE o.c[j] = toE o'.c[j]) (h : rowSpec R i o) : rowSpec R i o' := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨h1 ▸ a, h2 ▸ b, fun j hj => ?_⟩
  rw [← h3 j hj, c j hj]
  cases R.c.hasMask <;> simp [h1, h2]

/-- `rowSpec` fixes its outputs (read through `toE`). -/
theorem rowSpec_unique (R : RowPlan) (i : SeedIn R.B (F P)) (o o' : RowOut R.n (F P))
    (h : rowSpec R i o) (h' : rowSpec R i o') :
    toE o.fMain = toE o'.fMain ∧ toE o.fMask = toE o'.fMask ∧
      ∀ j (hj : j < R.n), toE o.c[j] = toE o'.c[j] := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨a', b', c'⟩ := h'
  refine ⟨a.trans a'.symm, b.trans b'.symm, fun j hj => ?_⟩
  rw [c j hj, c' j hj]
  cases R.c.hasMask <;> simp [a, a', b, b']

/-! ## Two extension cells are equal, as rows -/

structure ExtPair (F : Type) where
  a : Ext F
  b : Ext F
deriving ProvableStruct

def eqExtMain (x : Var ExtPair (F P)) : Circuit (F P) Unit := do
  assertZero (x.a.c0 - x.b.c0)
  assertZero (x.a.c1 - x.b.c1)
  assertZero (x.a.c2 - x.b.c2)

instance eqExtElaborated : ElaboratedCircuit (F P) ExtPair unit eqExtMain := by
  elaborate_circuit

/-- **Two extension cells are equal** (three constraints). -/
def EqExt.circuit : FormalAssertion (F P) ExtPair where
  main := eqExtMain
  Spec x := toE x.a = toE x.b
  soundness := by
    circuit_proof_start [eqExtMain]
    obtain ⟨h1, h2, h3⟩ := h_holds
    simp only [toE, sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3]
  completeness := by
    circuit_proof_start [eqExtMain]
    simp only [toE, Code.Cubic.mk.injEq] at h_spec
    obtain ⟨h1, h2, h3⟩ := h_spec
    exact ⟨sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, sub_eq_zero.mpr h3⟩

@[circuit_norm] theorem eqExt_req : EqExt.circuit.channelsWithRequirements = [] := rfl
@[circuit_norm] theorem rowE_req (R : RowPlan) : (RowE R).channelsWithRequirements = [] := rfl

/-! ## One sample row: `RowE` on its seed, its outputs equal to its cells -/

/-- The cells of a sending with its sample rows. -/
structure RowsIn (sd na nr : ℕ) (F : Type) where
  send : SendIn sd na F
  rows : Vector (Ext F) nr
deriving ProvableStruct

def rowAMain (R : RowPlan) (si off : ℕ) {sd na nr : ℕ} (x : Var (RowsIn sd na nr) (F P)) :
    Circuit (F P) Unit := do
  let o ← RowE R (seedVar R si x.send.drawn)
  EqExt.circuit ⟨o.fMain, vget x.rows off zeroX⟩
  EqExt.circuit ⟨o.fMask, vget x.rows (off + 1) zeroX⟩
  let _ ← Circuit.map (Vector.ofFn fun j : Fin R.n =>
    (⟨o.c[j.val], vget x.rows (off + 2 + j.val) zeroX⟩ : Var ExtPair (F P))) fun pr =>
      EqExt.circuit pr
  pure ()

instance rowAElaborated (R : RowPlan) (si off : ℕ) (sd na nr : ℕ) :
    ElaboratedCircuit (F P) (RowsIn sd na nr) unit (rowAMain R si off) := by
  elaborate_circuit


theorem rowA_of (R : RowPlan) (off : ℕ) {nr : ℕ} (s : SeedIn R.B (F P)) (fM fK : Ext (F P))
    (cv : Vector (Ext (F P)) R.n) (rows : Vector (Ext (F P)) nr) (hr : rowSpec R s ⟨fM, fK, cv⟩)
    (h1 : toE fM = toE (vget rows off zeroXV))
    (h2 : toE fK = toE (vget rows (off + 1) zeroXV))
    (h3 : ∀ j (hj : j < R.n), toE cv[j] = toE (vget rows (off + 2 + j) zeroXV)) :
    rowSpec R s (rowV R.n off rows) :=
  rowSpec_congr R s _ _ h1 h2 (fun j hj => by rw [h3 j hj]; simp [rowV]) hr

theorem rowA_complete_of (R : RowPlan) (off : ℕ) {nr : ℕ} (s : SeedIn R.B (F P))
    (fM fK : Ext (F P)) (cv : Vector (Ext (F P)) R.n) (rows : Vector (Ext (F P)) nr)
    (h : rowSpec R s ⟨fM, fK, cv⟩) (h' : rowSpec R s (rowV R.n off rows)) :
    toE fM = toE (vget rows off zeroXV) ∧ toE fK = toE (vget rows (off + 1) zeroXV) ∧
      ∀ j (hj : j < R.n), toE cv[j] = toE (vget rows (off + 2 + j) zeroXV) := by
  obtain ⟨a, b, c⟩ := rowSpec_unique R s _ _ h h'
  exact ⟨a, b, fun j hj => by rw [c j hj]; simp [rowV]⟩

/-- **One sample row, as rows:** `RowE R` on seed `si`'s cells, and its `2 + n` outputs equal to
the row's cells at offset `off` (`3 (2 + n)` constraints). Spec: `rowSpec` at the cells. -/
def rowA (R : RowPlan) (si off : ℕ) (sd na nr : ℕ) : FormalAssertion (F P) (RowsIn sd na nr) where
  main := rowAMain R si off
  Spec x := rowSpec R (seedV R si x.send.drawn) (rowV R.n off x.rows)
  soundness := by
    circuit_proof_start [rowAMain, RowE, EqExt.circuit]
    obtain ⟨hr, h1, h2, h3⟩ := h_holds
    have hdr := h_input.1.2.1
    have hrw := h_input.2
    rw [eval_seedVar', hdr] at hr
    refine rowA_of R off _ _ _ _ input_rows hr ?_ ?_ ?_
    · exact h1.trans (toE_vget_eval env _ _ hrw _)
    · exact h2.trans (toE_vget_eval env _ _ hrw _)
    · intro j hj
      simp only [eval_vector, Vector.getElem_map]
      rw [ProvableStruct.eval_eq_eval]
      exact (h3 ⟨j, hj⟩).trans (toE_vget_eval env _ _ hrw _)
  completeness := by
    circuit_proof_start [rowAMain, RowE, EqExt.circuit]
    have hdr := h_input.1.2.1
    have hrw := h_input.2
    rw [eval_seedVar', hdr] at h_env
    obtain ⟨c1, c2, c3⟩ := rowA_complete_of R off _ _ _ _ input_rows h_env h_spec
    refine ⟨c1.trans (toE_vget_eval _ _ _ hrw _).symm,
      c2.trans (toE_vget_eval _ _ _ hrw _).symm, fun i => ?_⟩
    have := c3 i.val i.isLt
    simp only [eval_vector, Vector.getElem_map] at this
    rw [ProvableStruct.eval_eq_eval] at this
    exact this.trans (toE_vget_eval _ _ _ hrw _).symm

/-! ## Joining assertions over one input -/

def bothMain {In : TypeMap} [ProvableType In] (A B : FormalAssertion (F P) In)
    (x : Var In (F P)) : Circuit (F P) Unit := do
  A x
  B x

instance bothElaborated {In : TypeMap} [ProvableType In] (A B : FormalAssertion (F P) In) :
    ElaboratedCircuit (F P) In unit (bothMain A B) := by
  elaborate_circuit

/-- Two assertions on one input (both without assumptions or requirement channels). -/
def both {In : TypeMap} [ProvableType In] (A B : FormalAssertion (F P) In)
    (hA : ∀ x, A.Assumptions x) (hB : ∀ x, B.Assumptions x)
    (hAR : A.channelsWithRequirements = []) (hBR : B.channelsWithRequirements = []) :
    FormalAssertion (F P) In where
  main := bothMain A B
  Spec x := A.Spec x ∧ B.Spec x
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [bothMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [hAR, hBR]
  soundness := by
    circuit_proof_start [bothMain]
    exact ⟨⟨h_holds.1 (hA _), h_holds.2 (hB _)⟩, Or.inl hAR, Or.inl hBR⟩
  completeness := by
    circuit_proof_start [bothMain]
    exact ⟨⟨hA _, h_spec.1⟩, hB _, h_spec.2⟩

/-- No rows. -/
def trivA {In : TypeMap} [ProvableType In] : FormalAssertion (F P) In where
  main _ := pure ()
  Spec _ := True
  soundness := by circuit_proof_start
  completeness := by circuit_proof_start

/-! ## All sample rows: a chain over the plan's slots -/

/-- One sample row's place in the plan: its row plan, its seed, the offset of its cells. -/
structure Slot where
  R : RowPlan
  seed : ℕ
  off : ℕ

/-- Every slot's row spec holds at its cells. -/
def RowsOk {sd na nr : ℕ} (l : List Slot) (x : RowsIn sd na nr (F P)) : Prop :=
  ∀ s ∈ l, rowSpec s.R (seedV s.R s.seed x.send.drawn) (rowV s.R.n s.off x.rows)

/-- **The rows of a slot list as one assertion**, built by recursion on the list (one `rowA` per
slot), with its facts. -/
def allA (sd na nr : ℕ) : (l : List Slot) → { A : FormalAssertion (F P) (RowsIn sd na nr) //
    (∀ x, A.Assumptions x) ∧ (∀ x, A.Spec x ↔ RowsOk l x) ∧ A.channelsWithRequirements = [] }
  | [] => ⟨trivA, fun _ => trivial, fun x => by simp [RowsOk, trivA], rfl⟩
  | s :: l =>
    let r := allA sd na nr l
    ⟨both (rowA s.R s.seed s.off sd na nr) r.1 (fun _ => trivial) r.2.1 rfl r.2.2.2,
      fun _ => trivial,
      fun x => by
        show (rowSpec _ _ _ ∧ r.1.Spec x) ↔ _
        rw [r.2.2.1 x]
        simp [RowsOk],
      rfl⟩

/-! ## The plan's messages and the layout -/

/-- What the plan fixes for one message to sample: its number, cube, pad places, answers. -/
structure MsgPlan where
  o : ℕ
  c : OnBytes.SampleCube
  places : List OnBytes.PadPlace
  answers : ℕ

namespace MsgPlan
/-- The plan of the message's row for answer `i`, seed points of `B` coordinates. -/
def row (m : MsgPlan) (i B : ℕ) : RowPlan := ⟨m.c, m.places, i, B⟩
/-- The cells of one row: `front` main, `front` mask, the coefficients. -/
abbrev w (m : MsgPlan) : ℕ := 2 + m.places.length
end MsgPlan

/-- The slots of the messages' rows, message after message, row after row; cells from `c0`. -/
def slotsL (B : ℕ) : List MsgPlan → ℕ → List Slot
  | [], _ => []
  | m :: ms, c0 => (List.range m.answers).map (fun i => ⟨m.row i B, i, c0 + i * m.w⟩) ++
      slotsL B ms (c0 + m.answers * m.w)

/-- The row cells of the messages. -/
def cellsL : List MsgPlan → ℕ
  | [] => 0
  | m :: ms => m.answers * m.w + cellsL ms

/-- The plan of a message to sample (number, shape) at the codes. -/
def msgOf (codes : OnBytes.Codes) (m : ℕ × OnBytes.OracleShape) : MsgPlan :=
  ⟨m.1, OnBytes.Send.cube codes m.2, (VerifiableInference.Desc.Own.padMade codes m.2).getD [],
    m.2.answers⟩

/-! ## The send circuit with its sample rows -/

def rowsMain (Pl : SendPlan) (ms : List MsgPlan)
    (x : Var (RowsIn Pl.sd Pl.need (cellsL ms)) (F P)) : Circuit (F P) Unit := do
  circuit Pl x.send
  (allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).1 x

instance rowsElaborated (Pl : SendPlan) (ms : List MsgPlan) :
    ElaboratedCircuit (F P) (RowsIn Pl.sd Pl.need (cellsL ms)) unit (rowsMain Pl ms) := by
  elaborate_circuit

/-- What the rows give: `Send.circuit`'s `CellSpec`, and every sample row's spec at its cells. -/
def RowsSpec (Pl : SendPlan) (ms : List MsgPlan) (x : RowsIn Pl.sd Pl.need (cellsL ms) (F P)) :
    Prop :=
  CellSpec Pl x.send ∧ RowsOk (slotsL Pl.bits ms 0) x

@[circuit_norm] theorem circuit_req (Pl : SendPlan) :
    (circuit Pl).channelsWithRequirements = [] := rfl

/-- **The K1 send circuit with its sample rows** (`FormalAssertion`, no assumptions):
`Send.circuit Pl` on the send cells, then per sample row (plan slots `slotsL`) one `RowE` on its
seed's cells with its outputs equal to the row's cells. Spec `RowsSpec`; with `Tie`, `PlanSend`
and the message plans `ms` = the sending's messages (`msgOf`) it is `Send.Spec` plus the new sample
rows of `d₂` bound to the cells (`soundRows`, `completeRows`). -/
def circuitRows (Pl : SendPlan) (ms : List MsgPlan) :
    FormalAssertion (F P) (RowsIn Pl.sd Pl.need (cellsL ms)) where
  main := rowsMain Pl ms
  Spec := RowsSpec Pl ms
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [rowsMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [(allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.2.2]
  soundness := by
    circuit_proof_start [rowsMain]
    obtain ⟨h1, h2⟩ := h_holds
    exact ⟨⟨h1 trivial, ((allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.2.1 _).1
      (h2 ((allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.1 _))⟩,
      Or.inl (allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.2.2⟩
  completeness := by
    circuit_proof_start [rowsMain]
    exact ⟨⟨trivial, h_spec.1⟩, (allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.1 _,
      ((allA Pl.sd Pl.need (cellsL ms) (slotsL Pl.bits ms 0)).2.2.1 _).2 h_spec.2⟩

/-! ## From the cells to `formMade`'s values -/

section Bridge
open OnBytes Desc.Plain
open OnBytes.Slice (readE)

variable {L : Type}

/-- An element's limb words, read as extension cells, are the element read in `Cb.Gl.E`. -/
theorem toE_extV (b : BetaC (F P)) (h : b.Ok) : toE (extV b) = readE b.toE := by
  obtain ⟨h0, h1, h2⟩ := h
  have e : ∀ w : Word (F P), w.Ok → ((w.toU.toNat : ℕ) : F P) = w.lo + w.hi * 4294967296 := by
    intro w hw
    rw [FlashVerify.Transcript.Query.toU_toNat_word hw]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring
  apply Code.Cubic.ext
  · exact (e _ h0).symm
  · exact (e _ h1).symm
  · exact (e _ h2).symm

theorem zeroBV_ok : zeroBV.Ok := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [zeroBV]

theorem vget_ok {sd : ℕ} (dr : Vector (BetaC (F P)) sd) (h : ∀ k : Fin sd, (dr[k.val]).Ok)
    (k : ℕ) : (vget dr k zeroBV).Ok := by
  unfold vget
  split
  · rename_i hk; exact h ⟨k, hk⟩
  · exact zeroBV_ok

/-- Seed `i` as the drawn cells spell it (point of `B` elements, then the factor). -/
def seedE (B : ℕ) {sd : ℕ} (dr : Vector (BetaC (F P)) sd) (i : ℕ) : SampleSeed :=
  ⟨List.ofFn fun j : Fin B => (vget dr (i * (B + 1) + j.val) zeroBV).toE,
    (vget dr (i * (B + 1) + B) zeroBV).toE⟩

/-- `RowE`'s seed input reads the seed the cells spell. -/
theorem seedV_read (R : RowPlan) {sd : ℕ} (dr : Vector (BetaC (F P)) sd)
    (h : ∀ k : Fin sd, (dr[k.val]).Ok) (i : ℕ) :
    (seedV R i dr).z.toList.map toE = (seedE R.B dr i).z.map readE ∧
    toE (seedV R i dr).beta = readE (seedE R.B dr i).beta := by
  refine ⟨?_, toE_extV _ (vget_ok dr h _)⟩
  simp only [seedV, seedE, Vector.toList_ofFn, List.map_ofFn]
  congr 1
  funext j
  exact toE_extV _ (vget_ok dr h _)

/-- **The seed cut is the cells:** seed `i` of the fixed-place cut of the drawn elements is the
seed the drawn cells spell. -/
theorem cut_eq_seedE (Pl : SendPlan) (x : SendIn Pl.sd Pl.need (F P)) (i : ℕ) (hi : i < Pl.ans) :
    (cut Pl.bits Pl.ans (drawnE Pl x))[i]'(by rw [length_cut]; exact hi) =
      seedE Pl.bits x.drawn i := by
  rw [cut_getElem _ _ _ i hi]
  have hlt := betaAt_lt Pl.bits Pl.ans i hi
  have hl : (drawnE Pl x).length = Pl.sd := by simp [drawnE]
  have hlt' : i * (Pl.bits + 1) + Pl.bits < Pl.sd := hlt
  unfold seedE
  congr 1
  · apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hl, List.length_ofFn]
      generalize i * (Pl.bits + 1) = q at hlt' ⊢
      omega
    · intro j h1 h2
      simp only [List.length_ofFn, List.length_take, List.length_drop] at h1 h2
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      simp only [drawnE, List.getElem_ofFn]
      rw [vget_of_lt _ _ _ (by omega)]
  · rw [headD_drop _ _ _ (by rw [hl]; exact hlt)]
    simp only [drawnE, List.getElem_ofFn]
    rw [vget_of_lt _ _ _ hlt]

/-- **A row's cells hold `formMade`'s values** at the seed the drawn cells spell: `front` main,
`front` mask, and every pad unit's coefficient, read in `Cb.Gl.E`. -/
def RowCells (B : ℕ) (m : MsgPlan) (i off : ℕ) {sd na nr : ℕ} (x : RowsIn sd na nr (F P)) :
    Prop :=
  toE (vget x.rows off zeroXV) = readE (OnBytes.Send.front (seedE B x.send.drawn i).z
    (m.row i B).c (m.row i B).c.mainBits false) ∧
  toE (vget x.rows (off + 1) zeroXV) = readE (OnBytes.Send.front (seedE B x.send.drawn i).z
    (m.row i B).c (m.row i B).c.maskBits true) ∧
  ∀ j (hj : j < (m.row i B).n), toE (vget x.rows (off + 2 + j) zeroXV) =
    readE (unitOf m.o i (seedE B x.send.drawn i).beta (onMainOf (m.row i B) (seedE B x.send.drawn i))
      (onMaskOf (m.row i B) (seedE B x.send.drawn i)) (m.row i B).places[j]).coeff

/-- Every row of every message: its cells hold its values (offsets from `c0`). -/
def MsgsCells (B : ℕ) {sd na nr : ℕ} (x : RowsIn sd na nr (F P)) : List MsgPlan → ℕ → Prop
  | [], _ => True
  | m :: ms, c0 => (∀ i, i < m.answers → RowCells B m i (c0 + i * m.w) x) ∧
      MsgsCells B x ms (c0 + m.answers * m.w)

theorem rowSpec_iff_cells (B : ℕ) (m : MsgPlan) (i off : ℕ) {sd na nr : ℕ}
    (x : RowsIn sd na nr (F P)) (hok : ∀ k : Fin sd, (x.send.drawn[k.val]).Ok)
    (hpart : ∀ p ∈ m.places, p.part = if m.c.hasMask then OnBytes.Part.mask else OnBytes.Part.main) :
    rowSpec (m.row i B) (seedV (m.row i B) i x.send.drawn) (rowV (m.row i B).n off x.rows) ↔
      RowCells B m i off x := by
  obtain ⟨hz, hb⟩ := seedV_read (m.row i B) x.send.drawn hok i
  rw [row_iff (m.row i B) m.o (seedE B x.send.drawn i) _ _ hz hb hpart]
  simp only [RowCells, rowV, Vector.getElem_ofFn]
  try rfl

theorem rowsOk_cons (B : ℕ) (m : MsgPlan) (ms : List MsgPlan) (c0 : ℕ) {sd na nr : ℕ}
    (x : RowsIn sd na nr (F P)) :
    RowsOk (slotsL B (m :: ms) c0) x ↔
      (∀ i, i < m.answers → rowSpec (m.row i B) (seedV (m.row i B) i x.send.drawn)
        (rowV (m.row i B).n (c0 + i * m.w) x.rows)) ∧
      RowsOk (slotsL B ms (c0 + m.answers * m.w)) x := by
  simp only [RowsOk, slotsL, List.forall_mem_append, List.forall_mem_map, List.mem_range]

/-- **The rows' specs are the rows' values**, message after message. -/
theorem rowsOk_iff_cells (B : ℕ) {sd na nr : ℕ} (x : RowsIn sd na nr (F P))
    (hok : ∀ k : Fin sd, (x.send.drawn[k.val]).Ok) :
    ∀ (ms : List MsgPlan) (c0 : ℕ),
      (∀ m ∈ ms, ∀ p ∈ m.places, p.part =
        if m.c.hasMask then OnBytes.Part.mask else OnBytes.Part.main) →
      (RowsOk (slotsL B ms c0) x ↔ MsgsCells B x ms c0)
  | [], c0, _ => by simp [RowsOk, slotsL, MsgsCells]
  | m :: ms, c0, hp => by
    rw [rowsOk_cons, rowsOk_iff_cells B x hok ms _ (fun m' hm' => hp m' (List.mem_cons_of_mem _ hm'))]
    simp only [MsgsCells]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => (rowSpec_iff_cells B m i _ x hok (hp m (by simp))).1 (h1 i hi), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => (rowSpec_iff_cells B m i _ x hok (hp m (by simp))).2 (h1 i hi), h2⟩

theorem msgOf_part (codes : Codes) (m : ℕ × OracleShape)
    (h : (VerifiableInference.Desc.Own.padMade codes m.2).isSome) :
    ∀ p ∈ (msgOf codes m).places, p.part =
      if (msgOf codes m).c.hasMask then OnBytes.Part.mask else OnBytes.Part.main := by
  obtain ⟨places, hp⟩ := Option.isSome_iff_exists.1 h
  simp only [msgOf, hp, Option.getD_some]
  exact padMade_part codes m.2 places hp

/-! ## The rows `loopRows` makes, bound to the cells -/

/-- **A sample row bound to the cells:** its target is answer cell `a`, its units are `formMade`'s
units at the seed the drawn cells spell (message, plan part and index from the plan), its terms
the two tensors at that seed, and its cells hold its values (`RowCells`: the `front` scalars and
every coefficient, read in `Cb.Gl.E`). -/
def RowBound (B : ℕ) (m : MsgPlan) (i a off : ℕ) {sd na nr : ℕ} (x : RowsIn sd na nr (F P))
    (r : Row) : Prop :=
  r.target = (vget x.send.answers a zeroBV).toE ∧
  r.units.toList = (m.row i B).places.map (unitOf m.o i (seedE B x.send.drawn i).beta
    (onMainOf (m.row i B) (seedE B x.send.drawn i)) (onMaskOf (m.row i B) (seedE B x.send.drawn i))) ∧
  r.terms.toList =
    (if (m.row i B).c.hasMain then [⟨m.o, .main, onMainOf (m.row i B) (seedE B x.send.drawn i)⟩]
      else []) ++
    (if (m.row i B).c.hasMask then [⟨m.o, .mask, onMaskOf (m.row i B) (seedE B x.send.drawn i)⟩]
      else []) ∧
  RowCells B m i off x

/-- Every message's rows bound to the cells (cells from `c0`, answers from `a0`). -/
def MsgsBound (B : ℕ) {sd na nr : ℕ} (x : RowsIn sd na nr (F P)) :
    List MsgPlan → List (ℕ × Array Row) → ℕ → ℕ → Prop
  | [], [], _, _ => True
  | m :: ms, (o, rows) :: rs, c0, a0 => o = m.o ∧ rows.size = m.answers ∧
      (∀ i (hi : i < rows.size), RowBound B m i (a0 + i) (c0 + i * m.w) x rows[i]) ∧
      MsgsBound B x ms rs (c0 + m.answers * m.w) (a0 + m.answers)
  | _, _, _, _ => False

theorem row_bound (B : ℕ) {sd na nr : ℕ} (x : RowsIn sd na nr (F P))
    (hok : ∀ k : Fin sd, (x.send.drawn[k.val]).Ok) (codes : Codes) (o : ℕ) (s : OracleShape)
    (i a off : ℕ) (form : Row)
    (hf : VerifiableInference.Desc.Own.formMade codes s o (seedE B x.send.drawn i) i = some form)
    (y : E) (hy : y = (vget x.send.answers a zeroBV).toE)
    (hspec : rowSpec ((msgOf codes (o, s)).row i B)
      (seedV ((msgOf codes (o, s)).row i B) i x.send.drawn)
      (rowV ((msgOf codes (o, s)).row i B).n off x.rows)) :
    RowBound B (msgOf codes (o, s)) i a off x { form with target := y } := by
  obtain ⟨hz, hb⟩ := seedV_read ((msgOf codes (o, s)).row i B) x.send.drawn hok i
  obtain ⟨hu, hc, ht, h1, h2⟩ := sampleRow_cells codes s o i B _ form hf _ _ hz hb hspec
  refine ⟨hy, hu, ht, h1, h2, fun j hj => ?_⟩
  exact ((hc j hj).trans (congrArg toE (rowV_c _ off x.rows j hj))).symm

/-- **The rows `loopRows` makes are bound to the cells**, message after message, when the rows'
specs hold at their cells (`RowsOk`), the answers left are the answer cells from `a0`, and the
seeds are the fixed-place cut of the drawn cells. -/
theorem msgs_bound (Pl : SendPlan) {nr : ℕ} (x : RowsIn Pl.sd Pl.need nr (F P))
    (hok : ∀ k : Fin Pl.sd, (x.send.drawn[k.val]).Ok) (codes : Codes) :
    ∀ (l : List (ℕ × OracleShape)) (ys : List E) (rs : List (ℕ × Array Row)) (z : List E)
      (c0 a0 : ℕ),
      loopRows codes (cut Pl.bits Pl.ans (drawnE Pl x.send)) l ys = some (rs, z) →
      (∀ k (hk : k < ys.length), ys[k] = (vget x.send.answers (a0 + k) zeroBV).toE) →
      RowsOk (slotsL Pl.bits (l.map (msgOf codes)) c0) x →
      MsgsBound Pl.bits x (l.map (msgOf codes)) rs c0 a0
  | [], ys, rs, z, c0, a0, h, _, _ => by
    simp only [loopRows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [MsgsBound]
  | (o, s) :: l, ys, rs, z, c0, a0, h, hys, hrows => by
    simp only [loopRows, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨rows, ys'⟩, hr, ⟨rs', z'⟩, hl, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hlen, forms, hfo, hrowsL, rfl⟩ := (rowsFor_iff codes s o _ _ _ _ _ _).1 hr
    have hfl := formsOf_length hfo
    simp only [List.length_range] at hlen hfl
    have hsz : rows.size = s.answers := by
      rw [← Array.length_toList, hrowsL]; simp [targeted, hfl]; omega
    rw [List.map_cons, rowsOk_cons] at hrows
    obtain ⟨hrow, hrest⟩ := hrows
    simp only [List.map_cons, MsgsBound]
    refine ⟨rfl, hsz, fun i hi => ?_, ?_⟩
    · have hi' : i < forms.length := by rw [hfl, ← hsz]; exact hi
      obtain ⟨seed, hs, hf⟩ := formsOf_get codes s o _ _ forms hfo i hi'
        (by rw [List.length_range, ← hsz]; exact hi)
      simp only [List.getElem_range] at hs hf
      obtain ⟨hiL, hseed⟩ := List.getElem?_eq_some_iff.1 hs
      have hiA : i < Pl.ans := by rw [length_cut] at hiL; exact hiL
      rw [cut_eq_seedE Pl x.send i hiA] at hseed
      subst hseed
      have hget : rows[i] = { forms[i] with target := ys[i]'(by omega) } := by
        simp only [← Array.getElem_toList, hrowsL, List.nil_append, targeted,
          List.getElem_zipWith]
      rw [hget]
      exact row_bound Pl.bits x hok codes o s i (a0 + i) _ forms[i] hf _ (hys i (by omega))
        (hrow i (by show i < s.answers; omega))
    · refine msgs_bound Pl x hok codes l _ rs' z' _ _ hl (fun k hk => ?_) hrest
      simp only [List.length_drop, List.length_range] at hk
      have e := hys (s.answers + k) (by omega)
      simp only [List.getElem_drop, List.length_range]
      rw [e]
      simp only [msgOf, Nat.add_assoc]

/-! ## The new sample rows of the state -/

theorem admitAll_other (p : GPar) : ∀ (ms : List (ℕ × Array Row)) (d d' : DState L),
    admitAll groundG p d ms = some d' →
    ∀ o, o ∉ ms.map (·.1) → d'.st.oracles[o]? = d.st.oracles[o]?
  | [], d, d', h, o, _ => by simp only [admitAll, Option.some.injEq] at h; rw [h]
  | (o', rows) :: ms, d, d', h, o, ho => by
    simp only [admitAll, Option.bind_eq_some_iff] at h
    obtain ⟨d₁, h1, h2⟩ := h
    obtain ⟨x, places, -, -, -, -, -, rfl⟩ := (admitP_eq_some_iff d d₁ o' rows).1 h1
    simp only [List.map_cons, List.mem_cons, not_or] at ho
    rw [admitAll_other p ms _ d' h2 o ho.2]
    simp only [OnBytes.Slice.admitted]
    rw [Array.getElem?_modify, if_neg (fun e => ho.1 e.symm)]

/-- **The admits put the rows in the state:** after `admitAll` over distinct messages, each
message's `sampleRows` are its rows. -/
theorem admitAll_rows (p : GPar) : ∀ (ms : List (ℕ × Array Row)) (d d' : DState L),
    (ms.map (·.1)).Nodup → admitAll groundG p d ms = some d' →
    ∀ m ∈ ms, ∃ X, d'.st.oracles[m.1]? = some X ∧ X.sampleRows = m.2
  | [], _, _, _, _, m, hm => by simp at hm
  | (o, rows) :: ms, d, d', hnd, h, m, hm => by
    simp only [admitAll, Option.bind_eq_some_iff] at h
    obtain ⟨d₁, h1, h2⟩ := h
    obtain ⟨x, places, hx, -, -, -, -, rfl⟩ := (admitP_eq_some_iff d d₁ o rows).1 h1
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with rfl | hm
    · show ∃ X, d'.st.oracles[o]? = some X ∧ X.sampleRows = rows
      rw [admitAll_other p ms _ d' h2 o hnd.1]
      simp only [OnBytes.Slice.admitted]
      rw [Array.getElem?_modify, if_pos rfl, hx]
      exact ⟨_, rfl, rfl⟩
    · exact admitAll_rows p ms _ d' hnd.2 h2 m hm

/-! ## Sound and complete -/

/-- **Soundness with the rows:** `circuitRows`' spec on cells that read the sending's views, at
the plan, with the message plans the sending's messages, gives `Send.Spec groundG …` (as `sound`)
and the new sample rows of `d₂`: for the rows `rs` of every message, `MsgsBound` (each row's
target is its answer cell, its units and terms `formMade`'s at the seed the drawn cells spell, its
cells hold its values) and in `d₂` each message's `sampleRows` are its rows. -/
theorem soundRows (Pl : SendPlan) (ms : List MsgPlan) (x : RowsIn Pl.sd Pl.need (cellsL ms) (F P))
    (hx : RowsSpec Pl ms x) (p : GPar) (d : DState L) (sent : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) (pl : PlanSend Pl p d sent) (ht : Tie Pl x.send d r₁ r₂)
    (hm : ms = ((todoOf pl.ids pl.d₁.st).zip pl.shapes).map (msgOf pl.d₁.st.codes)) :
    ∃ d₂ : DState L, Nonempty (Spec groundG p Pl.own d sent r₁ r₂
      (pl.ids, drawnE Pl x.send, answersE Pl x.send, Pl.need, d₂)) ∧
      d₂.roots = x.send.roots.r'.val ∧
      ∃ rs, MsgsBound Pl.bits x ms rs 0 0 ∧
        ∀ m ∈ rs, ∃ X, d₂.st.oracles[m.1]? = some X ∧ X.sampleRows = m.2 := by
  obtain ⟨hc, hrows⟩ := hx
  have hok : ∀ k : Fin Pl.sd, (x.send.drawn[k.val]).Ok := hc.2.1.1
  obtain ⟨d₂, ⟨sp⟩, hroots⟩ := sound Pl x.send hc p d sent r₁ r₂ pl ht
  refine ⟨d₂, ⟨sp⟩, hroots, ?_⟩
  obtain ⟨ids, d₁, shapes, seeds, an, d₂', h1, h2, h3, -, h5, -, -, h8, h9⟩ := sp
  rw [pl.recv] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨hid, hd₁⟩ := h1
  subst hid hd₁
  rw [pl.shapes_eq] at h2
  simp only [Option.some.injEq] at h2
  subst h2
  simp only [Prod.mk.injEq] at h9
  obtain ⟨-, hdr, han, -, hd2⟩ := h9
  subst han hd2
  obtain ⟨-, hseeds⟩ := (seeds_eq_iff _ _ r₁ seeds).1 h3
  rw [← pl.bits, ← pl.ans, ← hdr] at hseeds
  subst hseeds
  obtain ⟨rs, hlr, had⟩ := (loop_iff groundG p _ _ _ _ _ _).1 h8
  subst hm
  refine ⟨rs, msgs_bound Pl x hok _ _ _ rs [] 0 0 hlr (fun k hk => ?_) hrows, ?_⟩
  · simp only [answersE, List.getElem_ofFn, Nat.zero_add]
    simp only [answersE, List.length_ofFn] at hk
    rw [vget_of_lt _ _ _ hk]
  · obtain ⟨-, hpw, -⟩ := (stateOk_iff _ _).1 h5
    have hlen := (shapesOf_length _ _ _ pl.shapes_eq).symm
    obtain ⟨-, hfst, -, -⟩ := loopRows_targets _ _ _ _ _ _ hlr
    have e : ((todoOf pl.ids pl.d₁.st).zip pl.shapes).map (·.1) = todoOf pl.ids pl.d₁.st :=
      List.map_fst_zip (by omega)
    apply admitAll_rows p rs _ _ _ had
    rw [hfst, e]
    exact hpw.imp (fun h => Nat.ne_of_lt h)

/-- **Completeness with the rows:** a sending that passes (`sendP groundG … = some out`), at the
plan, read by cells with canonical limbs, `roots < 2^32`, `roots'` the state after's, and row cells
holding the rows' values (`MsgsCells`, the honest layout), satisfies `circuitRows`' spec. -/
theorem completeRows (Pl : SendPlan) (ms : List MsgPlan)
    (x : RowsIn Pl.sd Pl.need (cellsL ms) (F P)) (p : GPar) (d : DState L)
    (sent : Array OracleNotice) (r₁ r₂ : Fmt.RoundView) (pl : PlanSend Pl p d sent)
    (ht : Tie Pl x.send d r₁ r₂)
    (hm : ms = ((todoOf pl.ids pl.d₁.st).zip pl.shapes).map (msgOf pl.d₁.st.codes))
    (out : Array Nat × List E × List E × Nat × DState L)
    (hs : sendP groundG p Pl.own d sent r₁ r₂ = some out)
    (hr' : x.send.roots.r'.val = out.2.2.2.2.roots)
    (hok : ∀ i : Fin Pl.sd, (x.send.drawn[i.val]).Ok)
    (haok : ∀ i : Fin Pl.need, (x.send.answers[i.val]).Ok) (hr : d.roots < 2 ^ 32)
    (hcells : MsgsCells Pl.bits x ms 0) : RowsSpec Pl ms x := by
  refine ⟨complete Pl x.send p d sent r₁ r₂ pl ht out hs hr' hok haok hr, ?_⟩
  refine (rowsOk_iff_cells Pl.bits x hok ms 0 ?_).2 hcells
  intro m hmm
  rw [hm] at hmm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hmm
  exact msgOf_part _ m' (pl.pad _ (List.of_mem_zip hm').2)

end Bridge

/-! ## At the level of the constraints -/

section Holds
open OnBytes Desc.Plain
variable {L : Type}

/-- `circuitRows`' constraints hold on input cells with values `x`. -/
def HoldsRows (Pl : SendPlan) (ms : List MsgPlan) (x : RowsIn Pl.sd Pl.need (cellsL ms) (F P)) :
    Prop :=
  ∃ (offset : ℕ) (env : Environment (F P)) (xv : Var (RowsIn Pl.sd Pl.need (cellsL ms)) (F P)),
    eval env xv = x ∧
      ConstraintsHold.Soundness env ((circuitRows Pl ms).main xv |>.operations offset)

/-- **Constraints ⇒ `Send.Spec` and the new sample rows** (`soundRows` at the constraints). -/
theorem rows_of_holds (Pl : SendPlan) (ms : List MsgPlan)
    (x : RowsIn Pl.sd Pl.need (cellsL ms) (F P)) (hc : HoldsRows Pl ms x) (p : GPar)
    (d : DState L) (sent : Array OracleNotice) (r₁ r₂ : Fmt.RoundView) (pl : PlanSend Pl p d sent)
    (ht : Tie Pl x.send d r₁ r₂)
    (hm : ms = ((todoOf pl.ids pl.d₁.st).zip pl.shapes).map (msgOf pl.d₁.st.codes)) :
    ∃ d₂ : DState L, Nonempty (Spec groundG p Pl.own d sent r₁ r₂
      (pl.ids, drawnE Pl x.send, answersE Pl x.send, Pl.need, d₂)) ∧
      d₂.roots = x.send.roots.r'.val ∧
      ∃ rs, MsgsBound Pl.bits x ms rs 0 0 ∧
        ∀ m ∈ rs, ∃ X, d₂.st.oracles[m.1]? = some X ∧ X.sampleRows = m.2 := by
  obtain ⟨offset, env, xv, hx, hc⟩ := hc
  exact soundRows Pl ms x ((circuitRows Pl ms).soundness offset env xv x hx trivial hc).1
    p d sent r₁ r₂ pl ht hm

/-- **`sendP` and the honest row cells ⇒ the constraints hold.** -/
theorem circuitRows_of_sendP (Pl : SendPlan) (ms : List MsgPlan) (offset : ℕ)
    (env : ProverEnvironment (F P)) (xv : Var (RowsIn Pl.sd Pl.need (cellsL ms)) (F P))
    (hw : env.UsesLocalWitnessesCompleteness offset ((circuitRows Pl ms).main xv |>.operations offset))
    (x : RowsIn Pl.sd Pl.need (cellsL ms) (F P)) (hx : eval env xv = x) (p : GPar) (d : DState L)
    (sent : Array OracleNotice) (r₁ r₂ : Fmt.RoundView) (pl : PlanSend Pl p d sent)
    (ht : Tie Pl x.send d r₁ r₂)
    (hm : ms = ((todoOf pl.ids pl.d₁.st).zip pl.shapes).map (msgOf pl.d₁.st.codes))
    (out : Array Nat × List E × List E × Nat × DState L)
    (hs : sendP groundG p Pl.own d sent r₁ r₂ = some out)
    (hr' : x.send.roots.r'.val = out.2.2.2.2.roots)
    (hok : ∀ i : Fin Pl.sd, (x.send.drawn[i.val]).Ok)
    (haok : ∀ i : Fin Pl.need, (x.send.answers[i.val]).Ok) (hr : d.roots < 2 ^ 32)
    (hcells : MsgsCells Pl.bits x ms 0) :
    ConstraintsHold.Completeness env ((circuitRows Pl ms).main xv |>.operations offset) :=
  (circuitRows Pl ms).completeness offset env xv hw x hx trivial
    (completeRows Pl ms x p d sent r₁ r₂ pl ht hm out hs hr' hok haok hr hcells)

end Holds

end FlashVerify.Lane.Enc.Send
