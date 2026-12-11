import FlashVerify.Lane.Enc.K1Plain
import FlashVerify.Lane.Enc.SendRecv
import FlashVerify.Lane.Batch.K13Seq
import FlashVerify.Lane.Batch.K13Rows

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K1-INST / K1-IDS: the K1-side glue that K13's `commitW` needs

K13 lays W's send as its `commitW` parameter (`K13.atM4 p commitW`, upstream K13/AtS.lean:76);
upstream's own instance is `commitW = K1.sendAtS P`. This file gives the K1-side facts that the
instantiation needs, generic in the plan `P` and the gadget plan `Pl`:

* `sendAtS_keeps`: `KeepsRest (K1.sendAtS P)` (the frame hypothesis of `K13Seq.atM4_keeps` and
  `K13Seq.proofSteps_frame`); `atM4_sendAtS_keeps` composes it.
* `messageW_toOption`, `messageW_ok_iff`, `msgW_eq_of_lin`, `msgW_beq_of_lin`: K13's
  `Own.messageW` (an `Ans`) and `linMessageW` (an `Option`) are the same text. This is where the
  `hmsg` premise of `K1Plain.sendAtS_of_spec` comes from. **Upstream does not give us this: it
  carries `a.msg == P.sent` as a hypothesis (sendAtS's own test).** These lemmas reduce it to the
  public-file fact `linMessageW p.lin = some P.sent`.
* K1-IDS: `ids_size_of_spec` / `ids_size_of_plan` (`ids.size = sent.size`), `need_le_of_messageW` /
  `need_le_of_lin` (`need S ≤ msg.size`), `need_le_ids_of_spec` / `need_le_ids_of_plan`
  (`K13Rows.need S ≤ ids.size`, the first half of `K13Rows.localOk`).
* `sendAtS_of_circuit`, `sendingSeat_of_circuit`: circuit ⇒ seat decision, through
  `Send.spec_of_holds` and `K1Plain.sendAtS_of_spec` / `sendingSeat_of_spec`.

Every premise is a hypothesis of the lemma that states it; nothing here uses an honest thread or a
completeness lemma.
-/

namespace FlashVerify.Lane.Enc.K1Inst
open OnBytes Desc.Plain
open OnBytes.Params (LinShape)
open VerifiableInference.Desc.K1 (planOkOwn)
open FlashVerify.Lane.Enc.Send (Spec PlanSend)

/-- A mapped `Except` that answers came from an answer. -/
theorem exceptMap_eq_ok {ε α β : Type} {f : α → β} {x : Except ε α} {t : β}
    (h : Except.map f x = .ok t) : ∃ y, x = .ok y ∧ f y = t := by
  cases x with
  | error e => simp [Except.map] at h
  | ok y =>
    simp only [Except.map, Except.ok.injEq] at h
    exact ⟨y, rfl, h⟩

/-! ## 1. `KeepsRest (K1.sendAtS P)` -/

section Keeps
variable {Cl : Type}

/-- **W's sending keeps the rest of the chain state.** `sendAtS` writes `st`, `book`, `roots`,
`rowsOwed` (through `laid`) and `here`; `proofRest` erases exactly those. -/
theorem sendAtS_keeps (P : VerifiableInference.Desc.K1.Par) :
    Batch.K13Seq.KeepsRest (VerifiableInference.Desc.K1.sendAtS (Cl := Cl) P) := by
  intro s t rs gs h
  simp only [VerifiableInference.Desc.K1.sendAtS] at h
  split at h
  · split at h
    · obtain ⟨y, -, rfl⟩ := exceptMap_eq_ok h
      rfl
    · simp at h
  · simp at h

/-- `atM4` with W's sending as `commitW` keeps the rest. -/
theorem atM4_sendAtS_keeps (p : VerifiableInference.Desc.K13.Where)
    (P : VerifiableInference.Desc.K1.Par) :
    Batch.K13Seq.KeepsRest
      (VerifiableInference.Desc.K13.atM4 p (VerifiableInference.Desc.K1.sendAtS (Cl := Cl) P)) :=
  Batch.K13Seq.atM4_keeps p _ (sendAtS_keeps P)

end Keeps

/-! ## 2. `Own.messageW` is `linMessageW` (the source of `hmsg`) -/

/-- W's message before the mask notice: upstream's `b` in `Own.messageW` (K13/Own.lean:149-150). -/
def baseW (Sh : LinShape) : Array OracleNotice :=
  let a : Array OracleNotice := #[⟨Sh.w, Sh.wLeafClass⟩]
  if VerifiableInference.Desc.K13.Own.splitNeeded Sh then a.push ⟨Sh.ownSplit, Sh.ownSplitLeafClass⟩
  else a

theorem messageW_eq (Sh : LinShape) :
    VerifiableInference.Desc.K13.Own.messageW Sh =
      if Sh.masksAhead then
        Except.map (Array.push (baseW Sh))
          (VerifiableInference.Desc.K13.Own.maskNotice Sh.testOwn Sh.wLeafClass)
      else Except.ok (baseW Sh) := rfl

/-- **K13's text of W's message is `linMessageW`'s**, `Ans` read as `Option`. -/
theorem messageW_toOption (Sh : LinShape) :
    (VerifiableInference.Desc.K13.Own.messageW Sh).toOption = linMessageW Sh := by
  rw [messageW_eq]
  unfold linMessageW
  cases hm : Sh.masksAhead
  · rfl
  · cases ht : Sh.testOwn <;> rfl

theorem messageW_ok_iff (Sh : LinShape) (m : Array OracleNotice) :
    VerifiableInference.Desc.K13.Own.messageW Sh = .ok m ↔ linMessageW Sh = some m := by
  rw [← messageW_toOption]
  cases h : VerifiableInference.Desc.K13.Own.messageW Sh <;> simp [Except.toOption]

/-- **`hmsg`, as an equation.** The message the quiet part writes (`K13Quiet.msgW p`, the record's
`msg`) is the plan's `sent` when `linMessageW p.lin = some sent` (a public-file fact). Upstream does
NOT give this: `sendAtS` carries `a.msg == P.sent` as its own test, and `sendAtS_of_spec` as a
hypothesis. -/
theorem msgW_eq_of_lin {p : VerifiableInference.Desc.K13.Where} {sent : Array OracleNotice}
    (hl : linMessageW p.lin = some sent) : Batch.K13Quiet.msgW p = sent :=
  Batch.K13Quiet.msgW_eq ((messageW_ok_iff p.lin sent).2 hl)

/-- **`hmsg`, in `sendAtS_of_spec`'s form** (see `msgW_eq_of_lin`; upstream carries it as a
hypothesis, it is not inherited). -/
theorem msgW_beq_of_lin {p : VerifiableInference.Desc.K13.Where} {sent : Array OracleNotice}
    (hl : linMessageW p.lin = some sent) : (Batch.K13Quiet.msgW p == sent) = true := by
  rw [msgW_eq_of_lin hl]
  first | exact beq_self_eq_true sent | simp

/-! ## 3. K1-IDS part 1: `ids.size = sent.size` -/

/-- **The send's numbers are one per sent message** (from `Spec.recv` at `groundG`). -/
theorem ids_size_of_spec {L : Type} {p} {own : Bool} {d d' : DState L}
    {sent : Array OracleNotice} {r₁ r₂ : Fmt.RoundView} {ids : Array Nat} {sd an : List E}
    {nd : Nat} (hs : Spec groundG p own d sent r₁ r₂ (ids, sd, an, nd, d')) :
    ids.size = sent.size := by
  have ho := hs.out_eq
  simp only [Prod.mk.injEq] at ho
  obtain ⟨-, _lay, -, hids, -, -⟩ := Send.recvP_spec p.firstTree d hs.d₁ sent hs.ids hs.recv
  rw [ho.1, hids]
  simp

/-- The same at the plan (`PlanSend.recv`). -/
theorem ids_size_of_plan {L : Type} {Pl : Send.SendPlan} {p} {d : DState L}
    {sent : Array OracleNotice} (pl : PlanSend Pl p d sent) : pl.ids.size = sent.size := by
  obtain ⟨-, _lay, -, hids, -, -⟩ := Send.recvP_spec p.firstTree d pl.d₁ sent pl.ids pl.recv
  rw [hids]
  simp

/-! ## 4. K1-IDS part 2: `need S ≤ ids.size` -/

theorem baseW_size (Sh : LinShape) : (baseW Sh).size = Batch.K13Rows.need Sh := by
  unfold baseW Batch.K13Rows.need
  cases VerifiableInference.Desc.K13.Own.splitNeeded Sh <;> first | rfl | simp

/-- W's message holds at least `need S` notices (W, and the split if one is needed). -/
theorem need_le_of_messageW {Sh : LinShape} {m : Array OracleNotice}
    (h : VerifiableInference.Desc.K13.Own.messageW Sh = .ok m) :
    Batch.K13Rows.need Sh ≤ m.size := by
  have hb := baseW_size Sh
  rw [messageW_eq] at h
  split at h
  · obtain ⟨y, -, rfl⟩ := exceptMap_eq_ok h
    simp only [Array.size_push]
    omega
  · have hm := Except.ok.inj h
    subst hm
    omega

theorem need_le_of_lin {Sh : LinShape} {m : Array OracleNotice} (h : linMessageW Sh = some m) :
    Batch.K13Rows.need Sh ≤ m.size :=
  need_le_of_messageW ((messageW_ok_iff Sh m).2 h)

/-- **K1-IDS.** At a send of W's message, `need S ≤ ids.size` (the first half of
`K13Rows.localOk`). -/
theorem need_le_ids_of_spec {L : Type} {Sh : LinShape} {p} {own : Bool} {d d' : DState L}
    {sent : Array OracleNotice} {r₁ r₂ : Fmt.RoundView} {ids : Array Nat} {sd an : List E}
    {nd : Nat} (hl : linMessageW Sh = some sent)
    (hs : Spec groundG p own d sent r₁ r₂ (ids, sd, an, nd, d')) :
    Batch.K13Rows.need Sh ≤ ids.size := by
  rw [ids_size_of_spec hs]
  exact need_le_of_lin hl

/-- **K1-IDS at the plan.** -/
theorem need_le_ids_of_plan {L : Type} {Sh : LinShape} {Pl : Send.SendPlan} {p} {d : DState L}
    {sent : Array OracleNotice} (hl : linMessageW Sh = some sent) (pl : PlanSend Pl p d sent) :
    Batch.K13Rows.need Sh ≤ pl.ids.size := by
  rw [ids_size_of_plan pl]
  exact need_le_of_lin hl

/-! ## 5. Circuit ⇒ seat decision -/

section Circuit
variable {Cl : Type}

/-- **Circuit ⇒ W's sending at S** (proof (1,none,4)). -/
theorem sendAtS_of_circuit (P : VerifiableInference.Desc.K1.Par) (Pl : Send.SendPlan)
    (hown : Pl.own = true) (x : Send.Cells Pl) (hcirc : Send.Holds Pl x)
    (s : VerifiableInference.Desc.First.S) (a : VerifiableInference.Desc.First.MemOwn)
    (r₁ r₂ : Fmt.RoundView)
    (pl : PlanSend Pl P.gp (VerifiableInference.Desc.K1.stateOf s (#[] : Array Nat)) P.sent)
    (ht : Send.Tie Pl x (VerifiableInference.Desc.K1.stateOf s (#[] : Array Nat)) r₁ r₂)
    (gs : List (List (Nat × List UInt64)))
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : s.st.codes = P.codes)
    (hhere : s.here = VerifiableInference.Desc.First.Here.mem a) (hmsg : (a.msg == P.sent) = true)
    (howed : VerifiableInference.Desc.K1.owedOf s = none) :
    ∃ d' : DState (Array Nat),
      (VerifiableInference.Desc.K1.sendAtS (Cl := Cl) P).decide s [r₁, r₂] gs =
        .ok { VerifiableInference.Desc.K1.laid s { d' with loc := pl.ids } with
          here := .mem { a with ids := pl.ids } } ∧ d'.roots = x.roots.r'.val := by
  obtain ⟨d', ⟨hs⟩, hr⟩ := Send.spec_of_holds Pl x hcirc P.gp _ P.sent r₁ r₂ pl ht
  rw [hown] at hs
  exact ⟨d', K1Plain.sendAtS_of_spec (Cl := Cl) P s a d' r₁ r₂ pl.ids _ _ _ gs hB hl hc hhere hmsg
    howed hs, hr⟩

/-- **Circuit ⇒ the key seat of a sending** (key (1,none,1/2/14)). -/
theorem sendingSeat_of_circuit {β : Type} (name : String) (P : VerifiableInference.Desc.K1.Par)
    (Pl : Send.SendPlan) (hown : Pl.own = true) (x : Send.Cells Pl) (hcirc : Send.Holds Pl x)
    (s : VerifiableInference.Desc.Key.ChainState β) (r₁ r₂ : Fmt.RoundView)
    (pl : PlanSend Pl P.gp (VerifiableInference.Desc.Key.withLoc s.d (#[] : Array Nat)) P.sent)
    (ht : Send.Tie Pl x (VerifiableInference.Desc.Key.withLoc s.d (#[] : Array Nat)) r₁ r₂)
    (gs : List (List (Nat × List UInt64)))
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : s.d.st.codes = P.codes)
    (howed : s.debt = none) :
    ∃ d' : DState (Array Nat),
      (VerifiableInference.Desc.Key.sendingSeat (Cl := Cl) name P).decide s [r₁, r₂] gs =
        .ok { s with d := VerifiableInference.Desc.Key.withLoc { d' with loc := pl.ids } (),
                     owed := none, sent := pl.ids } ∧ d'.roots = x.roots.r'.val := by
  obtain ⟨d', ⟨hs⟩, hr⟩ := Send.spec_of_holds Pl x hcirc P.gp _ P.sent r₁ r₂ pl ht
  rw [hown] at hs
  exact ⟨d', K1Plain.sendingSeat_of_spec (Cl := Cl) name P s d' r₁ r₂ pl.ids _ _ _ gs hB hl hc
    howed hs, hr⟩

end Circuit

end FlashVerify.Lane.Enc.K1Inst
