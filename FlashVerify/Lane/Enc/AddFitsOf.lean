import FlashVerify.Lane.Enc.Target
import FlashVerify.Lane.Enc.SendRows
import FlashVerify.Lane.Enc.K2Join

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# SW-ADDFITS: producers for `K2Join.AddFits`' open fields (Enc-SW's side)

Enc-K12 states the fields in `K2Join.lean` (`AddFits`, :387); Enc-SW proves them here and Enc-K12
wires them in. Classes: (a) a check in the circuit of the chunk that consumes the fact, (b) an
earlier chunk's fact that crosses by the cut relation or a finished channel, (c) plan/public data.
See `docs/lane-notes/SW-ADDFITS.md`, section "Prover's findings".

* `check_of_holds` — `AddFits.check` from SW-4's `Target.circuit` (a wrapper of
  `Target.targetOk_of_holds`; soundness direction only).
* `stored_of_padsMade` — `AddFits.stored` (`PadsStored`) from `SeatedAt` and `PadsMade` at the
  carrying message and at each copy.
* `Send.admitAll_pads` — the write that makes `PadsMade`: after the SEND gadget's admits
  (`admitAll`, the switch step's own sending), every admitted message's `pad` is `padPlaces` of its
  shape at the codes of the state the admits began at. (The pad twin of `Send.admitAll_rows`.)
* `seatNew_of_send` — `K2Join.SeatNew i (S3 i)` (class (a)) from the switch step's own SEND
  gadget's `Send.Spec` (its receive numbers and shapes the notices; the admits, the ledger closing
  and the joins move no shape) and the step's wiring `i.st = d.st`, `i.ids = ids`.
* `stored_of_send` — `K2Join.AddFits.stored` (`PadsStored (S3 i) …`, class (a)) from the same
  `Send.Spec` and wiring: the sample loop's admits write every new pad, a 0-answers copy keeps the
  receive's `[]` (= `padPlaces` at 0 answers, `padPlaces_zero`), and the ledger and joins keep pads.

Not used anywhere here: `spec_of_targetOk` / `holds_of_targetOk` (completeness), any honest-run
lemma (`Honest/*` proofs, `*_of_yes`, `close_yes_of`, `P5J.AtMgA`). `PadsStored` and `SeatedAt` are
upstream STATEMENTS that live under `Johnson/Desc/K2/Honest/Inner/`; only their definitions are used.
-/

namespace FlashVerify.Lane.Enc.Send
open OnBytes Desc.Plain
variable {L : Type}

/-- **The admits write the pads** (the pad twin of `admitAll_rows`): after `admitAll` over
distinct messages, each message stands in the state with `pad` equal to the places of
`Send.pad` at its shape and at the codes of the state the admits began at (upstream `Send.admit`,
`OnBytes/Iop/Send.lean:167-177`: `pad := places.map fun p => (p.part, p.index)`). -/
theorem admitAll_pads (p : GPar) : ∀ (ms : List (ℕ × Array Row)) (d d' : DState L),
    (ms.map (·.1)).Nodup → admitAll groundG p d ms = some d' →
    ∀ m ∈ ms, ∃ X : OnBytes.Oracle, d'.st.oracles[m.1]? = some X ∧
      X.pad = (OnBytes.padPlaces d.st.codes X.shape).map fun q => (q.part, q.index)
  | [], _, _, _, _, m, hm => by simp at hm
  | (o, rows) :: ms, d, d', hnd, h, m, hm => by
    simp only [admitAll, Option.bind_eq_some_iff] at h
    obtain ⟨d₁, h1, h2⟩ := h
    obtain ⟨x, places, hx, hpm, -, -, -, rfl⟩ := (admitP_eq_some_iff d d₁ o rows).1 h1
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with rfl | hm
    · show ∃ X : OnBytes.Oracle, d'.st.oracles[o]? = some X ∧
        X.pad = (OnBytes.padPlaces d.st.codes X.shape).map fun q => (q.part, q.index)
      rw [admitAll_other p ms _ d' h2 o hnd.1]
      simp only [OnBytes.Slice.admitted]
      rw [Array.getElem?_modify, if_pos rfl, hx]
      have h' : OnBytes.Send.pad d.st.codes x.shape = some places := hpm
      refine ⟨_, rfl, ?_⟩
      show places.map (fun q => (q.part, q.index)) =
        (OnBytes.padPlaces d.st.codes x.shape).map fun q => (q.part, q.index)
      simp only [OnBytes.padPlaces, h', Option.getD_some]
    · exact admitAll_pads p ms _ d' hnd.2 h2 m hm

end FlashVerify.Lane.Enc.Send

namespace FlashVerify.Lane.Enc.AddFitsOf
open OnBytes
open FlashVerify.Draw (P P_eq)

/-! ## `check` — class (a) -/

/-- **`AddFits.check` from SW-4's circuit** (soundness direction).

Premises by class:
* (a) `h`: the constraints of SW-4's `Target.main K hK` hold at the cells `v_var` — a check in the
  switch step's own circuit (`K2Step.Rows.target` is this gadget's spec).
* (a)/(c) `hs`: every cell is below `2^32` (`Target.Small`, the gadget's `Assumptions`); at plan
  cells this is a `decide`.
* (c) `hK`, `hk`: the kept count `K` (plan constant: `K2Plan`'s targets).
* (c) `hv`: the cells' numbers are the view of `(S, i.old, i.T)`. `K2Plan.viewNumbers_record`
  gives the view as plan numbers from `S.codes = proofSizedFull.codes`, the frame's sizes of `old`
  and the old kept members' shapes in `S` (its `hs`/`hp`).

**Which statement.** The conclusion is at the `S` of `hv`. The switch step's gadget sits at the
step's FRONT statement (`x.st`, before the sending), while `AddFits` wants `S3 i` (behind the
sending and the joins). So either `hv` is shown at `S3 i` directly (the view reads only
`S.codes`, the shapes of the old kept members, and their pads through `switchParts`; the sending,
`closeLedgers` and the joins change none of them), or a transport `switchTargetCheck x.st =
switchTargetCheck (S3 i)` is added. Neither is proved here. -/
theorem check_of_holds {K : ℕ} (hK : K < 2 ^ 32) {i : _root_.Tw.K2.SwIn} {S : Statement}
    (hk : (switchKept i.old).size = K) (offset : ℕ) (env : Environment (F P))
    (v_var : Var (FlashVerify.Lane.Enc.Target.TV K) (F P))
    (v : FlashVerify.Lane.Enc.Target.TV K (F P)) (he : eval env v_var = v)
    (hs : FlashVerify.Lane.Enc.Target.Small v)
    (hv : FlashVerify.Lane.Enc.Target.natV v = FlashVerify.Lane.Enc.Target.view K S i.old i.T)
    (h : ConstraintsHold.Soundness env
      ((FlashVerify.Lane.Enc.Target.main K hK v_var).operations offset)) :
    switchTargetCheck S i.old i.T = true := by
  rw [← _root_.Tw.K2.targetOk_eq]
  exact FlashVerify.Lane.Enc.Target.targetOk_of_holds hK hk offset env v_var v he hs hv h

/-! ## `stored` — class (a): the switch step's own SEND writes the pads -/

/-- Message `o` stands in `S` with the pad of its own shape at `S`'s codes: what `Send.admit`
writes (`Send.admitAll_pads`). -/
def PadsMade (S : Statement) (o : ℕ) : Prop :=
  ∃ X : OnBytes.Oracle, S.oracles[o]? = some X ∧
    X.pad = (OnBytes.padPlaces S.codes X.shape).map fun q => (q.part, q.index)

/-- **`AddFits.stored` from the seats and the written pads.** `seated` gives the shapes at `g` and
at the copies (the target's); `PadsMade` gives each one's pad at its own shape. Both are writes of
the switch step's own sending (`receiveOracles` lays the notices' shapes, `Send.admit` the pads),
so `stored` is (a) given those two. -/
theorem stored_of_padsMade {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : ℕ}
    {anew : Array ℕ} (seated : VerifiableInference.Desc.K2.Honest.SeatedAt S old T g anew)
    (hg : PadsMade S g)
    (hk : ∀ (a : ℕ) (k : KeptTarget), T.kept[a]? = some k → PadsMade S (anew.getD a noId)) :
    VerifiableInference.Desc.K2.Honest.PadsStored S T g anew := by
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX, hp⟩ := hg
    have h := seated.carrying
    rw [hX] at h
    have hs : X.shape = T.shape := Option.some.inj h
    rw [hX]
    show some X.pad = _
    rw [hp, hs]
  · intro a k hka
    have hc := seated.copies a k hka
    obtain ⟨X, hX, hp⟩ := hk a k hka
    cases ho : anew[a]? with
    | none => rw [ho] at hc; simp at hc
    | some o =>
      have hgo : anew.getD a noId = o := by
        rw [Array.getD_eq_getD_getElem?, ho, Option.getD_some]
      rw [ho] at hc
      rw [hgo] at hX ⊢
      have h : Option.map (fun x : OnBytes.Oracle => x.shape) S.oracles[o]? = some k.shape := hc
      rw [hX] at h
      have hs : X.shape = k.shape := Option.some.inj h
      rw [hX]
      show some X.pad = _
      rw [hp, hs]

end FlashVerify.Lane.Enc.AddFitsOf

/-! ## `seatNew` — class (a): the switch step's own RECEIVE lays the shapes and the numbers

`K2Join.SeatNew i (S3 i)` (`carrying`, `copies`, `fresh`). Upstream `receiveOracles`
(`OnBytes/Iop/Ground.lean:1472-1494`; the plain ground's `recvP`, `Johnson/Desc/First/Base/
Ground.lean:132`) numbers the notices `n0, n0 + 1, …` from the statement's size `n0` in front of the
sending and appends them with the notices' shapes (`stSent`). The switch's notices are
`switchNotices T others = #[g's] ++ T.kept.map … ++ others` (`Tw.K2.switchNotices`), so g is
`n0` with `T.shape` and copy `a` is `n0 + 1 + a` with `T.kept[a].shape`. Nothing after the receive
in the same step moves a shape: the admits (`admitted`: sampled, rows, pad, ledger), the ledger
closing (`closeLedgers`: ledger) and the joins (`withMessageInGroup`: the message's groups) all
`modify` one message and keep its `shape`. -/

namespace FlashVerify.Lane.Enc.AddFitsOf
open OnBytes
open _root_.Tw.K2 (SwIn switchNotices)
open FlashVerify.Lane.Enc.K2Join (id0 keptIds S1 S2 S3 stepS joinS SeatNew)

/-- `S'` has the oracle shapes of `S` at every number. -/
def ShapesAs (S S' : Statement) : Prop :=
  ∀ o : ℕ, (S'.oracles[o]?).map (fun x : OnBytes.Oracle => x.shape) =
    (S.oracles[o]?).map (fun x : OnBytes.Oracle => x.shape)

theorem ShapesAs.refl (S : Statement) : ShapesAs S S := fun _ => rfl

theorem ShapesAs.trans {S S' S'' : Statement} (h1 : ShapesAs S S') (h2 : ShapesAs S' S'') :
    ShapesAs S S'' := fun o => (h2 o).trans (h1 o)

/-- A `modify` that keeps the shape keeps every shape. -/
theorem shapes_modify (a : Array OnBytes.Oracle) (o : ℕ) (f : OnBytes.Oracle → OnBytes.Oracle)
    (hf : ∀ x, (f x).shape = x.shape) (n : ℕ) :
    ((a.modify o f)[n]?).map (fun x : OnBytes.Oracle => x.shape) =
      (a[n]?).map (fun x : OnBytes.Oracle => x.shape) := by
  rw [Array.getElem?_modify]
  split
  · cases a[n]? <;> simp [hf]
  · rfl

theorem shapesAs_foldl {α : Type} (f : Statement → α → Statement)
    (hf : ∀ (S : Statement) (a : α), ShapesAs S (f S a)) :
    ∀ (l : List α) (S : Statement), ShapesAs S (l.foldl f S)
  | [], S => ShapesAs.refl S
  | a :: l, S => by
    rw [List.foldl_cons]
    exact (hf S a).trans (shapesAs_foldl f hf l (f S a))

/-- `closeLedgers` touches only ledgers. -/
theorem shapes_closeLedgers (S : Statement) (l : List ℕ) :
    ShapesAs S (OnBytes.Slice.closeLedgers S l) := by
  unfold OnBytes.Slice.closeLedgers
  exact shapesAs_foldl _ (fun S o n => shapes_modify S.oracles o _ (by intro _; rfl) n) l S

/-- A join touches only the message's groups. -/
theorem shapes_joinS (S : Statement) (g o : ℕ) (kept : Bool) : ShapesAs S (joinS S g o kept) := by
  unfold joinS
  split
  · intro n
    exact shapes_modify S.oracles o (fun x => { x with groups := x.groups ++ [g] })
      (by intro _; rfl) n
  · exact ShapesAs.refl S

/-- **Behind the ledger and the joins the shapes are those of `i.st`** (no premise: `S1`, `S2`,
`S3` are `K2Join`'s definitions). -/
theorem shapes_S3 (i : SwIn) : ShapesAs i.st (S3 i) := by
  have h1 : ShapesAs i.st (S1 i) := by
    unfold S1
    split
    · exact shapes_closeLedgers _ _
    · exact ShapesAs.refl _
  have h2 : ShapesAs i.st (S2 i) := h1.trans (shapes_joinS _ _ _ _)
  exact h2.trans (shapesAs_foldl (stepS i.grp)
    (fun S p => shapes_joinS S i.grp p.1 p.2.keptAgain) _ _)

/-- An admit touches sampled, rows, pad and ledger, not the shape. -/
theorem shapes_admitted (S : Statement) (o : ℕ) (s : OracleShape) (places : List PadPlace)
    (rows : Array Row) : ShapesAs S (OnBytes.Slice.admitted S o s places rows) :=
  fun n => shapes_modify S.oracles o _ (by intro _; rfl) n

/-- **The sample loop keeps the shapes** (it only admits). -/
theorem shapes_sampleLoop {L : Type} (p : Desc.Plain.GPar) (codes : Codes)
    (seeds : List SampleSeed) :
    ∀ (l : List (ℕ × OracleShape)) (ys : List E) (d d' : Desc.Plain.DState L) (z : List E),
      Desc.Plain.sampleLoop Desc.Plain.groundG p codes seeds l ys d = some (d', z) →
        ShapesAs d.st d'.st
  | [], ys, d, d', z, h => by
    simp only [Desc.Plain.sampleLoop, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact ShapesAs.refl _
  | (o, s) :: l, ys, d, d', z, h => by
    simp only [Desc.Plain.sampleLoop] at h
    cases hr : Desc.Plain.rowsFor codes s o seeds (List.range s.answers) ys #[] with
    | none => simp only [hr] at h; exact absurd h (by simp)
    | some rz =>
      obtain ⟨rows, ys'⟩ := rz
      simp only [hr] at h
      cases ha : (Desc.Plain.groundG : Desc.Plain.Ground L).admit p d o rows with
      | none => simp only [ha] at h; exact absurd h (by simp)
      | some d₁ =>
        simp only [ha] at h
        obtain ⟨x, places, -, -, -, -, -, rfl⟩ :=
          (FlashVerify.Lane.Enc.Send.admitP_eq_some_iff d d₁ o rows).1 ha
        exact (shapes_admitted d.st o x.shape places rows).trans
          (shapes_sampleLoop p codes seeds l ys' _ d' z h)

/-- **What the SEND gadget's spec gives about the receive** (soundness direction of
`Send.Spec`): the numbers are the next ones from the size in front, and the state the sending
leaves has the shapes of `stSent` (the receive's statement; the sample loop moves no shape). -/
theorem recv_of_send {L : Type} {p : Desc.Plain.GPar} {own : Bool} {d0 : Desc.Plain.DState L}
    {sent : Array OracleNotice} {r₁ r₂ : Fmt.RoundView} {ids : Array ℕ} {sd an : List E}
    {took : ℕ} {d : Desc.Plain.DState L}
    (s : FlashVerify.Lane.Enc.Send.Spec Desc.Plain.groundG p own d0 sent r₁ r₂
      (ids, sd, an, took, d)) :
    ids = (Array.range sent.size).map (· + d0.st.oracles.size) ∧
      ShapesAs (OnBytes.Slice.stSent d0.st sent) d.st := by
  obtain ⟨-, lay, -, hids, hst, -⟩ :=
    FlashVerify.Lane.Enc.Send.recvP_spec p.firstTree d0 s.d₁ sent s.ids s.recv
  have he := s.out_eq
  simp only [Prod.mk.injEq] at he
  obtain ⟨hi, -, -, -, hd⟩ := he
  refine ⟨hi.trans hids, ?_⟩
  rw [hd, ← hst]
  exact shapes_sampleLoop p _ _ _ _ s.d₁ s.d₂ [] s.loop

/-- The receive's statement at number `n0 + j` has notice `j`'s shape. -/
theorem shapes_stSent (S : Statement) (sent : Array OracleNotice) (j : ℕ) :
    ((OnBytes.Slice.stSent S sent).oracles[j + S.oracles.size]?).map
        (fun x : OnBytes.Oracle => x.shape) =
      (sent[j]?).map (fun n : OracleNotice => n.shape) := by
  simp only [OnBytes.Slice.stSent]
  rw [Array.getElem?_append_right (by omega), Nat.add_sub_cancel, Array.getElem?_map,
    Option.map_map]
  rfl

theorem size_notices (T : SwitchTarget) (others : Array OracleNotice) :
    (switchNotices T others).size = 1 + T.kept.size + others.size := by
  simp [switchNotices]
  omega

/-- Notice 0 is g's, with the target's shape. -/
theorem notices_zero (T : SwitchTarget) (others : Array OracleNotice) :
    ((switchNotices T others)[0]?).map (fun n : OracleNotice => n.shape) = some T.shape := by
  unfold switchNotices
  rw [Array.getElem?_append_left (by simp), Array.getElem?_append_left (by simp)]
  rfl

/-- Notice `1 + a` is copy `a`'s, with its kept target's shape. -/
theorem notices_kept (T : SwitchTarget) (others : Array OracleNotice) (a : ℕ) (k : KeptTarget)
    (h : T.kept[a]? = some k) :
    ((switchNotices T others)[1 + a]?).map (fun n : OracleNotice => n.shape) = some k.shape := by
  have ha : a < T.kept.size := (Array.getElem?_eq_some_iff.1 h).1
  unfold switchNotices
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp)]
  simp [h]

theorem ids_get {i : SwIn} {N n0 : ℕ} (hids : i.ids = (Array.range N).map (· + n0)) (j : ℕ)
    (hj : j < N) : i.ids[j]? = some (j + n0) := by
  rw [hids, Array.getElem?_map, Array.getElem?_range, if_pos hj]
  rfl

theorem keptIds_get {i : SwIn} {N n0 : ℕ} (hids : i.ids = (Array.range N).map (· + n0))
    (hK : 1 + i.T.kept.size ≤ N) (a : ℕ) (ha : a < i.T.kept.size) :
    (keptIds i)[a]? = some (1 + a + n0) := by
  have hlt : a < min (1 + i.T.kept.size) i.ids.size - 1 := by
    rw [hids, Array.size_map, Array.size_range]
    omega
  unfold keptIds
  rw [Array.getElem?_extract, if_pos hlt, ids_get hids _ (by omega)]

/-- A list with first element `x` and no duplicates: `x` before the next `K` has none. -/
theorem nodup_head_take (K : ℕ) : ∀ (L : List ℕ) (x : ℕ), L[0]? = some x → L.Nodup →
    (x :: (L.drop 1).take K).Nodup
  | [], _, h, _ => by simp at h
  | a :: l, x, h, hnd => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    show (a :: l.take K).Nodup
    exact hnd.sublist ((List.take_sublist K l).cons₂ a)

/-- **`SeatNew` from the receive** (the core: plain facts about the numbers and the shapes). -/
theorem seatNew_of_recv {i : SwIn} {S0 : Statement} {others : Array OracleNotice}
    (hids : i.ids = (Array.range (switchNotices i.T others).size).map (· + S0.oracles.size))
    (hsh : ShapesAs (OnBytes.Slice.stSent S0 (switchNotices i.T others)) i.st) :
    SeatNew i (S3 i) := by
  have hN := size_notices i.T others
  have hat : ∀ j : ℕ, ((S3 i).oracles[j + S0.oracles.size]?).map
      (fun x : OnBytes.Oracle => x.shape) =
        ((switchNotices i.T others)[j]?).map (fun n : OracleNotice => n.shape) :=
    fun j => ((shapes_S3 i) _).trans ((hsh _).trans (shapes_stSent S0 _ j))
  have h0 : id0 i = 0 + S0.oracles.size := by
    unfold id0
    rw [Array.getD_eq_getD_getElem?, ids_get hids 0 (by omega)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, hat 0]
    exact notices_zero i.T others
  · intro a k hka
    have ha : a < i.T.kept.size := (Array.getElem?_eq_some_iff.1 hka).1
    rw [keptIds_get hids (by omega) a ha, Option.bind_some, hat (1 + a)]
    exact notices_kept i.T others a k hka
  · have hk : (keptIds i).toList = (i.ids.toList.drop 1).take i.T.kept.size := by
      unfold keptIds
      rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    have hnd : i.ids.toList.Nodup := by
      rw [hids, Array.toList_map, Array.toList_range]
      exact List.nodup_range.map fun _ _ h => Nat.add_right_cancel h
    rw [hk]
    refine nodup_head_take _ _ _ ?_ hnd
    rw [Array.getElem?_toList, ids_get hids 0 (by omega), h0]

/-- **The `SeatNew` producer** (class (a)): `K2Join.SeatNew i (S3 i)` from the switch step's own
SEND gadget.

Premises by class:
* (a) `s`: the K1-1 send gadget's spec `Send.Spec groundG p own d0 (switchNotices i.T others) …`
  — the `send` field of the switch step's rows (`K2Step.Rows.send`, with `d0 = dIn x.st …`,
  `others = x.others`). Only its soundness direction is used: `recv` (via `recvP_spec`), `loop`
  (only that it admits) and `out_eq`.
* (c) `hst`, `hid`: `i` is the switch input built from that sending's result —
  `i.st = d.st` and `i.ids = ids`. Both are `rfl` at `behindArgs Q x ⟨d.st, d.book, d.roots, ids,
  took⟩ rL cols` (`K2Step.Rows.behind`), i.e. the wiring of the step, not a fact about a run.
* (c) `i.T` is the target the notices are made from (it appears in `s`'s `switchNotices i.T
  others`); `behindArgs` takes `x.T` for both.

No cut is crossed: the receive, the admits, `closeLedgers` and the joins are all inside the one
switch step. Not used: any completeness lemma (`spec_iff` right-to-left, `spec_of_decide`), any
`Honest/*` proof, `*_of_yes`, `close_yes_of`, `P5J.AtMgA`. -/
theorem seatNew_of_send {L : Type} {i : SwIn} {p : Desc.Plain.GPar} {own : Bool}
    {d0 : Desc.Plain.DState L} {others : Array OracleNotice} {r₁ r₂ : Fmt.RoundView}
    {ids : Array ℕ} {sd an : List E} {took : ℕ} {d : Desc.Plain.DState L}
    (s : FlashVerify.Lane.Enc.Send.Spec Desc.Plain.groundG p own d0 (switchNotices i.T others)
      r₁ r₂ (ids, sd, an, took, d))
    (hst : i.st = d.st) (hid : i.ids = ids) : SeatNew i (S3 i) := by
  obtain ⟨hids, hsh⟩ := recv_of_send s
  rw [← hst] at hsh
  exact seatNew_of_recv (hid.trans hids) hsh

end FlashVerify.Lane.Enc.AddFitsOf

/-! ## `stored` — the producer (class (a)): the switch step's own SEND writes every new pad

`K2Join.AddFits.stored` = `PadsStored (S3 i) i.T (id0 i) (keptIds i)`. Inside the one switch step:
the receive appends each notice as `{ shape := n.shape }` (pad `[]`, `Ground.lean:361`); the sample
loop admits every new message with answers (`todoOf`) and `Send.admit` writes its pad as the places
of `Send.pad` at its own shape (`admitted`); a message with 0 answers is never admitted, so its pad
stays `[]`, which is `padPlaces` at 0 answers (`padPlaces_zero`). After that, `closeLedgers` (ledger)
and the joins (groups) keep codes, shapes and pads. Nothing crosses a cut. -/

namespace FlashVerify.Lane.Enc.AddFitsOf
open OnBytes
open _root_.Tw.K2 (SwIn switchNotices)
open FlashVerify.Lane.Enc.K2Join (id0 keptIds S1 S2 S3 stepS joinS SeatNew)

/-- Every pad made in `S` (`PadsMade`) is still made in `S'`. -/
def PadsKept (S S' : Statement) : Prop := ∀ o : ℕ, PadsMade S o → PadsMade S' o

theorem PadsKept.refl (S : Statement) : PadsKept S S := fun _ h => h

theorem PadsKept.trans {S S' S'' : Statement} (h1 : PadsKept S S') (h2 : PadsKept S' S'') :
    PadsKept S S'' := fun o h => h2 o (h1 o h)

/-- A `modify` that keeps the shape and the pad, at unchanged codes, keeps every made pad. -/
theorem padsKept_modify {S S' : Statement} (o : ℕ) (f : OnBytes.Oracle → OnBytes.Oracle)
    (hc : S'.codes = S.codes) (ho : S'.oracles = S.oracles.modify o f)
    (hs : ∀ x, (f x).shape = x.shape) (hp : ∀ x, (f x).pad = x.pad) : PadsKept S S' := by
  intro n hn
  obtain ⟨X, hX, hX'⟩ := hn
  unfold PadsMade
  rw [ho, hc, Array.getElem?_modify, hX]
  split
  · exact ⟨f X, rfl, by rw [hp, hs, hX']⟩
  · exact ⟨X, rfl, hX'⟩

theorem padsKept_foldl {α : Type} (f : Statement → α → Statement)
    (hf : ∀ (S : Statement) (a : α), PadsKept S (f S a)) :
    ∀ (l : List α) (S : Statement), PadsKept S (l.foldl f S)
  | [], S => PadsKept.refl S
  | a :: l, S => by
    rw [List.foldl_cons]
    exact (hf S a).trans (padsKept_foldl f hf l (f S a))

/-- `closeLedgers` touches only ledgers. -/
theorem pads_closeLedgers (S : Statement) (l : List ℕ) :
    PadsKept S (OnBytes.Slice.closeLedgers S l) := by
  unfold OnBytes.Slice.closeLedgers
  refine padsKept_foldl _ (fun S o => ?_) l S
  exact padsKept_modify o
    (fun x => { x with ledger := x.ledger.map fun l => { l with closed := true } }) rfl rfl
    (by intro _; rfl) (by intro _; rfl)

/-- A join touches only the message's groups (and the group). -/
theorem pads_joinS (S : Statement) (g o : ℕ) (kept : Bool) : PadsKept S (joinS S g o kept) := by
  unfold joinS
  split
  · exact padsKept_modify o (fun x => { x with groups := x.groups ++ [g] }) rfl rfl
      (by intro _; rfl) (by intro _; rfl)
  · exact PadsKept.refl S

/-- **Behind the ledger and the joins the made pads are those of `i.st`** (no premise). -/
theorem pads_S3 (i : SwIn) : PadsKept i.st (S3 i) := by
  have h1 : PadsKept i.st (S1 i) := by
    unfold S1
    split
    · exact pads_closeLedgers _ _
    · exact PadsKept.refl _
  have h2 : PadsKept i.st (S2 i) := h1.trans (pads_joinS _ _ _ _)
  exact h2.trans (padsKept_foldl (stepS i.grp)
    (fun S p => pads_joinS S i.grp p.1 p.2.keptAgain) _ _)

/-- **One admit:** it keeps every made pad and makes the admitted message's pad (upstream
`Send.admit` writes `pad := places.map …` with `places = Send.pad codes x.shape` at the message's
own shape; the codes do not move). -/
theorem pads_admit {L : Type} (p : Desc.Plain.GPar) (d d₁ : Desc.Plain.DState L) (o : ℕ)
    (rows : Array Row)
    (h : (Desc.Plain.groundG : Desc.Plain.Ground L).admit p d o rows = some d₁) :
    PadsKept d.st d₁.st ∧ PadsMade d₁.st o := by
  obtain ⟨x, places, hx, hpm, -, -, -, rfl⟩ :=
    (FlashVerify.Lane.Enc.Send.admitP_eq_some_iff d d₁ o rows).1 h
  have hpm' : OnBytes.Send.pad d.st.codes x.shape = some places := hpm
  have hnew : PadsMade (OnBytes.Slice.admitted d.st o x.shape places rows) o := by
    unfold PadsMade
    simp only [OnBytes.Slice.admitted]
    rw [Array.getElem?_modify, if_pos rfl, hx]
    refine ⟨_, rfl, ?_⟩
    show places.map (fun q => (q.part, q.index)) =
      (OnBytes.padPlaces d.st.codes x.shape).map fun q => (q.part, q.index)
    simp only [OnBytes.padPlaces, hpm', Option.getD_some]
  refine ⟨fun n hn => ?_, hnew⟩
  by_cases hno : o = n
  · subst hno
    exact hnew
  · obtain ⟨X, hX, hX'⟩ := hn
    refine ⟨X, ?_, hX'⟩
    show (OnBytes.Slice.admitted d.st o x.shape places rows).oracles[n]? = some X
    simp only [OnBytes.Slice.admitted]
    rw [Array.getElem?_modify, if_neg hno, hX]

/-- **The sample loop** keeps every made pad and makes the pad of every message it admits. -/
theorem pads_sampleLoop {L : Type} (p : Desc.Plain.GPar) (codes : Codes)
    (seeds : List SampleSeed) :
    ∀ (l : List (ℕ × OracleShape)) (ys : List E) (d d' : Desc.Plain.DState L) (z : List E),
      Desc.Plain.sampleLoop Desc.Plain.groundG p codes seeds l ys d = some (d', z) →
        PadsKept d.st d'.st ∧ ∀ o ∈ l.map Prod.fst, PadsMade d'.st o
  | [], ys, d, d', z, h => by
    simp only [Desc.Plain.sampleLoop, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact ⟨PadsKept.refl _, by simp⟩
  | (o, s) :: l, ys, d, d', z, h => by
    simp only [Desc.Plain.sampleLoop] at h
    cases hr : Desc.Plain.rowsFor codes s o seeds (List.range s.answers) ys #[] with
    | none => simp only [hr] at h; exact absurd h (by simp)
    | some rz =>
      obtain ⟨rows, ys'⟩ := rz
      simp only [hr] at h
      cases ha : (Desc.Plain.groundG : Desc.Plain.Ground L).admit p d o rows with
      | none => simp only [ha] at h; exact absurd h (by simp)
      | some d₁ =>
        simp only [ha] at h
        obtain ⟨hk1, hm1⟩ := pads_admit p d d₁ o rows ha
        obtain ⟨hk2, hm2⟩ := pads_sampleLoop p codes seeds l ys' d₁ d' z h
        refine ⟨hk1.trans hk2, ?_⟩
        intro m hm
        rw [List.map_cons] at hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hk2 _ hm1
        · exact hm2 m hm

/-- **The pad at 0 answers is empty** (upstream `Send.pad`: `len < each * 0` is false, and the
places range over `List.range 0`). This is the default pad of a received message. -/
theorem padPlaces_zero (codes : Codes) (s : OracleShape) (h : s.answers = 0) :
    OnBytes.padPlaces codes s = [] := by
  simp [OnBytes.padPlaces, OnBytes.Send.pad, h]

/-- **Every message the sending receives has its pad made** in the state the sending leaves: one
with answers is in `todoOf` and the sample loop admits it (`pads_admit`); one with 0 answers is
never admitted and keeps the receive's default pad `[]`, which is `padPlaces` at 0 answers
(`padPlaces_zero`). Soundness direction of `Send.Spec` only (`recv`, `shapes_eq`, `loop`,
`out_eq`). -/
theorem pads_of_send {L : Type} {p : Desc.Plain.GPar} {own : Bool} {d0 : Desc.Plain.DState L}
    {sent : Array OracleNotice} {r₁ r₂ : Fmt.RoundView} {ids : Array ℕ} {sd an : List E}
    {took : ℕ} {d : Desc.Plain.DState L}
    (s : FlashVerify.Lane.Enc.Send.Spec Desc.Plain.groundG p own d0 sent r₁ r₂
      (ids, sd, an, took, d)) :
    ∀ j < sent.size, PadsMade d.st (j + d0.st.oracles.size) := by
  obtain ⟨-, lay, -, hids, hst, -⟩ :=
    FlashVerify.Lane.Enc.Send.recvP_spec p.firstTree d0 s.d₁ sent s.ids s.recv
  have he := s.out_eq
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, -, -, -, hd⟩ := he
  rw [hd]
  obtain ⟨hkeep, hmade⟩ := pads_sampleLoop p _ _ _ _ s.d₁ s.d₂ [] s.loop
  intro j hj
  have hm : s.d₁.st.oracles[j + d0.st.oracles.size]? =
      some ({ shape := sent[j].shape } : OnBytes.Oracle) := by
    rw [hst]
    simp only [OnBytes.Slice.stSent]
    rw [Array.getElem?_append_right (by omega), Nat.add_sub_cancel, Array.getElem?_map,
      Array.getElem?_eq_getElem hj]
    rfl
  by_cases h0 : sent[j].shape.answers = 0
  · apply hkeep
    refine ⟨_, hm, ?_⟩
    show ([] : List (Part × ℕ)) =
      (OnBytes.padPlaces s.d₁.st.codes sent[j].shape).map fun q => (q.part, q.index)
    rw [padPlaces_zero _ _ h0]
    rfl
  · apply hmade
    rw [List.map_fst_zip (le_of_eq
      (FlashVerify.Lane.Enc.Send.shapesOf_length _ _ _ s.shapes_eq).symm)]
    unfold FlashVerify.Lane.Enc.Send.todoOf
    rw [List.mem_filter, hm]
    refine ⟨?_, by simp [h0]⟩
    rw [hids, Array.toList_map, Array.toList_range, List.mem_map]
    exact ⟨j, List.mem_range.2 hj, rfl⟩

/-- `PadsStored` from `SeatNew` (the shapes at g and at the copies) and the made pads there. -/
theorem stored_of_seatNew {i : SwIn} {S : Statement} (n : SeatNew i S)
    (hg : PadsMade S (id0 i))
    (hk : ∀ (a : ℕ) (k : KeptTarget), i.T.kept[a]? = some k →
      PadsMade S ((keptIds i).getD a noId)) :
    VerifiableInference.Desc.K2.Honest.PadsStored S i.T (id0 i) (keptIds i) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX, hp⟩ := hg
    have h := n.carrying
    rw [hX] at h
    have hs : X.shape = i.T.shape := Option.some.inj h
    rw [hX]
    show some X.pad = _
    rw [hp, hs]
  · intro a k hka
    have hc := n.copies a k hka
    obtain ⟨X, hX, hp⟩ := hk a k hka
    cases ho : (keptIds i)[a]? with
    | none => rw [ho] at hc; simp at hc
    | some o =>
      have hgo : (keptIds i).getD a noId = o := by
        rw [Array.getD_eq_getD_getElem?, ho, Option.getD_some]
      rw [ho] at hc
      rw [hgo] at hX ⊢
      have h : Option.map (fun x : OnBytes.Oracle => x.shape) S.oracles[o]? = some k.shape := hc
      rw [hX] at h
      have hs : X.shape = k.shape := Option.some.inj h
      rw [hX]
      show some X.pad = _
      rw [hp, hs]

/-- **The `stored` producer** (class (a)): `K2Join.AddFits.stored`, i.e.
`PadsStored (S3 i) i.T (id0 i) (keptIds i)`, from the switch step's own SEND gadget.

Premises by class:
* (a) `s`: the K1-1 send gadget's spec `Send.Spec groundG p own d0 (switchNotices i.T others) …`
  — the `send` field of the switch step's rows (`K2Step.Rows.send`, `d0 = dIn x.st …`,
  `others = x.others`). Soundness direction only: `recv` (numbers, default pads), `shapes_eq`
  (lengths), `loop` (the admits write the pads), `out_eq`.
* (c) `hst`, `hid`: the step's wiring `i.st = d.st`, `i.ids = ids`, both `rfl` at
  `behindArgs Q x ⟨d.st, d.book, d.roots, ids, took⟩ rL cols` (`K2Step.Rows.behind`); `i.T` is the
  target the notices are made from.

The shapes come from `seatNew_of_send` (same premises). No cut is crossed: the receive, the admits,
`closeLedgers` and the joins are all inside the one switch step. Copies with 0 answers are covered
(`padPlaces_zero`), not assumed away. Not used: any completeness lemma (`spec_iff` right-to-left,
`spec_of_decide`), any `Honest/*` proof, `*_of_yes`, `close_yes_of`, `P5J.AtMgA`. -/
theorem stored_of_send {L : Type} {i : SwIn} {p : Desc.Plain.GPar} {own : Bool}
    {d0 : Desc.Plain.DState L} {others : Array OracleNotice} {r₁ r₂ : Fmt.RoundView}
    {ids : Array ℕ} {sd an : List E} {took : ℕ} {d : Desc.Plain.DState L}
    (s : FlashVerify.Lane.Enc.Send.Spec Desc.Plain.groundG p own d0 (switchNotices i.T others)
      r₁ r₂ (ids, sd, an, took, d))
    (hst : i.st = d.st) (hid : i.ids = ids) :
    VerifiableInference.Desc.K2.Honest.PadsStored (S3 i) i.T (id0 i) (keptIds i) := by
  obtain ⟨hids, -⟩ := recv_of_send s
  have hids' := hid.trans hids
  have hN := size_notices i.T others
  have hS : ∀ j < (switchNotices i.T others).size,
      PadsMade (S3 i) (j + d0.st.oracles.size) := by
    intro j hj
    apply pads_S3 i
    rw [hst]
    exact pads_of_send s j hj
  refine stored_of_seatNew (seatNew_of_send s hst hid) ?_ ?_
  · have h0 : id0 i = 0 + d0.st.oracles.size := by
      unfold id0
      rw [Array.getD_eq_getD_getElem?, ids_get hids' 0 (by omega)]
      rfl
    rw [h0]
    exact hS 0 (by omega)
  · intro a k hka
    have ha : a < i.T.kept.size := (Array.getElem?_eq_some_iff.1 hka).1
    rw [Array.getD_eq_getD_getElem?, keptIds_get hids' (by omega) a ha, Option.getD_some]
    exact hS (1 + a) (by omega)

end FlashVerify.Lane.Enc.AddFitsOf
