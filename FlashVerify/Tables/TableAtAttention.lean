import FlashVerify.Tables.TableAt
import OnBytes.Model.Look
import OnBytes.Model.AttentionShape

/-!
# The TableAt circuit computes `Forest.tableAt` of the attention calls KR, WH, KFD

The attention sub-proof's records come from `layCall` (`OnBytes/Model/AttentionShape.lean:513`): a KR
call has `tableOf 16 (rowKR sh)`, a WH call `tableOf 16 rowWH`, a KFD call
`tableOf kFD (rowKFD Tt (shdOf Tt.size Smax sh) sh)`, R16 none. `calls_of_shape` (copied from
upstream `Johnson/Road/Lane5AttCalls.lean:80`) says every call of `Attention.shape` comes from
`layCall`; `shapeHid` hands `A.calls.map (·.call)` to `Forest.shape` (AttentionShape.lean:600).
The words are generic in the shift sh, the exponential table Tt and kFD: the circuit for a call takes
them as constants.
-/

namespace FlashVerify.Tables.Att
open OnBytes OnBytes.Model OnBytes.Slice OnBytes.Attention FlashVerify.Tables

/-- `Forest.tableAt` with an explicit table is `tableBody` (as `Tables.tableAt_eq_body`). -/
theorem tableAt_eq_body' (c : Call) (rows : Array UInt64) (hτ : c.tau = some rows) (u : Array E) :
    Forest.tableAt c u = tableBody rows u := by
  have e : eqTab u = eqTabBody u := by unfold eqTab eqTabStep eqTabBody; rfl
  unfold Forest.tableAt tableBody
  rw [hτ, e]

theorem ok_of_bind {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem ok_of_refuse {β : Type} {b : Bool} {n : String} {f : Unit → Except String β} {y : β}
    (h : (refuseIf b n >>= f) = .ok y) : b = false ∧ f () = .ok y := by
  obtain ⟨a, h1, h2⟩ := ok_of_bind h
  refine ⟨?_, h2⟩
  cases b with
  | false => rfl
  | true => cases h1

/-- The rows of a table from its row function, as `tableOf` makes them. -/
def rowsOf (k : ℕ) (row : ℕ → ℕ) : Array UInt64 := (Array.range (2 ^ k)).map fun t => UInt64.ofNat (row t)

/-- The table that `layCall` gives a call of this kind. -/
def tauOfKind (cf : Cfg) (Smax : ℕ) (Tt : Array ℕ) (kind : Table) (sh : ℕ) :
    Option (Array UInt64) :=
  match kind with
  | .kr => some (rowsOf 16 (rowKR sh))
  | .wh => some (rowsOf 16 rowWH)
  | .r16 => none
  | .kfd => some (rowsOf cf.kFD (rowKFD Tt (shdOf Tt.size Smax sh) sh))

/-- **What `layCall` returns**: the kind and shift of the line, and the kind's table. -/
theorem layCall_eq {cf : Cfg} {HA Smax : ℕ} {Tt : Array ℕ} {x : Listed} {a : ACall}
    (h : layCall cf HA Smax Tt x = .ok a) :
    a.kind = x.2.1 ∧ a.sh = x.2.2.1 ∧ a.call.tau = tauOfKind cf Smax Tt a.kind a.sh := by
  obtain ⟨name, kind, sh, segs⟩ := x
  unfold layCall at h
  dsimp only at h
  generalize placePieces cf HA kind sh segs = pp at h
  obtain ⟨pcs, tot⟩ := pp
  dsimp only at h
  obtain ⟨-, h⟩ := ok_of_refuse h
  cases kind <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem layCall_k {cf : Cfg} {HA Smax : ℕ} {Tt : Array ℕ} {x : Listed} {a : ACall}
    (h : layCall cf HA Smax Tt x = .ok a) :
    a.call.k = if a.kind = .kfd then cf.kFD else 16 := by
  obtain ⟨name, kind, sh, segs⟩ := x
  unfold layCall at h
  dsimp only at h
  generalize placePieces cf HA kind sh segs = pp at h
  obtain ⟨pcs, tot⟩ := pp
  dsimp only at h
  obtain ⟨-, h⟩ := ok_of_refuse h
  cases kind <;> cases h <;> rfl

/-! ## The calls of `Attention.shape` -/

/-- If a `mapM` in `Except` returns, each output entry is the function at the input entry. -/
theorem mapM_getElem? {α β : Type} (f : α → Except String β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ (q : ℕ) (b : β), r[q]? = some b →
      ∃ a, l[q]? = some a ∧ f a = .ok b
  | [], r, h, q, b, hb => by
    rw [List.mapM_nil] at h
    cases h
    simp at hb
  | a :: l, r, h, q, b, hb => by
    rw [List.mapM_cons] at h
    obtain ⟨b0, h0, h⟩ := ok_of_bind h
    obtain ⟨r1, h1, h⟩ := ok_of_bind h
    cases h
    match q, hb with
    | 0, hb =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      exact ⟨a, rfl, h0⟩
    | q + 1, hb =>
      simp only [List.getElem?_cons_succ] at hb
      obtain ⟨a', ha', hf⟩ := mapM_getElem? f l r1 h1 q b hb
      exact ⟨a', by simpa using ha', hf⟩

/-- The values of the shift in the group (as in `shape`). -/
def shsOf (cf : Cfg) : List ℕ := (cf.sh.toList.mergeSort fun a b => decide (a ≤ b)).eraseDups

/-- The verifier's bound on a score (`Smax` in `shape`). -/
def smOf (cf : Cfg) : ℕ := 2 ^ cf.ldh * clamp * clamp

/-- The calls of an attention shape are `layCall` of the expanded lines (upstream
`OnBytes.Road.calls_of_shape`, Lane5AttCalls.lean:80, without its last two conjuncts). -/
theorem calls_of_shape {cf : Cfg} {S : Shape} (h : shape cf = Except.ok S) :
    ∃ calls : List ACall,
      (cf.lines.flatMap (expandLine (shsOf cf))).mapM
          (layCall cf (cf.H / 2 ^ cf.lgk) (smOf cf) S.Tt) = Except.ok calls ∧
        S.calls = calls.toArray := by
  unfold Attention.shape at h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨Tt, -, h⟩ := ok_of_bind h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨u, -, h⟩ := ok_of_bind h
  obtain ⟨-, -, h⟩ := ok_of_bind h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨-, h⟩ := ok_of_refuse h
  obtain ⟨calls, hM, h⟩ := ok_of_bind h
  have e := Except.ok.inj h
  subst e
  exact ⟨calls, hM, rfl⟩

/-- **Call q of an attention shape** is `layCall` of a line: its kind, shift and table. -/
theorem call_of_shape {cf : Cfg} {S : Shape} (h : shape cf = Except.ok S) {q : ℕ} {a : ACall}
    (ha : S.calls[q]? = some a) :
    a.call.tau = tauOfKind cf (smOf cf) S.Tt a.kind a.sh ∧
      a.call.k = if a.kind = .kfd then cf.kFD else 16 := by
  obtain ⟨calls, hM, e⟩ := calls_of_shape h
  rw [e, List.getElem?_toArray] at ha
  obtain ⟨x, -, hx⟩ := mapM_getElem? _ _ _ hM q a ha
  exact ⟨(layCall_eq hx).2.2, layCall_k hx⟩

/-! ## The circuit, per kind -/

/-- **KR**: the circuit with the words `rowKR a.sh` computes the call's table value. -/
theorem tableAt_KR {cf : Cfg} {S : Shape} (h : shape cf = Except.ok S) {q : ℕ} {a : ACall}
    (ha : S.calls[q]? = some a) (hk : a.kind = .kr)
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hs : (E3.TableAt 16 fun t => toF ((rowsOf 16 (rowKR a.sh)).getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) := by
  have hτ := (call_of_shape h ha).1
  rw [hk] at hτ
  rw [tableAt_eq_body' a.call _ hτ u]
  exact tableBody_of_spec 16 _ u hu v hv o hs

/-- **WH**. -/
theorem tableAt_WH {cf : Cfg} {S : Shape} (h : shape cf = Except.ok S) {q : ℕ} {a : ACall}
    (ha : S.calls[q]? = some a) (hk : a.kind = .wh)
    (u : Array E) (hu : u.size = 16) (v : Vector (E3.Ext (F E3.P)) 16)
    (hv : ∀ j (hj : j < 16), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hs : (E3.TableAt 16 fun t => toF ((rowsOf 16 rowWH).getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) := by
  have hτ := (call_of_shape h ha).1
  rw [hk] at hτ
  rw [tableAt_eq_body' a.call _ hτ u]
  exact tableBody_of_spec 16 _ u hu v hv o hs

/-- **KFD**: kFD coordinates; the words are `rowKFD` of the shape's exponential table. -/
theorem tableAt_KFD {cf : Cfg} {S : Shape} (h : shape cf = Except.ok S) {q : ℕ} {a : ACall}
    (ha : S.calls[q]? = some a) (hk : a.kind = .kfd)
    (u : Array E) (hu : u.size = cf.kFD) (v : Vector (E3.Ext (F E3.P)) cf.kFD)
    (hv : ∀ j (hj : j < cf.kFD), E3.toE v[j] = readL u.toList j) (o : E3.Ext (F E3.P))
    (hs : (E3.TableAt cf.kFD fun t => toF ((rowsOf cf.kFD
      (rowKFD S.Tt (shdOf S.Tt.size (smOf cf) a.sh) a.sh)).getD t.val 0)).Spec v o) :
    E3.toE o = readE (Forest.tableAt a.call u) := by
  have hτ := (call_of_shape h ha).1
  rw [hk] at hτ
  rw [tableAt_eq_body' a.call _ hτ u]
  exact tableBody_of_spec cf.kFD _ u hu v hv o hs

/-- R16 is a range table (`tau = none`): `Forest.tableAt` is its linear closed form. -/
theorem tau_R16 {cf : Cfg} {S : Shape} (h : shape cf = Except.ok S) {q : ℕ} {a : ACall}
    (ha : S.calls[q]? = some a) (hk : a.kind = .r16) : a.call.tau = none := by
  have hτ := (call_of_shape h ha).1
  rw [hk] at hτ
  exact hτ

end FlashVerify.Tables.Att
