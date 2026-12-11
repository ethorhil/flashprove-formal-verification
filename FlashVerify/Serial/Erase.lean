import Lean
import FlashVerify.Serial.FirstChainV

/-!
# Erasing the stored forms of the first chain's state (4.4, contract 18 r2b §1, §9)

`docs/lane-notes/value-law-r2.md` §0/§1: the first chain's E is **`ErasedEq s s' := eraseForms s =
eraseForms s'`**, equality after erasing every stored `OnBytes.Form` (set to the empty form `{}`;
`stErase`/`groupRowErase` from `FirstChainV` set `default`, the same form: `form_default`). Erasure
keeps every array length and every other field, `oracle` included.

* **Erasers**: `eraseKept`, `eraseSingle`, `eraseFrame`, `eraseCheck`, `eraseLink`, `eraseHere`,
  `eraseForms`; `ErasedEq`, `ErasedEqC` (on `S × ChainCarry`, the carry exact).
* **Positions**: `Copy` (which `ReqFrame` copy), `FPos` (the 16 paths), `frameAt`, `stFormAt`
  (paths 1–2, on a `Statement`), `formAt` (`none` off range or at the wrong `here`); `NoForms`.
* **Algebra** (§9): `eraseForms_idem`, `firstRest_eraseForms`, `formAt_eraseForms`,
  `eraseForms_of_noForms` (replaces `start_exact`), `ErasedEq.refl/symm/trans`
  (`erasedEq_equivalence`), `erasedEq_firstParting`.

## Flag 1: the 16 positions are all the forms (checked by the compiler)

`FormPaths.formPaths` walks a type's fields recursively: structure fields, the constructors' fields
of every inductive (here `Here`), the element type of `Array`/`List`/`Option`/`Vector` (printed `[]`
/ `?`), function codomains (`→`), unfolding definitions (`whnf`). It stops at the first `OnBytes.Form`
on a path and cuts a path when a type repeats on it (cycles). Proofs and type-valued fields are
skipped. Its listing for `VerifiableInference.Desc.First.S` (the `#eval` below fails the build if it
changes):
```
.st.oracles[].sampleRows[].forms[].c          -- 1
.st.groups[].rows[].forms[].c                 -- 2
.check.frame.rows.c                           -- 3
.check.frame.rows.kept[].c                    -- 4
.here.lay.a.L.check.frame.rows.c              -- 5
.here.lay.a.L.check.frame.rows.kept[].c       -- 6
.here.att.a.L.check.frame.rows.c              -- 7
.here.att.a.L.check.frame.rows.kept[].c       -- 8
.here.head.a.fr.rows.c                        -- 11
.here.head.a.fr.rows.kept[].c                 -- 12
.here.head.a.L.check.frame.rows.c             -- 9
.here.head.a.L.check.frame.rows.kept[].c      -- 10
.here.fin.a.fr.rows.c                         -- 13
.here.fin.a.fr.rows.kept[].c                  -- 14
.here.fin.a.row.c                             -- 15
.here.fin.a.row.kept[].c                      -- 16
```
These are exactly §1's 16 paths (numbers as there). The same program on the other arms' states
(a scratch file importing `Johnson.Desc.{K14.Text, K15.K15, Key.Link, Third.State}`; not checked here,
to keep this module's imports small):
```
== Desc.K14.St: 2 paths
  .st.oracles[].sampleRows[].forms[].c
  .st.groups[].rows[].forms[].c
== VerifiableInference.Desc.Third.S₃: 4 paths
  .st.oracles[].sampleRows[].forms[].c
  .st.groups[].rows[].forms[].c
  .loc.border?.shared.st.oracles[].sampleRows[].forms[].c
  .loc.border?.shared.st.groups[].rows[].forms[].c
== VerifiableInference.Desc.Key.FirstState: 4 paths
  .base.rows[][].forms[].c
  .base.keys[][].weights
  .d.st.oracles[].sampleRows[].forms[].c
  .d.st.groups[].rows[].forms[].c
== Desc.K15.St: 2 paths
  .st.oracles[].sampleRows[].forms[].c
  .st.groups[].rows[].forms[].c
```
-/

set_option autoImplicit false

namespace FlashVerify.Serial

open OnBytes
open VerifiableInference.Desc.First (S Here)

/-! ## 0. The form-path listing (Flag 1) -/

namespace FormPaths

open Lean Meta

/-- The walk's memo: a type's relative paths to the target, for results that cut no ancestor. -/
abbrev M := StateRefT (Std.HashMap Expr (Array String)) MetaM

/-- The relative paths from a value of type `ty` to each field of type `target` (the first on each
path), and the ancestor types (on `stack`) at which a cycle was cut. -/
partial def go (target : Name) (ty : Expr) (stack : Array Expr) (depth : Nat) :
    M (Array String × Array Expr) := do
  let ty ← instantiateMVars (← whnf ty)
  if let some r := (← get)[ty]? then return (r, #[])
  if stack.contains ty then return (#[], #[ty])
  if depth > 60 then throwError "formPaths: depth limit at {ty}"
  if ty.isForall then
    return ← forallTelescope ty fun _ b => do
      let (ps, cs) ← go target b stack (depth + 1)
      return (ps.map ("→" ++ ·), cs)
  let .const n us := ty.getAppFn | return (#[], #[])
  if n == target then return (#[""], #[])
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | return (#[], #[])
  let args := ty.getAppArgs
  if args.size < iv.numParams then return (#[], #[])
  let stack' := stack.push ty
  let elem (suffix : String) : M (Array String × Array Expr) := do
    let (ps, cs) ← go target args[0]! stack' (depth + 1)
    return (ps.map (suffix ++ ·), cs)
  let (ps, cs) ← do
    if n == ``Array || n == ``List || n == ``Vector then elem "[]"
    else if n == ``Option then elem "?"
    else
      let params := args.extract 0 iv.numParams
      let isStruct := isStructure env n
      let mut ps : Array String := #[]
      let mut cs : Array Expr := #[]
      for c in iv.ctors do
        let cty ← inferType (mkAppN (mkConst c us) params)
        let (ps', cs') ← forallTelescopeReducing cty fun xs _ => do
          let mut ps : Array String := #[]
          let mut cs : Array Expr := #[]
          for i in [0:xs.size] do
            let x := xs[i]!
            let xty ← inferType x
            if (← isProp xty) then continue
            if (← whnf xty).isSort then continue
            let ld ← x.fvarId!.getDecl
            let fname := if ld.userName.isAnonymous || ld.userName.hasMacroScopes
              then s!"#{i}" else ld.userName.toString
            let pre := if isStruct then s!".{fname}" else s!".{c.componentsRev.head!}.{fname}"
            let (q, cq) ← go target xty stack' (depth + 1)
            ps := ps ++ q.map (pre ++ ·)
            cs := cs ++ cq
          return (ps, cs)
        ps := ps ++ ps'
        cs := cs ++ cs'
      pure (ps, cs)
  let cs := cs.filter (· != ty)
  if cs.isEmpty then modify (·.insert ty ps)
  return (ps, cs)

/-- Every field path of the type `root` whose type is `target` (default `OnBytes.Form`). -/
def formPaths (root : Name) (target : Name := ``OnBytes.Form) : MetaM (Array String) := do
  let (ps, _) ← (go target (mkConst root) #[] 0).run' {}
  return ps

/-- The expected listing for `First.S`: §1's 16 paths. -/
def firstSPaths : Array String := #[
  ".st.oracles[].sampleRows[].forms[].c",
  ".st.groups[].rows[].forms[].c",
  ".check.frame.rows.c",
  ".check.frame.rows.kept[].c",
  ".here.lay.a.L.check.frame.rows.c",
  ".here.lay.a.L.check.frame.rows.kept[].c",
  ".here.att.a.L.check.frame.rows.c",
  ".here.att.a.L.check.frame.rows.kept[].c",
  ".here.head.a.fr.rows.c",
  ".here.head.a.fr.rows.kept[].c",
  ".here.head.a.L.check.frame.rows.c",
  ".here.head.a.L.check.frame.rows.kept[].c",
  ".here.fin.a.fr.rows.c",
  ".here.fin.a.fr.rows.kept[].c",
  ".here.fin.a.row.c",
  ".here.fin.a.row.kept[].c"]

end FormPaths

-- Flag 1's check: the compiler's listing of `First.S`'s form fields is §1's 16 paths.
#eval show Lean.Meta.MetaM Unit from do
  let ps ← FormPaths.formPaths ``VerifiableInference.Desc.First.S
  unless ps == FormPaths.firstSPaths do
    throwError "First.S's form paths changed ({ps.size}): {ps}"

/-! ## 1. The erasers -/

/-- Each kept member's form erased. -/
def eraseKept (ks : Array KeptForm) : Array KeptForm := ks.map fun k => { k with c := {} }

/-- A stage's `SingleRows` with its forms (`c`, `kept[*].c`) erased. -/
def eraseSingle (r : SingleRows) : SingleRows := { r with c := {}, kept := eraseKept r.kept }

def eraseFrame (f : ReqFrame) : ReqFrame := { f with rows := eraseSingle f.rows }

def eraseCheck (c : Model.ChainCheck) : Model.ChainCheck := { c with frame := eraseFrame c.frame }

def eraseLink (L : Model.LinkCtx) : Model.LinkCtx := { L with check := eraseCheck L.check }

/-- The mark with every form it holds erased (paths 5–16). -/
def eraseHere : Here → Here
  | .lay a => .lay { a with L := eraseLink a.L }
  | .att a => .att { a with L := eraseLink a.L }
  | .head a => .head { a with L := eraseLink a.L, fr := eraseFrame a.fr }
  | .fin a => .fin { a with fr := eraseFrame a.fr, row := groupRowErase a.row }
  | h => h

/-- **The state with every stored form erased** (the 16 paths). -/
def eraseForms (s : S) : S :=
  { s with st := stErase s.st, check := eraseCheck s.check, here := eraseHere s.here }

/-- **E of the first chain**: equal after erasing every stored form. -/
def ErasedEq (s s' : S) : Prop := eraseForms s = eraseForms s'

/-- On the arm state: erased-equal chain states, the carry exact. -/
def ErasedEqC (p p' : S × FlashVerify.Contract.ChainCarry) : Prop :=
  eraseForms p.1 = eraseForms p'.1 ∧ p.2 = p'.2

/-! ## 2. Positions -/

/-- The four copies of a `ReqFrame` in `S`: the walk's (`check.frame`, paths 3–4), a link's live one
(`L.check.frame` at `.lay`/`.att`/`.head`, 5–10), the head's (`fr`, 11–12), the finish's (`fr`, 13–14). -/
inductive Copy | walk | link | headFr | finFr
  deriving DecidableEq, Repr

/-- A stored form's position: paths 1–2 (`sample`, `open`, by oracle/group, row, form), a frame
copy's `rows.c` and `rows.kept[k].c` (3–14), the finish's open row `c` and `kept[k].c` (15–16). -/
inductive FPos
  | sample (o r m : Nat)
  | «open» (g r m : Nat)
  | rowsC (cp : Copy)
  | rowsKept (cp : Copy) (k : Nat)
  | finRowC
  | finRowKept (k : Nat)
  deriving DecidableEq, Repr

/-- The frame copy `cp`, if the mark holds it. -/
def frameAt (s : S) : Copy → Option ReqFrame
  | .walk => some s.check.frame
  | .link => match s.here with
    | .lay a => some a.L.check.frame
    | .att a => some a.L.check.frame
    | .head a => some a.L.check.frame
    | _ => none
  | .headFr => match s.here with
    | .head a => some a.fr
    | _ => none
  | .finFr => match s.here with
    | .fin a => some a.fr
    | _ => none

/-- Form `m` of row `r`. -/
def rowFormAt (rs : Array Row) (r m : Nat) : Option Form :=
  (rs[r]?.bind fun x => x.forms[m]?).map (·.c)

/-- A Statement's forms (paths 1–2; `none` at the other positions). -/
def stFormAt (st : Statement) : FPos → Option Form
  | .sample o r m => (st.oracles[o]?).bind fun x => rowFormAt x.sampleRows r m
  | .open g r m => (st.groups[g]?).bind fun x => rowFormAt x.rows r m
  | _ => none

/-- **The form at a position** (the 16 paths); `none` off range or at the wrong `here`. -/
def formAt (s : S) : FPos → Option Form
  | .sample o r m => stFormAt s.st (.sample o r m)
  | .open g r m => stFormAt s.st (.open g r m)
  | .rowsC cp => (frameAt s cp).map (·.rows.c)
  | .rowsKept cp k => ((frameAt s cp).bind fun f => f.rows.kept[k]?).map (·.c)
  | .finRowC => match s.here with
    | .fin a => some a.row.c
    | _ => none
  | .finRowKept k => match s.here with
    | .fin a => a.row.kept[k]?.map (·.c)
    | _ => none

/-- Every stored form is empty. -/
def NoForms (s : S) : Prop := ∀ p c, formAt s p = some c → c = {}

/-! ## 3. Idempotence -/

/-- `FirstChainV`'s erasers set `default`; it is the empty form. -/
theorem form_default : (default : Form) = {} := rfl

theorem arr_map_self {α : Type} {f : α → α} {xs : Array α}
    (h : ∀ i (hi : i < xs.size), f xs[i] = xs[i]) : xs.map f = xs :=
  Array.ext (by simp) fun i _ h2 => by simp only [Array.getElem_map]; exact h i h2

theorem rowErase_idem (r : Row) : rowErase (rowErase r) = rowErase r := by
  simp [rowErase, Array.map_map, Function.comp_def]

theorem stErase_idem (st : Statement) : stErase (stErase st) = stErase st := by
  simp [stErase, oracleErase, groupErase, rowErase, Array.map_map, Function.comp_def]

theorem groupRowErase_idem (r : GroupRow) : groupRowErase (groupRowErase r) = groupRowErase r := by
  simp [groupRowErase, Array.map_map, Function.comp_def]

theorem eraseKept_idem (ks : Array KeptForm) : eraseKept (eraseKept ks) = eraseKept ks := by
  simp [eraseKept, Array.map_map, Function.comp_def]

theorem eraseSingle_idem (r : SingleRows) : eraseSingle (eraseSingle r) = eraseSingle r := by
  simp [eraseSingle, eraseKept_idem]

theorem eraseFrame_idem (f : ReqFrame) : eraseFrame (eraseFrame f) = eraseFrame f := by
  simp [eraseFrame, eraseSingle_idem]

theorem eraseCheck_idem (c : Model.ChainCheck) : eraseCheck (eraseCheck c) = eraseCheck c := by
  simp [eraseCheck, eraseFrame_idem]

theorem eraseLink_idem (L : Model.LinkCtx) : eraseLink (eraseLink L) = eraseLink L := by
  simp [eraseLink, eraseCheck_idem]

theorem eraseHere_idem (h : Here) : eraseHere (eraseHere h) = eraseHere h := by
  cases h <;> simp [eraseHere, eraseLink_idem, eraseFrame_idem, groupRowErase_idem]

/-- **Erasing twice is erasing once.** -/
theorem eraseForms_idem (s : S) : eraseForms (eraseForms s) = eraseForms s := by
  simp [eraseForms, stErase_idem, eraseCheck_idem, eraseHere_idem]

/-- **Erasure keeps the rest** (`book`, `roots`, `out`, `req`). -/
theorem firstRest_eraseForms (s : S) : firstRest (eraseForms s) = firstRest s := rfl

/-! ## 4. The forms after erasing -/

theorem rowFormAt_erase (rs : Array Row) (r m : Nat) :
    rowFormAt (rs.map rowErase) r m = (rowFormAt rs r m).map fun _ => {} := by
  unfold rowFormAt
  rw [Array.getElem?_map]
  cases rs[r]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.bind_some, rowErase, Array.getElem?_map, Option.map_map]
    cases x.forms[m]? <;> rfl

theorem stFormAt_stErase (st : Statement) (p : FPos) :
    stFormAt (stErase st) p = (stFormAt st p).map fun _ => {} := by
  cases p with
  | sample o r m =>
    simp only [stFormAt, stErase, Array.getElem?_map]
    cases st.oracles[o]? with
    | none => rfl
    | some x => exact rowFormAt_erase x.sampleRows r m
  | «open» g r m =>
    simp only [stFormAt, stErase, Array.getElem?_map]
    cases st.groups[g]? with
    | none => rfl
    | some x => exact rowFormAt_erase x.rows r m
  | _ => rfl

theorem frameAt_eraseForms (s : S) (cp : Copy) :
    frameAt (eraseForms s) cp = (frameAt s cp).map eraseFrame := by
  rcases s with ⟨st, book, roots, ro, fl, ch, out, here, req⟩
  cases cp <;> cases here <;> rfl

/-- **After erasing, each position holds the empty form exactly where it held a form.** -/
theorem formAt_eraseForms (s : S) (p : FPos) :
    formAt (eraseForms s) p = (formAt s p).map fun _ => {} := by
  cases p with
  | sample o r m => exact stFormAt_stErase s.st (.sample o r m)
  | «open» g r m => exact stFormAt_stErase s.st (.open g r m)
  | rowsC cp =>
    show Option.map _ (frameAt (eraseForms s) cp) = Option.map _ (Option.map _ (frameAt s cp))
    rw [frameAt_eraseForms]
    cases frameAt s cp <;> rfl
  | rowsKept cp k =>
    show Option.map _ ((frameAt (eraseForms s) cp).bind _) =
      Option.map _ (Option.map _ ((frameAt s cp).bind _))
    rw [frameAt_eraseForms]
    cases frameAt s cp with
    | none => rfl
    | some f =>
      simp only [Option.map_some, Option.bind_some, eraseFrame, eraseSingle, eraseKept,
        Array.getElem?_map, Option.map_map]
      cases f.rows.kept[k]? <;> rfl
  | finRowC =>
    rcases s with ⟨st, book, roots, ro, fl, ch, out, here, req⟩
    cases here <;> rfl
  | finRowKept k =>
    rcases s with ⟨st, book, roots, ro, fl, ch, out, here, req⟩
    cases here with
    | fin a =>
      simp only [formAt, eraseForms, eraseHere, groupRowErase, Array.getElem?_map, Option.map_map]
      cases a.row.kept[k]? <;> rfl
    | _ => rfl

/-! ## 5. A state with no forms is its own erasure -/

theorem mainForm_erase_self (x : MainForm) (h : x.c = {}) : { x with c := default } = x := by
  obtain ⟨o, c⟩ := x
  simp only at h
  subst h
  rfl

theorem keptForm_erase_self (x : KeptForm) (h : x.c = {}) : { x with c := {} } = x := by
  obtain ⟨o, c⟩ := x
  simp only at h
  subst h
  rfl

theorem rowErase_self (r : Row) (h : ∀ m (hm : m < r.forms.size), r.forms[m].c = {}) :
    rowErase r = r := by
  unfold rowErase
  rw [arr_map_self fun m hm => mainForm_erase_self _ (h m hm)]

theorem stErase_self (st : Statement) (h : ∀ p c, stFormAt st p = some c → c = {}) :
    stErase st = st := by
  have ho : st.oracles.map oracleErase = st.oracles := arr_map_self fun o ho => by
    unfold oracleErase
    have : st.oracles[o].sampleRows.map rowErase = st.oracles[o].sampleRows :=
      arr_map_self fun r hr =>
        rowErase_self _ fun m hm => h (.sample o r m) _ (by simp [stFormAt, rowFormAt, ho, hr, hm])
    rw [this]
  have hg : st.groups.map groupErase = st.groups := arr_map_self fun g hg => by
    unfold groupErase
    have : st.groups[g].rows.map rowErase = st.groups[g].rows :=
      arr_map_self fun r hr =>
        rowErase_self _ fun m hm => h (.open g r m) _ (by simp [stFormAt, rowFormAt, hg, hr, hm])
    rw [this]
  unfold stErase
  rw [ho, hg]

theorem eraseFrame_self (f : ReqFrame) (hc : f.rows.c = {})
    (hk : ∀ k (hk : k < f.rows.kept.size), f.rows.kept[k].c = {}) : eraseFrame f = f := by
  unfold eraseFrame eraseSingle eraseKept
  rw [arr_map_self fun k h => keptForm_erase_self _ (hk k h), ← hc]

theorem groupRowErase_self (r : GroupRow) (hc : r.c = {})
    (hk : ∀ k (hk : k < r.kept.size), r.kept[k].c = {}) : groupRowErase r = r := by
  unfold groupRowErase
  rw [arr_map_self fun k h => keptForm_erase_self _ (hk k h), form_default, ← hc]

/-- **A state whose stored forms are all empty is its own erasure** (replaces `start_exact`). -/
theorem eraseForms_of_noForms {s : S} (h : NoForms s) : eraseForms s = s := by
  have hst : stErase s.st = s.st := stErase_self s.st fun p c hp => by
    cases p with
    | sample o r m => exact h (.sample o r m) c hp
    | «open» g r m => exact h (.open g r m) c hp
    | _ => simp [stFormAt] at hp
  have hfr : ∀ cp f, frameAt s cp = some f → eraseFrame f = f := fun cp f hf =>
    eraseFrame_self f (h (.rowsC cp) _ (by simp [formAt, hf]))
      fun k hk => h (.rowsKept cp k) _ (by simp [formAt, hf, hk])
  rcases s with ⟨st, book, roots, ro, fl, ch, out, here, req⟩
  have hch : eraseCheck ch = ch := by
    unfold eraseCheck
    rw [hfr .walk ch.frame rfl]
  have hh : eraseHere here = here := by
    cases here with
    | lay a =>
      simp only [eraseHere, eraseLink, eraseCheck]
      rw [hfr .link a.L.check.frame rfl]
    | att a =>
      simp only [eraseHere, eraseLink, eraseCheck]
      rw [hfr .link a.L.check.frame rfl]
    | head a =>
      simp only [eraseHere, eraseLink, eraseCheck]
      rw [hfr .link a.L.check.frame rfl, hfr .headFr a.fr rfl]
    | fin a =>
      simp only [eraseHere]
      rw [hfr .finFr a.fr rfl, groupRowErase_self a.row (h .finRowC _ rfl)
        fun k hk => h (.finRowKept k) _ (by simp [formAt, hk])]
    | _ => rfl
  simp only [eraseForms, hst, hch, hh]

/-! ## 6. `ErasedEq` is an equivalence; its parting form -/

theorem ErasedEq.refl (s : S) : ErasedEq s s := rfl

theorem ErasedEq.symm {s s' : S} (h : ErasedEq s s') : ErasedEq s' s := Eq.symm h

theorem ErasedEq.trans {s s' s'' : S} (h : ErasedEq s s') (h' : ErasedEq s' s'') :
    ErasedEq s s'' :=
  Eq.trans h h'

theorem erasedEq_equivalence : Equivalence ErasedEq :=
  ⟨ErasedEq.refl, ErasedEq.symm, ErasedEq.trans⟩

theorem ErasedEq.of_eq {s s' : S} (h : s = s') : ErasedEq s s' := by
  subst h
  exact ErasedEq.refl s

/-- **Erased-equal from the parting**: the erased cores equal and the rests equal (`firstParting.inj`
on the erased states, `firstRest_eraseForms`). -/
theorem erasedEq_firstParting {s s' : S}
    (hc : firstCore (eraseForms s) = firstCore (eraseForms s')) (hr : firstRest s = firstRest s') :
    ErasedEq s s' :=
  firstParting.inj (eraseForms s) (eraseForms s') hc
    ((firstRest_eraseForms s).trans (hr.trans (firstRest_eraseForms s').symm))

/-- `ErasedEqC` is an equivalence. -/
theorem erasedEqC_equivalence : Equivalence ErasedEqC :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.1.symm, h.2.symm⟩, fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩

end FlashVerify.Serial
