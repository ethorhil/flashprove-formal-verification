import FlashVerify.Contract.Ledger

/-!
# Step 4.1 contract: side logs given as a witness (`LogSplitR`; contract.md 16.6, K13-5 recipe log)

`LogSplit` (`Compose.lean`) asks each side log to be a **function** of the upstream state
(`closed`, `tail`). Some logs hold data the state no longer has: K13's pile log holds one *recipe*
per link (what fixes the row: `WsForkOut`'s fields and the mask entry), written at the link's
closing, while the state keeps only the rows (`out.pending`). Upstream gets no new field: the
logs are a **witness** inside the relation.

* **`LogSplitR S C m`**: a core function and a relation `Logs s cl t` (the closed blocks `cl` and
  open tails `t` of the `m` logs that the state `s` allows), one to one: states with one core and
  one allowed log content are equal (`inj`), or equal up to an equivalence `E` (`Eq` by default;
  contract.md section 18).
* **`logRelR`**: the core cells abstract to the core, and **some** allowed log content has the
  cells' digests, counts and tails. **`logRelR_unique`**: two states behind one cell state are equal
  or there is a `HashCollision` (the digest pins the blocks by `logDigest_inj_or_collision`, the
  tail cells pin the tails, then `inj`). **`StateRelR.ofLogsR`**.
* The functional case: `LogSplit.toR` (`Logs s cl t := cl = closed s ∧ t = tail s`),
  **`logRelR_toR`** (`logRelR` of `toR` is `logRel`).
* **`Ledger.LogStateForR`** (`LogStateFor` with a `LogSplitR`), its `rel`, `LogStateFor.toR`,
  **`LogStateFor.rel_toR`** (same `Rel`).

`Compose.lean`, `Ledger.lean`, `MainStatementB` and `ChunkSpecR` are unchanged: a `StateRelR` is
what the composition takes, and `ofLogsR` gives one.
-/

namespace FlashVerify.Contract

/-- **A state split into a core and `m` side logs given as a witness**: `Logs s cl t` says which
closed blocks and open tails the state allows; one core and one allowed content fix the state. -/
structure LogSplitR (S C : Type) (m : ℕ) (E : S → S → Prop := Eq) where
  core : S → C
  Logs : S → (Fin m → List ByteArray) → (Fin m → List (F P)) → Prop
  inj : ∀ s s' cl t, core s = core s' → Logs s cl t → Logs s' cl t → E s s'

/-- **Cells with witnessed side logs represent a state**: the core cells abstract to its core, and
some content the state allows has each log's digest, closed-block count and open tail. -/
def logRelR {Cells : TypeMap} {S C : Type} {m : ℕ} {E : S → S → Prop} (abs : Cells (F P) → C)
    (view : Cells (F P) → LogView m) (sp : LogSplitR S C m E) (x : Cells (F P)) (s : S) : Prop :=
  sp.core s = abs x ∧ ∃ cl t, sp.Logs s cl t ∧ ∀ j,
    (view x).dig j = logDigest (cl j) ∧ (cl j).length = (view x).cnt j ∧ t j = (view x).tail j

/-- **One cell state, one state** (or a collision). -/
theorem logRelR_unique {Cells : TypeMap} {S C : Type} {m : ℕ} {E : S → S → Prop}
    (abs : Cells (F P) → C) (view : Cells (F P) → LogView m) (sp : LogSplitR S C m E)
    (x : Cells (F P)) (s s' : S)
    (h : logRelR abs view sp x s) (h' : logRelR abs view sp x s') : E s s' ∨ HashCollision := by
  by_cases hc : HashCollision
  · exact Or.inr hc
  · left
    obtain ⟨hcore, cl, t, hL, hv⟩ := h
    obtain ⟨hcore', cl', t', hL', hv'⟩ := h'
    have hcl : cl' = cl := funext fun j => by
      rcases logDigest_inj_or_collision ((hv' j).2.1.trans (hv j).2.1.symm)
        ((hv' j).1.symm.trans (hv j).1) with he | hcol
      · exact he
      · exact absurd hcol hc
    have ht : t' = t := funext fun j => (hv' j).2.2.trans (hv j).2.2.symm
    rw [hcl, ht] at hL'
    exact sp.inj s s' cl t (hcore.trans hcore'.symm) hL hL'

/-- The witnessed side-log state relation. -/
def StateRelR.ofLogsR (Cells : TypeMap) [ProvableType Cells] {S C : Type} {m : ℕ}
    {E : S → S → Prop} (abs : Cells (F P) → C) (view : Cells (F P) → LogView m)
    (sp : LogSplitR S C m E) : StateRelR S E where
  Cells := Cells
  Rel := logRelR abs view sp
  unique := logRelR_unique abs view sp

/-- **The functional case**: the logs the state allows are its own. -/
def LogSplit.toR {S C : Type} {m : ℕ} (sp : LogSplit S C m) : LogSplitR S C m where
  core := sp.core
  Logs s cl t := cl = sp.closed s ∧ t = sp.tail s
  inj s s' _ _ hc h h' := sp.inj s s' hc (h.1.symm.trans h'.1) (h.2.symm.trans h'.2)

theorem logRelR_toR {Cells : TypeMap} {S C : Type} {m : ℕ} (abs : Cells (F P) → C)
    (view : Cells (F P) → LogView m) (sp : LogSplit S C m) (x : Cells (F P)) (s : S) :
    logRelR abs view sp.toR x s ↔ logRel abs view sp x s := by
  unfold logRelR logRel
  constructor
  · rintro ⟨hc, _, _, ⟨rfl, rfl⟩, hv⟩
    exact ⟨hc, hv⟩
  · rintro ⟨hc, hv⟩
    exact ⟨hc, sp.closed s, sp.tail s, ⟨rfl, rfl⟩, hv⟩

namespace Ledger

/-- **`LogStateFor` with witnessed side logs.** -/
structure LogStateForR (S C : Type) (m : ℕ) (E : S → S → Prop := Eq) where
  Cells : TypeMap
  [inst : ProvableType Cells]
  abs : Cells (F P) → C
  view : Cells (F P) → LogView m
  split : LogSplitR S C m E

attribute [instance] LogStateForR.inst

/-- The `StateRelR` of a state with witnessed logs. -/
def LogStateForR.rel {S C : Type} {m : ℕ} {E : S → S → Prop} (ls : LogStateForR S C m E) :
    StateRelR S E :=
  StateRelR.ofLogsR ls.Cells ls.abs ls.view ls.split

/-- A functional logged state as a witnessed one. -/
def LogStateFor.toR {S C : Type} {m : ℕ} (ls : LogStateFor S C m) : LogStateForR S C m where
  Cells := ls.Cells
  abs := ls.abs
  view := ls.view
  split := ls.split.toR

/-- **Same relation.** -/
theorem LogStateFor.rel_toR {S C : Type} {m : ℕ} (ls : LogStateFor S C m) (x : ls.Cells (F P))
    (s : S) : ls.toR.rel.Rel x s ↔ ls.rel.Rel x s :=
  logRelR_toR ls.abs ls.view ls.split x s

end Ledger

end FlashVerify.Contract
