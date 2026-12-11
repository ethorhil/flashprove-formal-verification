import FlashVerify.Contract.LaneBnd

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `mainB`, the proved part: the collision exit and the exported family

Step 4.6. **This file carries no `sorry` and IS
imported** — by `FlashVerify/Axioms/Contract.lean`, which audits its three declarations. The
`sorry` leaves of the end-to-end claim live in `FlashVerify/Contract/MainB.lean`, which is never
imported by anything.

## The spine

`docs/contract.md` section 19 is **FROZEN** and names the join interface:
`FlashVerify/Contract/LaneBnd.lean`, namespace `FlashVerify.Contract.JoinB`, with
`mainStatementB_ofList` among the frozen names. It lists `Join.LaneDuty`, `Join.mainB_of_duties`
and `BlockCut`/`ExitCut` as **superseded** — "don't build new work on them". So the end-to-end
spine is `JoinB.mainStatementB_ofList` (`LaneBnd.lean:469`) and `theChunks` is
`JoinB.flatEns fe l`.

⚠️ **The "Not frozen" lines in the headers of `LaneBnd.lean` and `LaneDuty.lean` (line 9 of
each) are STALE — section 19 is frozen and supersedes them.** This is recorded here because
reading those headers instead of section 19 is exactly how the first version of this work chose
the wrong spine (`Ledger.mainB_of_ledgerR`).
A file header is not the contract.

## Why the collision wrapper existed (since deleted), and why it was not a workaround

Section 19.1's own table states the frozen shape of the arm lemma as

> `harm : Init pub s₀ → Bnd Q.len pub d s → Q.Runs s₀ s → SoundSpec pub ∨ Blake2bCollision`
> (arm ties' lemma; fix 1)

— **with the collision exit.** Section 19.2 records that fix as "applied in place".
~~In `LaneBnd.lean` it was not applied at first: `LaneBnd.lean:471-472` still ended in
`SoundSpec nP nO pub`, with no disjunct. So `LaneBnd.lean` and the frozen contract disagreed.~~
**STRUCK:** the fix is now in `LaneBnd.lean`; `LaneBnd.lean:471-472` now ends in
`SoundSpec nP nO pub ∨ Blake2bCollision`, which is exactly `ArmLemmaOr B Fs`.

~~`mainStatementB_ofList_or` below closes that gap **without touching a frozen signature**: it takes
the arm lemma in the shape section 19 froze and discharges `LaneBnd.lean`'s narrower one classically. It is
therefore a restoration of the frozen interface, not a workaround for it, and it costs only
`Classical.choice` (`by_cases` on a `Prop`), which is on the project's standard list.~~ **STRUCK: the
wrapper is DELETED.** Use `JoinB.mainStatementB_ofList` with `harm : ArmLemmaOr B Fs` directly.

~~This also means the wrapper becomes redundant the day `LaneBnd.lean` receives the fix, and should be deleted then
rather than left as a second route.~~ **STRUCK: the fix is in `LaneBnd.lean`, so
`mainStatementB_ofList_or` became an alias of `JoinB.mainStatementB_ofList`, with no case split,
kept only while callers remained (`Axioms/Contract.lean`'s audit line, `Contract/MainB.lean` and
`Contract/MainBProbeK3.lean`).** **DONE: the alias and its audit line are deleted; `MainB.lean`
and `MainBProbeK3.lean` call `JoinB.mainStatementB_ofList`.**
**State the layer:** at the contract layer the disjunctive `harm` is the
obligation arm-ties owes, because the arm ties prove their goal under `¬ Blake2bCollision`; the
`LaneBnd` layer now states the same shape.
-/

namespace FlashVerify.Contract.MainBCore

open FlashVerify.Contract
open FlashVerify.Contract.JoinB
open Air.Flat

variable {nP nO : ℕ} {Q : SeqSpec} {B : BFrame nP nO Q} {Fs : Facts Q}

/-- **The arm lemma in the shape section 19 froze**: the collision exit is on the right, because
the arm ties discharge their goal only under `¬ Blake2bCollision`.
~~`JoinB.mainStatementB_ofList` took the narrower form without the disjunct;
`mainStatementB_ofList_or` bridges the two.~~ (STRUCK: `JoinB.mainStatementB_ofList`'s `harm` is now exactly this
`Prop`, and the bridge is deleted.) It stays as the name of section 19's arm-lemma obligation, the `arm_lemma`
leaf of `MainB.lean`. -/
def ArmLemmaOr (B : BFrame nP nO Q) (Fs : Facts Q) : Prop :=
  ∀ pub s₀ d s, B.Init pub s₀ → Bnd B Fs Q.len pub d s → Q.Runs s₀ s →
    SoundSpec nP nO pub ∨ Blake2bCollision

/-- **The exported chunk family.** `theChunks` of `Statement.lean:217`, at the frozen spine: the
front chunk followed by the duties' chunks, in the order of the join table. Symbolic — the length
is `1 + Σ Mᵢ` and must never be evaluated (70–400 chunks; `docs/step4-7-design.md:95`). -/
def theChunks {k₀ : ℕ} (fe : FrontE B Fs k₀) (l : List (DutyAt B Fs)) :
    Fin (flatL fe l).length → Ensemble (F P) (ChunkPub nP nO) :=
  flatEns fe l

/-- **The family is non-empty**, by construction rather than by assumption: `flatL` is
`fe.ens :: _`, so the front chunk is always there.

This is one of two obligations that the Ledger spine had to assume and this spine does not. Under
`Ledger.mainB_of_ledgerR` the family was a bare parameter `ens : Fin N → Ensemble`, so both
`0 < N` and "every chunk is owned by some lane" were `sorry` leaves that no part was to prove. Here the family
is *built* from the front and the duties, so both hold definitionally and neither is a leaf. -/
theorem family_nonempty {k₀ : ℕ} (fe : FrontE B Fs k₀) (l : List (DutyAt B Fs)) :
    0 < (flatL fe l).length := by
  simp [flatL]

end FlashVerify.Contract.MainBCore
