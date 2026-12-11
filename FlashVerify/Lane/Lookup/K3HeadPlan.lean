import FlashVerify.Lane.Lookup.K3SeatTie
import Johnson.IMR.SeatOpen
import Johnson.IMR.PureJoin
import Johnson.Desc.ProofFile.Lot.K2
import Johnson.Top.H0.Tw.K2C.HeadLedger

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3 at the head's calls: the ledger's slot count and first slot (class (c), in scope)

Link 24's head-calls K3 place (flat 340) is `p3` with `placeAt X 24 false = some p3`. Its ledger is
laid by upstream `headOpenQ HP` (`Top/H0/Tw/K2C/Head.lean:104-137`) as
`emptySlots (weightsAtZero ..) HP.hp.ns`, with `next = 0` (`HeadLedger.headOpenQ_laid`). The `HP` the
program hands at 339 is `P1K2.pureLetters Bs.G₀ 24` (`K11Live.live_at_339`, `Lot/K2.lean:50`,
`pureAt`), whose `hp` is `G₀.W.H`; and `G₀.W` is the public record `X` (`IM.ground_publicK`).

* `calls_first_in_scope`: `p3.first = 0` (what `K3LayEntry.first : F.next = p3.first` needs).
* `calls_ns_in_scope`: `p3.ns = X.H.ns`.
* `pureLetters_hp`: `pureLetters G l = some HP → HP.hp = G.W.H`.
* `head_ns_in_scope`: `p3.ns = HP.hp.ns` at the program's `HP` (what `Entry3.left : LeftQ p3.ns F`
  needs of `headOpenQ_laid`'s `F.ns = HP.hp.ns`); `head_ns_open` the same from `IM.Open`.
* `open_first`, `open_ns`: the ledger laid by `headOpenQ HP` has `F.next = p3.first`, `F.ns = p3.ns`.
-/

namespace FlashVerify.Lane.Lookup.K3HeadPlan

open VerifiableInference.Desc.Kinds
open VerifiableInference.Desc.First.K2 (HeadPar headOpenQ)

section
variable {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
  {X : OnBytes.Model.Verify.Public} {p3 : VerifiableInference.Desc.First.Look.P}

/-- **`p3.first = 0`**: the head-calls K3 place's first scalar is slot 0 of the link. -/
theorem calls_first_in_scope (hZ : VerifierAndGoals.InScope Z = true)
    (h : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3) : p3.first = 0 := by
  obtain ⟨p, e, -, f, -⟩ := Head.Law.InScope.calls_place hZ h
  rw [hp] at e
  obtain rfl := Option.some.inj e
  exact f

/-- The head-calls K3 place's slot count is the head plan's `X.H.ns`. -/
theorem calls_ns_in_scope (hZ : VerifierAndGoals.InScope Z = true)
    (h : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3) : p3.ns = X.H.ns := by
  obtain ⟨p, e, -, -, n⟩ := Head.Law.InScope.calls_place hZ h
  rw [hp] at e
  obtain rfl := Option.some.inj e
  exact n

end

/-- The program's head letters: their plan is the ground's record's head plan. -/
theorem pureLetters_hp {G : ProofFile.Ground} {l : Nat} {HP : HeadPar}
    (h : P1K2.pureLetters G l = some HP) : HP.hp = G.W.H ∧ HP.l = l := by
  unfold P1K2.pureLetters at h
  obtain ⟨Y, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, rfl⟩

/-- **`p3.ns = HP.hp.ns`** at the head letters the program hands to `headOpenQ` at 339. -/
theorem head_ns_in_scope {P : VerifierAndGoals.PublicFiles} {lay : ByteArray}
    {X : OnBytes.Model.Verify.Public} {p3 : VerifiableInference.Desc.First.Look.P}
    {Zp : ProofFile.Pub} {G₀ : ProofFile.Ground} {HP : HeadPar}
    (hS : VerifierAndGoals.InScope P = true)
    (h : OnBytes.Model.Verify.publicOf P.pol P.KL (some lay) = .ok X)
    (hZ : ProofFile.pubPlain OnBytes.secondHashFunction P.pol lay P.KL = .ok Zp)
    (hG : ProofFile.blankBy ProofFile.pureRoad.links Zp = some G₀)
    (hL : P1K2.pureLetters G₀ 24 = some HP)
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3) :
    p3.ns = HP.hp.ns := by
  have eW : G₀.W = X := Except.ok.inj ((IM.ground_publicK hZ hG).symm.trans h)
  rw [(pureLetters_hp hL).1, eW]
  exact calls_ns_in_scope hS h hp

/-- `head_ns_in_scope` and `calls_first_in_scope` from the opened description (`IM.Open`), at its
ground `Bs.G₀`. -/
theorem head_ns_open {P : VerifierAndGoals.PublicFiles} {lay : ByteArray}
    {F : VerifiableInference.Desc.FileDescription ProofFile.Inst} {Zp : ProofFile.Pub}
    {Bs : ProofFile.PureBase} {base : List (VerifiableInference.Desc.Block VerifiableInference.Desc.First.S ProofFile.Cl)}
    {c : VerifiableInference.Desc.Chain VerifiableInference.Desc.First.S ProofFile.Cl}
    {A : ProofFile.SharedSeat} {B : ProofFile.SecondSeat}
    {X : OnBytes.Model.Verify.Public} {p3 : VerifiableInference.Desc.First.Look.P} {HP : HeadPar}
    (hS : VerifierAndGoals.InScope P = true)
    (O : IM.Open OnBytes.secondHashFunction P.pol lay P.KL F Zp Bs base c A B)
    (h : OnBytes.Model.Verify.publicOf P.pol P.KL (some lay) = .ok X)
    (hL : P1K2.pureLetters Bs.G₀ 24 = some HP)
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3) :
    p3.ns = HP.hp.ns ∧ p3.first = 0 := by
  have hG : ProofFile.blankBy ProofFile.pureRoad.links Zp = some Bs.G₀ := (IM.base_made O.made).2.2.1
  exact ⟨head_ns_in_scope hS h O.pub hG hL hp, calls_first_in_scope hS h hp⟩

/-- The ledger `headOpenQ HP` lays starts at `p3`'s first slot, once `p3.first = 0`. -/
theorem open_first {HP : HeadPar} {s s' : VerifiableInference.Desc.First.S}
    {p3 : VerifiableInference.Desc.First.Look.P} (h : headOpenQ HP s = .ok s') (h0 : p3.first = 0) :
    ∀ F, s'.fork? = some F → F.next = p3.first := by
  intro F hF
  obtain ⟨F', e, -, -, -, -, -, n⟩ := VerifiableInference.Desc.First.K2.headOpenQ_laid h
  rw [hF] at e
  obtain rfl := Option.some.inj e
  rw [n, h0]

/-- The ledger `headOpenQ HP` lays has `p3`'s slot count, once `p3.ns = HP.hp.ns`. -/
theorem open_ns {HP : HeadPar} {s s' : VerifiableInference.Desc.First.S}
    {p3 : VerifiableInference.Desc.First.Look.P} (h : headOpenQ HP s = .ok s')
    (hn : p3.ns = HP.hp.ns) : ∀ F, s'.fork? = some F → F.ns = p3.ns := by
  intro F hF
  obtain ⟨F', e, n, -⟩ := VerifiableInference.Desc.First.K2.headOpenQ_laid h
  rw [hF] at e
  obtain rfl := Option.some.inj e
  rw [n, hn]

end FlashVerify.Lane.Lookup.K3HeadPlan

