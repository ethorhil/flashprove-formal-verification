import Johnson.Top.H0.K2Ties.WrittenAt
import Johnson.Top.H0.Tw.K2C.PossWritten
import Johnson.Desc.First.RowsAtPlan

/-!
# SW-0b: the sizes of the last switch's fragment at the pinned stored files

PLAN decision 2 (a fixed layout for the pinned full-size files). The fragment of SW-0
(`SwitchState.frag N n s`) has as many items as the plan's numbers say: the class `carried` and the
class `position` of group `N.groupAt n` (`Numbers.places`, i.e. `rowsAt`), the moment-0 tenants
(`N.sent n 0`) and one list of positions. Here these counts are Lean constants, each a term of
upstream's own definitions at the stored values, evaluated by `decide`:

* `nSeg` = `P5J.At.links.length` = 25 (upstream `LinkJoin.links_25`);
* `nPos` = `K2Caller.posW nSeg` = 219: the positions the last switch draws (upstream
  `possAt_links`: `possAt cF.blocksInOrder 25 = posW`, in scope where the value is laid);
* `nCarried` = `carriedRows P5T.N0Full nSeg` (the carried claim and one row a kept copy);
* `nPosRows` = `positionRows proofSizedFull.request nPos nSeg` (per draw one main row, one row a main
  row of each kept member, two mask rows);
* `sent0W` = `P5T.N0Full.sent nSeg 0` (the moment-0 tenants), `nSample0` its length.

`stored_numbers` ties them to the live numbers `P5J.At.N Zp cF` that the table of joints reads:
under upstream's `AtWritten` (the closed constant's parameters are the written values) and `LaidAt`
in scope, group `nSeg`'s classes lie at exactly these places and the moment-0 tenants are `sent0W`.
-/

namespace FlashVerify.Lane.Enc.SwitchSizes
open VerifiableInference.Desc.First
open VerifiableInference.PlanWritten (proofSizedFull)

/-- The number of segments (the last switch's group has this number). -/
def nSeg : ℕ := P5J.At.links.length

theorem nSeg_eq : nSeg = 25 := VerifiableInference.Desc.LinkJoin.links_25

/-- The positions that the last switch draws. -/
def nPos : ℕ := K2Caller.posW nSeg

theorem nPos_eq : nPos = 219 := by rw [nPos, nSeg_eq]; rfl

/-- The kept tenants of the group in front of the last switch's. -/
def keptW : List (ℕ × ℕ) := P5T.N0Full.keptOf (nSeg - 1)

/-- The rows of the class `carried` (the carried claim, one row a kept copy). -/
def nCarried : ℕ := carriedRows P5T.N0Full nSeg

/-- The rows of the class `position` (the generator rows the last switch lays). -/
def nPosRows : ℕ := positionRows proofSizedFull.request nPos nSeg

/-- The moment-0 tenants of the last switch's group. -/
def sent0W : List (ℕ × ℕ) := P5T.N0Full.sent nSeg 0

/-- Their number. -/
def nSample0 : ℕ := sent0W.length

/-! ### The values, by evaluation in Lean's kernel -/

set_option maxRecDepth 100000 in
theorem keptW_eq : keptW = [] := by rw [keptW, nSeg_eq]; decide +kernel

theorem nCarried_eq : nCarried = 1 := by
  rw [nCarried, carriedRows, nSeg_eq]
  have h : P5T.N0Full.keptOf (25 - 1) = [] := by rw [← nSeg_eq]; exact keptW_eq
  rw [h]; rfl

set_option maxRecDepth 100000 in
theorem nPosRows_eq : nPosRows = 657 := by
  rw [nPosRows, nPos_eq, nSeg_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem sent0W_eq : sent0W = [(76, 0)] := by rw [sent0W, nSeg_eq]; decide +kernel

theorem nSample0_eq : nSample0 = 1 := by rw [nSample0, sent0W_eq]; rfl

/-! ### The tie to the live numbers at the stored files -/

/-- **At the stored files the live numbers place the last switch's classes at these constants.**
Under upstream's `AtWritten` (the closed constant's parameters, seats and numbers are the written
values) and `LaidAt` in scope (whence `possAt_links`: the switches draw `posW` positions). -/
theorem stored_numbers {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
    {r : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : VerifiableInference.Desc.Chain P5J.TS ProofFile.Cl}
    (hW : VerifierAndGoals.InScope Z = true)
    (L : P5J.LaidAt OnBytes.secondHashFunction Z.pol Z.lay Z.KL D r Zp Np cF)
    (A : K2Ties.AtWritten Zp cF) :
    (P5J.At.N Zp cF).groupAt nSeg = nSeg ∧
      (P5J.At.N Zp cF).rowsAt nSeg .carried = (0, nCarried) ∧
      (P5J.At.N Zp cF).rowsAt nSeg .position = (nCarried, nPosRows) ∧
      (P5J.At.N Zp cF).sent nSeg 0 = sent0W := by
  have hp : possAt cF.blocksInOrder P5J.At.links.length = K2Caller.posW :=
    K2Caller.possAt_links hW L
  refine ⟨by rw [A.groupAt]; rfl, ?_, ?_, by rw [A.sent]; rfl⟩
  · show rowsAtPlan (P5J.At.shape Zp) (possAt cF.blocksInOrder P5J.At.links.length)
      (P5T.numbersOf (P5J.At.pseats Zp)) P5J.At.links.length nSeg .carried = _
    rw [A.pseats]; rfl
  · show rowsAtPlan (P5J.At.shape Zp) (possAt cF.blocksInOrder P5J.At.links.length)
      (P5T.numbersOf (P5J.At.pseats Zp)) P5J.At.links.length nSeg .position = _
    rw [A.pseats, A.shape, hp]
    show (carriedRows P5T.N0Full nSeg,
      if nSeg == 0 then 0 else positionRows proofSizedFull.request (K2Caller.posW nSeg) nSeg) = _
    rw [show (nSeg == 0) = false by rw [nSeg_eq]; rfl]
    rfl

end FlashVerify.Lane.Enc.SwitchSizes
