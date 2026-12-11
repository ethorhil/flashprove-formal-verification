import FlashVerify.Lane.Lookup.K3Duty
import FlashVerify.Contract.LaneBnd

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# DRAFT (branch `draft/laneduty`): K3-C as a `Duty` over the boundary record

`k3Duty` (`K3Duty.lean`, a `LaneDuty`) ported to `JoinB.Duty` by `Duty.ofLane`:
* the boundary frame is `bOf (frameOfR R sb Init)` (K3's concrete arm cut `cellsB`, `Keep = True`);
* K3's exit (`PosInv` of `frameOfR`, here `True`) is the duty's `Out`;
* its one made fact is the K3 → K6 handover on K3's own `Q`: `k3HandFact rec3 Pr`, made and used
  at K3's exit `Q.len`, `P t = Pr (rec3 t)` (`Pr` = `FromK3Lay6`, `rec3` = the record read from K3's
  state, both parameters as in `K3LayOwes`). Its `makes` is K3-lay's `owes` (not proved: no K3-lay
  chunk exists); `k3DutyB_ofOwes` takes it from a `K3LayOwes` of the draft's `Handover`.
The block-level carry from K3's exit to `k₆` is `Handover.factAt` with `recFixed_of_lenses`
(`LensFixes` stays a hypothesis there).
-/

namespace FlashVerify.Lane.Lookup.K3Chunk

open FlashVerify.Contract
open FlashVerify.Contract.Join
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Pilot.ChunkVmM
open Air.Flat

variable (lab : ℕ) (hlab : lab < 2 ^ 48) {m : ℕ} (hm : m < P) (shapes : Fin m → Shape)
  (plan : List (PlanE m 0)) (hok : ∀ s, (shapes s).Ok)
  (hR : ∀ s, rname (shapes s) ∉ nm :: baseNames)
  (hall : (((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (shapes s).e.name) ++
    [nm ++ ":exit"]) ++ (((List.finRange m).map fun s => rname (shapes s)).reverse ++ baseNames)).Nodup)
  (nP nO : ℕ) {N : ℕ} (cuts : Cuts (placeQ lab shapes plan) N)
  (hlenP : (placeQ lab shapes plan).len + 2 < P) (mN mD : Fin N → ℕ) (b₀ : Balance (F P))

/-- **K3's made fact** on its own `Q`: the handover predicate `Pr` of the record `rec3 t`, made and
used at K3's exit `Q.len` (frame vacuous). -/
def k3HandFact {Rc : Type} (rec3 : TS → Rc) (Pr : Rc → Prop) : JoinB.Fact (placeQ lab shapes plan) :=
  JoinB.Fact.ofRec rec3 Pr (placeQ lab shapes plan).len (placeQ lab shapes plan).len
    (fun _ _ _ hm hu _ => absurd hu (Nat.not_lt.mpr hm))

/-- K3's facts: the one handover fact. -/
def k3Facts {Rc : Type} (rec3 : TS → Rc) (Pr : Rc → Prop) : JoinB.Facts (placeQ lab shapes plan) :=
  ⟨Unit, fun _ => k3HandFact lab shapes plan rec3 Pr⟩

/-- **K3-C as a `Duty`** over the boundary record, from the real chunks (`k3Duty`). `owes`: every
K3 segment over its span ends in the handover predicate (K3-lay's obligation; a parameter). -/
def k3DutyB (Init : PubIn nP nO (F P) → TS → Prop) (hN : 0 < N) {Rc : Type} (rec3 : TS → Rc)
    (Pr : Rc → Prop)
    (owes : ∀ t t', (placeQ lab shapes plan).Segment 0 (placeQ lab shapes plan).len t t' →
      Pr (rec3 t')) :
    JoinB.Duty (JoinB.bOf (frameOfR (Q := placeQ lab shapes plan) R sb Init))
      (k3Facts lab shapes plan rec3 Pr) 0 (placeQ lab shapes plan).len :=
  JoinB.Duty.ofLane _ _ (k3Duty lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD b₀ Init hN)
    (fun _ _ => trivial) (fun _ s s' _ _ hseg _ _ _ _ => owes s s' hseg)

/-- `k3DutyB`'s chunk `i` is K3-C's real chunk ensemble. -/
theorem k3DutyB_ens (Init : PubIn nP nO (F P) → TS → Prop) (hN : 0 < N) {Rc : Type}
    (rec3 : TS → Rc) (Pr : Rc → Prop)
    (owes : ∀ t t', (placeQ lab shapes plan).Segment 0 (placeQ lab shapes plan).len t t' →
      Pr (rec3 t')) (i : Fin N) :
    (k3DutyB lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD b₀ Init hN rec3 Pr owes).ens i
      = ensAt lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD i b₀ := rfl

/-- **The handover as K3's made fact**: from the draft's `Handover` (K3's lens `ℓ3` into a block
`Q`, local state K3's `placeQ`) and K3-lay's `K3LayOwes` (no entry condition), when K3's span is its
whole local run. The fact is `FromK3Lay6 ∘ ho.rec3`. -/
def k3DutyB_ofOwes (Init : PubIn nP nO (F P) → TS → Prop) (hN : 0 < N) {Qb L6 : SeqSpec}
    {Rc : Type} (h : Handover Qb (placeQ lab shapes plan) L6 Rc) (ho : K3LayOwes h (fun _ => True))
    (hlo : h.ℓ3.lpos h.ℓ3.lo = 0) (hhi : h.ℓ3.lpos h.k₆ = (placeQ lab shapes plan).len) :
    JoinB.Duty (JoinB.bOf (frameOfR (Q := placeQ lab shapes plan) R sb Init))
      (k3Facts lab shapes plan ho.rec3 h.FromK3Lay6) 0 (placeQ lab shapes plan).len :=
  k3DutyB lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD b₀ Init hN ho.rec3
    h.FromK3Lay6 (fun t t' hseg => ho.owes t t' trivial (by rw [hlo, hhi]; exact hseg))

/-- **K3-C lifted to the block `Q`** (`Duty.lift` of `k3DutyB_ofOwes` through K3's lens `h.ℓ3`):
span `ℓ3.lo … k₆`. The arm layout is abstract (`X`: wrappers, positions, `hin`/`hout`, `keeps`);
the made facts are the handover (`honly`), proved from K3-lay's `owes` through `LensDown`. -/
def k3DutyLift (Init : PubIn nP nO (F P) → TS → Prop) (hN : 0 < N) {Qb L6 : SeqSpec}
    {Rc : Type} (h : Handover Qb (placeQ lab shapes plan) L6 Rc) (ho : K3LayOwes h (fun _ => True))
    (hlo : h.ℓ3.lpos h.ℓ3.lo = 0) (hhi : h.ℓ3.lpos h.k₆ = (placeQ lab shapes plan).len)
    (Bq : JoinB.BFrame nP nO Qb) (Fq : JoinB.Facts Qb)
    (X : JoinB.LiftData Bq Fq h.ℓ3.lo h.k₆ h.ℓ3
      (k3DutyB_ofOwes lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD b₀ Init hN h ho
        hlo hhi))
    (hdown : JoinB.LensDown h.ℓ3)
    (honly : ∀ i, h.ℓ3.lo < (Fq.fact i).made → (Fq.fact i).made ≤ h.k₆ →
      h.k₆ ≤ (Fq.fact i).used → ∃ mf fx, Fq.fact i = h.factAt mf fx) :
    JoinB.Duty Bq Fq h.ℓ3.lo h.k₆ :=
  (k3DutyB_ofOwes lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD b₀ Init hN h ho
    hlo hhi).lift X (fun i s s' _ _ hseg _ h1 h2 h3 => by
      obtain ⟨mf, fx, he⟩ := honly i h1 h2 h3
      rw [he]
      show h.FromK3Lay6 (h.recOf s')
      rw [ho.hrec]
      have hk : h.ℓ3.lo ≤ h.k₆ := Nat.le_of_lt (Nat.lt_of_lt_of_le h1 h2)
      exact ho.owes _ _ trivial (hdown _ _ s s' le_rfl hk (Nat.le_of_eq h.k3_end.symm) hseg))

/-- **K3 and K6 in one `Meets` list:** the lifted K3 duty ends at `k₆`, where any K6 duty on the
block `Q` starts (the join table, checked by `rfl`); K6 then reads the handover from `Bnd k₆`
(`Handover.posInv_of_bnd`). -/
theorem k3_k6_meets (Init : PubIn nP nO (F P) → TS → Prop) (hN : 0 < N) {Qb L6 : SeqSpec}
    {Rc : Type} (h : Handover Qb (placeQ lab shapes plan) L6 Rc) (ho : K3LayOwes h (fun _ => True))
    (hlo : h.ℓ3.lpos h.ℓ3.lo = 0) (hhi : h.ℓ3.lpos h.k₆ = (placeQ lab shapes plan).len)
    (Bq : JoinB.BFrame nP nO Qb) (Fq : JoinB.Facts Qb)
    (X : JoinB.LiftData Bq Fq h.ℓ3.lo h.k₆ h.ℓ3
      (k3DutyB_ofOwes lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD b₀ Init hN h ho
        hlo hhi))
    (hdown : JoinB.LensDown h.ℓ3)
    (honly : ∀ i, h.ℓ3.lo < (Fq.fact i).made → (Fq.fact i).made ≤ h.k₆ →
      h.k₆ ≤ (Fq.fact i).used → ∃ mf fx, Fq.fact i = h.factAt mf fx)
    {k'' : ℕ} (D6 : JoinB.Duty Bq Fq h.k₆ k'') :
    JoinB.Meets h.ℓ3.lo
      [⟨_, _, k3DutyLift lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD b₀ Init hN h ho
          hlo hhi Bq Fq X hdown honly⟩, ⟨_, _, D6⟩] k'' :=
  ⟨rfl, rfl, rfl⟩

end FlashVerify.Lane.Lookup.K3Chunk
