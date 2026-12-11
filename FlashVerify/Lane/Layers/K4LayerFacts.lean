import FlashVerify.Lane.Layers.K4LayerEnsemble
import FlashVerify.Lane.Layers.K4ClaimFacts
import FlashVerify.Lane.Layers.K4HearIff

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K4-C (whole layer step): chunk accepts ⇒ K4's decide, claims and after hold

* **`decide_of_chunk`**: the chunk's `ChunkSpecR` (what `ensemble_soundness` gives at every
  balance check) at the stored block (`p.g = 0`, the stored numbers `Stored`), with premises of
  class (a)/(b)/(c) only (`K4HearIff`: the plan's test `PlanB`, K3's `FromK3Look`/`FromK3Merged`,
  the ledger's room, the seat, the request's tokens): the chain value behind `digIn` is carried
  through the 170 rounds to one behind `digOut`, the rounds' views `vs` are those of the messages
  that carry the chain, and K4's `decide` at `blockAtC p` says yes on them, laying
  `laidS S a o G` with HEAR's own output `o` (`HearRuns`: its seven sumchecks) — or a collision.
* `part_laid`: what the laid state's part is.
* `front_fact_laid`, `back_fact_laid`: the claim sites "front"/"back" at the laid state, as CL-1
  facts (`K4ClaimFacts.k4_front_fact`/`k4_back_fact`). The claims' items on the ledger
  (`decClaims m.k m.items = …`) are the hypothesis that stands for the B→C crossing (Batch's
  skeleton plus value-blob extension): the chunk does not compute the claim forms.
* `after_fact_laid`: the after site "free-slot" (`k4_after_fact`), from `freeSlotOk`.
-/

namespace FlashVerify.Lane.Layers.K4L

open FlashVerify.Contract
open OnBytes (E)
open OnBytes.Model (Fork Aff)
open OnBytes.Desc.First.K4 (Rd rounds Par blockAtC part? setPart frontOf claimOf formsBack freeSlotOk)
open FlashVerify.Lane.Layers.K4 (laidS HearRuns k4_front_fact k4_back_fact k4_after_fact)
open FlashVerify.Lane.Batch (ClaimAppend AfterFact decClaims)

/-- At the stored numbers the "coin-zero" round is position 49. -/
theorem kc_stored (p : Par) (hg : p.g = 0) (hst : Stored (numsOf p.P p.hp)) : 49 = kcOf p.P p.g := by
  rw [hg, kcOf_zero]
  have h1 : p.P.rd.muV = 26 := hst.muV
  have h2 : p.P.y.h.lt = 10 := hst.lt
  omega

/-- **Chunk accepts ⇒ K4's decision says yes** (at the stored block). Every premise has a class
(STANDING SOUNDNESS RULE): (a) `hc`, this chunk's checks (`ensemble_soundness`); (b) `hx` (the entry
digest is the previous chunk's exit), the seat `hw`/`ha`/`hfo`, the carried ledger's room `hR`, K3's
guarantees `hK : FromK3Look` and `hM : FromK3Merged`, the request's tokens `hTk`; (c) the stored
block `hg`, `hst` and the plan's test `hP : PlanB`. No `HearPub`, no merged-point premise on
values held nowhere: the merged point is K3-C's guarantee `FromK3Merged`. -/
theorem decide_of_chunk {nP nO : ℕ} (p : Par) (hg : p.g = 0) (hst : Stored (numsOf p.P p.hp))
    {lab r0 : ℕ} (c : ChunkPub nP nO (F P))
    (hc : ChunkSpecR RL (cutsL lab r0 (rounds p.P p.hp p.g)) sbL (fun _ _ => True) (fun _ _ => True)
      0 c)
    (x : LC (F P)) (hx : digestOf c.digIn = stateHash (sbL.enc x))
    (S : VerifiableInference.Desc.First.S) (cols : List (List (ℕ × List UInt64)))
    {a : VerifiableInference.Desc.First.LayOwn} {fo : OnBytes.Model.Forest.Heard} {k : ℕ}
    (hw : S.noneWaits = true) (ha : S.here = .lay a) (hfo : a.fo = some fo)
    (hP : FlashVerify.Lane.Layers.K4.PlanB p.P p.hp p.g = true)
    (hR : D6.Ret.Room a.F (OnBytes.Desc.First.K4.Rt.k4Takes p.P p.hp p.g + k))
    (hK : FlashVerify.Lane.Layers.K4.FromK3Look p.P fo a.F)
    (hM : FlashVerify.Lane.Layers.K4.FromK3Merged p.P fo)
    (hTk : OnBytes.Desc.First.K4.RtPub.tokensFit { p.P with tokv := S.tokv } p.g = true) :
    (∃ (x' : LC (F P)) (W : ℕ → List UInt64 × ℕ) (vs : List Fmt.RoundView) (o : OnBytes.Model.Layer.Own)
        (G : Fork), digestOf c.digOut = stateHash (sbL.enc x') ∧
      vrun lab r0 49 (rounds p.P p.hp p.g) W 0 (rounds p.P p.hp p.g).length (rhoOf x) =
        some (rhoOf x', vs) ∧
      (blockAtC p).decide S vs cols = .ok (laidS S a o G) ∧
      HearRuns { p.P with tokv := S.tokv } p.hp p.g o ∧ D6.Ret.Room G k) ∨ HashCollision := by
  rcases hc.2 x (rhoOf x) hx rfl with ⟨x', s', hdo, hrel, ⟨W, hW⟩, -⟩ | hcol
  · change s' = rhoOf x' at hrel
    subst hrel
    simp only [cutsL, Fin.val_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.sub_zero] at hW
    obtain ⟨vs, o, G, hv, hd, hr, hRm⟩ := decide_of_run p S cols (kc_stored p hg hst) W hW hw ha
      hfo hP hR hK hM hTk
    exact Or.inl ⟨x', W, vs, o, G, hdo, hv, hd, hr, hRm⟩
  · exact Or.inr hcol

/-- The laid state's part. -/
theorem part_laid (S : VerifiableInference.Desc.First.S) (a : VerifiableInference.Desc.First.LayOwn)
    (o : OnBytes.Model.Layer.Own) (G : Fork) :
    part? (laidS S a o G) = some ({ a with F := G, own := some o }, none, S.tokv) := by
  simp [part?, laidS, VerifiableInference.Desc.First.S.noneWaits]
  first
    | rfl
    | simp [VerifiableInference.Desc.First.S.tokv]

variable {each : ℕ × String → List VerifiableInference.Desc.Claim → VerifiableInference.Desc.First.S →
    Except String Unit} {bs : List (VerifiableInference.Desc.Block VerifiableInference.Desc.First.S
    VerifiableInference.Desc.Claim)} {order : List (ℕ × String)}

/-- **Claim site "front" at the laid state** (CL-1 `ClaimAppend.Fact`); `hd` is the B→C hypothesis:
the message's items decode to the claims. -/
theorem front_fact_laid {p : Par} {i : ℕ} {m : ClaimAppend} {S : VerifiableInference.Desc.First.S}
    {a : VerifiableInference.Desc.First.LayOwn} {o : OnBytes.Model.Layer.Own} {G F : Fork}
    {fs : Array Aff} (hb : bs[i]? = some (blockAtC p)) (ho : order[m.run]? = some (i, "front"))
    (hf : frontOf p o G = some (fs, F))
    (he : each (i, "front") (fs.toList.map claimOf)
      (setPart (laidS S a o G) ({ { a with F := G, own := some o } with F := F }, none, S.tokv)) = .ok ())
    (hd : decClaims m.k m.items = some (fs.toList.map claimOf, [])) :
    m.Fact each bs order (laidS S a o G) (fs.toList.map claimOf)
      (setPart (laidS S a o G) ({ { a with F := G, own := some o } with F := F }, none, S.tokv)) :=
  k4_front_fact hb ho (part_laid S a o G) rfl hf he hd

/-- **Claim site "back" at the laid state.** -/
theorem back_fact_laid {p : Par} {i : ℕ} {m : ClaimAppend} {S : VerifiableInference.Desc.First.S}
    {a : VerifiableInference.Desc.First.LayOwn} {o : OnBytes.Model.Layer.Own} {G F : Fork}
    {fs : Array Aff} (hb : bs[i]? = some (blockAtC p)) (ho : order[m.run]? = some (i, "back"))
    (hf : formsBack o G = some (fs, F))
    (he : each (i, "back") (fs.toList.map claimOf)
      (setPart (laidS S a o G) ({ { a with F := G, own := some o } with F := F }, none, S.tokv)) = .ok ())
    (hd : decClaims m.k m.items = some (fs.toList.map claimOf, [])) :
    m.Fact each bs order (laidS S a o G) (fs.toList.map claimOf)
      (setPart (laidS S a o G) ({ { a with F := G, own := some o } with F := F }, none, S.tokv)) :=
  k4_back_fact hb ho (part_laid S a o G) rfl hf he hd

/-- **After site "free-slot" at the laid state** (CL-1 `AfterFact`). -/
theorem after_fact_laid {p : Par} {i k : ℕ} {S : VerifiableInference.Desc.First.S}
    {a : VerifiableInference.Desc.First.LayOwn} {o : OnBytes.Model.Layer.Own} {G : Fork}
    (hb : bs[i]? = some (blockAtC p)) (ho : order[k]? = some (i, "free-slot"))
    (hf : freeSlotOk p.hp.used o.wo.sFv G = true) :
    AfterFact bs order k (laidS S a o G)
      (setPart (laidS S a o G) ({ a with F := G, own := some o }, none, S.tokv)) :=
  k4_after_fact hb ho (part_laid S a o G) rfl hf

end FlashVerify.Lane.Layers.K4L
