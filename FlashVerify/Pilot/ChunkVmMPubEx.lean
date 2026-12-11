import FlashVerify.Pilot.ChunkVmM
import FlashVerify.Pilot.ChunkVmEx

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# MS-1 check: a one-shape public-view kind as an `MKind` (`ofPubKind`)

`ChunkVmEx`'s counter with a public finish (K7's pattern): the counter's final value is the public
last output token. Built with `ChunkVmPub.Std.kind`:
* the exit's view keeps the value (`view x = (x.v, 0)`), `FinZ z y := y.v = z.v`;
* the verifier's public view `pv c = (pub.output[nO - 1], 0)`, so `hpv` gives
  `Finish pub y := y.v = pub.output[nO - 1]`.
`mkind := ofPubKind pubKind`: the same verifier (`mkind_verifier`, `rfl`) and chain
(`mkind_chain`), and `MKind.soundness` gives `ChunkSpecR … Finish` (`mkind_soundness`).
-/

namespace FlashVerify.Pilot.ChunkVmMPubEx

open FlashVerify.Contract
open FlashVerify.Pilot.ChunkVmM
open FlashVerify.Pilot.ChunkVmEx (Cnt size_cnt hL gChans entryHint hsb sb)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable (n nP nO : ℕ) (hnO : 0 < nO)

/-- The public last output token. -/
def lastOut {T : Type} (pub : PubIn nP nO T) : T := pub.output[nO - 1]'(Nat.sub_lt hnO Nat.one_pos)

/-- **The finish**: the counter's final value is the public last output token. -/
def Finish (pub : PubIn nP nO (F P)) (y : Cnt (F P)) : Prop := y.v = lastOut nP nO hnO pub

/-- The exit's view of the last cut cells: the value; the passive cell zero. -/
def view (x : Var Cnt (F P)) : Var Cnt (F P) := ⟨x.v, 0⟩

def viewV (x : Cnt (F P)) : Cnt (F P) := ⟨x.v, 0⟩

theorem hview (env : Environment (F P)) (x : Var Cnt (F P)) :
    eval env (view x) = viewV (eval env x) := by
  simp only [view, viewV, circuit_norm, explicit_provable_type]

/-- The end message's cells against the end cut cells: the same value. -/
def FinZ (z y : Cnt (F P)) : Prop := y.v = z.v

/-- The verifier's public view: `(pub.output[nO - 1], 0)`. -/
def pv (c : Var (ChunkPub nP nO) (F P)) : Var Cnt (F P) := ⟨lastOut nP nO hnO c.pub, 0⟩

theorem eval_lastOut (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) :
    lastOut nP nO hnO (eval env c).pub = Expression.eval env (lastOut nP nO hnO c.pub) := by
  simp only [lastOut, circuit_norm, explicit_provable_type]

theorem eval_pv (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) :
    eval env (pv nP nO hnO c) = (⟨lastOut nP nO hnO (eval env c).pub, 0⟩ : Cnt (F P)) := by
  rw [eval_lastOut]
  simp only [pv, circuit_norm, explicit_provable_type]

theorem hpv (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) (y : Cnt (F P))
    (h : FinZ (eval env (pv nP nO hnO c)) y) :
    Finish nP nO hnO (eval env c : ChunkPub nP nO (F P)).pub y := by
  unfold FinZ at h
  rw [eval_pv] at h
  exact h

/-- **The public counter** as a one-shape `ChunkVmPub.Kind`. -/
def pubKind (hn : n + 2 < P) :
    ChunkVmPub.Kind nP nO (ChunkVmEx.R n) (ChunkVmEx.cuts n) sb (fun _ _ => True)
      (Finish nP nO hnO) 0 Cnt (ChunkVmEx.R n).Rel FinZ 1 n "cntpub" :=
  ChunkVmPub.Std.kind (ChunkVmEx.R n) (CutDigest.blake2b Cnt (by rw [size_cnt]) hL) view viewV
    (ChunkVmEx.cuts n) sb (fun _ _ => True) (Finish nP nO hnO) FinZ 0 hview hsb rfl
    (fun _ _ x => ⟨x.v.val, trivial, rfl⟩) (fun _ _ => rfl) (pv nP nO hnO) (hpv nP nO hnO)
    1 n "cntpub" hn (by simp [ChunkVmEx.cuts]) ChunkVmEx.step (fun _ _ => trivial)
    (ChunkVmEx.stepOK n)
    (by
      intro ch hch
      simp only [ChunkVmEx.step, ChunkVmEx.stepElaborated, circuit_norm] at hch
      try dsimp only [FormalCircuitBase.channelsWithGuarantees] at hch
      try unfold ElaboratedCircuit.channelsWithGuarantees at hch
      try dsimp only at hch
      simp [circuit_norm] at hch)
    (fun ch hch => by
      rcases List.mem_append.mp hch with h | h
      · rcases gChans h with rfl | rfl | rfl <;>
          simp [bytes, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel]
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (fun _ => ()) entryHint ⟨0, 0, ⟨0, 0⟩, ()⟩ ⟨0, ⟨0, 0⟩⟩ ⟨0, ⟨0, 0⟩, ()⟩

/-- **The public counter as a multi-shape kind** (`m = 1`, `q = 0`). -/
def mkind (hn : n + 2 < P) :
    MKind nP nO (ChunkVmEx.R n) (ChunkVmEx.cuts n) sb (fun _ _ => True) (Finish nP nO hnO) 0 Cnt
      (ChunkVmEx.R n).Rel (linP (ChunkVmEx.cuts n) 0 1) n "cntpub" 1 0 :=
  ofPubKind (pubKind n nP nO hnO hn)

/-- The embedding keeps `ChunkVmPub`'s verifier. -/
theorem mkind_verifier (hn : n + 2 < P) :
    (mkind n nP nO hnO hn).vm.verifier = (pubKind n nP nO hnO hn).vm.verifier :=
  ofPubKind_verifier _

/-- The embedding's chain is `ChunkVmPub`'s chain. -/
theorem mkind_chain (hn : n + 2 < P) :
    chainOf (mkind n nP nO hnO hn).ends.G "cntpub" =
      ChunkVmPub.chain nP nO (ChunkVmEx.R n) (ChunkVmEx.cuts n) sb (fun _ _ => True) FinZ 0
        (ChunkVmEx.R n).Rel 1 n "cntpub" :=
  ofPubKind_chain _

/-- **Soundness through the embedding**: any sound VM ensemble with `ChunkVmPub`'s verifier gives
`ChunkSpecR … Finish`: the counter reaches the public last output token, or a hash collides. -/
theorem mkind_soundness (hn : n + 2 < P) {balance : Balance (F P)}
    (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (pubKind n nP nO hnO hn).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (ChunkVmEx.R n) (ChunkVmEx.cuts n) sb (fun _ _ => True) (Finish nP nO hnO) 0) :=
  (mkind n nP nO hnO hn).soundness ens (hv.trans (mkind_verifier n nP nO hnO hn).symm) hA

end FlashVerify.Pilot.ChunkVmMPubEx
