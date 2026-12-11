import FlashVerify.Lane.Lookup.K3Chunk
import FlashVerify.Contract.LaneDutyK3

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# DRAFT (branch `draft/laneduty`): K3-C as a `LaneDuty`

* **Open question 5 (settled).** `K3Chunk.ens` is a `SoundVmEnsemble … balance`: the balance check
  is a type index, used only by the soundness proofs. Its `.ensemble` (the tables, the channels,
  the verifier) does not depend on it: `ens_ensemble_balance_free`. It is **not** `rfl`:
  `addRs` recurses over `List.finRange m` with `m` abstract, so the proof is an induction over the
  shape list (`addRs_ensemble`); the base `e0` and the outer `addVm` are `rfl` / congruence.
  `LaneDuty` stays as it is (`ens` balance-free, `fwd` at every balance, as `MainStatementB`
  needs one family for all balances); the adapter is `soundness_of_balance_free`.
* **`k3Duty`**: the real K3-C chunks (`K3Chunk.ens`, chunk `i` covering `cuts.pos i … cuts.pos (i+1)`)
  as a `LaneDuty` over `frameOfR K3Chunk.R K3Chunk.sb Init`, one span `0 … Q.len` of `placeQ`, via
  `laneOfChunks`. Hypotheses: K3's own (`hlab hm hok hR hall`), `0 < N`, and `Q.len + 2 < P`
  (K3's per-chunk `hpos`). The hint widths `mN mD` are free per chunk.
-/

namespace FlashVerify.Lane.Lookup.K3Chunk

open FlashVerify.Contract
open FlashVerify.Contract.Join
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Pilot.ChunkVmM
open Air.Flat

/-! ## 1. The ensemble does not depend on the balance check -/

section Free

variable {nP nO : ℕ}

theorem addR_ensemble (lab : ℕ) (hlab : lab < 2 ^ 48) {b₁ b₂ : Balance (F P)}
    (e₁ : SoundEnsemble (F P) (ChunkPub nP nO) b₁) (e₂ : SoundEnsemble (F P) (ChunkPub nP nO) b₂)
    (h : e₁.ensemble = e₂.ensemble) (hc₁ : Chips e₁) (hc₂ : Chips e₂) (sh : Shape) (hok : sh.Ok)
    (hf₁ : rname sh ∉ e₁.channels.map (·.name)) (hn₁ : rname sh ∉ e₁.tables.map (·.circuit.name))
    (hf₂ : rname sh ∉ e₂.channels.map (·.name)) (hn₂ : rname sh ∉ e₂.tables.map (·.circuit.name)) :
    (addR lab hlab e₁ hc₁ sh hok hf₁ hn₁).ensemble = (addR lab hlab e₂ hc₂ sh hok hf₂ hn₂).ensemble := by
  cases e₁; cases e₂
  dsimp only at h
  subst h
  rfl

theorem addRs_ensemble (lab : ℕ) (hlab : lab < 2 ^ 48) {m : ℕ} (shapes : Fin m → Shape)
    (hok : ∀ s, (shapes s).Ok) {b₁ b₂ : Balance (F P)} :
    ∀ (ss : List (Fin m)) (e₁ : SoundEnsemble (F P) (ChunkPub nP nO) b₁)
      (e₂ : SoundEnsemble (F P) (ChunkPub nP nO) b₂), e₁.ensemble = e₂.ensemble →
    ∀ (hc₁ : Chips e₁) (hc₂ : Chips e₂) hf₁ hf₂ hnd,
      (addRs lab hlab shapes hok e₁ hc₁ ss hf₁ hnd).ensemble =
        (addRs lab hlab shapes hok e₂ hc₂ ss hf₂ hnd).ensemble
  | [], _, _, h, _, _, _, _, _ => h
  | s :: ss, e₁, e₂, h, hc₁, hc₂, hf₁, hf₂, hnd =>
    addRs_ensemble lab hlab shapes hok ss _ _
      (addR_ensemble lab hlab e₁ e₂ h hc₁ hc₂ (shapes s) (hok s) _ _ _ _) _ _ _ _ _

theorem addVm_congr {E₁ E₂ : Ensemble (F P) (ChunkPub nP nO)} (h : E₁ = E₂)
    (vm : VmTables (F P) (ChunkPub nP nO)) (f₁ : vm.FitsInto E₁) (f₂ : vm.FitsInto E₂) :
    E₁.addVm vm f₁ = E₂.addVm vm f₂ := by
  subst h; rfl

end Free

variable (lab : ℕ) (hlab : lab < 2 ^ 48) {m : ℕ} (hm : m < P) (shapes : Fin m → Shape)
  (plan : List (PlanE m 0)) (hok : ∀ s, (shapes s).Ok)
  (hR : ∀ s, rname (shapes s) ∉ nm :: baseNames)
  (hall : (((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (shapes s).e.name) ++
    [nm ++ ":exit"]) ++ (((List.finRange m).map fun s => rname (shapes s)).reverse ++ baseNames)).Nodup)
  (nP nO : ℕ) {N : ℕ} (cuts : Cuts (placeQ lab shapes plan) N) (i : Fin N) (n off : ℕ)
  (hoff : cuts.pos i.val = off) (hlen : cuts.pos (i.val + 1) = off + n) (hpos : off + n + 2 < P)
  (mN mD : ℕ)

/-- **Open question 5:** K3-C's chunk ensemble is the same at every balance check. -/
theorem ens_ensemble_balance_free (b₁ b₂ : Balance (F P)) :
    (ens lab hlab hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD b₁).ensemble =
      (ens lab hlab hm shapes plan hok hR hall nP nO cuts i n off hoff hlen hpos mN mD b₂).ensemble :=
  by
  have h := addRs_ensemble lab hlab shapes hok (List.finRange m) (e0 nP nO b₁ (planSlice plan off (off + n)))
    (e0 nP nO b₂ (planSlice plan off (off + n))) rfl
    (chips_e0 nP nO b₁ _) (chips_e0 nP nO b₂ _)
    (fun s _ => ⟨by rw [e0_chs]; exact hRb shapes hR s, by rw [e0_tbs]; exact hRb shapes hR s⟩)
    (fun s _ => ⟨by rw [e0_chs]; exact hRb shapes hR s, by rw [e0_tbs]; exact hRb shapes hR s⟩)
    (hrnd shapes hall)
  unfold ens
  simp only [SoundEnsemble.addVm]
  congr 1

end FlashVerify.Lane.Lookup.K3Chunk

namespace FlashVerify.Contract.Join

open FlashVerify.Contract
open Air.Flat

/-- **The adapter for open question 5**: an ensemble family built per balance check, the same at
every check, is sound at every check from one representative `b₀`. -/
theorem soundness_of_balance_free {nP nO : ℕ}
    (ensB : Balance (F P) → Ensemble (F P) (ChunkPub nP nO))
    (hfree : ∀ b b', ensB b = ensB b') (Spec : ChunkPub nP nO (F P) → Prop)
    (hs : ∀ b, (ensB b).Soundness b (fun _ _ => True) Spec) (b₀ b : Balance (F P)) :
    (ensB b₀).Soundness b (fun _ _ => True) Spec := by
  rw [hfree b₀ b]; exact hs b

end FlashVerify.Contract.Join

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

include hlenP in
theorem hposC (i : Fin N) :
    cuts.pos i.val + (cuts.pos (i.val + 1) - cuts.pos i.val) + 2 < P := by
  have h1 := Cuts.mono' cuts (i.val + 1) i.val (by omega) (by omega)
  have h2 := Cuts.mono' cuts N (i.val + 1) (by omega) le_rfl
  rw [cuts.last] at h2
  omega

theorem hlenC (i : Fin N) :
    cuts.pos (i.val + 1) = cuts.pos i.val + (cuts.pos (i.val + 1) - cuts.pos i.val) := by
  have := Cuts.mono' cuts (i.val + 1) i.val (by omega) (by omega)
  omega

/-- **K3-C's chunk `i`** at the balance check `b`: the chunk's own rounds `cuts.pos i … cuts.pos (i+1)`. -/
abbrev ensAt (i : Fin N) (b : Balance (F P)) : Ensemble (F P) (ChunkPub nP nO) :=
  (ens lab hlab hm shapes plan hok hR hall nP nO cuts i (cuts.pos (i.val + 1) - cuts.pos i.val)
    (cuts.pos i.val) rfl (hlenC lab shapes plan cuts i) (hposC lab shapes plan cuts hlenP i)
    (mN i) (mD i) b).ensemble

/-- **The K3-C lane duty** (the real chunks, via `laneOfChunks`): one span `0 … Q.len` of the
place's `Q`, every cut `cellsB K3Chunk.R K3Chunk.sb`. The ensembles are taken at `b₀`; by
`ens_ensemble_balance_free` the choice does not matter. -/
def k3Duty (Init : PubIn nP nO (F P) → TS → Prop) (hN : 0 < N) :
    LaneDuty (frameOfR (Q := placeQ lab shapes plan) R sb Init) 0 (placeQ lab shapes plan).len :=
  laneOfChunks R sb Init cuts hN
    (fun i => ensAt lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD i b₀)
    (T3 nP nO) (T3 nP nO)
    (fun i balance =>
      soundness_of_balance_free (ensAt lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD i)
        (fun b b' => ens_ensemble_balance_free lab hlab hm shapes plan hok hR hall nP nO cuts i _ _ rfl
          (hlenC lab shapes plan cuts i) (hposC lab shapes plan cuts hlenP i) (mN i) (mD i) b b')
        _
        (fun b => ensemble_soundness lab hlab hm shapes plan hok hR hall nP nO cuts i _ _ rfl
          (hlenC lab shapes plan cuts i) (hposC lab shapes plan cuts hlenP i) (mN i) (mD i) b)
        b₀ balance)

/-- `k3Duty`'s chunk `i` is K3-C's real chunk ensemble. -/
theorem k3Duty_ens (Init : PubIn nP nO (F P) → TS → Prop) (hN : 0 < N) (i : Fin N) :
    (k3Duty lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD b₀ Init hN).ens i =
      ensAt lab hlab hm shapes plan hok hR hall nP nO cuts hlenP mN mD i b₀ := rfl

end FlashVerify.Lane.Lookup.K3Chunk
