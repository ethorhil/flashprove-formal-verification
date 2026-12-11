import FlashVerify.Lane.Lookup.K3ChunkKey
import FlashVerify.Lane.Lookup.K3ChunkProof
import Clean.Backends.Plonky3.Print
import Code.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, card K3-C: export of the K3 place chunks (MS-1)

* `cuts2 c`: a place cut once, at position `c` (two chunks `[0, c)`, `[c, len)`; the lead's rule: each
  key-K3 cut as early in its link as the cap allows). `cuts1`: the whole place as one chunk.
* `exportKey c path`: chunk 0 of the key place `key:c1:l0:p2` cut at `c` (rounds `0 … c − 1`);
  `exportProof path`: the whole proof place `proof:c1:l0:p2`. Both at `nP = nO = 1`:
  `withProverInput` (hint tables `k3in`, 9 cells, and `k3r`, `hW mN mD` cells per step),
  `Backends.lower`, the Plonky3 printer.
* `exported_key`, `exported_proof`: the printed ensembles are the proved ones, so
  `ensemble_soundness` holds of them.
Not an exe (upstream declares `main`): run `tools/k3_chunk_export.lean` with `lake env lean`.
-/

namespace FlashVerify.Lane.Lookup.K3ChunkExport

open FlashVerify.Contract
open FlashVerify.Pilot.ChunkVmM
open FlashVerify.Lane.Lookup.K3Chunk
open Air.Flat

/-- **A place cut once, at `c`**: two chunks. -/
def cuts2 (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0)) (c : ℕ)
    (hc : c ≤ plan.length) : Cuts (placeQ lab shapes plan) 2 where
  pos k := if k = 0 then 0 else if k = 1 then c else plan.length
  zero := rfl
  last := rfl
  mono k hk := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp <;> omega

/-- **The whole place as one chunk.** -/
def cuts1 (lab : ℕ) {m : ℕ} (shapes : Fin m → Shape) (plan : List (PlanE m 0)) :
    Cuts (placeQ lab shapes plan) 1 where
  pos k := if k = 0 then 0 else plan.length
  zero := rfl
  last := rfl
  mono k hk := by
    rcases (show k = 0 by omega) with rfl
    simp

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

/-- The prover's input of a chunk with `n` steps and hint width `W`: `k3in` (9) and `k3r` (`W` per
row, rows `0 … n`). -/
def hints (n W : ℕ) : List HintTable := [⟨"k3in", 9, 0, 1⟩, ⟨"k3r", W, 9, n + 1⟩]

theorem lt_P {a : ℕ} (h : a < 2 ^ 32) : a < P := lt_trans h (by rw [hPv]; norm_num)

/-! ## Generic in the place (the stored plan is never reduced by the kernel) -/

section Gen

variable (lab : ℕ) (hlab : lab < 2 ^ 48) {m : ℕ} (hm : m < P) (shapes : Fin m → Shape)
  (plan : List (PlanE m 0)) (hok : ∀ s, (shapes s).Ok)
  (hR : ∀ s, rname (shapes s) ∉ nm :: baseNames)
  (hall : (((nm ++ ":entry") :: (List.ofFn fun s => nm ++ ":step:" ++ (shapes s).e.name) ++
    [nm ++ ":exit"]) ++ (((List.finRange m).map fun s => rname (shapes s)).reverse ++ baseNames)).Nodup)
  (mN mD : ℕ)

/-- Chunk 0 of a place cut at `c`: rounds `0 … c − 1`. -/
def ensCut (c : ℕ) (hc : c ≤ plan.length) (hc2 : 0 + c + 2 < 2 ^ 32) (balance : Balance (F P)) :=
  ens lab hlab hm shapes plan hok hR hall 1 1 (cuts2 lab shapes plan c hc) ⟨0, by norm_num⟩ c 0 rfl
    (by simp [cuts2]) (lt_P hc2) mN mD balance

/-- The whole place as one chunk. -/
def ensWhole (hc2 : 0 + plan.length + 2 < 2 ^ 32) (balance : Balance (F P)) :=
  ens lab hlab hm shapes plan hok hR hall 1 1 (cuts1 lab shapes plan) ⟨0, by norm_num⟩ plan.length 0 rfl
    (by simp [cuts1]) (lt_P hc2) mN mD balance

/-- **An exported cut chunk is the proved one**: declaring the prover input changes neither tables,
channels nor verifier, so `ensemble_soundness` holds of what is printed. -/
theorem exported_cut (c : ℕ) (hc : c ≤ plan.length) (hc2 : 0 + c + 2 < 2 ^ 32) (balance : Balance (F P)) :
    ((ensCut lab hlab hm shapes plan hok hR hall mN mD c hc hc2 balance).withProverInput
      (fields (9 + hW mN mD * (c + 1))) (hints c (hW mN mD))).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR R (cuts2 lab shapes plan c hc) sb (T3 1 1) (T3 1 1) ⟨0, by norm_num⟩) := by
  rintro pi hs _ ⟨hfit, w, h1, h2', h3, h4⟩
  exact K3Chunk.ensemble_soundness lab hlab hm shapes plan hok hR hall 1 1 (cuts2 lab shapes plan c hc)
    ⟨0, by norm_num⟩ c 0 rfl (by simp [cuts2]) (lt_P hc2) mN mD balance pi hs trivial
    ⟨hfit, { w with }, h1, h2', h3, h4⟩

/-- **An exported whole-place chunk is the proved one.** -/
theorem exported_whole (hc2 : 0 + plan.length + 2 < 2 ^ 32) (balance : Balance (F P)) :
    ((ensWhole lab hlab hm shapes plan hok hR hall mN mD hc2 balance).withProverInput
      (fields (9 + hW mN mD * (plan.length + 1))) (hints plan.length (hW mN mD))).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR R (cuts1 lab shapes plan) sb (T3 1 1) (T3 1 1) ⟨0, by norm_num⟩) := by
  rintro pi hs _ ⟨hfit, w, h1, h2', h3, h4⟩
  exact K3Chunk.ensemble_soundness lab hlab hm shapes plan hok hR hall 1 1 (cuts1 lab shapes plan)
    ⟨0, by norm_num⟩ plan.length 0 rfl (by simp [cuts1]) (lt_P hc2) mN mD balance pi hs trivial
    ⟨hfit, { w with }, h1, h2', h3, h4⟩

/-- Print chunk 0 of a place cut at `c`. -/
def exportCut (c : ℕ) (path : System.FilePath) : IO Unit := do
  if h : c ≤ plan.length ∧ 0 + c + 2 < 2 ^ 32 then
    let e := (ensCut lab hlab hm shapes plan hok hR hall mN mD c h.1 h.2 .logUp).withProverInput
      (fields (9 + hW mN mD * (c + 1))) (hints c (hW mN mD))
    match Backends.lower e.ensemble 4000000000 with
    | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
    | .error e => throw (IO.userError s!"lowering failed: {e}")
  else throw (IO.userError "bad cut")

/-- Print the whole place as one chunk. -/
def exportWhole (path : System.FilePath) : IO Unit := do
  if h : 0 + plan.length + 2 < 2 ^ 32 then
    let n := plan.length
    let e := (ensWhole lab hlab hm shapes plan hok hR hall mN mD h .logUp).withProverInput
      (fields (9 + hW mN mD * (n + 1))) (hints n (hW mN mD))
    match Backends.lower e.ensemble 4000000000 with
    | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
    | .error e => throw (IO.userError s!"lowering failed: {e}")
  else throw (IO.userError "place too long")

end Gen

/-! ## The two places -/

/-- Chunk 0 of the key place `key:c1:l0:p2` cut at `c`. -/
def exportKey (c : ℕ) (path : System.FilePath) : IO Unit :=
  open K3ChunkKey in exportCut lab lab_lt hm shapes plan hok hR hall mN mD c path

/-- The whole proof place `proof:c1:l0:p2`. -/
def exportProof (path : System.FilePath) : IO Unit :=
  open K3ChunkProof in exportWhole lab lab_lt hm shapes plan hok hR hall mN mD path

section Key
open K3ChunkKey

/-- **The exported key chunk is the proved one** (`exported_cut` at `key:c1:l0:p2`). -/
theorem exported_key (c : ℕ) (hc : c ≤ plan.length) (hc2 : 0 + c + 2 < 2 ^ 32) (balance : Balance (F P)) :
    ((ensCut lab lab_lt hm shapes plan hok hR hall mN mD c hc hc2 balance).withProverInput
      (fields (9 + hW mN mD * (c + 1))) (hints c (hW mN mD))).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR R (cuts2 lab shapes plan c hc) sb (T3 1 1) (T3 1 1) ⟨0, by norm_num⟩) :=
  exported_cut lab lab_lt hm shapes plan hok hR hall mN mD c hc hc2 balance

end Key

section Proof
open K3ChunkProof

/-- **The exported proof-place chunk is the proved one** (`exported_whole` at `proof:c1:l0:p2`). -/
theorem exported_proof (hc2 : 0 + plan.length + 2 < 2 ^ 32) (balance : Balance (F P)) :
    ((ensWhole lab lab_lt hm shapes plan hok hR hall mN mD hc2 balance).withProverInput
      (fields (9 + hW mN mD * (plan.length + 1))) (hints plan.length (hW mN mD))).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR R (cuts1 lab shapes plan) sb (T3 1 1) (T3 1 1) ⟨0, by norm_num⟩) :=
  exported_whole lab lab_lt hm shapes plan hok hR hall mN mD hc2 balance

end Proof

end FlashVerify.Lane.Lookup.K3ChunkExport
