import FlashVerify.Lane.Layers.K5GroupEns
import Clean.Backends.Plonky3.Print
import Code.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the group step at the stored file, and its export

* **Class (c) parameters at the stored file** (`fixtures/k5/payload.json`, `proof:c1:l1:p3`, one
  group): label `labS = 1179798785`, first chain round `r0S = 2966`, work bits `wkS = 0` (every
  round of the file has `work = 0`). The plan constants are bounded for **every** first ledger slot
  `n0 < 2^32` (`hA_of`, through `planFrom_bd`): the file does not hold `n0` (the arm's ledger
  counter at the group), so `ensemble_soundness_stored` keeps `n0` as a parameter with that bound.
* `exported`: `ensembleG` at the stored constants with the prover's hint tables declared: `k5gin`
  (one row, the chunk's first cut cells, 86) and per code `k5g:<tag>` (163 rows; row `k` holds the
  hint cells `HK s` of position `k - 1` where the plan puts code `s` there; row 0 unused).
  `withProverInput` only declares them, so `exported_soundness` is `ensemble_soundness_stored`.
* `exportK5G`: CLean's lowering and Plonky3 printer at the LogUp balance, `nP = nO = 1`.
Driven by `slice-k5/k5g_fixture.lean` (`lake env lean`).
-/

namespace FlashVerify.Lane.Layers.K5G

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVmM

/-! ## The plan constants are small -/

theorem ownsG_le (kv : ℕ) : ownsG.getD kv 0 ≤ 178 := by
  rcases kv with _ | _ | _ | _ | _ | _ | _ | _ | kv <;> simp [ownsG]

/-- The values count of a `val` op (0 for the others). -/
def Op.valN : Op → ℕ
  | .val n _ => n
  | _ => 0

theorem val_le : ∀ s : Fin NC, (opC s).valN ≤ 204 := by decide

theorem moves0_le : ∀ s : Fin NC, (opC s).moves 0 ≤ 204 := by decide

/-- **The plan's constants grow by at most 400 a round** from the counter `nx` (or the last
values' slot `se`). -/
theorem planFrom_bd : ∀ (l : List ℕ) (nx kv se : ℕ), ∀ e ∈ planFrom l nx kv se,
    e.2[0] ≤ nx + 400 * l.length ∧ e.2[1] ≤ max se (nx + 400 * l.length)
  | [], _, _, _, e, he => by simp [planFrom] at he
  | j :: l, nx, kv, se, e, he => by
    unfold planFrom at he
    split_ifs at he with h
    · have hv := val_le ⟨j, h⟩
      have hm := moves0_le ⟨j, h⟩
      have ho := ownsG_le kv
      dsimp only at he
      generalize ownsG.getD kv 0 = own at he ho
      generalize opC ⟨j, h⟩ = o at he hv hm
      have IH := fun nx' kv' se' => planFrom_bd l nx' kv' se' e
      cases o with
      | val n keep =>
        simp only [Op.valN] at hv
        simp only at he
        rcases List.mem_cons.mp he with rfl | he
        · refine ⟨?_, ?_⟩ <;> simp <;> omega
        · have := IH _ _ _ he
          simp only [Op.moves, List.length_cons] at this ⊢
          omega
      | bat L tk =>
        cases tk <;> simp only at he <;> simp only [Op.moves] at hm <;>
        rcases List.mem_cons.mp he with rfl | he <;>
        first
          | (refine ⟨?_, ?_⟩ <;> simp <;> omega)
          | (have := IH _ _ _ he
             simp only [Op.moves, List.length_cons] at this ⊢
             omega)
      | _ =>
        simp only at he
        simp only [Op.moves] at hm
        rcases List.mem_cons.mp he with rfl | he
        · refine ⟨?_, ?_⟩ <;> simp <;> omega
        · have := IH _ _ _ he
          simp only [Op.moves, List.length_cons] at this ⊢
          omega
    · simp at he

/-- **`hA` at every first ledger slot below `2^32`.** -/
theorem hA_of (n0 : ℕ) (h : n0 < 2 ^ 32) : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P := by
  intro e he
  have := planFrom_bd codesG n0 0 0 e he
  rw [codesG_length] at this
  rw [show P = 18446744069414584321 from Code.pGold_eq]
  omega

/-! ## The stored constants -/

/-- The stored label (`fixtures/k5/payload.json`, `lab`). -/
abbrev labS : ℕ := 1179798785
/-- The stored first chain round (`rounds[0].r`, `instance.round_start_in_chain`). -/
abbrev r0S : ℕ := 2966
/-- The stored work bits (`work = 0` on all 162 rounds). -/
abbrev wkS : ℕ := 0

theorem hlabS : labS < 2 ^ 48 := by norm_num

theorem hrS : r0S + 163 < P := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num

theorem hwkS : wkS = 0 ∨ (16 ≤ wkS ∧ wkS ≤ 32) := Or.inl rfl

/-- **Ensemble soundness of the K5 group step at the stored file** (class (c) parameters closed):
label, chain round and work bits of `proof:c1:l1:p3`, any first ledger slot `n0 < 2^32`. -/
theorem ensemble_soundness_stored (n0 : ℕ) (hn0 : n0 < 2 ^ 32) {nP nO : ℕ} (balance : Balance (F P)) :
    (ensembleG labS r0S wkS n0 hwkS hlabS balance hrS (hA_of n0 hn0) (nP := nP) (nO := nO)).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR R5G (cutsG labS r0S wkS n0) sbG (fun _ _ => True) (fun _ _ => True) ⟨1, by decide⟩) :=
  ensemble_soundness labS r0S wkS n0 hwkS hlabS balance hrS (hA_of n0 hn0)

/-! ## The export -/

namespace Export

open Air.Flat (HintTable)

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

abbrev bal : Balance (F P) := Balance.logUp

/-- A code's hint width. -/
def hW (s : Fin NC) : ℕ := ProvableType.size (HK s)

/-- The hint tables' offsets: `k5gin` (86), then the codes' tables (163 rows each). -/
def offs : ℕ → ℕ
  | 0 => ProvableType.size GCut
  | j + 1 => offs j + 163 * hW (Fin.ofNat NC j)

def hints : List HintTable :=
  ⟨"k5gin", ProvableType.size GCut, 0, 1⟩ ::
    (List.finRange NC).map fun s => ⟨"k5g:" ++ tagC s, hW s, offs s.val, 163⟩

/-- The prover input's width. -/
def proverW : ℕ := offs NC

/-- **The exported ensemble**: the proved one at the stored constants, with the hint tables
declared. -/
def exported (n0 : ℕ) (hn0 : n0 < 2 ^ 32) :=
  (ensembleG labS r0S wkS n0 hwkS hlabS bal hrS (hA_of n0 hn0) (nP := 1) (nO := 1)).ensemble.withProverInput
    (fields proverW) hints

/-- **The exported ensemble is the proved one** (at every balance check). -/
theorem exported_soundness (n0 : ℕ) (hn0 : n0 < 2 ^ 32) (balance : Balance (F P)) :
    ((ensembleG labS r0S wkS n0 hwkS hlabS balance hrS (hA_of n0 hn0) (nP := 1) (nO := 1)).ensemble.withProverInput
      (fields proverW) hints).Soundness balance (fun _ _ => True)
      (ChunkSpecR R5G (cutsG labS r0S wkS n0) sbG (fun _ _ => True) (fun _ _ => True) ⟨1, by decide⟩) := by
  rintro pi hs _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact ensemble_soundness_stored n0 hn0 balance pi hs trivial ⟨hfit, { w with }, h1, h2, h3, h4⟩

/-- **Write the Rust file** at first ledger slot `n0`. -/
def exportK5G (n0 : ℕ) (hn0 : n0 < 2 ^ 32) (path : System.FilePath) : IO Unit := do
  match Backends.lower (exported n0 hn0) 4000000000 with
  | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
  | .error e => throw (IO.userError s!"lowering failed: {e}")

end Export

end FlashVerify.Lane.Layers.K5G
