import FlashVerify.Transcript.Call

/-!
# One transcript call with the round counter as a cell

`Transcript.Call` hashes the words `[label word, i] ++ msg ++ [tail word, nonce]` with the counter
`i` a constant of the circuit. Here the counter word is an input (`Inputs.idx`, two limb cells), so
one circuit serves every round of a chain: the second hashed word is `x.idx`. The spec is
`Call.Spec` at `i := x.idx.toU.toNat` (the word's value), on the other inputs (`Inputs.toCall`).
Sound for any witness; complete for `Ok` inputs (now including `idx`). The proofs are Call.lean's,
with the constant counter word replaced by `x.idx` (`wordsV_toU`: `UInt64.ofNat_toNat`); the
value-level lemmas (`call_chain`, `fold_chain`, …) are reused from `Call`.
-/

namespace FlashVerify.Transcript.CallC
open Run.Blake2b
open FlashVerify.Chain (st full ones)
open FlashVerify.Transcript.Call (wordsBA callWords nf tK fK stepV fold_chain call_chain blkOf Blk H0
  eval_constW toU_constW toU_constW' vec4_toList vec8_toList getD_toU wordsBA_cv eval_wordVar
  cv_init initV outV constW_ok getD_ok OkAt init_ok)

section Circuit
open FlashVerify.Narrow
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
set_option linter.unusedSectionVars false

/-- A call's inputs with the counter word: the counter `idx`, the start `rho` (4 words), the `n`
message words, the nonce word. -/
structure Inputs (n : ℕ) (F : Type) where
  idx : Word F
  rho : Vector (Word F) 4
  msg : Vector (Word F) n
  nonce : Word F
deriving ProvableStruct

/-- The inputs without the counter, as `Call` takes them. -/
def Inputs.toCall {n : ℕ} {F : Type} (x : Inputs n F) : Call.Inputs n F := ⟨x.rho, x.msg, x.nonce⟩

/-- The hashed message's words, as limb expressions: the counter word is the input `idx`. -/
def wordsV {n : ℕ} (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ) (x : Var (Inputs n) (F p)) :
    List (Word (Expression (F p))) :=
  [constW (UInt64.ofNat (162 + 65536 * lab)), x.idx] ++ x.msg.toList ++
    [constW (UInt64.ofNat (kind.num + 2 ^ 8 * w + 2 ^ 16 * j)), x.nonce]

/-- The `nf n + 1` blocks with their counters and flags. -/
def blocks {n : ℕ} (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ) (x : Var (Inputs n) (F p)) :
    Vector (Blk (Expression (F p))) (nf n + 1) :=
  Vector.ofFn fun k => ⟨Vector.ofFn fun r => (wordsV lab kind w j x).getD (16 * k.val + r.val)
    (constW 0), constW (UInt64.ofNat (tK n k.val)), constW (fK n k.val)⟩

def main (n : ℕ) (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ) (x : Var (Inputs n) (F p)) :
    Circuit (F p) (Var FPull.Output (F p)) := do
  let s0 ← XPull.circuit ⟨constW IV.h4, x.rho[0]⟩
  let s1 ← XPull.circuit ⟨constW IV.h5, x.rho[1]⟩
  let s2 ← XPull.circuit ⟨constW IV.h6, x.rho[2]⟩
  let s3 ← XPull.circuit ⟨constW IV.h7, x.rho[3]⟩
  Circuit.foldl (blocks lab kind w j x)
    #v[constW H0, constW IV.h1, constW IV.h2, constW IV.h3, s0, s1, s2, s3]
    fun acc b => FPull.circuit ⟨acc, b.m, b.t0, constW 0, b.f0, constW 0⟩

instance elaborated (n : ℕ) (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ) :
    ElaboratedCircuit (F p) (Inputs n) FPull.Output (main n lab kind w j) := by
  elaborate_circuit

/-- `Call.Spec` at the counter `x.idx`'s value. -/
def Spec {n : ℕ} (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ) (x : Inputs n (F p))
    (o : FPull.Output (F p)) : Prop :=
  Call.Spec lab x.idx.toU.toNat kind w j x.toCall o

def Assumptions {n : ℕ} (x : Inputs n (F p)) : Prop :=
  x.idx.Ok ∧ Call.Assumptions x.toCall

theorem wordsV_toU {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (msgv : Vector (Word (F p)) n) (hm : eval env x.msg = msgv)
    (hi : (ProvableStruct.eval env x.idx).toU = UInt64.ofNat i) :
    (wordsV lab kind w j x).map (fun v => (ProvableStruct.eval env v).toU) =
      callWords lab i kind w j (msgv.toList.map Word.toU) (ProvableStruct.eval env x.nonce).toU := by
  have hmsg : x.msg.toList.map (fun v => (ProvableStruct.eval env v).toU) =
      msgv.toList.map Word.toU := by
    rw [← hm, eval_vector, Vector.toList_map, List.map_map]
    congr 1
    funext v
    simp only [Function.comp, ProvableStruct.eval_eq_eval]
  simp only [wordsV, callWords, List.map_append, List.map_cons, List.map_nil, toU_constW, hmsg, hi]

theorem block_toU {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (msgv : Vector (Word (F p)) n) (hm : eval env x.msg = msgv)
    (hi : (ProvableStruct.eval env x.idx).toU = UInt64.ofNat i)
    (k : ℕ) (hk : k < nf n + 1) (r : ℕ) (hr : r < 16) :
    (eval env (blocks lab kind w j x)[k].m)[r].toU =
      (callWords lab i kind w j (msgv.toList.map Word.toU)
        (ProvableStruct.eval env x.nonce).toU).getD (16 * k + r) 0 := by
  rw [← getElem_eval_vector, ← wordsV_toU env lab i kind w j x msgv hm hi, ← getD_toU,
    ProvableStruct.eval_eq_eval]
  simp only [blocks, Vector.getElem_ofFn]

theorem blockW_eq {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (msgv : Vector (Word (F p)) n) (hm : eval env x.msg = msgv)
    (hi : (ProvableStruct.eval env x.idx).toU = UInt64.ofNat i)
    (k : ℕ) (hk : k < nf n + 1) (h : Vector (Word (F p)) 8) (t0 t1 f0 f1 : Word (F p))
    (o : Vector (Word (F p)) 8) :
    blockW ⟨h, eval env (blocks lab kind w j x)[k].m, t0, t1, f0, f1, o⟩ =
      blkOf (callWords lab i kind w j (msgv.toList.map Word.toU)
        (ProvableStruct.eval env x.nonce).toU) k := by
  simp only [blockW, blkOf, block_toU env lab i kind w j x msgv hm hi k hk]

theorem t0_toU {n : ℕ} (env : Environment (F p)) (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (k : ℕ) (hk : k < nf n + 1) :
    (ProvableStruct.eval env (blocks lab kind w j x)[k].t0).toU = UInt64.ofNat (tK n k) := by
  simp only [blocks, Vector.getElem_ofFn, toU_constW]

theorem f0_toU {n : ℕ} (env : Environment (F p)) (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (k : ℕ) (hk : k < nf n + 1) :
    (ProvableStruct.eval env (blocks lab kind w j x)[k].f0).toU = fK n k := by
  simp only [blocks, Vector.getElem_ofFn, toU_constW]

/-- One `FPull` guarantee in the fold, read as values: block `k`'s compression. -/
theorem step_of_fok {n : ℕ} (env : Environment (F p)) (lab i : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (msgv : Vector (Word (F p)) n) (hm : eval env x.msg = msgv)
    (hi : (ProvableStruct.eval env x.idx).toU = UInt64.ofNat i)
    (k : ℕ) (hk : k < nf n + 1) (hv o : Vector (Word (F p)) 8)
    (h : FOK (FPull.msg ⟨hv, eval env (blocks lab kind w j x)[k].m,
      ProvableStruct.eval env (blocks lab kind w j x)[k].t0, ProvableStruct.eval env (constW 0),
      ProvableStruct.eval env (blocks lab kind w j x)[k].f0,
      ProvableStruct.eval env (constW 0)⟩ o)) :
    (∀ r : Fin 8, o[r].Ok) ∧
      cvW o = stepV n (callWords lab i kind w j (msgv.toList.map Word.toU)
        (ProvableStruct.eval env x.nonce).toU) k (cvW hv) := by
  obtain ⟨-, -, -, -, -, -, ho, he⟩ := h
  refine ⟨ho, Eq.trans he ?_⟩
  unfold stepV
  show (compress ⟨cvW hv, (ProvableStruct.eval env (blocks lab kind w j x)[k].t0).toU,
    (ProvableStruct.eval env (constW 0)).toU,
    (ProvableStruct.eval env (blocks lab kind w j x)[k].f0).toU,
    (ProvableStruct.eval env (constW 0)).toU⟩
    (blockW ⟨hv, eval env (blocks lab kind w j x)[k].m, _, _, _, _, o⟩)).h = _
  rw [t0_toU env lab kind w j x k hk, f0_toU env lab kind w j x k hk, toU_constW,
    blockW_eq env lab i kind w j x msgv hm hi k hk]

set_option maxHeartbeats 4000000 in
/-- **The call's spec from its sub-facts**: the four salt XOR guarantees and the `nf n + 1`
compression guarantees, wired as in `main`. -/
theorem spec_of {n : ℕ} (env : Environment (F p)) (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (hn : 8 * n + 32 < 2 ^ 64) (i₀ : ℕ) (x : Var (Inputs n) (F p)) (xv : Inputs n (F p))
    (ei : ProvableStruct.eval env x.idx = xv.idx)
    (er : eval env x.rho = xv.rho) (em : eval env x.msg = xv.msg)
    (en : ProvableStruct.eval env x.nonce = xv.nonce)
    (X0 : XOK ⟨ProvableStruct.eval env (constW IV.h4), ProvableStruct.eval env x.rho[0],
      ⟨env.get i₀, env.get (i₀ + 1)⟩⟩)
    (X1 : XOK ⟨ProvableStruct.eval env (constW IV.h5), ProvableStruct.eval env x.rho[1],
      ⟨env.get (i₀ + 2), env.get (i₀ + 2 + 1)⟩⟩)
    (X2 : XOK ⟨ProvableStruct.eval env (constW IV.h6), ProvableStruct.eval env x.rho[2],
      ⟨env.get (i₀ + 2 + 2), env.get (i₀ + 2 + 2 + 1)⟩⟩)
    (X3 : XOK ⟨ProvableStruct.eval env (constW IV.h7), ProvableStruct.eval env x.rho[3],
      ⟨env.get (i₀ + 2 + 2 + 2), env.get (i₀ + 2 + 2 + 2 + 1)⟩⟩)
    (F0 : FOK (FPull.msg ⟨eval env (initV (p := p) i₀), eval env (blocks lab kind w j x)[0].m,
      ProvableStruct.eval env (blocks lab kind w j x)[0].t0, ProvableStruct.eval env (constW 0),
      ProvableStruct.eval env (blocks lab kind w j x)[0].f0, ProvableStruct.eval env (constW 0)⟩
      (eval env (varFromOffset (ProvableVector Word 8) (i₀ + 2 + 2 + 2 + 2) :
        Vector (Word (Expression (F p))) 8))))
    (FS : ∀ k (hk : k + 1 < nf n + 1), FOK (FPull.msg ⟨eval env (outV (p := p) i₀ k),
      eval env (blocks lab kind w j x)[k + 1].m,
      ProvableStruct.eval env (blocks lab kind w j x)[k + 1].t0,
      ProvableStruct.eval env (constW 0),
      ProvableStruct.eval env (blocks lab kind w j x)[k + 1].f0,
      ProvableStruct.eval env (constW 0)⟩ (eval env (outV (p := p) i₀ (k + 1))))) :
    Spec lab kind w j xv (eval env (outV (p := p) i₀ (nf n))) := by
  have hi : (ProvableStruct.eval env x.idx).toU = UInt64.ofNat xv.idx.toU.toNat := by
    rw [ei, UInt64.ofNat_toNat]
  have er' : ∀ k (hk : k < 4), ProvableStruct.eval env x.rho[k] = xv.rho[k] :=
    fun k hk => by rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, er]
  obtain ⟨-, -, -, u0⟩ := X0
  obtain ⟨-, -, -, u1⟩ := X1
  obtain ⟨-, -, -, u2⟩ := X2
  obtain ⟨-, -, -, u3⟩ := X3
  rw [er' 0 (by omega), toU_constW] at u0
  rw [er' 1 (by omega), toU_constW] at u1
  rw [er' 2 (by omega), toU_constW] at u2
  rw [er' 3 (by omega), toU_constW] at u3
  dsimp only at u0 u1 u2 u3
  have H := cv_init env i₀ u0 u1 u2 u3
  have s0 := step_of_fok env lab _ kind w j _ xv.msg em hi 0 (by omega) _ _ F0
  rw [initV, H] at s0
  have sS := fun k hk => step_of_fok env lab _ kind w j _ xv.msg em hi (k + 1) hk _ _ (FS k hk)
  simp only [en] at s0 sS
  have hchain := fold_chain n _ (Call.h0W xv.rho[0].toU xv.rho[1].toU xv.rho[2].toU xv.rho[3].toU)
    (fun k => cvW (eval env (outV (p := p) i₀ k)))
    (by simp only [outV, Nat.zero_mul, Nat.add_zero]; exact s0.2) (fun k hk => (sS k hk).2)
  simp only [Spec, Call.Spec, Inputs.toCall]
  refine ⟨?_, ?_⟩
  · have okAll : ∀ k, k < nf n + 1 → ∀ r : Fin 8, (eval env (outV (p := p) i₀ k))[r].Ok := by
      intro k hk
      cases k with
      | zero => simpa only [outV, Nat.zero_mul, Nat.add_zero] using s0.1
      | succ k => exact (sS k hk).1
    exact okAll (nf n) (by omega)
  · rw [wordsBA_cv]
    simp only at hchain
    rw [hchain, vec4_toList]
    simp only [List.map_cons, List.map_nil]
    rw [call_chain lab _ kind w j _ _ _ _ _ _
      (by simp only [List.length_map, Vector.length_toList]; omega)]
    simp only [List.length_map, Vector.length_toList]

set_option maxHeartbeats 4000000 in
theorem soundness (n : ℕ) (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ) (hn : 8 * n + 32 < 2 ^ 64) :
    GeneralFormalCircuit.Soundness (F p) (main n lab kind w j) (fun _ _ => True)
      (fun x o _ => Spec lab kind w j x o) := by
  circuit_proof_start [main, XPull.circuit, FPull.circuit, XPull.Spec, FPull.Spec]
  obtain ⟨⟨ei0, ei1⟩, er, em, en0, en1⟩ := h_input
  obtain ⟨X0, X1, X2, X3, F0, FS⟩ := h_holds
  have h0lt : 0 < nf n + 1 := Nat.succ_pos _
  simp only [h0lt, ↓reduceIte, Nat.add_sub_cancel]
  exact spec_of env lab kind w j hn i₀ _
    ⟨⟨input_idx_lo, input_idx_hi⟩, input_rho, input_msg, ⟨input_nonce_lo, input_nonce_hi⟩⟩
    (by rw [← ProvableStruct.eval_eq_eval, GPull.eval_wordE, ei0, ei1])
    er em (by rw [← ProvableStruct.eval_eq_eval, GPull.eval_wordE, en0, en1]) X0 X1 X2 X3 F0 FS

theorem blocks_ok {n : ℕ} (env : Environment (F p)) (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ)
    (x : Var (Inputs n) (F p)) (hi : (ProvableStruct.eval env x.idx).Ok)
    (hm : ∀ k (hk : k < n), (ProvableStruct.eval env x.msg[k]).Ok)
    (hn : (ProvableStruct.eval env x.nonce).Ok) (k : ℕ) (hk : k < nf n + 1) :
    NRound.AllOk (eval env (blocks lab kind w j x)[k].m) ∧
      (ProvableStruct.eval env (blocks lab kind w j x)[k].t0).Ok ∧
      (ProvableStruct.eval env (blocks lab kind w j x)[k].f0).Ok := by
  refine ⟨fun r => ?_, by simp only [blocks, Vector.getElem_ofFn]; exact constW_ok env _,
    by simp only [blocks, Vector.getElem_ofFn]; exact constW_ok env _⟩
  rw [Fin.getElem_fin, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  simp only [blocks, Vector.getElem_ofFn]
  apply getD_ok
  intro v hv
  simp only [wordsV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (hv | hv) | hv | hv
  · rcases hv with rfl | rfl
    · exact constW_ok env _
    · exact hi
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hv
    simp only [Vector.getElem_toList]
    exact hm q (by simpa using hq)
  · exact hv ▸ constW_ok env _
  · exact hv ▸ hn

set_option maxHeartbeats 4000000 in
theorem completeness (n : ℕ) (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ) (hn : 8 * n + 32 < 2 ^ 64) :
    GeneralFormalCircuit.Completeness (F p) (main n lab kind w j) (fun x _ _ => Assumptions x)
      (fun x o _ => Spec lab kind w j x o) := by
  circuit_proof_start [main, XPull.circuit, FPull.circuit, XPull.Spec, FPull.Spec,
    FPull.Assumptions]
  obtain ⟨⟨ei0, ei1⟩, er, em, en0, en1⟩ := h_input
  obtain ⟨ho_idx, ho_rho, ho_msg, ho_n⟩ := h_assumptions
  obtain ⟨X0, X1, X2, X3, F0, FS⟩ := h_env
  have cok := constW_ok env.toEnvironment
  have er' : ∀ k (hk : k < 4), ProvableStruct.eval env.toEnvironment input_var_rho[k] =
      input_rho[k] :=
    fun k hk => by rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, er]
  have rok : ∀ k (hk : k < 4), (ProvableStruct.eval env.toEnvironment input_var_rho[k]).Ok :=
    fun k hk => by rw [er' k hk]; exact ho_rho ⟨k, hk⟩
  have mok : ∀ k (hk : k < n), (ProvableStruct.eval env.toEnvironment input_var_msg[k]).Ok :=
    fun k hk => by
      rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, em]; exact ho_msg ⟨k, hk⟩
  have hnon : ProvableStruct.eval env.toEnvironment
      ({ lo := input_var_nonce_lo, hi := input_var_nonce_hi } : Word (Expression (F p))) =
      ⟨input_nonce_lo, input_nonce_hi⟩ := by
    rw [← ProvableStruct.eval_eq_eval, GPull.eval_wordE, en0, en1]
  have hidx : ProvableStruct.eval env.toEnvironment
      ({ lo := input_var_idx_lo, hi := input_var_idx_hi } : Word (Expression (F p))) =
      ⟨input_idx_lo, input_idx_hi⟩ := by
    rw [← ProvableStruct.eval_eq_eval, GPull.eval_wordE, ei0, ei1]
  have bok := blocks_ok env.toEnvironment lab kind w j
    ⟨⟨input_var_idx_lo, input_var_idx_hi⟩, input_var_rho, input_var_msg,
      ⟨input_var_nonce_lo, input_var_nonce_hi⟩⟩ (by rw [hidx]; exact ho_idx) mok
    (by rw [hnon]; exact ho_n)
  have Y0 := X0 ⟨cok _, rok 0 (by omega)⟩
  have Y1 := X1 ⟨cok _, rok 1 (by omega)⟩
  have Y2 := X2 ⟨cok _, rok 2 (by omega)⟩
  have Y3 := X3 ⟨cok _, rok 3 (by omega)⟩
  have iok := init_ok env.toEnvironment i₀ Y0.2.2.1 Y1.2.2.1 Y2.2.2.1 Y3.2.2.1
  have G0 := F0 ⟨iok, (bok 0 (by omega)).1, (bok 0 (by omega)).2.1, cok 0,
    (bok 0 (by omega)).2.2, cok 0⟩
  have okO : ∀ k, k < nf n + 1 → OkAt env.toEnvironment i₀ k := by
    intro k
    induction k with
    | zero => intro _; simpa only [outV, Nat.zero_mul, Nat.add_zero] using G0.2.2.2.2.2.2.1
    | succ k ih =>
      intro hk
      exact (FS k hk ⟨ih (by omega), (bok (k + 1) hk).1, (bok (k + 1) hk).2.1, cok 0,
        (bok (k + 1) hk).2.2, cok 0⟩).2.2.2.2.2.2.1
  refine ⟨⟨⟨cok _, rok 0 (by omega)⟩, ⟨cok _, rok 1 (by omega)⟩, ⟨cok _, rok 2 (by omega)⟩,
    ⟨cok _, rok 3 (by omega)⟩, ⟨iok, (bok 0 (by omega)).1, (bok 0 (by omega)).2.1, cok 0,
    (bok 0 (by omega)).2.2, cok 0⟩, fun k hk => ⟨okO k (by omega), (bok (k + 1) hk).1,
      (bok (k + 1) hk).2.1, cok 0, (bok (k + 1) hk).2.2, cok 0⟩⟩, ?_⟩
  have h0lt : 0 < nf n + 1 := Nat.succ_pos _
  simp only [h0lt, ↓reduceIte, Nat.add_sub_cancel]
  exact spec_of env.toEnvironment lab kind w j hn i₀ _
    ⟨⟨input_idx_lo, input_idx_hi⟩, input_rho, input_msg, ⟨input_nonce_lo, input_nonce_hi⟩⟩
    hidx er em hnon Y0 Y1 Y2 Y3 G0
    (fun k hk => FS k hk ⟨okO k (by omega), (bok (k + 1) hk).1, (bok (k + 1) hk).2.1, cok 0,
      (bok (k + 1) hk).2.2, cok 0⟩)

/-- **One transcript call with the counter as a cell** (`Fmt.call`, number 162) for `n` message
words: the counter is the input word `idx`. Sound for any witness (the spec is FlashProve's call
at the counter `idx.toU.toNat`), complete for `Ok` inputs. -/
def circuit (n : ℕ) (lab : ℕ) (kind : Fmt.Kind) (w j : ℕ) (hn : 8 * n + 32 < 2 ^ 64) :
    GeneralFormalCircuit (F p) (Inputs n) FPull.Output where
  main := main n lab kind w j
  elaborated := elaborated n lab kind w j
  Spec x o _ := Spec lab kind w j x o
  ProverAssumptions x _ _ := Assumptions x
  ProverSpec x o _ := Spec lab kind w j x o
  soundness := soundness n lab kind w j hn
  completeness := completeness n lab kind w j hn

theorem localLength_eq (n lab : ℕ) (kind : Fmt.Kind) (w j : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (x : Var (Inputs n) (F p)) (o : ℕ) :
    ((circuit (p := p) n lab kind w j hn) x).localLength o = 8 + (nf n + 1) * (8 * 2) := by
  simp only [circuit_norm, circuit]
  omega

end Circuit

end FlashVerify.Transcript.CallC
