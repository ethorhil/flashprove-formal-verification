import FlashVerify.Transcript.Call

/-!
# Hashing a list of words with a 32-byte start (`WHash`)

A generic narrow circuit for FlashProve's `Fmt.formatHash n t i start bytes` when the hashed
message `label n t i ++ bytes` is a list of `L` 64-bit words (everything word-aligned), as in
`Transcript.Call` (which it generalises: any label, any word list, digest length `dlen`).

* `formatHash_words`: `formatHash` is FlashProve's chain of compressions on the words
  (via `FormatChain.formatHash_chain`).
* `WHash.circuit L dlen`: inputs `start` (4 words) and the `L` words; the first chaining value
  from `start` (4 `XPull`s), then `nf (L - 4) + 1` `FPull`s with FlashProve's counters and flags.
  Spec: all output limbs `Ok`, and the output chaining value is the chain's last compression.
  `spec_bytes`: with `formatHash_words`, the output bytes are `formatHash`.
  Soundness needs no assumption; completeness needs `Ok` inputs.
-/

namespace FlashVerify.Narrow.WHash
open Run.Blake2b
open FlashVerify.Chain (st full ones)
open FlashVerify.Transcript.Call (wordsBA blkOf nf tK fK stepV fold_chain Blk size_wordsBA
  ofBytesPlain_wordsBA load_wordsBA vec4_toList vec8_toList)

/-! ## The chain on values -/

/-- The first chaining value's first word for digest length `dlen`. -/
def H0 (dlen : ℕ) : UInt64 := IV.h0 ^^^ parameterBlockFirstWord 0 dlen

/-- The first chaining value of a hash with start `[r0, r1, r2, r3]`. -/
def h0W (dlen : ℕ) (r0 r1 r2 r3 : UInt64) : ChainingValue :=
  ⟨H0 dlen, IV.h1, IV.h2, IV.h3, IV.h4 ^^^ r0, IV.h5 ^^^ r1, IV.h6 ^^^ r2, IV.h7 ^^^ r3⟩

theorem h0_eq (dlen : ℕ) (r0 r1 r2 r3 : UInt64) :
    FormatChain.h0 dlen (wordsBA [r0, r1, r2, r3]) = h0W dlen r0 r1 r2 r3 := by
  have hs : (wordsBA [r0, r1, r2, r3]).size = 32 := size_wordsBA _
  unfold FormatChain.h0 firstStateSaltedPlain initParam init0 h0W H0
  rw [Bytes.load_extract _ 0 16 0 (by norm_num) (by omega),
    Bytes.load_extract _ 0 16 8 (by norm_num) (by omega),
    Bytes.load_extract _ 16 32 0 (by norm_num) (by omega),
    Bytes.load_extract _ 16 32 8 (by norm_num) (by omega),
    show (0 + 0 : ℕ) = 8 * 0 from rfl, show (0 + 8 : ℕ) = 8 * 1 from rfl,
    show (16 + 0 : ℕ) = 8 * 2 from rfl, show (16 + 8 : ℕ) = 8 * 3 from rfl,
    load_wordsBA, load_wordsBA, load_wordsBA, load_wordsBA]
  simp only [UInt64.xor_zero, List.getD_cons_zero, List.getD_cons_succ]

/-- The chain's last chaining value for `L` words `Wd` and first chaining value `H`. -/
def chainV (Wd : List UInt64) (L : ℕ) (H : ChainingValue) : ChainingValue :=
  (compress (st (full (blkOf Wd) H (nf (L - 4))) (8 * (L - 4 + 4)) true) (blkOf Wd (nf (L - 4)))).h

/-- **`formatHash` of a word-aligned message is the chain on its words.** -/
theorem formatHash_words (n t i : ℕ) (r0 r1 r2 r3 : UInt64) (bytes : ByteArray)
    (Wd : List UInt64) (hw : Fmt.label n t i ++ bytes = wordsBA Wd) (hL : 4 ≤ Wd.length)
    (hlen : 8 * Wd.length < 2 ^ 64) :
    Fmt.formatHash n t i (wordsBA [r0, r1, r2, r3]) bytes =
      (chainV Wd Wd.length (h0W (Fmt.dlen n) r0 r1 r2 r3)).bytes (Fmt.dlen n) := by
  have hsz : 16 + bytes.size = 8 * Wd.length := by
    have := congrArg ByteArray.size hw
    rwa [ByteArray.size_append, FormatChain.size_label, size_wordsBA] at this
  rw [FormatChain.formatHash_chain _ _ _ _ _ (size_wordsBA _) (by omega), ← h0_eq]
  unfold FormatChain.blk FormatChain.msg chainV
  rw [hw]
  simp only [ofBytesPlain_wordsBA]
  rw [show 16 + bytes.size = 8 * (Wd.length - 4 + 4) by omega,
    show (8 * (Wd.length - 4 + 4) - 1) / 128 = nf (Wd.length - 4) from rfl]

/-! ## The circuit -/

section Circuit
open FlashVerify.Narrow
open FlashVerify.Transcript.Call (getD_toU constW_ok getD_ok toU_constW toU_constW' eval_constW
  eval_wordVar wordsBA_cv outV)
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
set_option linter.unusedSectionVars false

/-- The inputs: the start (4 words) and the `L` hashed words. -/
structure Inputs (L : ℕ) (F : Type) where
  start : Vector (Word F) 4
  w : Vector (Word F) L
deriving ProvableStruct

/-- The `nf (L - 4) + 1` blocks with their counters and flags. -/
def blocks {L : ℕ} (x : Var (Inputs L) (F p)) : Vector (Blk (Expression (F p))) (nf (L - 4) + 1) :=
  Vector.ofFn fun k => ⟨Vector.ofFn fun r => x.w.toList.getD (16 * k.val + r.val) (constW 0),
    constW (UInt64.ofNat (tK (L - 4) k.val)), constW (fK (L - 4) k.val)⟩

def main (L dlen : ℕ) (x : Var (Inputs L) (F p)) : Circuit (F p) (Var FPull.Output (F p)) := do
  let s0 ← XPull.circuit ⟨constW IV.h4, x.start[0]⟩
  let s1 ← XPull.circuit ⟨constW IV.h5, x.start[1]⟩
  let s2 ← XPull.circuit ⟨constW IV.h6, x.start[2]⟩
  let s3 ← XPull.circuit ⟨constW IV.h7, x.start[3]⟩
  Circuit.foldl (blocks x)
    #v[constW (H0 dlen), constW IV.h1, constW IV.h2, constW IV.h3, s0, s1, s2, s3]
    fun acc b => FPull.circuit ⟨acc, b.m, b.t0, constW 0, b.f0, constW 0⟩

instance elaborated (L dlen : ℕ) : ElaboratedCircuit (F p) (Inputs L) FPull.Output (main L dlen) := by
  elaborate_circuit

/-- The output is the chain's last chaining value, with `Ok` limbs. -/
def Spec {L : ℕ} (dlen : ℕ) (x : Inputs L (F p)) (o : FPull.Output (F p)) : Prop :=
  (∀ k : Fin 8, o[k].Ok) ∧
  cvW o = chainV (x.w.toList.map Word.toU) L
    (h0W dlen x.start[0].toU x.start[1].toU x.start[2].toU x.start[3].toU)

def Assumptions {L : ℕ} (x : Inputs L (F p)) : Prop :=
  (∀ k : Fin 4, x.start[k].Ok) ∧ (∀ k : Fin L, x.w[k].Ok)

theorem words_toU {L : ℕ} (env : Environment (F p)) (x : Var (Inputs L) (F p))
    (wv : Vector (Word (F p)) L) (hm : eval env x.w = wv) :
    x.w.toList.map (fun v => (ProvableStruct.eval env v).toU) = wv.toList.map Word.toU := by
  rw [← hm, eval_vector, Vector.toList_map, List.map_map]
  congr 1
  funext v
  simp only [Function.comp, ProvableStruct.eval_eq_eval]

theorem block_toU {L : ℕ} (env : Environment (F p)) (x : Var (Inputs L) (F p))
    (wv : Vector (Word (F p)) L) (hm : eval env x.w = wv)
    (k : ℕ) (hk : k < nf (L - 4) + 1) (r : ℕ) (hr : r < 16) :
    (eval env (blocks x)[k].m)[r].toU = (wv.toList.map Word.toU).getD (16 * k + r) 0 := by
  rw [← getElem_eval_vector, ← words_toU env x wv hm, ← getD_toU, ProvableStruct.eval_eq_eval]
  simp only [blocks, Vector.getElem_ofFn]

theorem blockW_eq {L : ℕ} (env : Environment (F p)) (x : Var (Inputs L) (F p))
    (wv : Vector (Word (F p)) L) (hm : eval env x.w = wv)
    (k : ℕ) (hk : k < nf (L - 4) + 1) (h : Vector (Word (F p)) 8) (t0 t1 f0 f1 : Word (F p))
    (o : Vector (Word (F p)) 8) :
    blockW ⟨h, eval env (blocks x)[k].m, t0, t1, f0, f1, o⟩ = blkOf (wv.toList.map Word.toU) k := by
  simp only [blockW, blkOf, block_toU env x wv hm k hk]

theorem t0_toU {L : ℕ} (env : Environment (F p)) (x : Var (Inputs L) (F p)) (k : ℕ)
    (hk : k < nf (L - 4) + 1) :
    (ProvableStruct.eval env (blocks x)[k].t0).toU = UInt64.ofNat (tK (L - 4) k) := by
  simp only [blocks, Vector.getElem_ofFn, toU_constW]

theorem f0_toU {L : ℕ} (env : Environment (F p)) (x : Var (Inputs L) (F p)) (k : ℕ)
    (hk : k < nf (L - 4) + 1) :
    (ProvableStruct.eval env (blocks x)[k].f0).toU = fK (L - 4) k := by
  simp only [blocks, Vector.getElem_ofFn, toU_constW]

/-- One `FPull` guarantee in the fold, read as values: block `k`'s compression. -/
theorem step_of_fok {L : ℕ} (env : Environment (F p)) (x : Var (Inputs L) (F p))
    (wv : Vector (Word (F p)) L) (hm : eval env x.w = wv)
    (k : ℕ) (hk : k < nf (L - 4) + 1) (hv o : Vector (Word (F p)) 8)
    (h : FOK (FPull.msg ⟨hv, eval env (blocks x)[k].m,
      ProvableStruct.eval env (blocks x)[k].t0, ProvableStruct.eval env (constW 0),
      ProvableStruct.eval env (blocks x)[k].f0,
      ProvableStruct.eval env (constW 0)⟩ o)) :
    (∀ r : Fin 8, o[r].Ok) ∧
      cvW o = stepV (L - 4) (wv.toList.map Word.toU) k (cvW hv) := by
  obtain ⟨-, -, -, -, -, -, ho, he⟩ := h
  refine ⟨ho, Eq.trans he ?_⟩
  unfold stepV
  show (compress ⟨cvW hv, (ProvableStruct.eval env (blocks x)[k].t0).toU,
    (ProvableStruct.eval env (constW 0)).toU,
    (ProvableStruct.eval env (blocks x)[k].f0).toU,
    (ProvableStruct.eval env (constW 0)).toU⟩
    (blockW ⟨hv, eval env (blocks x)[k].m, _, _, _, _, o⟩)).h = _
  rw [t0_toU env x k hk, f0_toU env x k hk, toU_constW, blockW_eq env x wv hm k hk]

/-- The fold's first chaining value as limb expressions: four constants, the four salt XORs. -/
def initV (dlen i₀ : ℕ) : Vector (Word (Expression (F p))) 8 :=
  #v[constW (H0 dlen), constW IV.h1, constW IV.h2, constW IV.h3,
    { lo := var { index := i₀ }, hi := var { index := i₀ + 1 } },
    { lo := var { index := i₀ + 2 }, hi := var { index := i₀ + 2 + 1 } },
    { lo := var { index := i₀ + 2 + 2 }, hi := var { index := i₀ + 2 + 2 + 1 } },
    { lo := var { index := i₀ + 2 + 2 + 2 }, hi := var { index := i₀ + 2 + 2 + 2 + 1 } }]

/-- The fold's first chaining value, from the four salt XORs. -/
theorem cv_init (env : Environment (F p)) (dlen i₀ : ℕ) {z0 z1 z2 z3 : UInt64}
    (h0 : (⟨env.get i₀, env.get (i₀ + 1)⟩ : Word (F p)).toU = z0)
    (h1 : (⟨env.get (i₀ + 2), env.get (i₀ + 2 + 1)⟩ : Word (F p)).toU = z1)
    (h2 : (⟨env.get (i₀ + 2 + 2), env.get (i₀ + 2 + 2 + 1)⟩ : Word (F p)).toU = z2)
    (h3 : (⟨env.get (i₀ + 2 + 2 + 2), env.get (i₀ + 2 + 2 + 2 + 1)⟩ : Word (F p)).toU = z3) :
    cvW (eval env (initV (p := p) dlen i₀)) =
      ⟨H0 dlen, IV.h1, IV.h2, IV.h3, z0, z1, z2, z3⟩ := by
  rw [initV, eval_vector]
  simp only [cvW, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, eval_wordVar,
    toU_constW', h0, h1, h2, h3]

set_option maxHeartbeats 4000000 in
/-- **The spec from its sub-facts**: the four salt XOR guarantees and the `nf (L - 4) + 1`
compression guarantees, wired as in `main`. -/
theorem spec_of {L : ℕ} (env : Environment (F p)) (dlen : ℕ) (i₀ : ℕ)
    (x : Var (Inputs L) (F p)) (xv : Inputs L (F p))
    (er : eval env x.start = xv.start) (em : eval env x.w = xv.w)
    (X0 : XOK ⟨ProvableStruct.eval env (constW IV.h4), ProvableStruct.eval env x.start[0],
      ⟨env.get i₀, env.get (i₀ + 1)⟩⟩)
    (X1 : XOK ⟨ProvableStruct.eval env (constW IV.h5), ProvableStruct.eval env x.start[1],
      ⟨env.get (i₀ + 2), env.get (i₀ + 2 + 1)⟩⟩)
    (X2 : XOK ⟨ProvableStruct.eval env (constW IV.h6), ProvableStruct.eval env x.start[2],
      ⟨env.get (i₀ + 2 + 2), env.get (i₀ + 2 + 2 + 1)⟩⟩)
    (X3 : XOK ⟨ProvableStruct.eval env (constW IV.h7), ProvableStruct.eval env x.start[3],
      ⟨env.get (i₀ + 2 + 2 + 2), env.get (i₀ + 2 + 2 + 2 + 1)⟩⟩)
    (F0 : FOK (FPull.msg ⟨eval env (initV (p := p) dlen i₀), eval env (blocks x)[0].m,
      ProvableStruct.eval env (blocks x)[0].t0, ProvableStruct.eval env (constW 0),
      ProvableStruct.eval env (blocks x)[0].f0, ProvableStruct.eval env (constW 0)⟩
      (eval env (varFromOffset (ProvableVector Word 8) (i₀ + 2 + 2 + 2 + 2) :
        Vector (Word (Expression (F p))) 8))))
    (FS : ∀ k (hk : k + 1 < nf (L - 4) + 1), FOK (FPull.msg ⟨eval env (outV (p := p) i₀ k),
      eval env (blocks x)[k + 1].m,
      ProvableStruct.eval env (blocks x)[k + 1].t0,
      ProvableStruct.eval env (constW 0),
      ProvableStruct.eval env (blocks x)[k + 1].f0,
      ProvableStruct.eval env (constW 0)⟩ (eval env (outV (p := p) i₀ (k + 1))))) :
    Spec dlen xv (eval env (outV (p := p) i₀ (nf (L - 4)))) := by
  have er' : ∀ k (hk : k < 4), ProvableStruct.eval env x.start[k] = xv.start[k] :=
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
  have H := cv_init env dlen i₀ u0 u1 u2 u3
  have s0 := step_of_fok env _ xv.w em 0 (by omega) _ _ F0
  rw [H] at s0
  have sS := fun k hk => step_of_fok env _ xv.w em (k + 1) hk _ _ (FS k hk)
  have hchain := fold_chain (L - 4) _
    (h0W dlen xv.start[0].toU xv.start[1].toU xv.start[2].toU xv.start[3].toU)
    (fun k => cvW (eval env (outV (p := p) i₀ k)))
    (by simp only [outV, Nat.zero_mul, Nat.add_zero]; exact s0.2) (fun k hk => (sS k hk).2)
  refine ⟨?_, ?_⟩
  · have okAll : ∀ k, k < nf (L - 4) + 1 → ∀ r : Fin 8, (eval env (outV (p := p) i₀ k))[r].Ok := by
      intro k hk
      cases k with
      | zero => simpa only [outV, Nat.zero_mul, Nat.add_zero] using s0.1
      | succ k => exact (sS k hk).1
    exact okAll (nf (L - 4)) (by omega)
  · exact hchain

set_option maxHeartbeats 4000000 in
theorem soundness (L dlen : ℕ) :
    GeneralFormalCircuit.Soundness (F p) (main L dlen) (fun _ _ => True)
      (fun x o _ => Spec dlen x o) := by
  circuit_proof_start [main, XPull.circuit, FPull.circuit, XPull.Spec, FPull.Spec]
  obtain ⟨er, em⟩ := h_input
  obtain ⟨X0, X1, X2, X3, F0, FS⟩ := h_holds
  have h0lt : 0 < nf (L - 4) + 1 := Nat.succ_pos _
  simp only [h0lt, ↓reduceIte, Nat.add_sub_cancel]
  exact spec_of env dlen i₀ _ ⟨input_start, input_w⟩ er em X0 X1 X2 X3 F0 FS

theorem blocks_ok {L : ℕ} (env : Environment (F p)) (x : Var (Inputs L) (F p))
    (hm : ∀ k (hk : k < L), (ProvableStruct.eval env x.w[k]).Ok) (k : ℕ)
    (hk : k < nf (L - 4) + 1) :
    NRound.AllOk (eval env (blocks x)[k].m) ∧
      (ProvableStruct.eval env (blocks x)[k].t0).Ok ∧
      (ProvableStruct.eval env (blocks x)[k].f0).Ok := by
  refine ⟨fun r => ?_, by simp only [blocks, Vector.getElem_ofFn]; exact constW_ok env _,
    by simp only [blocks, Vector.getElem_ofFn]; exact constW_ok env _⟩
  rw [Fin.getElem_fin, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  simp only [blocks, Vector.getElem_ofFn]
  apply getD_ok
  intro v hv
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hv
  simp only [Vector.getElem_toList]
  exact hm q (by simpa using hq)

theorem init_ok (env : Environment (F p)) (dlen i₀ : ℕ)
    (h0 : (⟨env.get i₀, env.get (i₀ + 1)⟩ : Word (F p)).Ok)
    (h1 : (⟨env.get (i₀ + 2), env.get (i₀ + 2 + 1)⟩ : Word (F p)).Ok)
    (h2 : (⟨env.get (i₀ + 2 + 2), env.get (i₀ + 2 + 2 + 1)⟩ : Word (F p)).Ok)
    (h3 : (⟨env.get (i₀ + 2 + 2 + 2), env.get (i₀ + 2 + 2 + 2 + 1)⟩ : Word (F p)).Ok) :
    ∀ r : Fin 8, (eval env (initV (p := p) dlen i₀))[r].Ok := by
  have c' : ∀ c, (eval env (constW c : Word (Expression (F p))) : Word (F p)).Ok :=
    fun c => by rw [ProvableStruct.eval_eq_eval]; exact constW_ok env c
  intro r
  rw [Fin.getElem_fin, ← getElem_eval_vector]
  fin_cases r
  · exact c' _
  · exact c' _
  · exact c' _
  · exact c' _
  · show (eval env (⟨var ⟨i₀⟩, var ⟨i₀ + 1⟩⟩ : Word (Expression (F p)))).Ok
    rw [eval_wordVar]; exact h0
  · show (eval env (⟨var ⟨i₀ + 2⟩, var ⟨i₀ + 2 + 1⟩⟩ : Word (Expression (F p)))).Ok
    rw [eval_wordVar]; exact h1
  · show (eval env (⟨var ⟨i₀ + 2 + 2⟩, var ⟨i₀ + 2 + 2 + 1⟩⟩ : Word (Expression (F p)))).Ok
    rw [eval_wordVar]; exact h2
  · show (eval env (⟨var ⟨i₀ + 2 + 2 + 2⟩, var ⟨i₀ + 2 + 2 + 2 + 1⟩⟩ :
      Word (Expression (F p)))).Ok
    rw [eval_wordVar]; exact h3

/-- The fold's output after block `k` has `Ok` limbs. -/
def OkAt (env : Environment (F p)) (i₀ k : ℕ) : Prop :=
  ∀ r : Fin 8, (eval env (outV (p := p) i₀ k))[r].Ok

set_option maxHeartbeats 4000000 in
theorem completeness (L dlen : ℕ) :
    GeneralFormalCircuit.Completeness (F p) (main L dlen) (fun x _ _ => Assumptions x)
      (fun x o _ => Spec dlen x o) := by
  circuit_proof_start [main, XPull.circuit, FPull.circuit, XPull.Spec, FPull.Spec,
    FPull.Assumptions]
  obtain ⟨er, em⟩ := h_input
  obtain ⟨ho_s, ho_w⟩ := h_assumptions
  obtain ⟨X0, X1, X2, X3, F0, FS⟩ := h_env
  have cok := constW_ok env.toEnvironment
  have er' : ∀ k (hk : k < 4), ProvableStruct.eval env.toEnvironment input_var_start[k] =
      input_start[k] :=
    fun k hk => by rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, er]
  have rok : ∀ k (hk : k < 4), (ProvableStruct.eval env.toEnvironment input_var_start[k]).Ok :=
    fun k hk => by rw [er' k hk]; exact ho_s ⟨k, hk⟩
  have mok : ∀ k (hk : k < L), (ProvableStruct.eval env.toEnvironment input_var_w[k]).Ok :=
    fun k hk => by
      rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, em]; exact ho_w ⟨k, hk⟩
  have bok := blocks_ok env.toEnvironment ⟨input_var_start, input_var_w⟩ mok
  have Y0 := X0 ⟨cok _, rok 0 (by omega)⟩
  have Y1 := X1 ⟨cok _, rok 1 (by omega)⟩
  have Y2 := X2 ⟨cok _, rok 2 (by omega)⟩
  have Y3 := X3 ⟨cok _, rok 3 (by omega)⟩
  have iok := init_ok env.toEnvironment dlen i₀ Y0.2.2.1 Y1.2.2.1 Y2.2.2.1 Y3.2.2.1
  have G0 := F0 ⟨iok, (bok 0 (by omega)).1, (bok 0 (by omega)).2.1, cok 0,
    (bok 0 (by omega)).2.2, cok 0⟩
  have okO : ∀ k, k < nf (L - 4) + 1 → OkAt env.toEnvironment i₀ k := by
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
  have h0lt : 0 < nf (L - 4) + 1 := Nat.succ_pos _
  simp only [h0lt, ↓reduceIte, Nat.add_sub_cancel]
  exact spec_of env.toEnvironment dlen i₀ _ ⟨input_start, input_w⟩ er em Y0 Y1 Y2 Y3 G0
    (fun k hk => FS k hk ⟨okO k (by omega), (bok (k + 1) hk).1, (bok (k + 1) hk).2.1, cok 0,
      (bok (k + 1) hk).2.2, cok 0⟩)

/-- **Hash `L` words with a 32-byte start**: sound for any witness (the output is FlashProve's
chain on the words' values), complete for `Ok` inputs. -/
def circuit (L dlen : ℕ) : GeneralFormalCircuit (F p) (Inputs L) FPull.Output where
  main := main L dlen
  elaborated := elaborated L dlen
  Spec x o _ := Spec dlen x o
  ProverAssumptions x _ _ := Assumptions x
  ProverSpec x o _ := Spec dlen x o
  soundness := soundness L dlen
  completeness := completeness L dlen

/-- **The spec as `formatHash`**: if the words are `label n t i ++ bytes`, the output's first
`dlen n / 8` words, as bytes, are `formatHash n t i start bytes`. -/
theorem spec_bytes {L : ℕ} {x : Inputs L (F p)} {o : FPull.Output (F p)} {n t i : ℕ}
    {bytes : ByteArray} (hs : Spec (Fmt.dlen n) x o)
    (hw : Fmt.label n t i ++ bytes = wordsBA (x.w.toList.map Word.toU)) (hL : 4 ≤ L)
    (hlen : 8 * L < 2 ^ 64) :
    (cvW o).bytes (Fmt.dlen n) =
      Fmt.formatHash n t i (wordsBA (x.start.toList.map Word.toU)) bytes := by
  rw [vec4_toList, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    formatHash_words n t i _ _ _ _ bytes _ hw (by simpa using hL) (by simpa using hlen), hs.2]
  simp only [List.length_map, Vector.length_toList]

end Circuit

end FlashVerify.Narrow.WHash
