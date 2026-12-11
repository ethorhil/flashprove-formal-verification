import FlashVerify.Leaf.Hash
import FlashVerify.Contract.Channels
import FlashVerify.Pilot.CutDigest

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-Cf, part 1: one opened column bound to its forest root (`forestChannelP`)

`LeafCol.circuit sh a T d W s8`: one slot of one opened tree at one position. It hashes the column
(`W` words) with the salt (`s8` words) by FlashProve's leaf hash (`Leaf.circuit`, the body of
`leafV`), turns the four digest words into 32 range-checked byte cells (`DWord`, as the cut digest
does) and pulls the 1-slot forest opening `forestChannelP 1 a T d` with the configuration digest,
the slot's position bits, that leaf digest, the `T` roots and the slot's path.

Spec (**forward clause**): some leaf digest `lf` is, for every position `x` the index word names
(`idx = 2^a + x`), the leaf hash of the column and salt, and the forest guarantee `ForestGTP`
holds for the opening with leaf `lf` and roots `R`: a node valuation walks from `lf` at the slot's
position to its tree's root among `R`, with the path's digests as the lone siblings.

Sound for any cells (the pull's guarantee is the forest grid's push); complete for `Ok` column,
salt, start and index words (the pull asks nothing of the prover but multiplicity 1).

`ForestPull.circuit` is the bare pull (its own small circuit, so the leaf circuit's proof never
unfolds the nested `OMsgP` message).
-/

namespace FlashVerify.Lane.Enc.K2ChunkLeaf

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Transcript.Call (wordsBA)

/-! ## The bare forest pull -/

namespace ForestPull

variable (N a T d : ℕ)

/-- The honest prover's duty for a pull: the opening is true (a wrapper, so `circuit_proof_start`
does not unfold `ForestGTP`). -/
structure Opens (m : OMsgP N a T d (F P)) : Prop where
  ok : ForestGTP d m

def main (m : Var (OMsgP N a T d) (F P)) : Circuit (F P) Unit :=
  (forestChannelP N a T d).pull m

instance elaborated : ElaboratedCircuit (F P) (OMsgP N a T d) unit (main N a T d) := by
  elaborate_circuit

/-- **Pull one forest opening.** Sound for any cells: the spec is the channel's guarantee. -/
def circuit : GeneralFormalCircuit (F P) (OMsgP N a T d) unit where
  main := main N a T d
  elaborated := elaborated N a T d
  Spec m _ _ := ForestGTP d m
  ProverAssumptions m _ _ := Opens N a T d m
  ProverSpec _ _ _ := True
  soundness := by
    circuit_proof_start [main, forestChannelP]
    exact h_holds
  completeness := by
    circuit_proof_start [main, forestChannelP]
    exact h_assumptions.ok

end ForestPull

/-! ## Four digest words as 32 bytes -/

/-- Four `DWord`-checked words read as bytes are the words' little-endian bytes. -/
theorem lf_of (o : Vector (Word (F P)) 4) (c0 c1 c2 c3 : U64 (F P))
    (h0 : DWord.Spec o[0] c0) (h1 : DWord.Spec o[1] c1) (h2 : DWord.Spec o[2] c2)
    (h3 : DWord.Spec o[3] c3) :
    digestOf (NVertex.dBytes c0 c1 c2 c3) = wordsBA (o.toList.map Word.toU) := by
  have t : ∀ (w : Word (F P)) (c : U64 (F P)), DWord.Spec w c → G.toU c = w.toU :=
    fun w c h => by rw [← (packV_ok h.1).2, h.2]
  unfold Contract.digestOf NVertex.dBytes
  rw [← Bytes.bytes32_toBA h0.1 h1.1 h2.1 h3.1 0 0 0 0, Leaf.bytes32_eq]
  simp only [t _ _ h0, t _ _ h1, t _ _ h2, t _ _ h3]
  rw [show o.toList.map Word.toU = [o[0].toU, o[1].toU, o[2].toU, o[3].toU] by
    rw [Log.Absorb.toList4]; rfl]

/-! ## One column bound to its root -/

namespace LeafCol

/-- The leaf words' evaluation, entry by entry. -/
theorem eval_getElem (env : Environment (F P)) (V : Vector (Word (Expression (F P))) 8) (k : ℕ)
    (hk : k < 4) :
    ProvableStruct.eval env (#v[V[0], V[1], V[2], V[3]] : Var Leaf.Output (F P))[k] =
      (eval env (#v[V[0], V[1], V[2], V[3]] : Var Leaf.Output (F P)))[k] := by
  rw [← getElem_eval_vector, ProvableStruct.eval_eq_eval]

/-- A 1-vector of cells, evaluated. -/
theorem eval_one {M : TypeMap} [ProvableType M] (env : Environment (F P)) (v : Var M (F P)) :
    eval env (#v[v] : Var (ProvableVector M 1) (F P)) = #v[eval env v] := by
  rw [eval_vector]; simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil]

/-- **Completeness, value level**: the leaf words are `Ok`. -/
theorem ok_of (env : Environment (F P)) (V : Vector (Word (Expression (F P))) 8)
    (h : ∀ k : Fin 4, (eval env (#v[V[0], V[1], V[2], V[3]] : Var Leaf.Output (F P)))[k].Ok) :
    (ProvableStruct.eval env V[0]).Ok ∧ (ProvableStruct.eval env V[1]).Ok ∧
      (ProvableStruct.eval env V[2]).Ok ∧ (ProvableStruct.eval env V[3]).Ok := by
  have g : ∀ k (hk : k < 4),
      (ProvableStruct.eval env (#v[V[0], V[1], V[2], V[3]] : Var Leaf.Output (F P))[k]).Ok :=
    fun k hk => by rw [eval_getElem env V k hk]; exact h ⟨k, hk⟩
  exact ⟨g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide)⟩


theorem eval_dBytes (env : Environment (F P)) (u0 u1 u2 u3 : Var U64 (F P)) :
    (eval env (NVertex.dBytes u0 u1 u2 u3 : Var (fields 32) (F P)) : Vector (F P) 32) =
      NVertex.dBytes (eval env u0) (eval env u1) (eval env u2) (eval env u3) := by
  rw [ProvableType.eval_fields, NVertex.map_dBytes]

/-- The four `DWord` specs on the leaf words, read on the evaluated output vector. -/
theorem dw_of (env : Environment (F P)) (V : Vector (Word (Expression (F P))) 8) (k : ℕ) (hk : k < 4)
    (c : U64 (F P))
    (h : DWord.Spec (ProvableStruct.eval env (#v[V[0], V[1], V[2], V[3]] : Var Leaf.Output (F P))[k]) c) :
    DWord.Spec (eval env (#v[V[0], V[1], V[2], V[3]] : Var Leaf.Output (F P)))[k] c := by
  rw [← eval_getElem env V k hk]; exact h

variable (sh : Fmt.Shape) (a T d W s8 : ℕ) (h4 : 4 ≤ Leaf.L W s8) (h64 : 8 * Leaf.L W s8 < 2 ^ 64)

/-- One slot's cells: configuration digest, the `T` roots, the position bits, the path (`d`
digests, the leaf's sibling first) and the leaf hash's inputs (start, column, salt, index). -/
structure In (F : Type) where
  cfg : Vector F 32
  R : ProvableVector (fields 32) T F
  b : fields a F
  path : ProvableVector (fields 32) d F
  leaf : Leaf.Inputs W s8 F
deriving ProvableStruct

/-- The 1-slot forest opening of a slot with leaf digest `lf`. -/
def msg {F : Type} (x : In a T d W s8 F) (lf : Vector F 32) : OMsgP 1 a T d F :=
  ⟨⟨x.cfg, #v[x.b], #v[lf], x.R⟩, #v[x.path]⟩

def main (x : Var (In a T d W s8) (F P)) : Circuit (F P) Unit := do
  let o ← Leaf.circuit sh W s8 h4 h64 x.leaf
  let c0 ← DWord.circuit o[0]
  let c1 ← DWord.circuit o[1]
  let c2 ← DWord.circuit o[2]
  let c3 ← DWord.circuit o[3]
  ForestPull.circuit 1 a T d (msg a T d W s8 x (NVertex.dBytes c0 c1 c2 c3))

instance elaborated : ElaboratedCircuit (F P) (In a T d W s8) unit (main sh a T d W s8 h4 h64) := by
  elaborate_circuit

/-- **The leaf binding** (forward clause): some leaf digest is the leaf hash of the column and
salt (at every position the index word names) and the forest guarantee holds for it under the
roots `R`. -/
def Spec (x : In a T d W s8 (F P)) : Prop :=
  ∃ lf : Vector (F P) 32, ForestGTP d (msg a T d W s8 x lf) ∧
    ∀ xp : ℕ, x.leaf.idx.value = 2 ^ sh.a + xp →
      digestOf lf = Merkle.leafHash Fmt.formatHash sh (wordsBA (x.leaf.start.toList.map Word.toU)) xp
        (x.leaf.col.toList.map Word.toU, wordsBA (x.leaf.salt.toList.map Word.toU))

/-- The value-level step: the leaf spec, four `DWord` specs and the forest guarantee give `Spec`. -/
theorem spec_of (x : In a T d W s8 (F P)) (o : Leaf.Output (F P)) (c0 c1 c2 c3 : U64 (F P))
    (hL : Leaf.Spec sh x.leaf o) (h0 : DWord.Spec o[0] c0) (h1 : DWord.Spec o[1] c1)
    (h2 : DWord.Spec o[2] c2) (h3 : DWord.Spec o[3] c3)
    (hF : ForestGTP d (msg a T d W s8 x (NVertex.dBytes c0 c1 c2 c3))) :
    Spec sh a T d W s8 x :=
  ⟨_, hF, fun xp hx => by rw [lf_of o c0 c1 c2 c3 h0 h1 h2 h3]; exact hL.2 xp hx⟩

/-- The pulled message, evaluated, is `msg` at the digest bytes. -/
theorem msg_eval (env : Environment (F P)) (u0 u1 u2 u3 : Var U64 (F P)) (vb : Var (fields a) (F P))
    (vp : Var (ProvableVector (fields 32) d) (F P)) (x : In a T d W s8 (F P))
    (hb : Vector.map (Expression.eval env) vb = x.b) (hp : eval env vp = x.path) :
    (⟨⟨x.cfg, eval env (#v[vb] : Var (ProvableVector (fields a) 1) (F P)),
      eval env (#v[NVertex.dBytes u0 u1 u2 u3] : Var (ProvableVector (fields 32) 1) (F P)), x.R⟩,
      eval env (#v[vp] : Var (ProvableVector (ProvableVector (fields 32) d) 1) (F P))⟩ :
        OMsgP 1 a T d (F P)) =
      msg a T d W s8 x (NVertex.dBytes (eval env u0) (eval env u1) (eval env u2) (eval env u3)) := by
  have el := eval_one (M := fields 32) env (NVertex.dBytes u0 u1 u2 u3)
  rw [eval_dBytes env u0 u1 u2 u3] at el
  have eb := eval_one env vb
  rw [ProvableType.eval_fields env vb, hb] at eb
  have ep := eval_one env vp
  rw [hp] at ep
  unfold msg
  rw [el, eb, ep]

/-- **Soundness, value level.** -/
theorem sound_of (env : Environment (F P)) (V : Vector (Word (Expression (F P))) 8)
    (u0 u1 u2 u3 : Var U64 (F P)) (vb : Var (fields a) (F P))
    (vp : Var (ProvableVector (fields 32) d) (F P)) (x : In a T d W s8 (F P))
    (hb : Vector.map (Expression.eval env) vb = x.b) (hp : eval env vp = x.path)
    (hL : Leaf.Spec sh x.leaf (eval env (#v[V[0], V[1], V[2], V[3]] : Var Leaf.Output (F P))))
    (h0 : DWord.Spec (ProvableStruct.eval env V[0]) (eval env u0))
    (h1 : DWord.Spec (ProvableStruct.eval env V[1]) (eval env u1))
    (h2 : DWord.Spec (ProvableStruct.eval env V[2]) (eval env u2))
    (h3 : DWord.Spec (ProvableStruct.eval env V[3]) (eval env u3))
    (hF : ForestGTP d ⟨⟨x.cfg, eval env (#v[vb] : Var (ProvableVector (fields a) 1) (F P)),
      eval env (#v[NVertex.dBytes u0 u1 u2 u3] : Var (ProvableVector (fields 32) 1) (F P)), x.R⟩,
      eval env (#v[vp] : Var (ProvableVector (ProvableVector (fields 32) d) 1) (F P))⟩) :
    Spec sh a T d W s8 x := by
  rw [msg_eval a T d W s8 env u0 u1 u2 u3 vb vp x hb hp] at hF
  exact spec_of sh a T d W s8 x _ _ _ _ _ hL (dw_of env V 0 (by decide) _ h0)
    (dw_of env V 1 (by decide) _ h1) (dw_of env V 2 (by decide) _ h2) (dw_of env V 3 (by decide) _ h3) hF

/-- What the honest prover owes the pull: the slot opens under `R` for the true leaf digest. -/
structure ProverReq (x : In a T d W s8 (F P)) : Prop where
  opens : ∀ lf : Vector (F P) 32, (∀ xp : ℕ, x.leaf.idx.value = 2 ^ sh.a + xp →
      digestOf lf = Merkle.leafHash Fmt.formatHash sh (wordsBA (x.leaf.start.toList.map Word.toU)) xp
        (x.leaf.col.toList.map Word.toU, wordsBA (x.leaf.salt.toList.map Word.toU))) →
    ForestGTP d (msg a T d W s8 x lf)

/-- **Completeness, value level**: the honest leaf digest opens. -/
theorem opens_of (env : Environment (F P)) (V : Vector (Word (Expression (F P))) 8)
    (u0 u1 u2 u3 : Var U64 (F P)) (vb : Var (fields a) (F P))
    (vp : Var (ProvableVector (fields 32) d) (F P)) (x : In a T d W s8 (F P))
    (hb : Vector.map (Expression.eval env) vb = x.b) (hp : eval env vp = x.path)
    (hH : ProverReq sh a T d W s8 x)
    (hL : Leaf.Spec sh x.leaf (eval env (#v[V[0], V[1], V[2], V[3]] : Var Leaf.Output (F P))))
    (h0 : DWord.Spec (ProvableStruct.eval env V[0]) (eval env u0))
    (h1 : DWord.Spec (ProvableStruct.eval env V[1]) (eval env u1))
    (h2 : DWord.Spec (ProvableStruct.eval env V[2]) (eval env u2))
    (h3 : DWord.Spec (ProvableStruct.eval env V[3]) (eval env u3)) :
    ForestPull.Opens 1 a T d ⟨⟨x.cfg, eval env (#v[vb] : Var (ProvableVector (fields a) 1) (F P)),
      eval env (#v[NVertex.dBytes u0 u1 u2 u3] : Var (ProvableVector (fields 32) 1) (F P)), x.R⟩,
      eval env (#v[vp] : Var (ProvableVector (ProvableVector (fields 32) d) 1) (F P))⟩ := by
  rw [msg_eval a T d W s8 env u0 u1 u2 u3 vb vp x hb hp]
  refine ⟨hH.opens _ fun xp hx => ?_⟩
  rw [lf_of _ _ _ _ _ (dw_of env V 0 (by decide) _ h0) (dw_of env V 1 (by decide) _ h1)
    (dw_of env V 2 (by decide) _ h2) (dw_of env V 3 (by decide) _ h3)]
  exact hL.2 xp hx

set_option maxHeartbeats 4000000 in
/-- **One opened column bound to its forest root** (leaf hash, digest bytes, 1-slot forest pull). -/
def circuit : GeneralFormalCircuit (F P) (In a T d W s8) unit where
  main := main sh a T d W s8 h4 h64
  elaborated := elaborated sh a T d W s8 h4 h64
  Spec x _ _ := Spec sh a T d W s8 x
  ProverAssumptions x _ _ := Leaf.Assumptions x.leaf ∧ ProverReq sh a T d W s8 x
  ProverSpec _ _ _ := True
  soundness := by
    circuit_proof_start [main, ForestPull.circuit, Leaf.circuit, DWord.circuit, msg]
    obtain ⟨hL, h0, h1, h2, h3, hF⟩ := h_holds
    exact sound_of sh a T d W s8 env _ _ _ _ _ input_var_b input_var_path
      ⟨input_cfg, input_R, input_b, input_path, ⟨input_leaf_start, input_leaf_col, input_leaf_salt,
        ⟨input_leaf_idx_lo, input_leaf_idx_hi⟩⟩⟩ h_input.2.2.1 h_input.2.2.2.1 hL h0 h1 h2 h3 hF
  completeness := by
    circuit_proof_start [main, ForestPull.circuit, Leaf.circuit, DWord.circuit, msg]
    obtain ⟨hLA, hH⟩ := h_assumptions
    obtain ⟨hL, d0, d1, d2, d3, -⟩ := h_env
    have S := hL hLA
    obtain ⟨o0, o1, o2, o3⟩ := ok_of env.toEnvironment _ S.1
    exact ⟨hLA, o0, o1, o2, o3, opens_of sh a T d W s8 env.toEnvironment _ _ _ _ _ input_var_b
      input_var_path ⟨input_cfg, input_R, input_b, input_path, ⟨input_leaf_start, input_leaf_col,
        input_leaf_salt, ⟨input_leaf_idx_lo, input_leaf_idx_hi⟩⟩⟩ h_input.2.2.1 h_input.2.2.2.1 hH S
      (d0 o0) (d1 o1) (d2 o2) (d3 o3)⟩

end LeafCol

end FlashVerify.Lane.Enc.K2ChunkLeaf
