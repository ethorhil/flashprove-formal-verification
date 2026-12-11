import FlashVerify.Lane.Lookup.K8Rng
import FlashVerify.Lane.Lookup.K8Call
import FlashVerify.Lane.Lookup.K8Col
import FlashVerify.Lane.Lookup.K8Decide
import Johnson.Desc.First.K8.AtS

/-! K8-5: a rho recipe at the cut, and call/column refinement at the door.
The recipe is a component of the full carried-state relation. It carries no
matrix, log, digest of a matrix, or gamma vector. Round authentication and
closed hash-channel balance are obligations of the enclosing K8-C chunk. -/
namespace FlashVerify.Lane.Lookup.K8Consumer
open FlashVerify.E3 FlashVerify.Narrow FlashVerify.Transcript

set_option maxRecDepth 8000
set_option maxHeartbeats 100000
set_option Elab.async false

/-- Public schedule parameters, fixed by the enclosing round. K8 has no
prover message; work/nonce are retained explicitly, never replaced by zero. -/
structure Schedule where
  lab : Nat
  round : Nat
  work : Nat
  nonce : Nat
  count : Nat

/-- The only K8-specific cells at a cut: four two-limb words. -/
abbrev Cut := ProvableVector Word 4

def rhoBytes (rho : Cut (F P)) : ByteArray := Call.wordsBA (rho.toList.map Word.toU)

def row (p : Schedule) (rho : Cut (F P)) : Fmt.Row :=
  Fmt.word p.lab (rhoBytes rho) (p.round + 1) ByteArray.empty .entries p.work p.nonce

def matrix (p : Schedule) (rho : Cut (F P)) : Array Int :=
  (Fmt.drawTrits p.count (row p rho) 0).1.toArray

/-- A functional relation, unlike `Log.splitOf`: the omitted data is rebuilt
from the core. Other state fields remain the enclosing chunk's responsibility. -/
def recipeRel (p : Schedule) (rho : Cut (F P)) (cf : Array Int) : Prop :=
  cf = matrix p rho

/-- The uniqueness field needed by the enclosing `StateRelR`, with equality
unconditional (no collision alternative is needed for a recipe). Keeping
the component independent of Compose avoids importing the full verifier. -/
theorem recipe_unique (p : Schedule) (rho : Cut (F P)) (cf cf' : Array Int)
    (h : recipeRel p rho cf) (h' : recipeRel p rho cf') : cf = cf' :=
  h.trans h'.symm

theorem cut_size : ProvableType.size Cut = 8 := rfl

theorem calls_same_rho (p : Schedule) (rho rho' : Cut (F P))
    (hr : rhoBytes rho = rhoBytes rho') (j : Nat) :
    Fmt.call p.lab (rhoBytes rho) (p.round + 1) ByteArray.empty .entries p.work p.nonce j =
    Fmt.call p.lab (rhoBytes rho') (p.round + 1) ByteArray.empty .entries p.work p.nonce j :=
  K8Rng.call_of_rho Fmt.formatHash ⟨p.lab, rhoBytes rho, p.round⟩
    ⟨p.lab, rhoBytes rho', p.round⟩ ByteArray.empty .entries p.work p.nonce j rfl hr rfl

/-- Every block of an accepted query is the recomputed absolute block,
including the work-dependent offset. No acceptance premise is discarded. -/
theorem query_block (p : Schedule) (rho : Cut (F P)) (K : Nat)
    (next : Fmt.Chain) (bs : Array ByteArray)
    (hq : Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨p.lab, rhoBytes rho, p.round⟩
      ByteArray.empty .entries p.work p.nonce K = some (next, bs))
    (b : Nat) (hb : b < K) :
    bs.getD b ByteArray.empty = Fmt.block p.lab (rhoBytes rho) (p.round + 1)
      ByteArray.empty .entries p.work p.nonce (Fmt.firstBlock p.work + b) := by
  unfold Fmt.Chain.queryW at hq
  split at hq
  · change (if Fmt.passesA p.work _ then some _ else none) = some _ at hq
    split at hq
    · have e := congrArg Prod.snd (Option.some.inj hq)
      dsimp only at e
      rw [← e]
      have hz := Fmt.size_fetchW Fmt.formatHash p.lab (rhoBytes rho) (p.round + 1)
        ByteArray.empty .entries p.work p.nonce (Fmt.firstBlock p.work + K)
      unfold Fmt.msgA
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
      rw [if_pos (by omega)]
      rw [← Array.getD_eq_getD_getElem?]
      exact Fmt.fetchW_getD _ _ _ _ _ _ _ _ _ _ (by omega)
    · contradiction
  · contradiction

theorem query_draw (p : Schedule) (rho : Cut (F P)) (K : Nat)
    (next : Fmt.Chain) (bs : Array ByteArray)
    (hq : Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨p.lab, rhoBytes rho, p.round⟩
      ByteArray.empty .entries p.work p.nonce K = some (next, bs))
    (hK : (p.count + 31) / 32 ≤ 4 * K) :
    (Fmt.drawTrits p.count (Fmt.rowOf bs) 0).1.toArray = matrix p rho := by
  have he : Fmt.drawTrits p.count (Fmt.rowOf bs) 0 =
      Fmt.drawTrits p.count (row p rho) 0 := by
    apply (Fmt.within_drawTrits p.count).reads
    intro t _ ht
    simp only [Nat.zero_add] at ht
    unfold Fmt.rowOf row Fmt.word Fmt.vblock
    rw [query_block p rho K next bs hq (t / 4) (by omega)]
  exact congrArg (fun x : List Int × Nat => x.1.toArray) he

theorem matrix_get (p : Schedule) (rho : Cut (F P)) (t : Nat) (ht : t < p.count) :
    (matrix p rho).getD t 0 = Fmt.tritAt (row p rho (t / 32)) (t % 32) := by
  unfold matrix
  rw [DrawKinds.drawTrits_eq, DrawKinds.tritsOf_eq _ _ (by simp; omega)]
  simp [Array.getD, ht, List.getD_eq_getElem?_getD,
    show t / 32 < (p.count + 31) / 32 by omega]

/-- Generic seat bridge: the drawn trits are authenticated by queryW/drawTrits,
then K8's own decide stores precisely the recipe. -/
theorem decide_recipe {S Cl : Type} (seat : VerifiableInference.Desc.First.K8.Seat S)
    (par : VerifiableInference.Desc.First.K8.Par) (s s' : S) (r : Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (p : Schedule) (rho : Cut (F P))
    (hd : r.drawn.trits.toArray = matrix p rho) :
    ((VerifiableInference.Desc.First.K8.approximateRangeProofDrawKind (Cl := Cl) seat) par).decide
      s [r] gs = .ok s' ↔ K8Decide.Pre seat par s ∧
        seat.lay s (matrix p rho) (VerifiableInference.Desc.First.K8.firstColumns par) = .ok s' := by
  rw [K8Decide.decide_ok_iff, hd]

/-- The actual first-chain seat writes cfF and cfFirst; this is not an
abstract postulate about a seat supplied by the caller. -/
theorem decide_atS {Cl : Type} (par : VerifiableInference.Desc.First.K8.Par)
    (s : VerifiableInference.Desc.First.S) (tl : OnBytes.Model.HTailF2)
    (r : Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (p : Schedule) (rho : Cut (F P))
    (hpre : K8Decide.Pre VerifiableInference.Desc.First.K8.atS par s)
    (htl : s.tl? = some tl) (hd : r.drawn.trits.toArray = matrix p rho) :
    ((VerifiableInference.Desc.First.K8.approximateRangeProofDrawKind (Cl := Cl)
      VerifiableInference.Desc.First.K8.atS) par).decide s [r] gs =
      .ok (s.putTl { tl with cfF := matrix p rho, cfFirst := VerifiableInference.Desc.First.K8.firstColumns par }) := by
  rw [K8Decide.decide_one _ _ _ _ _ hpre, hd]
  simp only [VerifiableInference.Desc.First.K8.atS, htl]

def columnWords (p : Schedule) (rho : Cut (F P)) (c : Nat) : Vector UInt64 4 :=
  K8Call.blockWords (Fmt.block p.lab (rhoBytes rho) (p.round + 1) ByteArray.empty
    .entries p.work p.nonce (Fmt.firstBlock p.work + c))

theorem matrix_column_get (p : Schedule) (rho : Cut (F P)) (c u : Nat)
    (hc : 128 * (c + 1) ≤ p.count) (hu : u < 128) :
    (matrix p rho).getD (128 * c + u) 0 =
      (Fmt.tritsOf (columnWords p rho c).toList 128).getD u 0 := by
  rw [matrix_get _ _ _ (by omega), DrawKinds.tritsOf_eq _ _ (by simp)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, Option.map_some, Option.getD_some]
  have hq : u / 32 < 4 := by omega
  simp [columnWords, K8Call.blockWords, row, Fmt.word, Fmt.vblock,
    hq,
    show (128 * c + u) / 32 / 4 = c by omega,
    show (128 * c + u) / 32 % 4 = u / 32 by omega,
    show (128 * c + u) % 32 = u % 32 by omega]

/-- A full 128-trit column of the recipe, folded by upstream's actual fold. -/
theorem column_fold (p : Schedule) (rho : Cut (F P)) (c : Nat)
    (hc : 128 * (c + 1) ≤ p.count) (v : Array OnBytes.E) (x : Cb.Gl.E)
    (hv : v.size = 128)
    (hx : ∀ u, u < 128 → K8Word.readE (v.getD u OnBytes.zeroE) = x ^ u) :
    K8Word.readE (OnBytes.Model.HTailF2.foldColumn (matrix p rho) (c * 128) 128 v) =
      K8Call.tritsValue (columnWords p rho c).toList x := by
  rw [K8Word.foldColumn_eq _ _ _ _ hv, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro u _
  rw [hx _ u.isLt, Nat.mul_comm c 128, matrix_column_get _ _ _ _ hc u.isLt]

def callInput (p : Schedule) (rho : Cut (F P)) (theta : Ext (F P)) : K8Call.Input 0 (F P) :=
  ⟨⟨rho, #v[], GPull.splitV (UInt64.ofNat p.nonce)⟩, theta⟩

def select (o : K8Call.Output (F P)) (b : Nat) : Ext (F P) :=
  if b % 2 = 0 then o.first else o.second

/-- One call is shared by adjacent columns. `c` is a verifier column index;
`b` is the absolute block index, so work/chain halves are never consumed. -/
theorem call_column (p : Schedule) (rho : Cut (F P)) (theta : Ext (F P))
    (c : Nat) (o : K8Call.Output (F P)) (hn : p.nonce < 2^64)
    (hs : K8Call.Spec p.lab (p.round + 1) p.work ((Fmt.firstBlock p.work + c) / 2)
      (callInput p rho theta) o) :
    toE (select o (Fmt.firstBlock p.work + c)) =
      K8Call.tritsValue (columnWords p rho c).toList (toE theta) := by
  have h := K8Call.spec_tritsOf_wordAt_block _ _ _ _ _ _ hs
    ⟨(Fmt.firstBlock p.work + c) % 2, Nat.mod_lt _ (by decide)⟩
  simpa [select, columnWords, callInput, rhoBytes, (GPull.splitV_ok (p := P) _).2,
    UInt64.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show 2 * ((Fmt.firstBlock p.work + c) / 2) + (Fmt.firstBlock p.work + c) % 2 =
      Fmt.firstBlock p.work + c by omega] using h

/-- The word gadget remains valid at theta = 0 and for a nonzero accumulator;
this reuses the K8-2 bridge without changing its upstream specification. -/
theorem word_step (w : UInt64) (i : K8Word.Input (F P)) (o : Ext (F P))
    (hb : i.bits = K8Word.wordBits w) (hs : K8Word.Spec i o)
    (tl : OnBytes.Model.HTailF2)
    (hf : (K8Word.oneColumn w (toE i.theta)).foldSums 0 = some tl) :
    toE o = toE i.acc * toE i.theta ^ 32 +
      K8Word.readE ((tl.gamX.getD 0 #[]).getD 0 OnBytes.zeroE) :=
  K8Word.spec_foldSums w hb hs tl hf

/-- A successful fold's output columns, for a genuine record rather than a
fresh one-column surrogate. Array bounds and equal vp/vt are explicit. -/
theorem foldSums_columns (tl tl' : OnBytes.Model.HTailF2) (mu c : Nat)
    (hf : tl.foldSums mu = some tl') (hgX : mu < tl.gamX.size) (hgV : mu < tl.gamV.size)
    (hc : c < (tl.mats.getD mu {}).k) (hvt : tl.vt = tl.vp) :
    (tl'.gamX.getD mu #[]).getD c OnBytes.zeroE =
      OnBytes.Model.HTailF2.foldColumn tl.cfF ((tl.cfFirst.getD mu 0 + c) * tl.tau) tl.tau tl.vp ∧
    (tl'.gamV.getD mu #[]).getD c OnBytes.zeroE =
      OnBytes.Model.HTailF2.foldColumn tl.cfF ((tl.cfFirst.getD mu 0 + c) * tl.tau) tl.tau tl.vp := by
  unfold OnBytes.Model.HTailF2.foldSums at hf
  split at hf <;> dsimp only at hf <;> split at hf
  all_goals first
    | contradiction
    | cases Option.some.inj hf
      simp [hvt, Array.getD, hgX, hgV]
      intro hh
      exact (Nat.not_le_of_gt hc hh).elim

theorem foldSums_exists (tl : OnBytes.Model.HTailF2) (mu : Nat) (hm : mu < tl.NM)
    (ht : (if tl.foldTakenF.size != tl.NM then Array.replicate tl.NM false
      else tl.foldTakenF).getD mu true = false) :
    ∃ tl', tl.foldSums mu = some tl' := by
  unfold OnBytes.Model.HTailF2.foldSums
  dsimp only
  rw [ht]
  simp only [Bool.or_false, decide_eq_true_eq, if_neg (by omega : ¬ mu ≥ tl.NM)]
  exact ⟨_, rfl⟩

/-- The consumer theorem: accepted call facts at the saved rho give both
gamma arrays of upstream foldSums. The enclosing row instantiates these
facts using `circuit`; calls are indexed once, then selected by block. -/
theorem consumer_foldSums (p : Schedule) (rho : Cut (F P)) (theta : Ext (F P))
    (tl tl' : OnBytes.Model.HTailF2) (mu c : Nat)
    (hrel : recipeRel p rho tl.cfF) (htau : tl.tau = 128)
    (hf : tl.foldSums mu = some tl') (hgX : mu < tl.gamX.size) (hgV : mu < tl.gamV.size)
    (hc : c < (tl.mats.getD mu {}).k)
    (hcount : 128 * (tl.cfFirst.getD mu 0 + c + 1) ≤ p.count)
    (hvt : tl.vt = tl.vp) (hv : tl.vp.size = 128)
    (hx : ∀ u, u < 128 → K8Word.readE (tl.vp.getD u OnBytes.zeroE) = toE theta ^ u)
    (hn : p.nonce < 2^64) (calls : Nat → K8Call.Output (F P))
    (hs : K8Call.Spec p.lab (p.round + 1) p.work
      ((Fmt.firstBlock p.work + (tl.cfFirst.getD mu 0 + c)) / 2)
      (callInput p rho theta)
      (calls ((Fmt.firstBlock p.work + (tl.cfFirst.getD mu 0 + c)) / 2))) :
    let b := Fmt.firstBlock p.work + (tl.cfFirst.getD mu 0 + c)
    K8Word.readE ((tl'.gamX.getD mu #[]).getD c OnBytes.zeroE) = toE (select (calls (b / 2)) b) ∧
    K8Word.readE ((tl'.gamV.getD mu #[]).getD c OnBytes.zeroE) = toE (select (calls (b / 2)) b) := by
  obtain ⟨hX, hV⟩ := foldSums_columns tl tl' mu c hf hgX hgV hc hvt
  dsimp only
  rw [hX, hV, show tl.cfF = matrix p rho from hrel, htau,
    column_fold p rho _ hcount tl.vp (toE theta) hv hx, call_column p rho theta _ _ hn hs]
  exact ⟨rfl, rfl⟩

def NonzeroSelected (a b : Bool) (o : K8Call.Output (F P)) : Prop :=
  (a = true → toE o.first ≠ 0) ∧ (b = true → toE o.second ≠ 0)

/-- One recomputation row. Only actual verifier columns receive inverse
checks; a discarded chain/work half or final unused half is not constrained
to be nonzero. Each hash call is made once, even when both halves are used. -/
def main (lab i w j : Nat) (a b : Bool) (x : Var (K8Call.Input 0) (F P)) :
    Circuit (F P) (Var K8Call.Output (F P)) := do
  let o ← K8Call.circuit 0 lab i w j (by decide) x
  if a then
    let _ ← K8Col.circuit o.first
  if b then
    let _ ← K8Col.circuit o.second
  return o

instance elaborated (lab i w j : Nat) (a b : Bool) :
    ElaboratedCircuit (F P) (K8Call.Input 0) K8Call.Output (main lab i w j a b) := by
  cases a <;> cases b <;> elaborate_circuit

def Spec (lab i w j : Nat) (a b : Bool) (x : K8Call.Input 0 (F P))
    (o : K8Call.Output (F P)) : Prop :=
  K8Call.Spec lab i w j x o ∧ NonzeroSelected a b o

def Honest (lab i w j : Nat) (a b : Bool) (x : K8Call.Input 0 (F P)) : Prop :=
  Call.Assumptions x.call ∧
    ∀ o, K8Call.Spec lab i w j x o → NonzeroSelected a b o

/-- Selection is a schedule constant, not a prover-chosen enable bit. -/
def used (p : Schedule) (j h : Nat) : Bool :=
  decide (Fmt.firstBlock p.work ≤ 2*j+h ∧ 2*j+h < Fmt.firstBlock p.work + p.count / 128)

theorem spec_nonzero (p : Schedule) (rho : Cut (F P)) (theta : Ext (F P))
    (c : Nat) (hc : 128 * (c + 1) ≤ p.count) (o : K8Call.Output (F P))
    (hs : Spec p.lab (p.round + 1) p.work ((Fmt.firstBlock p.work + c) / 2)
      (used p ((Fmt.firstBlock p.work + c) / 2) 0)
      (used p ((Fmt.firstBlock p.work + c) / 2) 1) (callInput p rho theta) o) :
    toE (select o (Fmt.firstBlock p.work + c)) ≠ 0 := by
  have hb : c < p.count / 128 := by omega
  have hr : (Fmt.firstBlock p.work + c) % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold select
  split
  · apply hs.2.1
    simp only [used, decide_eq_true_eq]
    omega
  · apply hs.2.2
    simp only [used, decide_eq_true_eq]
    omega

theorem soundness (lab i w j : Nat) (a b : Bool) :
    GeneralFormalCircuit.Soundness (F P) (main lab i w j a b)
      (fun _ _ => True) (fun x o _ => Spec lab i w j a b x o) := by
  cases a <;> cases b <;>
    circuit_proof_start [main, K8Call.circuit, K8Col.circuit]
  all_goals simp only [NonzeroSelected, Bool.false_eq_true, false_implies,
    true_implies, and_true, true_and, eq_self]
  · exact h_holds
  · exact ⟨h_holds.1, h_holds.2.1⟩
  · exact ⟨h_holds.1, h_holds.2.1⟩
  · exact ⟨h_holds.1, h_holds.2.1.1, h_holds.2.2.1⟩

theorem completeness (lab i w j : Nat) (a b : Bool) :
    GeneralFormalCircuit.Completeness (F P) (main lab i w j a b)
      (fun x _ _ => Honest lab i w j a b x) (fun _ _ _ => True) := by
  cases a <;> cases b <;>
    circuit_proof_start [main, K8Call.circuit, K8Col.circuit]
  · exact h_assumptions.1
  · exact ⟨h_assumptions.1, (h_assumptions.2 _ (h_env.1 h_assumptions.1)).2 rfl⟩
  · exact ⟨h_assumptions.1, (h_assumptions.2 _ (h_env.1 h_assumptions.1)).1 rfl⟩
  · exact ⟨h_assumptions.1, (h_assumptions.2 _ (h_env.1 h_assumptions.1)).1 rfl,
      (h_assumptions.2 _ (h_env.1 h_assumptions.1)).2 rfl⟩

def circuit (lab i w j : Nat) (a b : Bool) :
    GeneralFormalCircuit (F P) (K8Call.Input 0) K8Call.Output where
  main := main lab i w j a b
  elaborated := elaborated lab i w j a b
  requirementsChannelsLawful := by
    cases a <;> cases b <;> intro input offset <;>
      simp only [main, circuit_norm, seval, K8Call.circuit, K8Col.circuit]
  Spec x o _ := Spec lab i w j a b x o
  ProverAssumptions x _ _ := Honest lab i w j a b x
  soundness := soundness lab i w j a b
  completeness := completeness lab i w j a b

/-- Finish facts transfer to the upstream readEnts check, without assuming
canonical words or silently assuming its table-index reads succeed. -/
theorem consumer_noneIsZero (tl : OnBytes.Model.HTailF2) (fn : OnBytes.Model.HFun)
    (sg tU cols count c : Nat) (minus : OnBytes.E) (gc : Array OnBytes.E)
    (ents out : Array OnBytes.Model.Ent) (b : Bool)
    (hr : tl.readEnts fn sg tU cols minus gc count c ents true = some (out, b))
    (g inv : Nat → Ext (F P))
    (hg : ∀ j, j < count → K8Word.readE (gc.getD (c + j) OnBytes.zeroE) = toE (g j))
    (hs : ∀ j, j < count → K8Col.Spec (g j) (inv j)) : b = true :=
  K8Col.readEnts_noneIsZero tl fn sg tU cols minus gc count c ents out b hr
    (fun j hj => by rw [hg j hj]; exact (hs j hj).1)

/-- Complete matrix-consumer refinement: the real upstream fold succeeds,
and both output arrays contain the circuit values and are nonzero. The
premises retain the upstream shape/taken checks and the theta-powers tie.
No matrix or gam data is part of `Cut`. -/
theorem consumer_sound (p : Schedule) (rho : Cut (F P)) (theta : Ext (F P))
    (tl : OnBytes.Model.HTailF2) (mu : Nat)
    (hrel : recipeRel p rho tl.cfF) (htau : tl.tau = 128)
    (hm : mu < tl.NM)
    (ht : (if tl.foldTakenF.size != tl.NM then Array.replicate tl.NM false
      else tl.foldTakenF).getD mu true = false)
    (hgX : mu < tl.gamX.size) (hgV : mu < tl.gamV.size)
    (hcount : 128 * (tl.cfFirst.getD mu 0 + (tl.mats.getD mu {}).k) ≤ p.count)
    (hvt : tl.vt = tl.vp) (hv : tl.vp.size = 128)
    (hx : ∀ u, u < 128 → K8Word.readE (tl.vp.getD u OnBytes.zeroE) = toE theta ^ u)
    (hn : p.nonce < 2^64) (calls : Nat → K8Call.Output (F P))
    (hs : ∀ c, c < (tl.mats.getD mu {}).k →
      let j := (Fmt.firstBlock p.work + (tl.cfFirst.getD mu 0 + c)) / 2
      Spec p.lab (p.round + 1) p.work j (used p j 0) (used p j 1)
        (callInput p rho theta) (calls j)) :
    ∃ tl', tl.foldSums mu = some tl' ∧ ∀ c, c < (tl.mats.getD mu {}).k →
      let b := Fmt.firstBlock p.work + (tl.cfFirst.getD mu 0 + c)
      K8Word.readE ((tl'.gamX.getD mu #[]).getD c OnBytes.zeroE) = toE (select (calls (b/2)) b) ∧
      K8Word.readE ((tl'.gamV.getD mu #[]).getD c OnBytes.zeroE) = toE (select (calls (b/2)) b) ∧
      K8Word.readE ((tl'.gamV.getD mu #[]).getD c OnBytes.zeroE) ≠ 0 := by
  obtain ⟨tl', hf⟩ := foldSums_exists tl mu hm ht
  refine ⟨tl', hf, fun c hc => ?_⟩
  have hbound : 128 * (tl.cfFirst.getD mu 0 + c + 1) ≤ p.count := by omega
  have hf' := consumer_foldSums p rho theta tl tl' mu c hrel htau hf hgX hgV hc
    hbound hvt hv hx hn calls (hs c hc).1
  refine ⟨hf'.1, hf'.2, ?_⟩
  rw [hf'.2]
  exact spec_nonzero p rho theta _ hbound _ (hs c hc)

end FlashVerify.Lane.Lookup.K8Consumer
