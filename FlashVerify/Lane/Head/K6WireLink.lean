import FlashVerify.Lane.Head.K6WireTape
import FlashVerify.Lane.Head.K11WireSound

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K6-W (3): the link row (K6's reader item cells to K6's transcript cells)

The K11-W link (`K11WireLink.lean`, `K11WireSound.lean` §1) for K6's 82 rounds:

* `El3`: three message words are bytes, read as canonical field cells, and those cells are an
  element cell (`El3Spec`; K11's `ElL` on three word cells);
* `ElsL n k`: words `3j, 3j+1, 3j+2` spell element `j`, for `j < k` (`ElsSpec`, `El3` per element);
* `VecEq k`: two vectors of element cells are equal (`ExtEq` per element; ZERO's point);
* `SumLk`: one masked sumcheck's link without its eps message (eps, the plain rounds by K11's
  `PlainL`, Y's two coefficients, beta, **beta not 0** by `NzInv`, the end values);
* `tlC6`: the link row; its spec is `TSpec6` (`tl6Soundness`).

**beta not 0** (the design decision in `docs/lanes/head/K6-D-premises.md`, "TapeLink6 port"): the
tape rule also asks that a PSC Y round's drawn element is not 0; the link row checks it on the
transcript cell `beta` (which `ExtEq` ties to Y's drawn cell) with `NzInv` (3 witness cells, 3
constraints, soundness with no assumption). `NzInv` here is a copy of `Lane.Layers.HA.NonZero.NzInv`
(`E3.invMain` with the spec `a ≠ 0 ∧ c = a⁻¹`): importing that file pulls the HA row chain into the
Head lane's build for one 3-cell gadget.
-/

namespace FlashVerify.Lane.Head.K6Wire

open FlashVerify.Contract
open FlashVerify.Narrow (Word packV_ok)
open FlashVerify.E3 (Ext toE)
open FlashVerify.Transcript.Draws (DrawL DrawLSpec)
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.HaLocal (RndC)
open FlashVerify.Lane.Head.K11Wire (RCd el0 ElSpec PlSpec PlPre ExtEq PlainL PlIn EqIn
  u64OfF_toNat ev_getElem ev_el0)
open FlashVerify.Lane.Head.K6Hear (TrC SumC)
open VerifiableInference.Desc.Kinds (Round)

/-! ## 0. `NzInv`: not 0 (copy of `Lane.Layers.HA.NonZero.NzInv`) -/

section Nz

open FlashVerify.E3 (invMain invElaborated mulExpr inv_completeness)

theorem nzInv_gsoundness :
    GeneralFormalCircuit.Soundness (Input := Ext) (Output := Ext) (F P) invMain
      (fun _ _ => True) (fun a c _ => toE a ≠ 0 ∧ toE c = (toE a)⁻¹) := by
  circuit_proof_start [invMain, mulExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  have hm : toE ⟨input_c0, input_c1, input_c2⟩ *
      toE ⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ = 1 := by
    apply Code.Cubic.ext
    · simp only [toE, Code.Cubic.mul_c0, Code.Cubic.one_c0]; exact h0
    · simp only [toE, Code.Cubic.mul_c1, Code.Cubic.one_c1]; exact h1
    · simp only [toE, Code.Cubic.mul_c2, Code.Cubic.one_c2]; exact h2
  refine ⟨fun hz => ?_, eq_inv_of_mul_eq_one_right hm⟩
  rw [hz, zero_mul] at hm
  exact zero_ne_one hm

theorem nzInv_gcompleteness :
    GeneralFormalCircuit.Completeness (Input := Ext) (Output := Ext) (F P) invMain
      (fun a _ _ => toE a ≠ 0) (fun _ _ _ => True) := by
  intro i₀ env a_var hw a ha hnz
  exact ⟨inv_completeness i₀ env a_var hw a ha hnz, trivial⟩

/-- **`NzInv`**: `c = a⁻¹` and `a ≠ 0` (3 cells, degree 2); soundness has no assumption. -/
def NzInv : GeneralFormalCircuit (F P) Ext Ext where
  main := invMain
  elaborated := invElaborated
  Spec a c _ := toE a ≠ 0 ∧ toE c = (toE a)⁻¹
  ProverAssumptions a _ _ := toE a ≠ 0
  ProverSpec _ _ _ := True
  soundness := nzInv_gsoundness
  completeness := nzInv_gcompleteness

end Nz

/-! ## 1. Three words to an element cell -/

/-- `El3`'s input: three message words and the element cell. -/
structure W3In (F : Type) where
  w0 : Word F
  w1 : Word F
  w2 : Word F
  x : Ext F
deriving ProvableStruct

/-- The three words spell the cell (as `extWordsOf`). -/
def El3Spec (w0 w1 w2 : Word (F P)) (x : Ext (F P)) : Prop :=
  extWordsOf x = (w0.toU, w1.toU, w2.toU)

/-- An honest prover's words: bytes, below `P`, spelling the cell. -/
def El3Pre (w0 w1 w2 : Word (F P)) (x : Ext (F P)) : Prop :=
  (w0.Ok ∧ w0.toU.toNat < P) ∧ (w1.Ok ∧ w1.toU.toNat < P) ∧ (w2.Ok ∧ w2.toU.toNat < P) ∧
    El3Spec w0 w1 w2 x

section El3

def el3Main (i : Var W3In (F P)) : Circuit (F P) Unit := do
  let _ ← FlashVerify.Narrow.DWord.circuit i.w0
  let _ ← FlashVerify.Narrow.DWord.circuit i.w1
  let _ ← FlashVerify.Narrow.DWord.circuit i.w2
  let c0 ← DrawL i.w0
  let c1 ← DrawL i.w1
  let c2 ← DrawL i.w2
  assertZero (c0 - i.x.c0)
  assertZero (c1 - i.x.c1)
  assertZero (c2 - i.x.c2)

instance el3Elaborated : ElaboratedCircuit (F P) W3In unit el3Main := by
  elaborate_circuit

theorem el3Soundness : GeneralFormalCircuit.Soundness (Input := W3In) (Output := unit) (F P)
    el3Main (fun _ _ => True) (fun i _ _ => El3Spec i.w0 i.w1 i.w2 i.x) := by
  circuit_proof_start [el3Main, FlashVerify.Narrow.DWord.circuit, FlashVerify.Narrow.DWord.Spec,
    DrawL, DrawLSpec, El3Spec]
  obtain ⟨⟨n0, p0⟩, ⟨n1, p1⟩, ⟨n2, p2⟩, q0, q1, q2, a0, a1, a2⟩ := h_holds
  have o0 := p0 ▸ (packV_ok n0).1
  have o1 := p1 ▸ (packV_ok n1).1
  have o2 := p2 ▸ (packV_ok n2).1
  obtain ⟨-, v0⟩ := q0 o0
  obtain ⟨-, v1⟩ := q1 o1
  obtain ⟨-, v2⟩ := q2 o2
  simp only [extWordsOf, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat, ← sub_eq_zero.mp a0]; exact v0
  · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat, ← sub_eq_zero.mp a1]; exact v1
  · apply UInt64.toNat_inj.mp; rw [u64OfF_toNat, ← sub_eq_zero.mp a2]; exact v2

theorem el3Completeness : GeneralFormalCircuit.Completeness (Input := W3In) (Output := unit) (F P)
    el3Main (fun i _ _ => El3Pre i.w0 i.w1 i.w2 i.x) (fun _ _ _ => True) := by
  circuit_proof_start [el3Main, FlashVerify.Narrow.DWord.circuit, FlashVerify.Narrow.DWord.Spec,
    DrawL, DrawLSpec, El3Spec, El3Pre]
  obtain ⟨⟨o0, l0⟩, ⟨o1, l1⟩, ⟨o2, l2⟩, hx⟩ := h_assumptions
  obtain ⟨-, -, -, q0, q1, q2⟩ := h_env
  have v0 := (q0 ⟨o0, l0⟩).2.2
  have v1 := (q1 ⟨o1, l1⟩).2.2
  have v2 := (q2 ⟨o2, l2⟩).2.2
  simp only [extWordsOf, Prod.mk.injEq] at hx
  obtain ⟨x0, x1, x2⟩ := hx
  have c0 := congrArg UInt64.toNat x0
  rw [u64OfF_toNat] at c0
  have c1 := congrArg UInt64.toNat x1
  rw [u64OfF_toNat] at c1
  have c2 := congrArg UInt64.toNat x2
  rw [u64OfF_toNat] at c2
  refine ⟨o0, o1, o2, ⟨o0, l0⟩, ⟨o1, l1⟩, ⟨o2, l2⟩, ?_, ?_, ?_⟩
  · rw [sub_eq_zero]; exact ZMod.val_injective _ (v0.trans c0.symm)
  · rw [sub_eq_zero]; exact ZMod.val_injective _ (v1.trans c1.symm)
  · rw [sub_eq_zero]; exact ZMod.val_injective _ (v2.trans c2.symm)

/-- **Three words to an element cell** (24 byte cells, 3 `DrawL` cells, 3 constraints). -/
def El3 : GeneralFormalCircuit (F P) W3In unit where
  main := el3Main
  elaborated := el3Elaborated
  Spec i _ _ := El3Spec i.w0 i.w1 i.w2 i.x
  ProverAssumptions i _ _ := El3Pre i.w0 i.w1 i.w2 i.x
  soundness := el3Soundness
  completeness := el3Completeness

end El3

/-! ## 2. Words to `k` elements -/

/-- `ElsL`'s input: the message words and the element cells. -/
structure ElsIn (n k : ℕ) (F : Type) where
  w : Vector (Word F) n
  xs : Vector (Ext F) k
deriving ProvableStruct

/-- Element `j`'s three words and cell. -/
def w3s {α : Type} {n k : ℕ} (hk : 3 * k ≤ n) (w : Vector (Word α) n) (xs : Vector (Ext α) k) :
    Vector (W3In α) k :=
  Vector.ofFn fun j => ⟨w[3 * j.val]'(by omega), w[3 * j.val + 1]'(by omega),
    w[3 * j.val + 2]'(by omega), xs[j.val]⟩

theorem getD_w {n : ℕ} (v : Vector (Word (F P)) n) (i : ℕ) (hi : i < n) :
    (v.toList.map wordOf).getD i 0 = (v[i]'hi).toU := by
  simp [List.getD_eq_getElem?_getD, hi, wordOf]

/-- `ElsSpec` from each element's three words. -/
theorem els_of {n k : ℕ} (hk : 3 * k ≤ n) (v : Vector (Word (F P)) n) (xs : Vector (Ext (F P)) k)
    (h : ∀ j (hj : j < k), El3Spec (v[3 * j]'(by omega)) (v[3 * j + 1]'(by omega))
      (v[3 * j + 2]'(by omega)) xs[j]) :
    ElsSpec v xs := by
  intro j hj
  rw [getD_w v _ (by omega), getD_w v _ (by omega), getD_w v _ (by omega)]
  exact h j hj

/-- An honest prover's words for `k` elements. -/
def ElsPre {n k : ℕ} (hk : 3 * k ≤ n) (v : Vector (Word (F P)) n) (xs : Vector (Ext (F P)) k) :
    Prop :=
  ∀ j (hj : j < k), El3Pre (v[3 * j]'(by omega)) (v[3 * j + 1]'(by omega))
    (v[3 * j + 2]'(by omega)) xs[j]

section Els

variable (n k : ℕ) (hk : 3 * k ≤ n)

instance instInhW3 : Inhabited (Var W3In (F P)) := ⟨varFromOffset W3In 0⟩

def elsMain (i : Var (ElsIn n k) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach (w3s hk i.w i.xs) fun x => El3 x

instance elsElaborated : ElaboratedCircuit (F P) (ElsIn n k) unit (elsMain n k hk) := by
  elaborate_circuit

theorem elsSoundness : GeneralFormalCircuit.Soundness (Input := ElsIn n k) (Output := unit) (F P)
    (elsMain n k hk) (fun _ _ => True) (fun i _ _ => ElsSpec i.w i.xs) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, elsMain, El3, w3s, Vector.getElem_ofFn, ev_getElem] at h_holds ⊢
  exact els_of hk _ _ fun j hj => h_holds ⟨j, hj⟩

theorem elsCompleteness :
    GeneralFormalCircuit.Completeness (Input := ElsIn n k) (Output := unit) (F P)
      (elsMain n k hk) (fun i _ _ => ElsPre hk i.w i.xs) (fun _ _ _ => True) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm] at h_assumptions
  simp only [circuit_norm, elsMain, El3, w3s, Vector.getElem_ofFn, ev_getElem] at h_env ⊢
  exact fun j => h_assumptions j.val j.isLt

/-- **Words to `k` element cells** (`El3` per element). -/
def ElsL : GeneralFormalCircuit (F P) (ElsIn n k) unit where
  main := elsMain n k hk
  elaborated := elsElaborated n k hk
  Spec i _ _ := ElsSpec i.w i.xs
  ProverAssumptions i _ _ := ElsPre hk i.w i.xs
  soundness := elsSoundness n k hk
  completeness := elsCompleteness n k hk

end Els

/-! ## 3. Two vectors of element cells are equal -/

/-- `VecEq`'s input. -/
structure VEqIn (k : ℕ) (F : Type) where
  a : Vector (Ext F) k
  b : Vector (Ext F) k
deriving ProvableStruct

/-- The pairs. -/
def eqs {α : Type} {k : ℕ} (a b : Vector (Ext α) k) : Vector (EqIn α) k :=
  Vector.ofFn fun j => ⟨a[j.val], b[j.val]⟩

section VEq

variable (k : ℕ)

instance instInhEq : Inhabited (Var EqIn (F P)) := ⟨varFromOffset EqIn 0⟩

def veqMain (i : Var (VEqIn k) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach (eqs i.a i.b) fun x => ExtEq x

instance veqElaborated : ElaboratedCircuit (F P) (VEqIn k) unit (veqMain k) := by
  elaborate_circuit

theorem veqSoundness : GeneralFormalCircuit.Soundness (Input := VEqIn k) (Output := unit) (F P)
    (veqMain k) (fun _ _ => True) (fun i _ _ => i.a = i.b) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, veqMain, ExtEq, eqs, Vector.getElem_ofFn, ev_getElem] at h_holds ⊢
  exact Vector.ext fun j hj => h_holds ⟨j, hj⟩

theorem veqCompleteness : GeneralFormalCircuit.Completeness (Input := VEqIn k) (Output := unit) (F P)
    (veqMain k) (fun i _ _ => i.a = i.b) (fun _ _ _ => True) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm] at h_assumptions
  simp only [circuit_norm, veqMain, ExtEq, eqs, Vector.getElem_ofFn, ev_getElem] at h_env ⊢
  intro j
  first | (simp only [h_assumptions]; done) | exact congrArg (fun v => v[j.val]) h_assumptions | simp [h_assumptions]

/-- **Two vectors of element cells are equal** (`ExtEq` per element). -/
def VecEq : GeneralFormalCircuit (F P) (VEqIn k) unit where
  main := veqMain k
  elaborated := veqElaborated k
  Spec i _ _ := i.a = i.b
  ProverAssumptions i _ _ := i.a = i.b
  soundness := veqSoundness k
  completeness := veqCompleteness k

end VEq

/-! ## 4. One masked sumcheck's link (without its eps message) -/

section Sum

variable {w : ℕ}

theorem hmE1 : 3 * 1 ≤ msgWords (dR w (rE 1)) := by simp [msgWords, dR, rE, Round.entry]
theorem hmE2 : 3 * 2 ≤ msgWords (dR w (rE 2)) := by simp [msgWords, dR, rE, Round.entry]
theorem hmP6 : 6 ≤ msgWords (dR w rP) := by simp [msgWords, dR, rP, Round.entry]
theorem hmY6 : 3 * 2 ≤ msgWords (dR w rY) := by simp [msgWords, dR, rY, Round.entry]
theorem hmV6 (m : ℕ) : 3 * m ≤ msgWords (dR w (rV m)) := by
  simp [msgWords, dR, rV, Round.entry]; omega
theorem hmB (k : ℕ) : 3 * k ≤ msgWords (dR w (rB k)) := by
  simp [msgWords, dR, rB, Round.entry]; omega

/-- `SumLk`'s input: a sumcheck's reader cells and its transcript cells. -/
structure SlIn (H X : TypeMap) (F : Type) where
  h : H F
  x : X F
deriving ProvableStruct

/-- **What `SumLk` proves** (`SumL` without the eps message). -/
structure SumLr {s n m : ℕ} (h : SumRd w s n m (F P)) (x : SumC n m (F P)) : Prop where
  eps : el0 h.e.drawn.elems = x.eps
  p : ∀ k (hk : k < n), PlSpec hmP6 h.p[k].msg (el0 h.p[k].drawn.elems) x.rs[k]
  y : ElsSpec h.y.msg x.y
  beta : el0 h.y.drawn.elems = x.beta
  nz : toE x.beta ≠ 0
  v : ElsSpec h.v.msg x.vals

/-- An honest prover's sumcheck link cells. -/
structure SumLrPre {s n m : ℕ} (h : SumRd w s n m (F P)) (x : SumC n m (F P)) : Prop where
  eps : el0 h.e.drawn.elems = x.eps
  p : ∀ k (hk : k < n), PlPre hmP6 h.p[k].msg (el0 h.p[k].drawn.elems) x.rs[k]
  y : ElsPre hmY6 h.y.msg x.y
  beta : el0 h.y.drawn.elems = x.beta
  nz : toE x.beta ≠ 0
  v : ElsPre (hmV6 m) h.v.msg x.vals

instance instInhPl6 {n : ℕ} : Inhabited (Var (PlIn n) (F P)) := ⟨varFromOffset (PlIn n) 0⟩

/-- The plain rounds' link inputs. -/
def plIns6 {α : Type} {n : ℕ} (p : Vector (RCd (dR w rP) α) n) (rs : Vector (RndC α) n) :
    Vector (PlIn (msgWords (dR w rP)) α) n :=
  Vector.ofFn fun k => ⟨p[k.val].msg, el0 p[k.val].drawn.elems, rs[k.val]⟩

variable (w) (s n m : ℕ)

def slMain (i : Var (SlIn (SumRd w s n m) (SumC n m)) (F P)) : Circuit (F P) Unit := do
  ExtEq ⟨el0 i.h.e.drawn.elems, i.x.eps⟩
  Circuit.forEach (plIns6 i.h.p i.x.rs) fun x => PlainL _ hmP6 x
  ElsL _ 2 hmY6 ⟨i.h.y.msg, i.x.y⟩
  ExtEq ⟨el0 i.h.y.drawn.elems, i.x.beta⟩
  let _ ← NzInv i.x.beta
  ElsL _ m (hmV6 m) ⟨i.h.v.msg, i.x.vals⟩

instance slElaborated :
    ElaboratedCircuit (F P) (SlIn (SumRd w s n m) (SumC n m)) unit (slMain w s n m) := by
  elaborate_circuit

theorem slSoundness :
    GeneralFormalCircuit.Soundness (Input := SlIn (SumRd w s n m) (SumC n m)) (Output := unit)
      (F P) (slMain w s n m) (fun _ _ => True) (fun i _ _ => SumLr i.h i.x) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, slMain, ExtEq, PlainL, ElsL, NzInv, plIns6,
    Vector.getElem_ofFn, ev_el0, ev_getElem] at h_holds ⊢
  obtain ⟨h1, h2, h3, h4, ⟨h5, -⟩, h6⟩ := h_holds
  exact ⟨h1, fun k hk => h2 ⟨k, hk⟩, h3, h4, h5, h6⟩

theorem slCompleteness :
    GeneralFormalCircuit.Completeness (Input := SlIn (SumRd w s n m) (SumC n m)) (Output := unit)
      (F P) (slMain w s n m) (fun i _ _ => SumLrPre i.h i.x) (fun _ _ _ => True) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm] at h_assumptions
  simp only [circuit_norm, slMain, ExtEq, PlainL, ElsL, NzInv, plIns6,
    Vector.getElem_ofFn, ev_el0, ev_getElem] at h_env ⊢
  exact ⟨h_assumptions.eps, fun k => h_assumptions.p k.val k.isLt, h_assumptions.y,
    h_assumptions.beta, h_assumptions.nz, h_assumptions.v⟩

/-- **One masked sumcheck's link** (eps, plain rounds, Y, beta not 0, the end values). -/
def SumLk : GeneralFormalCircuit (F P) (SlIn (SumRd w s n m) (SumC n m)) unit where
  main := slMain w s n m
  elaborated := slElaborated w s n m
  Spec i _ _ := SumLr i.h i.x
  ProverAssumptions i _ _ := SumLrPre i.h i.x
  soundness := slSoundness w s n m
  completeness := slCompleteness w s n m

end Sum

/-! ## 5. Value lemmas: the link's pieces give `SumL` -/

section Values

variable {w : ℕ}

theorem pl_els {n : ℕ} (hn : 6 ≤ n) (v : Vector (Word (F P)) n) (dr : Ext (F P)) (r : RndC (F P))
    (h : PlSpec hn v dr r) : ElsSpec v r.sent ∧ dr = r.r := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨els_of (by omega) v r.sent fun j hj => ?_, h2⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact h0
  · exact h1

theorem els_one {n : ℕ} (hn : 3 * 1 ≤ n) (v : Vector (Word (F P)) n) (a : Ext (F P))
    (h : El3Spec (v[0]'(by omega)) (v[1]'(by omega)) (v[2]'(by omega)) a) : ElsSpec v #v[a] :=
  els_of hn v _ fun j hj => by
    rcases (show j = 0 by omega) with rfl
    exact h

theorem els_two {n : ℕ} (hn : 3 * 2 ≤ n) (v : Vector (Word (F P)) n) (a b : Ext (F P))
    (ha : El3Spec (v[0]'(by omega)) (v[1]'(by omega)) (v[2]'(by omega)) a)
    (hb : El3Spec (v[3]'(by omega)) (v[4]'(by omega)) (v[5]'(by omega)) b) :
    ElsSpec v #v[a, b] :=
  els_of hn v _ fun j hj => by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact ha
    · exact hb

theorem sumL_of {s n m : ℕ} {h : SumRd w s n m (F P)} {x : SumC n m (F P)}
    {xe : Vector (Ext (F P)) s} (he : ElsSpec h.e.msg xe) (hl : SumLr h x) : SumL h x xe where
  e := he
  eps := hl.eps
  p k hk := pl_els _ _ _ _ (hl.p k hk)
  y := hl.y
  beta := hl.beta
  nz := hl.nz
  v := hl.v

end Values

/-! ## 6. The link row -/

section Link

variable (w lt lPd : ℕ)

/-- `tlC6`'s input (`TapeLink6`'s `TlIn` with no cells of its own). -/
abbrev TlIn6 : TypeMap :=
  FlashVerify.Lane.Head.K6Hear.TlIn (RdC6 w lt lPd) unit (TrC lt (lPd + lt) (lt + lPd))

def tlMain6 (i : Var (TlIn6 w lt lPd) (F P)) : Circuit (F P) Unit := do
  VecEq lt ⟨i.rd.z.drawn.elems, i.tr.pV⟩
  ElsL _ 9 (hmB 9) ⟨i.rd.b9.msg, i.tr.W⟩
  ExtEq ⟨el0 i.rd.b9.drawn.elems, i.tr.gam⟩
  -- the level: eps sends the mask's sum
  El3 ⟨i.rd.sq.e.msg[0]'(by have := @hmE1 w; omega), i.rd.sq.e.msg[1]'(by have := @hmE1 w; omega),
    i.rd.sq.e.msg[2]'(by have := @hmE1 w; omega), i.tr.sq.mu⟩
  SumLk w 1 (lPd + lt) 2 ⟨i.rd.sq, i.tr.sq⟩
  ExtEq ⟨el0 i.rd.ln.drawn.elems, i.tr.down⟩
  ElsL _ 7 (hmB 7) ⟨i.rd.b7.msg, i.tr.Pv⟩
  ExtEq ⟨el0 i.rd.b7.drawn.elems, i.tr.om⟩
  -- the three sumchecks: eps sends the claimed sum and the mask's sum
  El3 ⟨i.rd.pr.e.msg[0]'(by have := @hmE2 w; omega), i.rd.pr.e.msg[1]'(by have := @hmE2 w; omega),
    i.rd.pr.e.msg[2]'(by have := @hmE2 w; omega), i.tr.pr.cl⟩
  El3 ⟨i.rd.pr.e.msg[3]'(by have := @hmE2 w; omega), i.rd.pr.e.msg[4]'(by have := @hmE2 w; omega),
    i.rd.pr.e.msg[5]'(by have := @hmE2 w; omega), i.tr.pr.mu⟩
  SumLk w 2 lt 4 ⟨i.rd.pr, i.tr.pr⟩
  El3 ⟨i.rd.nm.e.msg[0]'(by have := @hmE2 w; omega), i.rd.nm.e.msg[1]'(by have := @hmE2 w; omega),
    i.rd.nm.e.msg[2]'(by have := @hmE2 w; omega), i.tr.nm.cl⟩
  El3 ⟨i.rd.nm.e.msg[3]'(by have := @hmE2 w; omega), i.rd.nm.e.msg[4]'(by have := @hmE2 w; omega),
    i.rd.nm.e.msg[5]'(by have := @hmE2 w; omega), i.tr.nm.mu⟩
  SumLk w 2 lt 2 ⟨i.rd.nm, i.tr.nm⟩
  El3 ⟨i.rd.lg.e.msg[0]'(by have := @hmE2 w; omega), i.rd.lg.e.msg[1]'(by have := @hmE2 w; omega),
    i.rd.lg.e.msg[2]'(by have := @hmE2 w; omega), i.tr.lg.cl⟩
  El3 ⟨i.rd.lg.e.msg[3]'(by have := @hmE2 w; omega), i.rd.lg.e.msg[4]'(by have := @hmE2 w; omega),
    i.rd.lg.e.msg[5]'(by have := @hmE2 w; omega), i.tr.lg.mu⟩
  SumLk w 2 (lt + lPd) 2 ⟨i.rd.lg, i.tr.lg⟩

instance tlElaborated6 : ElaboratedCircuit (F P) (TlIn6 w lt lPd) unit (tlMain6 w lt lPd) := by
  elaborate_circuit

/-- What the link row's sub-circuits prove, as they come out of the circuit. -/
structure TRaw6 (rd : RdC6 w lt lPd (F P)) (tr : TrC lt (lPd + lt) (lt + lPd) (F P)) : Prop where
  pV : rd.z.drawn.elems = tr.pV
  W : ElsSpec rd.b9.msg tr.W
  gam : el0 rd.b9.drawn.elems = tr.gam
  sqE : El3Spec (rd.sq.e.msg[0]'(by have := @hmE1 w; omega))
    (rd.sq.e.msg[1]'(by have := @hmE1 w; omega)) (rd.sq.e.msg[2]'(by have := @hmE1 w; omega))
    tr.sq.mu
  sq : SumLr rd.sq tr.sq
  down : el0 rd.ln.drawn.elems = tr.down
  Pv : ElsSpec rd.b7.msg tr.Pv
  om : el0 rd.b7.drawn.elems = tr.om
  prC : El3Spec (rd.pr.e.msg[0]'(by have := @hmE2 w; omega))
    (rd.pr.e.msg[1]'(by have := @hmE2 w; omega)) (rd.pr.e.msg[2]'(by have := @hmE2 w; omega))
    tr.pr.cl
  prM : El3Spec (rd.pr.e.msg[3]'(by have := @hmE2 w; omega))
    (rd.pr.e.msg[4]'(by have := @hmE2 w; omega)) (rd.pr.e.msg[5]'(by have := @hmE2 w; omega))
    tr.pr.mu
  pr : SumLr rd.pr tr.pr
  nmC : El3Spec (rd.nm.e.msg[0]'(by have := @hmE2 w; omega))
    (rd.nm.e.msg[1]'(by have := @hmE2 w; omega)) (rd.nm.e.msg[2]'(by have := @hmE2 w; omega))
    tr.nm.cl
  nmM : El3Spec (rd.nm.e.msg[3]'(by have := @hmE2 w; omega))
    (rd.nm.e.msg[4]'(by have := @hmE2 w; omega)) (rd.nm.e.msg[5]'(by have := @hmE2 w; omega))
    tr.nm.mu
  nm : SumLr rd.nm tr.nm
  lgC : El3Spec (rd.lg.e.msg[0]'(by have := @hmE2 w; omega))
    (rd.lg.e.msg[1]'(by have := @hmE2 w; omega)) (rd.lg.e.msg[2]'(by have := @hmE2 w; omega))
    tr.lg.cl
  lgM : El3Spec (rd.lg.e.msg[3]'(by have := @hmE2 w; omega))
    (rd.lg.e.msg[4]'(by have := @hmE2 w; omega)) (rd.lg.e.msg[5]'(by have := @hmE2 w; omega))
    tr.lg.mu
  lg : SumLr rd.lg tr.lg

variable {w lt lPd} in
/-- The sub-circuits' specs give `TSpec6`. -/
theorem tspec6_of {rd : RdC6 w lt lPd (F P)} {tr : TrC lt (lPd + lt) (lt + lPd) (F P)}
    (h : TRaw6 w lt lPd rd tr) : TSpec6 rd tr where
  pV := h.pV
  W := h.W
  gam := h.gam
  sq := sumL_of (els_one hmE1 _ _ h.sqE) h.sq
  down := h.down
  Pv := h.Pv
  om := h.om
  pr := sumL_of (els_two hmE2 _ _ _ h.prC h.prM) h.pr
  nm := sumL_of (els_two hmE2 _ _ _ h.nmC h.nmM) h.nm
  lg := sumL_of (els_two hmE2 _ _ _ h.lgC h.lgM) h.lg

set_option maxHeartbeats 4000000 in
theorem tl6Soundness :
    GeneralFormalCircuit.Soundness (Input := TlIn6 w lt lPd) (Output := unit) (F P)
      (tlMain6 w lt lPd) (fun _ _ => True) (fun i _ _ => TSpec6 i.rd i.tr) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, tlMain6, VecEq, ElsL, ExtEq, El3, SumLk, ev_el0, ev_getElem]
    at h_holds ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    h_holds
  exact tspec6_of ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

/-- An honest prover's reader and transcript cells. -/
structure TPre6 (rd : RdC6 w lt lPd (F P)) (tr : TrC lt (lPd + lt) (lt + lPd) (F P)) : Prop where
  pV : rd.z.drawn.elems = tr.pV
  W : ElsPre (hmB 9) rd.b9.msg tr.W
  gam : el0 rd.b9.drawn.elems = tr.gam
  sqE : El3Pre (rd.sq.e.msg[0]'(by have := @hmE1 w; omega))
    (rd.sq.e.msg[1]'(by have := @hmE1 w; omega)) (rd.sq.e.msg[2]'(by have := @hmE1 w; omega))
    tr.sq.mu
  sq : SumLrPre rd.sq tr.sq
  down : el0 rd.ln.drawn.elems = tr.down
  Pv : ElsPre (hmB 7) rd.b7.msg tr.Pv
  om : el0 rd.b7.drawn.elems = tr.om
  prC : El3Pre (rd.pr.e.msg[0]'(by have := @hmE2 w; omega))
    (rd.pr.e.msg[1]'(by have := @hmE2 w; omega)) (rd.pr.e.msg[2]'(by have := @hmE2 w; omega))
    tr.pr.cl
  prM : El3Pre (rd.pr.e.msg[3]'(by have := @hmE2 w; omega))
    (rd.pr.e.msg[4]'(by have := @hmE2 w; omega)) (rd.pr.e.msg[5]'(by have := @hmE2 w; omega))
    tr.pr.mu
  pr : SumLrPre rd.pr tr.pr
  nmC : El3Pre (rd.nm.e.msg[0]'(by have := @hmE2 w; omega))
    (rd.nm.e.msg[1]'(by have := @hmE2 w; omega)) (rd.nm.e.msg[2]'(by have := @hmE2 w; omega))
    tr.nm.cl
  nmM : El3Pre (rd.nm.e.msg[3]'(by have := @hmE2 w; omega))
    (rd.nm.e.msg[4]'(by have := @hmE2 w; omega)) (rd.nm.e.msg[5]'(by have := @hmE2 w; omega))
    tr.nm.mu
  nm : SumLrPre rd.nm tr.nm
  lgC : El3Pre (rd.lg.e.msg[0]'(by have := @hmE2 w; omega))
    (rd.lg.e.msg[1]'(by have := @hmE2 w; omega)) (rd.lg.e.msg[2]'(by have := @hmE2 w; omega))
    tr.lg.cl
  lgM : El3Pre (rd.lg.e.msg[3]'(by have := @hmE2 w; omega))
    (rd.lg.e.msg[4]'(by have := @hmE2 w; omega)) (rd.lg.e.msg[5]'(by have := @hmE2 w; omega))
    tr.lg.mu
  lg : SumLrPre rd.lg tr.lg

set_option maxHeartbeats 4000000 in
theorem tl6Completeness :
    GeneralFormalCircuit.Completeness (Input := TlIn6 w lt lPd) (Output := unit) (F P)
      (tlMain6 w lt lPd) (fun i _ _ => TPre6 w lt lPd i.rd i.tr) (fun _ _ _ => True) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm] at h_assumptions
  simp only [circuit_norm, tlMain6, VecEq, ElsL, ExtEq, El3, SumLk, ev_el0, ev_getElem]
    at h_env ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    h_assumptions
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

set_option maxRecDepth 100000 in
/-- **K6's link row** (reader item cells to K6's transcript cells; betas not 0). -/
def tlC6 : GeneralFormalCircuit (F P) (TlIn6 w lt lPd) unit where
  main := tlMain6 w lt lPd
  elaborated := tlElaborated6 w lt lPd
  Spec i _ _ := TSpec6 i.rd i.tr
  ProverAssumptions i _ _ := TPre6 w lt lPd i.rd i.tr
  soundness := tl6Soundness w lt lPd
  completeness := tl6Completeness w lt lPd

end Link

end FlashVerify.Lane.Head.K6Wire
