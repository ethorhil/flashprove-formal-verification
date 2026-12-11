import FlashVerify.Lane.Layers.K5GroupStepR
import FlashVerify.Lane.Layers.K5GroupDuty

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the round family's position duties (codes `b`, `c`, `l`, `m`, `n`, `o`)

`rDuty`: on an enabled row at a planned position of a `rnd d` code (`mom = momPl`, fixed 1) or a
`yr dY` code (`mom = momY`, fixed 0, β kept), every state the input cells represent goes by one
position of `Q5G` to a state the output cells represent.
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE addE subE mulE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Transcript.Call (wordsBA)
open FlashVerify.Pilot
open FlashVerify.Pilot.K3Log (Ev evOfW)
open FlashVerify.Round (tw)
open VerifiableInference.Desc.Part.MaskedSum (Var complete valueAt)

attribute [local irreducible] planG

/-- The plain weight's moments, `2, 1, …, 1`. -/
def momPl (k : ℕ) : Vector (Ext (F P)) (k + 1) :=
  Vector.ofFn fun i => if i.val = 0 then ⟨2, 0, 0⟩ else ⟨1, 0, 0⟩

/-- The Y weight's moments (`atZero`), `1, 0, …, 0`. -/
def momY (k : ℕ) : Vector (Ext (F P)) (k + 1) :=
  Vector.ofFn fun i => if i.val = 0 then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩

theorem toE_zero3 : toE (⟨0, 0, 0⟩ : Ext (F P)) = 0 := by
  apply Code.Cubic.ext <;> rfl

theorem momPl_toE (k : ℕ) : (momPl k).toList.map toE = 2 :: List.replicate k 1 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, Vector.getElem_toList, momPl, Vector.getElem_ofFn]
  rcases i with _ | i
  · simp only [if_true, List.getElem_cons_zero]
    rw [K5C.toE_two3, one_add_one_eq_two]
  · simp only [Nat.add_one_ne_zero, if_false, List.getElem_cons_succ, List.getElem_replicate]
    exact K5C.toE_one3

theorem momY_toE (k : ℕ) : (momY k).toList.map toE = 1 :: List.replicate k 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, Vector.getElem_toList, momY, Vector.getElem_ofFn]
  rcases i with _ | i
  · simp only [if_true, List.getElem_cons_zero]
    exact K5C.toE_one3
  · simp only [Nat.add_one_ne_zero, if_false, List.getElem_cons_succ, List.getElem_replicate]
    exact toE_zero3

/-- What the cells of a represented state mean. -/
theorem core_eq {x : GCut (F P)} {σ : GS} (h : R5G.Rel x σ) :
    σ.rho = wordsBA (x.rho.toList.map Word.toU) ∧ σ.h.claim = eOfExt x.claim ∧
      σ.h.beta = eOfExt x.beta ∧ σ.h.tp = eOfExt x.tp ∧ σ.h.vw = x.vw.toList.map eOfExt ∧
      ∀ n ∈ σ.h.ev.flatMap Ser.enc, n < P := by
  obtain ⟨hc, hs⟩ := compact_parts (rel_core h)
  simp only [coreOf, Core.mk.injEq] at hc
  obtain ⟨a, b, c, d, f⟩ := hc
  exact ⟨a.symm, b.symm, c.symm, d.symm, f.symm, hs⟩

/-- The count moves by one block without wrapping. -/
theorem cnt_succ {c : F P} (h : c.val < 2 ^ 32) : (c + 1).val = c.val + 10 / 10 := by
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; have := ChunkVmEx.p32; omega), ZMod.val_one]

/-- One drawn element. -/
theorem drawn1 {e : Fmt.Entry} (hE : e.drawE = 1) (d : DrawnCells e false (F P)) :
    d.elems.toList.map eOfExt = [eOfExt (d.elems[0]'(by omega))] := by
  rw [K5C.vec1_toList d.elems hE (by omega)]
  rfl

variable (lab r0 wk n0 : ℕ)

/-- **The round family's duty.** `s` a code with op `rnd (k + 1)` (`isY = false`, `mom = momPl k`,
fixed 1) or `yr k` (`isY = true`, `mom = momY k`, fixed 0), `k = (opC s).sent`. -/
theorem rDuty (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P) (s : Fin NC) [NeZero (opC s).sent] (fx : ℕ)
    (hfx : fx ≤ (opC s).sent) (mom : Vector (Ext (F P)) ((opC s).sent + 1)) (isY : Bool)
    (hE1 : (entC s).drawE = 1)
    (hop : (isY = false ∧ opC s = .rnd ((opC s).sent + 1) ∧ fx = 1 ∧ mom = momPl (opC s).sent) ∨
      (isY = true ∧ opC s = .yr (opC s).sent ∧ fx = 0 ∧ mom = momY (opC s).sent)) :
    ∀ (a : SA (RH (3 * (opC s).sent) (entC s)) (F P)) (o : GCut (F P)),
      RSpec lab r0 (entC s) (kindC s) (workC wk s) (KbC s) (opC s).sent fx mom isY (by omega) a o →
      a.en = 1 → 1 ≤ a.k.val → a.k.val ≤ 162 →
      ChunkVmM.tableAt 0 (planG n0) s (0 + (a.k.val - 1)) a.aux → ∀ σ, R5G.Rel a.x σ →
      (∃ σ', R5G.Rel o σ' ∧ (Q5G lab r0 wk n0).Segment (a.k.val - 1) a.k.val σ σ') ∨
        HashCollision := by
  intro a o hs hen hk1 hkn hat σ hσ
  obtain ⟨-, ae, hget, -⟩ := hat
  rw [Nat.zero_add, Nat.sub_zero] at hget
  obtain ⟨hR0, hcnt, ⟨vs, hel, hrs⟩, hrho, hbeta, htp, hvw, hdig, hco⟩ := hs
  obtain ⟨hR, hlog⟩ := hR0 hen
  obtain ⟨cr, cc, cb, ct, cv, csm⟩ := core_eq hσ
  -- the chain round
  have hch := chain_of_round (wk := wk) hlab s a.k hk1 (by omega) a.x.rho a.h.msg a.h.nonce
    a.h.nx a.h.d hR
  rw [← cr] at hch
  -- the elements and the draw
  have hsent := elems_eq hel
  have hdr := drawn1 hE1 a.h.d
  set r := a.h.d.elems[0]'(by omega) with hrdef
  -- the new claim
  have hlen : (vs.toList.map eOfExt).length = (opC s).sent := by simp
  have hne : vs.toList.map eOfExt ≠ [] := by
    intro h; rw [h] at hlen; have := NeZero.ne (opC s).sent; simp at hlen; omega
  have htwv : (vs.toList.map eOfExt).map tw = vs.toList.map toE := by
    rw [List.map_map]; congr 1; funext x; exact K3Cells.tw_eOfExt x
  have hcl : ∀ v : Var, ((v = .plain ((opC s).sent + 1) ∧ fx = 1 ∧ mom = momPl (opC s).sent) ∨
      (v = .point zeroE ((opC s).sent + 1) ∧ fx = 0 ∧ mom = momY (opC s).sent)) →
      valueAt (complete v (vs.toList.map eOfExt) σ.h.claim) (eOfExt r) = eOfExt o.claim := by
    intro v hv
    apply K3Cells.eq_eOfExt (K5C.canonE_valueAt _ _)
    rw [K3.masked_round v _ _ _ hne, hrs, hlen, htwv, cc, K3Cells.tw_eOfExt, K3Cells.tw_eOfExt]
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [momPl_toE]
      rfl
    · rw [momY_toE]
      simp [K3.momOf, K3.fixedOf, Round.tw_zero]
      rfl
  -- the hearing step
  set h' : HS := ⟨eOfExt o.claim, (if isY then eOfExt r else σ.h.beta), σ.h.tp, σ.h.vw, σ.h.ev ++ [.chal (eOfExt r), .chal (eOfExt o.claim)]⟩ with hh'
  have hh : hstep (opC s) ae[0] ae[1] σ.h (K3S.elems3 (a.h.msg.toList.map Word.toU))
      (a.h.d.elems.toList.map eOfExt) = some h' := by
    rw [hsent, hdr]
    rcases hop with ⟨hY, ho, hf, hm⟩ | ⟨hY, ho, hf, hm⟩
    · have e := hcl _ (Or.inl ⟨rfl, hf, hm⟩)
      have key : ∀ op, op = Op.rnd ((opC s).sent + 1) → hstep op ae[0] ae[1] σ.h
          (vs.toList.map eOfExt) [eOfExt r] = some h' := by
        intro op hop'
        subst hop'
        unfold hstep
        rw [if_pos (by simp [Op.sent])]
        dsimp only
        rw [e, hh', hY]
        rfl
      exact key _ ho
    · have e := hcl _ (Or.inr ⟨rfl, hf, hm⟩)
      have key : ∀ op, op = Op.yr (opC s).sent → hstep op ae[0] ae[1] σ.h
          (vs.toList.map eOfExt) [eOfExt r] = some h' := by
        intro op hop'
        subst hop'
        unfold hstep
        rw [if_pos (by simp [Op.sent])]
        dsimp only
        rw [e, hh', hY]
        rfl
      exact key _ ho
  refine Or.inl ⟨⟨wordsBA (a.h.nx.toList.map Word.toU), h'⟩, ?_, ?_⟩
  · refine rel_step (L := 2 * 5) (es := [eOfExt r, eOfExt o.claim].map Ev.chal) hσ rfl ?_ ?_ (by norm_num)
      (by rw [hdig]; exact hlog) (by rw [hco]; exact cnt_succ hcnt) ?_
    · apply HA.evH_enc
      simp only [Vector.toList_mk, List.forall₂_cons, List.Forall₂.nil, and_true]
      exact ⟨(K3Cells.tw_eOfExt _).symm, (K3Cells.tw_eOfExt _).symm⟩
    · exact chals_small (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact K3Cells.canonE_eOfExt _)
    · simp only [coreOf, hrho, hbeta, htp, hvw, hh', cb, ct, cv]
      cases isY <;> simp [r1, hrdef]
  · have := seg_of (w := (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat)) hget
      (by simp [nWC]) (elemsW_lt hel) hch hh
    rwa [Nat.sub_add_cancel hk1] at this

end FlashVerify.Lane.Layers.K5G
