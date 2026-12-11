import FlashVerify.Lane.Layers.K5GroupB

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the begin family's position duty (codes `a`, `e`, `f`, `h`, `i`)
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
open FlashVerify.Pilot.K3Tie (W runW)
open FlashVerify.Round (tw tw_add tw_mul tw_zero tw_one)

attribute [local irreducible] planG

/-- The round fact for a message length equal to the code's. -/
theorem chain_of_round' {lab r0 wk : ℕ} (hlab : lab < 2 ^ 48) (s : Fin NC) {n : ℕ} (hn : nWC s = n)
    (kc : F P) (hk1 : 1 ≤ kc.val) (hr : r0 + kc.val < P) (rho : Vector (Word (F P)) 4)
    (msg : Vector (Word (F P)) n) (nonce : Word (F P)) (nx : Vector (Word (F P)) 4)
    (d : DrawnCells (entC s) false (F P))
    (h : RoundOK (kindC s) (workC wk s) (KbC s)
      (⟨(lab : F P), (r0 : F P) + kc - 1, rho, msg, nonce, nx, d⟩ : RoundMsg n (entC s) false (F P))) :
    chainStep lab r0 wk s (kc.val - 1) (wordsBA (rho.toList.map Word.toU))
        (msg.toList.map Word.toU, nonce.toU.toNat) =
      some (wordsBA (nx.toList.map Word.toU), d.elems.toList.map eOfExt) := by
  subst hn
  exact chain_of_round hlab s kc hk1 hr rho msg nonce nx d h

/-- A slot's public part is the shown value (canonical). -/
theorem slotT_eq {v : E} (h : canonE v) : slotT v = v :=
  K3Cells.canon_inj (K3Cells.canonE_addE _ _) h (by simp [slotT, tw_add, tw_mul, tw_zero, tw_one])

/-- The begin's target and new carried target, on values. -/
def begTv (ts : TSrc) (sent : List E) (tp : E) : E :=
  match ts with
  | .sent j => slotT (sent.getD j zeroE)
  | .carried => tp

def begS (tset : Option ℕ) (sent : List E) (tp : E) : E :=
  match tset with
  | some j => slotT (sent.getD j zeroE)
  | none => tp

theorem hstep_beg (L : ℕ) (ts : TSrc) (tset : Option ℕ) (slot cst : ℕ) (σ : HS) (sent : List E) (eps : E)
    (hl : sent.length = L + 1) :
    hstep (.beg L ts tset) slot cst σ sent [eps] =
      some ⟨addE (sent.getD L zeroE) (mulE eps (begTv ts sent σ.tp)), σ.beta, begS tset sent σ.tp, σ.vw,
        σ.ev ++ (runW slot (sent.take L) oneE).map evOfW ++ [.chal eps, .chal (begTv ts sent σ.tp)] ++
          padEv (8 * L + 10)⟩ := by
  unfold hstep
  rw [if_pos (by simp [Op.sent, hl])]
  cases ts <;> cases tset <;> rfl

theorem getD_map {L : ℕ} (vs : Vector (Ext (F P)) (L + 1)) (j : ℕ) (hj : j < L + 1) :
    (vs.toList.map eOfExt).getD j zeroE = eOfExt vs[j] := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem firstL_map {L : ℕ} (vs : Vector (Ext (F P)) (L + 1)) :
    (firstL vs).toList.map eOfExt = (vs.toList.map eOfExt).take L := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [firstL]

theorem begT_eq {L : ℕ} (ts : TSrc) (hts : ∀ j, ts = .sent j → j < L + 1) (vs : Vector (Ext (F P)) (L + 1))
    (tp : Ext (F P)) : begTv ts (vs.toList.map eOfExt) (eOfExt tp) = eOfExt (tOfF ts vs tp) := by
  cases ts with
  | sent j =>
    have hj := hts j rfl
    simp only [begTv, tOfF, elemAtF, dif_pos hj]
    rw [getD_map vs j hj, slotT_eq (K3Cells.canonE_eOfExt _)]
  | carried => rfl

theorem begS_eq {L : ℕ} (tset : Option ℕ) (hset : ∀ j, tset = some j → j < L + 1)
    (vs : Vector (Ext (F P)) (L + 1)) (tp : Ext (F P)) :
    begS tset (vs.toList.map eOfExt) (eOfExt tp) = eOfExt (tsOfF tset vs tp) := by
  cases tset with
  | some j =>
    have hj := hset j rfl
    simp only [begS, tsOfF, elemAtF, dif_pos hj]
    rw [getD_map vs j hj, slotT_eq (K3Cells.canonE_eOfExt _)]
  | none => rfl

theorem bL_lt (L : ℕ) (h : L ≤ 300) : bL L / 10 < 2 ^ 32 := by
  have := padLen_le (8 * L + 10)
  unfold bL
  omega

theorem toE_one1 : toE (⟨1, 0, 0⟩ : Ext (F P)) = tw oneE := by rw [K5C.toE_one3, tw_one]

variable (lab r0 : ℕ)

/-- **The begin family's duty.** -/
theorem bDuty (wk n0 : ℕ) (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P) (s : Fin NC) (L : ℕ) (ts : TSrc)
    (tset : Option ℕ) (hE1 : (entC s).drawE = 1) (hop : opC s = .beg L ts tset)
    (hn : nWC s = 3 * (L + 1)) (hts : ∀ j, ts = .sent j → j < L + 1)
    (hset : ∀ j, tset = some j → j < L + 1) (hL : L ≤ 100)
    (hA : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P) (m : ℕ) :
    ∀ (a : SA (VH (3 * (L + 1)) (entC s) m) (F P)) (o : GCut (F P)),
      BSpec lab r0 (entC s) (kindC s) (workC wk s) (KbC s) L ts tset (by omega) m a o →
      a.en = 1 → 1 ≤ a.k.val → a.k.val ≤ 162 →
      ChunkVmM.tableAt 0 (planG n0) s (0 + (a.k.val - 1)) a.aux → ∀ σ, R5G.Rel a.x σ →
      (∃ σ', R5G.Rel o σ' ∧ (Q5G lab r0 wk n0).Segment (a.k.val - 1) a.k.val σ σ') ∨
        HashCollision := by
  intro a o hs hen hk1 hkn hat σ hσ
  obtain ⟨-, ae, hget, haux⟩ := hat
  rw [Nat.zero_add, Nat.sub_zero] at hget
  obtain ⟨hR0, hcnt, ⟨vs, hel, hlog0, hcl, htp⟩, hrho, hbeta, hvw, hdig, hco⟩ := hs
  have hR := hR0 hen
  have hlog := hlog0 hen
  obtain ⟨cr, cc, cb, ct, cv, csm⟩ := core_eq hσ
  have hch := chain_of_round' (wk := wk) hlab s hn a.k hk1 (by omega) a.x.rho a.h.msg a.h.nonce
    a.h.nx a.h.d hR
  rw [← cr] at hch
  have hsent := elems_eq hel
  have hdr := drawn1 hE1 a.h.d
  have hAe : ae[0] + ae[1] + 300 < P := hA _ (List.mem_of_getElem? hget)
  have ha0 : a.aux[0] = ((ae[0] : ℕ) : F P) := by rw [haux]; simp [ChunkVmM.auxOf]
  set r := a.h.d.elems[0]'(by omega) with hrdef
  have hT := begT_eq ts hts vs a.x.tp
  have hS := begS_eq tset hset vs a.x.tp
  have hlen : (vs.toList.map eOfExt).length = L + 1 := by simp
  have hc : addE ((vs.toList.map eOfExt).getD L zeroE) (mulE (eOfExt r)
      (begTv ts (vs.toList.map eOfExt) σ.h.tp)) = eOfExt o.claim := by
    apply K3Cells.eq_eOfExt (K3Cells.canonE_addE _ _)
    rw [tw_add, tw_mul, getD_map vs L (by omega), ct, hT, K3Cells.tw_eOfExt, K3Cells.tw_eOfExt,
      K3Cells.tw_eOfExt, hcl]
    rfl
  set A := (runW ae[0] ((vs.toList.map eOfExt).take L) oneE).map evOfW with hA'
  set h' : HS := ⟨eOfExt o.claim, σ.h.beta, eOfExt (tsOfF tset vs a.x.tp), σ.h.vw, σ.h.ev ++ A ++ [.chal (eOfExt r), .chal (eOfExt (tOfF ts vs a.x.tp))] ++ padEv (8 * L + 10)⟩ with hh'
  have hh : hstep (opC s) ae[0] ae[1] σ.h (K3S.elems3 (a.h.msg.toList.map Word.toU))
      (a.h.d.elems.toList.map eOfExt) = some h' := by
    rw [hsent, hdr, hop, hstep_beg L ts tset _ _ _ _ _ hlen, hc, ct, hT, hS]
  refine Or.inl ⟨⟨wordsBA (a.h.nx.toList.map Word.toU), h'⟩, ?_, ?_⟩
  · refine rel_step (L := bL L)
      (es := A ++ ([eOfExt r, eOfExt (tOfF ts vs a.x.tp)].map Ev.chal ++ padEv (8 * L + 10))) hσ
      (by show σ.h.ev ++ A ++ _ ++ _ = _; simp only [List.append_assoc]; rfl) ?_ ?_ ?_
      (by rw [hdig]; rw [ha0] at hlog; exact hlog) ?_ ?_
    · show (HA.evF (wcF ((ae[0] : ℕ) : F P) (firstL vs) ⟨1, 0, 0⟩) ++
        HA.evH #v[r, tOfF ts vs a.x.tp] ++ padF (8 * L + 10)).toList = _
      rw [Vector.toList_append, Vector.toList_append, wcF_enc _ (firstL vs) _ oneE toE_one1,
        firstL_map, HA.evH_enc _ [eOfExt r, eOfExt (tOfF ts vs a.x.tp)]
          (by simp only [Vector.toList_mk, List.forall₂_cons, List.Forall₂.nil, and_true]
              exact ⟨(K3Cells.tw_eOfExt _).symm, (K3Cells.tw_eOfExt _).symm⟩),
        padF_toList, padC, List.flatMap_append, List.flatMap_append, List.map_append, List.map_append,
        List.append_assoc]
    · intro m hm
      simp only [List.flatMap_append, List.mem_append] at hm
      rcases hm with hm | hm | hm
      · exact runW_small _ _ _ (by simp; omega)
          (fun v hv => by
            obtain ⟨z, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hv)
            exact K3Cells.canonE_eOfExt _) K3Cells.canonE_oneE m hm
      · exact chals_small (by
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> exact K3Cells.canonE_eOfExt _) m hm
      · exact pad_small _ m hm
    · have h := cells_mod (8 * L + 10)
      rw [show 8 * L + 10 + padLen (8 * L + 10) = bL L by unfold bL; ring] at h
      exact h
    · rw [hco]
      exact cnt_add hcnt _ (bL_lt L (by omega))
    · simp only [coreOf, hrho, hbeta, hvw, htp, hh', cb, cv]
  · have := seg_of (w := (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat)) hget
      (by simp [hn]) (elemsW_lt hel) hch hh
    rwa [Nat.sub_add_cancel hk1] at this

end FlashVerify.Lane.Layers.K5G
