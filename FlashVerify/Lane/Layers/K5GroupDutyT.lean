import FlashVerify.Lane.Layers.K5GroupDutyB
import FlashVerify.Lane.Layers.K5GroupT

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the batch and point families' position duties (codes `g`, `q`, `k`, `j`)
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
open VerifiableInference.Desc.First.Att.P (batched)

attribute [local irreducible] planG

/-- The batch round's new target, on values. -/
def batTv (L : ℕ) (tk : TK) (slot cst : ℕ) (vw sent : List E) (x : E) : E :=
  match tk with
  | .zero => zeroE
  | .vw => pubT (batched 20 (pw x 20) cst 2 1) (lookVW cst vw)
  | .takes => pubT (batched L (pw x L) slot 1 0) (lookT slot sent)

theorem hstep_bat (L : ℕ) (tk : TK) (slot cst : ℕ) (σ : HS) (sent : List E) (x : E)
    (hl : sent.length = L) :
    hstep (.bat L tk) slot cst σ sent [x] =
      some ⟨σ.claim, σ.beta, batTv L tk slot cst σ.vw sent x, σ.vw,
        σ.ev ++ (runW slot sent oneE).map evOfW ++ [.chal x, .chal (batTv L tk slot cst σ.vw sent x)] ++
          padEv (8 * L + 10)⟩ := by
  unfold hstep
  rw [if_pos (by simp [Op.sent, hl])]
  cases tk <;> rfl

theorem eOfExt_zero : eOfExt (⟨0, 0, 0⟩ : Ext (F P)) = zeroE :=
  (K3Cells.eq_eOfExt K3Cells.canonE_zeroE (by rw [tw_zero, toE_zero3])).symm

theorem padEv_10 : padEv 10 = [] := rfl

theorem padEv_170 : padEv 170 = [] := rfl

theorem padEv_150 : padEv 150 = [] := rfl

/-- The form value as a sum over the 20 members. -/
theorem form_sum (xc : Ext (F P)) {ps vs : Vector (Ext (F P)) 20} {t : Ext (F P)}
    (hp : HA.powersSpec 18 xc ps) (hf : HA.formSpec 20 ⟨⟨0, 0, 0⟩, termsF ps vs⟩ t) :
    toE t = ((List.range 20).map fun b => toE xc ^ b * toE (vs.toList.getD b ⟨0, 0, 0⟩)).sum := by
  unfold HA.formSpec at hf
  rw [hf, HA.formM_eq, toE_zero3, zero_add]
  apply congrArg List.sum
  apply List.ext_getElem (by simp [HA.termsM, termsF])
  intro b h1 h2
  have hb : b < 20 := by simpa using h2
  simp only [HA.termsM, termsF, List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn,
    List.getElem_range, Fin.getElem_fin]
  rw [hp b (by omega), List.getD_eq_getElem _ _ (by simpa using hb)]
  simp

theorem chal2_enc (u v : Ext (F P)) :
    (HA.evH #v[u, v]).toList = (([eOfExt u, eOfExt v].map Ev.chal).flatMap Ser.enc).map
      (fun (n : ℕ) => (n : F P)) :=
  HA.evH_enc _ _ (by
    simp only [Vector.toList_mk, List.forall₂_cons, List.Forall₂.nil, and_true]
    exact ⟨(K3Cells.tw_eOfExt _).symm, (K3Cells.tw_eOfExt _).symm⟩)


theorem hstep_pt (n slot cst : ℕ) (σ : HS) (ds : List E) (hl : ds.length = n) :
    hstep (.pt n) slot cst σ [] ds = some { σ with ev := σ.ev ++ ds.map Ev.chal ++ padEv (5 * n) } := by
  unfold hstep
  simp [Op.sent, hl]

theorem msg0 (m : Vector (Word (F P)) 0) : K3S.elems3 (m.toList.map Word.toU) = [] := by
  have : m.toList = [] := List.eq_nil_of_length_eq_zero (by simp)
  rw [this]
  rfl

theorem msg0_lt (m : Vector (Word (F P)) 0) : ∀ x ∈ m.toList.map Word.toU, x.toNat < P := by
  have : m.toList = [] := List.eq_nil_of_length_eq_zero (by simp)
  rw [this]
  intro x hx
  cases hx

variable (lab r0 : ℕ)

/-- **The batch family's duty without a message** (`g`: target 0; `q`: the key sum's target). -/
theorem gDuty (wk n0 : ℕ) (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P) (s : Fin NC) (useVW : Bool)
    (hE1 : (entC s).drawE = 1) (hop : opC s = .bat 0 (if useVW then .vw else .zero)) (hn : nWC s = 0) :
    ∀ (a : SA (GH 0 (entC s)) (F P)) (o : GCut (F P)),
      GSpec lab r0 (entC s) (kindC s) (workC wk s) (KbC s) (by omega) useVW a o →
      a.en = 1 → 1 ≤ a.k.val → a.k.val ≤ 162 →
      ChunkVmM.tableAt 0 (planG n0) s (0 + (a.k.val - 1)) a.aux → ∀ σ, R5G.Rel a.x σ →
      (∃ σ', R5G.Rel o σ' ∧ (Q5G lab r0 wk n0).Segment (a.k.val - 1) a.k.val σ σ') ∨
        HashCollision := by
  intro a o hs hen hk1 hkn hat σ hσ
  obtain ⟨-, ae, hget, haux⟩ := hat
  rw [Nat.zero_add, Nat.sub_zero] at hget
  obtain ⟨hR0, hcnt, hU, hZ, hrho, hcl, hbeta, hvw, hdig, hco⟩ := hs
  obtain ⟨hR, hlog⟩ := hR0 hen
  obtain ⟨cr, cc, cb, ct, cv, csm⟩ := core_eq hσ
  have hch := chain_of_round' (wk := wk) hlab s hn a.k hk1 (by omega) a.x.rho a.h.msg a.h.nonce
    a.h.nx a.h.d hR
  rw [← cr] at hch
  have hsent := msg0 a.h.msg
  have hdr := drawn1 hE1 a.h.d
  set x := a.h.d.elems[0]'(by omega) with hxdef
  have ht : batTv 0 (if useVW then .vw else .zero) ae[0] ae[1] σ.h.vw [] (eOfExt x) = eOfExt o.tp := by
    cases useVW
    · simp only [Bool.false_eq_true, if_false, batTv]
      rw [hZ rfl, eOfExt_zero]
    · simp only [if_true, batTv]
      obtain ⟨ps, hp, hf⟩ := hU rfl
      apply K3Cells.eq_eOfExt (canon_pubT_batched 20 (by norm_num) _ _ _ _ _)
      rw [tw_pubT_batched, form_sum _ hp hf, K3Cells.tw_eOfExt]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      have hb' : b < 20 := List.mem_range.mp hb
      congr 1
      rw [lookVW, show (ae[1] + (2 * b + 1) - ae[1] - 1) / 2 = b by omega, cv,
        List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp [K3Cells.tw_eOfExt]
  set h' : HS := ⟨σ.h.claim, σ.h.beta, eOfExt o.tp, σ.h.vw, σ.h.ev ++ (runW ae[0] [] oneE).map evOfW ++ [.chal (eOfExt x), .chal (eOfExt o.tp)] ++ padEv (8 * 0 + 10)⟩ with hh'
  have hh : hstep (opC s) ae[0] ae[1] σ.h (K3S.elems3 (a.h.msg.toList.map Word.toU))
      (a.h.d.elems.toList.map eOfExt) = some h' := by
    rw [hsent, hdr, hop, hstep_bat 0 _ _ _ _ _ _ rfl, ht]
  refine Or.inl ⟨⟨wordsBA (a.h.nx.toList.map Word.toU), h'⟩, ?_, ?_⟩
  · refine rel_step (L := 2 * 5) (es := [eOfExt x, eOfExt o.tp].map Ev.chal) hσ
      (by simp [hh', runW, padEv_10]) (chal2_enc _ _) (chals_small (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact K3Cells.canonE_eOfExt _)) (by norm_num)
      (by rw [hdig]; exact hlog) (by rw [hco]; exact cnt_succ hcnt) ?_
    simp only [coreOf, hrho, hcl, hbeta, hvw, hh', cc, cb, cv]
  · have := seg_of (w := (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat)) hget
      (by simp [hn]) (msg0_lt _) hch hh
    rwa [Nat.sub_add_cancel hk1] at this

/-- **The `k` duty** (atIndex's maxima, the batch, atIndex's target). -/
theorem kDuty (wk n0 : ℕ) (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P) (s : Fin NC)
    (hE1 : (entC s).drawE = 1) (hop : opC s = .bat 20 .takes) (hn : nWC s = 3 * 20)
    (hA : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P) :
    ∀ (a : SA (KH (3 * 20) (entC s) 16) (F P)) (o : GCut (F P)),
      KSpec lab r0 (entC s) (kindC s) (workC wk s) (KbC s) (by omega) a o →
      a.en = 1 → 1 ≤ a.k.val → a.k.val ≤ 162 →
      ChunkVmM.tableAt 0 (planG n0) s (0 + (a.k.val - 1)) a.aux → ∀ σ, R5G.Rel a.x σ →
      (∃ σ', R5G.Rel o σ' ∧ (Q5G lab r0 wk n0).Segment (a.k.val - 1) a.k.val σ σ') ∨
        HashCollision := by
  intro a o hs hen hk1 hkn hat σ hσ
  obtain ⟨-, ae, hget, haux⟩ := hat
  rw [Nat.zero_add, Nat.sub_zero] at hget
  obtain ⟨hR0, hcnt, ⟨vs, ps, hel, hp, hf, hlog0⟩, hrho, hcl, hbeta, hvw, hdig, hco⟩ := hs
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
  set x := a.h.d.elems[0]'(by omega) with hxdef
  have hlen : (vs.toList.map eOfExt).length = 20 := by simp
  have ht : batTv 20 .takes ae[0] ae[1] σ.h.vw (vs.toList.map eOfExt) (eOfExt x) = eOfExt o.tp := by
    simp only [batTv]
    apply K3Cells.eq_eOfExt (canon_pubT_batched 20 (by norm_num) _ _ _ _ _)
    rw [tw_pubT_batched, form_sum _ hp hf, K3Cells.tw_eOfExt]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have hb' : b < 20 := List.mem_range.mp hb
    congr 1
    rw [lookT, show ae[0] + (1 * b + 0) - ae[0] = b by omega,
      List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp [K3Cells.tw_eOfExt]
  set A := (runW ae[0] (vs.toList.map eOfExt) oneE).map evOfW with hA'
  set h' : HS := ⟨σ.h.claim, σ.h.beta, eOfExt o.tp, σ.h.vw, σ.h.ev ++ A ++ [.chal (eOfExt x), .chal (eOfExt o.tp)] ++ padEv (8 * 20 + 10)⟩ with hh'
  have hh : hstep (opC s) ae[0] ae[1] σ.h (K3S.elems3 (a.h.msg.toList.map Word.toU))
      (a.h.d.elems.toList.map eOfExt) = some h' := by
    rw [hsent, hdr, hop, hstep_bat 20 _ _ _ _ _ _ hlen, ht]
  refine Or.inl ⟨⟨wordsBA (a.h.nx.toList.map Word.toU), h'⟩, ?_, ?_⟩
  · refine rel_step (L := 20 * 8 + 2 * 5) (es := A ++ [eOfExt x, eOfExt o.tp].map Ev.chal) hσ
      (by simp [hh', padEv_170]) ?_ ?_ (by norm_num) (by rw [hdig]; rw [ha0] at hlog; exact hlog)
      (by rw [hco]; exact cnt_add hcnt 17 (by norm_num)) ?_
    · show (HA.evF (wcF ((ae[0] : ℕ) : F P) vs ⟨1, 0, 0⟩) ++ HA.evH #v[x, o.tp]).toList = _
      rw [Vector.toList_append, wcF_enc _ vs _ oneE toE_one1, chal2_enc, List.flatMap_append,
        List.map_append]
    · intro m hm
      simp only [List.flatMap_append, List.mem_append] at hm
      rcases hm with hm | hm
      · exact runW_small _ _ _ (by simp; omega)
          (fun v hv => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv; exact K3Cells.canonE_eOfExt _)
          K3Cells.canonE_oneE m hm
      · exact chals_small (by
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> exact K3Cells.canonE_eOfExt _) m hm
    · simp only [coreOf, hrho, hcl, hbeta, hvw, hh', cc, cb, cv]
  · have := seg_of (w := (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat)) hget
      (by simp [hn]) (elemsW_lt hel) hch hh
    rwa [Nat.sub_add_cancel hk1] at this

/-- **The point duty** (`j`: 30 drawn coordinates). -/
theorem jDuty (wk n0 : ℕ) (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P) (s : Fin NC)
    (hE30 : (entC s).drawE = 30) (hop : opC s = .pt 30) (hn : nWC s = 0) (q : ℕ) :
    ∀ (a : SA (VH 0 (entC s) q) (F P)) (o : GCut (F P)),
      JSpec lab r0 (entC s) (kindC s) (workC wk s) (KbC s) q a o →
      a.en = 1 → 1 ≤ a.k.val → a.k.val ≤ 162 →
      ChunkVmM.tableAt 0 (planG n0) s (0 + (a.k.val - 1)) a.aux → ∀ σ, R5G.Rel a.x σ →
      (∃ σ', R5G.Rel o σ' ∧ (Q5G lab r0 wk n0).Segment (a.k.val - 1) a.k.val σ σ') ∨
        HashCollision := by
  intro a o hs hen hk1 hkn hat σ hσ
  obtain ⟨-, ae, hget, haux⟩ := hat
  rw [Nat.zero_add, Nat.sub_zero] at hget
  obtain ⟨hR0, hcnt, hrho, hcl, hbeta, htp, hvw, hdig, hco⟩ := hs
  obtain ⟨hR, hlog⟩ := hR0 hen
  obtain ⟨cr, cc, cb, ct, cv, csm⟩ := core_eq hσ
  have hch := chain_of_round' (wk := wk) hlab s hn a.k hk1 (by omega) a.x.rho a.h.msg a.h.nonce
    a.h.nx a.h.d hR
  rw [← cr] at hch
  have hsent := msg0 a.h.msg
  set ds := a.h.d.elems.toList.map eOfExt with hds
  have hl : ds.length = 30 := by simp [hds, hE30]
  set h' : HS := { σ.h with ev := σ.h.ev ++ ds.map Ev.chal ++ padEv (5 * 30) } with hh'
  have hh : hstep (opC s) ae[0] ae[1] σ.h (K3S.elems3 (a.h.msg.toList.map Word.toU)) ds = some h' := by
    rw [hsent, hop, hstep_pt 30 _ _ _ _ hl]
  refine Or.inl ⟨⟨wordsBA (a.h.nx.toList.map Word.toU), h'⟩, ?_, ?_⟩
  · refine rel_step (L := (entC s).drawE * 5) (es := ds.map Ev.chal) hσ (by simp [hh', padEv_150])
      ?_ (chals_small (by
        intro y hy
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
        exact K3Cells.canonE_eOfExt _)) (by rw [hE30]) (by rw [hdig]; exact hlog)
      (by rw [hco]; exact cnt_add hcnt _ (by rw [hE30]; norm_num)) ?_
    · apply HA.evH_enc
      rw [hds, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr (fun z _ => (K3Cells.tw_eOfExt z).symm)
    · simp only [coreOf, hrho, hcl, hbeta, htp, hvw, hh', cc, cb, ct, cv]
  · have := seg_of (w := (a.h.msg.toList.map Word.toU, a.h.nonce.toU.toNat)) hget
      (by simp [hn]) (msg0_lt _) hch hh
    rwa [Nat.sub_add_cancel hk1] at this

end FlashVerify.Lane.Layers.K5G
