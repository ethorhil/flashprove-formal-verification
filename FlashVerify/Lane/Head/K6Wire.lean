import FlashVerify.Lane.Head.K11Wire
import FlashVerify.Lane.Head.K6Step

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K6-W (1): K6's 82 rounds as RC-1 reader rows (the concrete `Rounds`)

The K11-W pattern (`K11Wire.lean`) for K6's declared rounds `p.declare Head.rounds` (NI = 1, so no
JOIN round; 82 rounds at lt = 10, lPd = 13), generic in `lt`, `lPd` and the work `w`:

* the shapes are `dR w r` for the upstream table rows `r : Kinds.Round` (`rZ`, `rB`, `rE`, `rP`,
  `rY`, `rV`, `rL`); `rds6 w lt lPd` is the list, `rounds_split6` says it is `p.declare Head.rounds`;
* a masked sumcheck's rounds (eps, `n` plain, Y, values) are one sub-circuit `sumC` (the K11 rows
  without the batching round), used four times (the level, products, "normed", the head's own);
* `roundsC6`: ZERO, BAT-sigma (9), the level, LINE, BAT-sigma (7), three sumchecks, chained by the
  carry; `chain6` gives `ReadChain` over `rds6`; `wired6 : Rounds lab ds` for `ds = rds6 w lt lPd`.
-/

namespace FlashVerify.Lane.Head.K6Wire

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.K11Chunk (Rounds RdIn)
open FlashVerify.Lane.Head.K11Wire (RC RCd rinV wOf vOf rhoBV carryAtV RowOK nextV link
  carryAtV_succ carryAtV_zero plain_chain rootsOf_noRoot rin rhoB carryAt pIns RowPre)
open VerifiableInference.Desc.Kinds (Round)

/-! ## 1. K6's rounds -/

section Plan

/-- A table row as a declared round (`Par.declare`'s map). -/
def dR (w : ℕ) (r : Round) : Fmt.DeclaredRound := { entry := r.entry w }

/-- ZERO: draws the point (`n` elements). -/
def rZ (n : ℕ) : Round := ⟨"ZERO", 0, n, false, 0⟩
/-- BAT-sigma: sends `n` elements, batches `n` rows, draws one. -/
def rB (n : ℕ) : Round := ⟨"BAT-sigma", n, 1, false, n⟩
/-- PSC epsilon: sends `s` elements (the claimed sum, the mask's sum), draws eps. -/
def rE (s : ℕ) : Round := ⟨"PSC epsilon", s, 1, false, 0⟩
/-- PSC round: two coefficients, a challenge. -/
def rP : Round := ⟨"PSC round", 2, 1, false, 0⟩
/-- PSC Y: two coefficients, beta (never 0). -/
def rY : Round := ⟨"PSC Y", 2, 1, true, 0⟩
/-- PSC values: `m` end values. -/
def rV (m : ℕ) : Round := ⟨"PSC values", m, 0, false, 0⟩
/-- LINE: the level's element handed down. -/
def rL : Round := ⟨"LINE", 0, 1, false, 0⟩

/-- A masked sumcheck's rounds (`s` sent at eps, `n` plain rounds, `m` end values). -/
def sumR (w s n m : ℕ) : List Fmt.DeclaredRound :=
  dR w (rE s) :: (List.replicate n (dR w rP) ++ [dR w rY, dR w (rV m)])

/-- **K6's rounds**, in the order of the hearing. -/
def rds6 (w lt lPd : ℕ) : List Fmt.DeclaredRound :=
  dR w (rZ lt) :: dR w (rB 9) :: (sumR w 1 (lPd + lt) 2 ++ (dR w rL :: dR w (rB 7) ::
    (sumR w 2 lt 4 ++ (sumR w 2 lt 2 ++ sumR w 2 (lt + lPd) 2))))

/-- **K6's declared rounds, split by shape** (at the plan's sizes). -/
theorem rounds_split6 (p : VerifiableInference.Desc.Kinds.Head.Par) {lt lPd : ℕ}
    (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd) :
    p.declare (let _ := p.sizes; VerifiableInference.Desc.Kinds.Head.rounds) = rds6 p.work lt lPd := by
  subst hlt hlPd
  simp only [VerifiableInference.Desc.Kinds.Head.Par.declare, VerifiableInference.Desc.Kinds.Head.rounds,
    VerifiableInference.Desc.Kinds.Norm.rounds, VerifiableInference.Desc.Kinds.FinalNorm.rounds,
    VerifiableInference.Desc.Kinds.drawPoint.rounds, VerifiableInference.Desc.Kinds.sendThenBatch.rounds,
    VerifiableInference.Desc.Kinds.level.rounds, VerifiableInference.Desc.Kinds.sumcheck.rounds,
    K6Step.lNI_one, show VerifiableInference.Desc.Kinds.Norm.NI = 1 from rfl, Nat.zero_add,
    Nat.mul_one, List.map_append, List.map_cons, List.map_replicate, List.map_nil,
    rds6, sumR, dR, rZ, rB, rE, rP, rY, rV, rL, List.cons_append, List.append_assoc,
    List.nil_append, if_true, beq_self_eq_true]
  rfl

variable (w : ℕ)

theorem kZ (n : ℕ) : KindOf (dR w (rZ n)) .elems := by
  show Fmt.kindOf "ZERO" = some .elems; decide
theorem kB (n : ℕ) : KindOf (dR w (rB n)) .elems := by
  show Fmt.kindOf "BAT-sigma" = some .elems; decide
theorem kE (s : ℕ) : KindOf (dR w (rE s)) .join := by
  show Fmt.kindOf "PSC epsilon" = some .join; decide
theorem kP : KindOf (dR w rP) .elems := by
  show Fmt.kindOf "PSC round" = some .elems; decide
theorem kY : KindOf (dR w rY) .elems := by
  show Fmt.kindOf "PSC Y" = some .elems; decide
theorem kV (m : ℕ) : KindOf (dR w (rV m)) .nothing := by
  show Fmt.kindOf "PSC values" = some .nothing; decide
theorem kL : KindOf (dR w rL) .elems := by
  show Fmt.kindOf "LINE" = some .elems; decide

theorem wZ (n : ℕ) : itemWords (dR w (rZ n)).items = msgWords (dR w (rZ n)) := by
  simp [itemWords, msgWords, dR, rZ, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wB9 : itemWords (dR w (rB 9)).items = msgWords (dR w (rB 9)) := by
  simp [itemWords, msgWords, dR, rB, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wB7 : itemWords (dR w (rB 7)).items = msgWords (dR w (rB 7)) := by
  simp [itemWords, msgWords, dR, rB, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wE1 : itemWords (dR w (rE 1)).items = msgWords (dR w (rE 1)) := by
  simp [itemWords, msgWords, dR, rE, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wE2 : itemWords (dR w (rE 2)).items = msgWords (dR w (rE 2)) := by
  simp [itemWords, msgWords, dR, rE, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wP : itemWords (dR w rP).items = msgWords (dR w rP) := by
  simp [itemWords, msgWords, dR, rP, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wY : itemWords (dR w rY).items = msgWords (dR w rY) := by
  simp [itemWords, msgWords, dR, rY, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wV2 : itemWords (dR w (rV 2)).items = msgWords (dR w (rV 2)) := by
  simp [itemWords, msgWords, dR, rV, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wV4 : itemWords (dR w (rV 4)).items = msgWords (dR w (rV 4)) := by
  simp [itemWords, msgWords, dR, rV, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wL : itemWords (dR w rL).items = msgWords (dR w rL) := by
  simp [itemWords, msgWords, dR, rL, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]

end Plan

/-! ## 2. The cells -/

/-- **One masked sumcheck's readers' cells** (generic in the readers' cell types). -/
structure SumG (E Q Y V : TypeMap) (n : ℕ) (F : Type) where
  e : E F
  p : Vector (Q F) n
  y : Y F
  v : V F
deriving ProvableStruct

/-- A masked sumcheck's readers' cells at its shapes. -/
abbrev SumRd (w s n m : ℕ) : TypeMap :=
  SumG (RCd (dR w (rE s))) (RCd (dR w rP)) (RCd (dR w rY)) (RCd (dR w (rV m))) n

/-- **K6's rounds gadget's cells** (generic in the cell types). -/
structure RdG6 (Z B SQ L B' PR NM LG : TypeMap) (F : Type) where
  z : Z F
  b9 : B F
  sq : SQ F
  ln : L F
  b7 : B' F
  pr : PR F
  nm : NM F
  lg : LG F
deriving ProvableStruct

/-- K6's rounds gadget's cells. -/
abbrev RdC6 (w lt lPd : ℕ) : TypeMap :=
  RdG6 (RCd (dR w (rZ lt))) (RCd (dR w (rB 9))) (SumRd w 1 (lPd + lt) 2) (RCd (dR w rL))
    (RCd (dR w (rB 7))) (SumRd w 2 lt 4) (SumRd w 2 lt 2) (SumRd w 2 (lt + lPd) 2)

/-! ## 3. Values: one masked sumcheck as a chain segment -/

section Sum

variable {w s n m : ℕ}

/-- A sumcheck's items and nonces, in round order. -/
def sumWs (h : SumRd w s n m (F P)) : List (List Fmt.ItemValue × ℕ) :=
  wOf h.e :: (h.p.toList.map wOf ++ [wOf h.y, wOf h.v])

/-- A sumcheck's views, in round order. -/
def sumVs (h : SumRd w s n m (F P)) : List Fmt.RoundView :=
  vOf h.e :: (h.p.toList.map vOf ++ [vOf h.y, vOf h.v])

/-- The carry after a sumcheck. -/
def sEnd (c : CarryC (F P)) (h : SumRd w s n m (F P)) : CarryC (F P) :=
  nextV (nextV (carryAtV (nextV c h.e) h.p n) h.y) h.v

/-- What a sumcheck's rows' constraints say. -/
structure SumOK (lab : ℕ) (c : CarryC (F P)) (h : SumRd w s n m (F P)) : Prop where
  e : RowOK lab (dR w (rE s)) .join c h.e
  p : ∀ j (hj : j < n), RowOK lab (dR w rP) .elems (carryAtV (nextV c h.e) h.p j) h.p[j]
  y : RowOK lab (dR w rY) .elems (carryAtV (nextV c h.e) h.p n) h.y
  v : RowOK lab (dR w (rV m)) .nothing (nextV (carryAtV (nextV c h.e) h.p n) h.y) h.v

/-- **A sumcheck's rows are a chain segment.** -/
theorem sum_chain (lab : ℕ) (hlab : lab < P)
    (hwE : itemWords (dR w (rE s)).items = msgWords (dR w (rE s)))
    (hwV : itemWords (dR w (rV m)).items = msgWords (dR w (rV m)))
    (c : CarryC (F P)) (h : SumRd w s n m (F P)) (hr : SumOK lab c h)
    {ds : List Fmt.DeclaredRound} {ws : List (List Fmt.ItemValue × ℕ)} {rs : List Fmt.RoundView}
    {x'' : CarryC (F P)} (hch : ReadChain lab (sEnd c h) ds ws rs x'') :
    ReadChain lab c (sumR w s n m ++ ds) (sumWs h ++ ws) (sumVs h ++ rs) x'' := by
  simp only [sumR, sumWs, sumVs, List.cons_append, List.append_assoc, List.nil_append]
  refine link lab (kE w s) hlab hwE _ _ hr.e ?_
  refine plain_chain lab (kP w) hlab (wP w) _ _ hr.p ?_
  refine link lab (kY w) hlab (wY w) _ _ hr.y ?_
  exact link lab (kV w m) hlab hwV _ _ hr.v hch

end Sum

/-! ## 4. Values: K6's rows as a chain -/

section Chain

variable {w lt lPd : ℕ}

/-- The items and nonces the rows hand the value-level read, in K6's round order. -/
def wsOf6 (h : RdC6 w lt lPd (F P)) : List (List Fmt.ItemValue × ℕ) :=
  wOf h.z :: wOf h.b9 :: (sumWs h.sq ++ (wOf h.ln :: wOf h.b7 ::
    (sumWs h.pr ++ (sumWs h.nm ++ sumWs h.lg))))

/-- The rows' views, in K6's round order. -/
def viewsOf6 (h : RdC6 w lt lPd (F P)) : List Fmt.RoundView :=
  vOf h.z :: vOf h.b9 :: (sumVs h.sq ++ (vOf h.ln :: vOf h.b7 ::
    (sumVs h.pr ++ (sumVs h.nm ++ sumVs h.lg))))

/-- The carry before the level. -/
def cSq (c : CarryC (F P)) (h : RdC6 w lt lPd (F P)) : CarryC (F P) := nextV (nextV c h.z) h.b9
/-- The carry before the products' sumcheck. -/
def cPr (c : CarryC (F P)) (h : RdC6 w lt lPd (F P)) : CarryC (F P) :=
  nextV (nextV (sEnd (cSq c h) h.sq) h.ln) h.b7
/-- The carry before "normed"'s sumcheck. -/
def cNm (c : CarryC (F P)) (h : RdC6 w lt lPd (F P)) : CarryC (F P) := sEnd (cPr c h) h.pr
/-- The carry before the head's own sumcheck. -/
def cLg (c : CarryC (F P)) (h : RdC6 w lt lPd (F P)) : CarryC (F P) := sEnd (cNm c h) h.nm
/-- The carry after the last round. -/
def cEnd (c : CarryC (F P)) (h : RdC6 w lt lPd (F P)) : CarryC (F P) := sEnd (cLg c h) h.lg

/-- What the rows' constraints say, in K6's order. -/
structure RowsOK6 (lab : ℕ) (c : CarryC (F P)) (h : RdC6 w lt lPd (F P)) : Prop where
  z : RowOK lab (dR w (rZ lt)) .elems c h.z
  b9 : RowOK lab (dR w (rB 9)) .elems (nextV c h.z) h.b9
  sq : SumOK lab (cSq c h) h.sq
  ln : RowOK lab (dR w rL) .elems (sEnd (cSq c h) h.sq) h.ln
  b7 : RowOK lab (dR w (rB 7)) .elems (nextV (sEnd (cSq c h) h.sq) h.ln) h.b7
  pr : SumOK lab (cPr c h) h.pr
  nm : SumOK lab (cNm c h) h.nm
  lg : SumOK lab (cLg c h) h.lg

/-- **The rows are a chain over K6's rounds.** -/
theorem chain6 (lab : ℕ) (hlab : lab < P) (c : CarryC (F P)) (h : RdC6 w lt lPd (F P))
    (hr : RowsOK6 lab c h) :
    ReadChain lab c (rds6 w lt lPd) (wsOf6 h) (viewsOf6 h) (cEnd c h) := by
  unfold rds6 wsOf6 viewsOf6
  refine link lab (kZ w lt) hlab (wZ w lt) _ _ hr.z ?_
  refine link lab (kB w 9) hlab (wB9 w) _ _ hr.b9 ?_
  refine sum_chain lab hlab (wE1 w) (wV2 w) _ _ hr.sq ?_
  refine link lab (kL w) hlab (wL w) _ _ hr.ln ?_
  refine link lab (kB w 7) hlab (wB7 w) _ _ hr.b7 ?_
  refine sum_chain lab hlab (wE2 w) (wV4 w) _ _ hr.pr ?_
  refine sum_chain lab hlab (wE2 w) (wV2 w) _ _ hr.nm ?_
  have hl := sum_chain (ds := []) (ws := []) (rs := []) (x'' := cEnd c h) lab hlab (wE2 w) (wV2 w)
    _ _ hr.lg rfl
  rw [List.append_nil, List.append_nil, List.append_nil] at hl
  exact hl

/-- No table row's cut has a root. -/
theorem noRoot (w : ℕ) (r : Round) : Fmt.Item.root ∉ (dR w r).items := by
  simp [dR, Round.entry, Fmt.DeclaredRound.items, Fmt.Entry.cut]

theorem roots_wOf {w : ℕ} {r : Round} (x : RCd (dR w r) (F P)) : rootsOf (wOf x).1 = [] :=
  rootsOf_noRoot _ _ (noRoot w r)

theorem roots_sumWs {s n m : ℕ} (h : SumRd w s n m (F P)) :
    (sumWs h).flatMap (fun x => rootsOf x.1) = [] := by
  simp [sumWs, List.flatMap_cons, List.flatMap_append, List.flatMap_map, roots_wOf]

theorem roots_wsOf6 (h : RdC6 w lt lPd (F P)) : (wsOf6 h).flatMap (fun x => rootsOf x.1) = [] := by
  simp only [wsOf6, List.flatMap_cons, List.flatMap_append, roots_sumWs, roots_wOf,
    List.nil_append]

end Chain

/-! ## 5. The sumcheck circuit -/

section SumCircuit

variable (lab w s n m : ℕ)

/-- **One masked sumcheck's readers** (eps, the plain loop, Y, values) chained by the carry. -/
def sumMain (i : Var (RdIn (SumRd w s n m)) (F P)) : Circuit (F P) (Var CarryC (F P)) := do
  let c2 ← readerCircuit lab (dR w (rE s)) .join (rin i.carry i.h.e)
  Circuit.forEach (pIns c2 i.h.p) fun x => do
    let _ ← readerCircuit lab (dR w rP) .elems x
  let c3 ← readerCircuit lab (dR w rY) .elems (rin (carryAt c2 i.h.p n) i.h.y)
  readerCircuit lab (dR w (rV m)) .nothing (rin c3 i.h.v)

instance sumElaborated :
    ElaboratedCircuit (F P) (RdIn (SumRd w s n m)) CarryC (sumMain lab w s n m) := by
  elaborate_circuit

theorem ev_pS (env : Environment (F P)) (iv : Var (RdIn (SumRd w s n m)) (F P)) (k : ℕ)
    (hk : k < n) :
    ProvableStruct.eval env (iv.h.p[k]'hk) = (ProvableStruct.eval env iv).h.p[k]'hk := by
  rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]
  simp only [circuit_norm]

theorem ev_rhoS (env : Environment (F P)) (iv : Var (RdIn (SumRd w s n m)) (F P)) (k : ℕ) :
    (eval env (rhoB ⟨iv.carry.r + 1, iv.h.e.next⟩ iv.h.p k) : Vector (Word (F P)) 4) =
      rhoBV (nextV (ProvableStruct.eval env iv).carry (ProvableStruct.eval env iv).h.e)
        (ProvableStruct.eval env iv).h.p k := by
  cases k with
  | zero =>
    simp only [rhoB, rhoBV, nextV]
    simp only [circuit_norm]
  | succ k =>
    by_cases hk : k < n
    · simp only [rhoB, rhoBV, dif_pos hk]
      rw [← ev_pS w s n m env iv k hk]
      simp only [circuit_norm]
    · simp only [rhoB, rhoBV, dif_neg hk, nextV]
      simp only [circuit_norm]

theorem sumSoundness :
    GeneralFormalCircuit.Soundness (Input := RdIn (SumRd w s n m)) (Output := CarryC) (F P)
      (sumMain lab w s n m) (fun _ _ => True)
      (fun i o _ => SumOK lab i.carry i.h ∧ o = sEnd i.carry i.h) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, sumMain, readerCircuit, ReaderSpec, rin, carryAt, pIns,
    Vector.getElem_ofFn] at h_holds ⊢
  obtain ⟨⟨e1, e2⟩, hp, ⟨y1, y2⟩, ⟨v1, v2⟩⟩ := h_holds
  refine ⟨⟨⟨e1, e2⟩, fun j hj => ?_, ?_, ⟨v1, v2⟩⟩, rfl⟩
  · obtain ⟨p1, p2⟩ := hp ⟨j, hj⟩
    simp only [ev_pS, ev_rhoS] at p1 p2
    exact ⟨p1, p2⟩
  · simp only [ev_rhoS] at y1
    exact ⟨y1, y2⟩

/-- An honest prover's sumcheck rows. -/
structure SumPre (lab w s n m : ℕ) (c : CarryC (F P)) (h : SumRd w s n m (F P)) : Prop where
  e : RowPre lab (dR w (rE s)) .join c h.e
  p : ∀ j (hj : j < n), RowPre lab (dR w rP) .elems (carryAtV (nextV c h.e) h.p j) h.p[j]
  y : RowPre lab (dR w rY) .elems (carryAtV (nextV c h.e) h.p n) h.y
  v : RowPre lab (dR w (rV m)) .nothing (nextV (carryAtV (nextV c h.e) h.p n) h.y) h.v

theorem sumCompleteness :
    GeneralFormalCircuit.Completeness (Input := RdIn (SumRd w s n m)) (Output := CarryC) (F P)
      (sumMain lab w s n m) (fun i _ _ => SumPre lab w s n m i.carry i.h) (fun _ _ _ => True) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, sumMain, readerCircuit, rin, carryAt, pIns,
    Vector.getElem_ofFn] at h_env ⊢
  simp only [circuit_norm] at h_assumptions
  obtain ⟨he, hp, hy, hv⟩ := h_assumptions
  refine ⟨he, fun i => ?_, ?_, hv⟩
  · have hi := hp i.val i.isLt
    simp only [ev_pS, ev_rhoS]
    exact hi
  · simp only [ev_rhoS]
    exact hy

/-- **One masked sumcheck's rounds row** (its readers on the carry). -/
def sumC : GeneralFormalCircuit (F P) (RdIn (SumRd w s n m)) CarryC where
  main := sumMain lab w s n m
  elaborated := sumElaborated lab w s n m
  Spec i o _ := SumOK lab i.carry i.h ∧ o = sEnd i.carry i.h
  ProverAssumptions i _ _ := SumPre lab w s n m i.carry i.h
  soundness := sumSoundness lab w s n m
  completeness := sumCompleteness lab w s n m

end SumCircuit

/-! ## 6. K6's rounds row and `wired6` -/

section Circuit

variable (lab w lt lPd : ℕ)

/-- **K6's rounds row**: ZERO, BAT-sigma (9), the level, LINE, BAT-sigma (7), three sumchecks,
chained by the carry. -/
def rounds6Main (i : Var (RdIn (RdC6 w lt lPd)) (F P)) : Circuit (F P) (Var CarryC (F P)) := do
  let c1 ← readerCircuit lab (dR w (rZ lt)) .elems (rin i.carry i.h.z)
  let c2 ← readerCircuit lab (dR w (rB 9)) .elems (rin c1 i.h.b9)
  let c3 ← sumC lab w 1 (lPd + lt) 2 ⟨c2, i.h.sq⟩
  let c4 ← readerCircuit lab (dR w rL) .elems (rin c3 i.h.ln)
  let c5 ← readerCircuit lab (dR w (rB 7)) .elems (rin c4 i.h.b7)
  let c6 ← sumC lab w 2 lt 4 ⟨c5, i.h.pr⟩
  let c7 ← sumC lab w 2 lt 2 ⟨c6, i.h.nm⟩
  sumC lab w 2 (lt + lPd) 2 ⟨c7, i.h.lg⟩

set_option maxHeartbeats 2000000 in
instance rounds6Elaborated :
    ElaboratedCircuit (F P) (RdIn (RdC6 w lt lPd)) CarryC (rounds6Main lab w lt lPd) := by
  elaborate_circuit

set_option maxHeartbeats 2000000 in
theorem rounds6Soundness :
    GeneralFormalCircuit.Soundness (Input := RdIn (RdC6 w lt lPd)) (Output := CarryC) (F P)
      (rounds6Main lab w lt lPd) (fun _ _ => True)
      (fun i o _ => RowsOK6 lab i.carry i.h ∧ o = cEnd i.carry i.h) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, rounds6Main, readerCircuit, ReaderSpec, sumC, rin, carryAt] at h_holds ⊢
  obtain ⟨⟨z1, z2⟩, ⟨b1, b2⟩, hsq, ⟨l1, l2⟩, ⟨c1, c2⟩, hpr, hnm, hlg⟩ := h_holds
  have hpr1 := hpr.1
  have hnm1 := hnm.1
  have hlg1 := hlg.1
  have hlg2 := hlg.2
  simp only [sEnd, nextV, carryAtV] at hpr1 hnm1 hlg1 hlg2
  refine ⟨⟨⟨z1, z2⟩, ⟨b1, b2⟩, hsq.1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [RowOK, sEnd, nextV, carryAtV, cSq]
    exact ⟨l1, l2⟩
  · simp only [RowOK, sEnd, nextV, carryAtV, cSq]
    exact ⟨c1, c2⟩
  · simp only [cPr, sEnd, nextV, carryAtV, cSq]
    exact hpr1
  · simp only [cNm, cPr, sEnd, nextV, carryAtV, cSq]
    exact hnm1
  · simp only [cLg, cNm, cPr, sEnd, nextV, carryAtV, cSq]
    exact hlg1
  · simp only [cEnd, cLg, cNm, cPr, sEnd, nextV, carryAtV, cSq]

/-- An honest prover's rows, in K6's order. -/
structure RowsPre6 (lab w lt lPd : ℕ) (c : CarryC (F P)) (h : RdC6 w lt lPd (F P)) : Prop where
  z : RowPre lab (dR w (rZ lt)) .elems c h.z
  b9 : RowPre lab (dR w (rB 9)) .elems (nextV c h.z) h.b9
  sq : SumPre lab w 1 (lPd + lt) 2 (cSq c h) h.sq
  ln : RowPre lab (dR w rL) .elems (sEnd (cSq c h) h.sq) h.ln
  b7 : RowPre lab (dR w (rB 7)) .elems (nextV (sEnd (cSq c h) h.sq) h.ln) h.b7
  pr : SumPre lab w 2 lt 4 (cPr c h) h.pr
  nm : SumPre lab w 2 lt 2 (cNm c h) h.nm
  lg : SumPre lab w 2 (lt + lPd) 2 (cLg c h) h.lg

set_option maxHeartbeats 2000000 in
theorem rounds6Completeness :
    GeneralFormalCircuit.Completeness (Input := RdIn (RdC6 w lt lPd)) (Output := CarryC) (F P)
      (rounds6Main lab w lt lPd) (fun i _ _ => RowsPre6 lab w lt lPd i.carry i.h)
      (fun _ _ _ => True) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, rounds6Main, readerCircuit, sumC, rin, carryAt] at h_env ⊢
  simp only [circuit_norm] at h_assumptions
  obtain ⟨hz, hb, hsq, hl, hb7, hpr, hnm, hlg⟩ := h_assumptions
  simp only [RowPre, cPr, cNm, cLg, sEnd, nextV, carryAtV, cSq] at hl hb7 hpr hnm hlg
  exact ⟨hz, hb, hsq, hl, hb7, hpr, hnm, hlg⟩

/-- **K6's rounds row** (the readers of K6's 82 rounds on the carry). -/
def rounds6C : GeneralFormalCircuit (F P) (RdIn (RdC6 w lt lPd)) CarryC where
  main := rounds6Main lab w lt lPd
  elaborated := rounds6Elaborated lab w lt lPd
  Spec i o _ := RowsOK6 lab i.carry i.h ∧ o = cEnd i.carry i.h
  ProverAssumptions i _ _ := RowsPre6 lab w lt lPd i.carry i.h
  soundness := rounds6Soundness lab w lt lPd
  completeness := rounds6Completeness lab w lt lPd

/-- **K6's concrete `Rounds`** (RC-1's readers, counter as a cell; `lab < P`), at any list `ds`
that is K6's rounds (`rounds_split6` gives it for `p.declare Head.rounds`). -/
def wired6 (ds : List Fmt.DeclaredRound) (hds : ds = rds6 w lt lPd) (hlab : lab < P) :
    Rounds lab ds where
  Hr := RdC6 w lt lPd
  wsOf := wsOf6
  viewsOf := viewsOf6
  circuit := rounds6C lab w lt lPd
  assume _ _ := trivial
  sound i o _ h c hc := by
    obtain ⟨hr, rfl⟩ := h
    subst hds
    obtain ⟨c', h1, h2, h3, h4⟩ :=
      readsOfChain lab _ _ _ _ _ c (chain6 lab hlab _ _ hr) hc
    exact ⟨c', h1, h2, by rw [h3, roots_wsOf6, List.append_nil], h4⟩

end Circuit

end FlashVerify.Lane.Head.K6Wire
