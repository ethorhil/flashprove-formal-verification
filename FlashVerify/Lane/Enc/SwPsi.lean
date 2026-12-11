import FlashVerify.Lane.Enc.SwPsiIface

/-!
# SW-PSI: Ψ of a link switch's main generator row (spec level)

Statements: `docs/lane-notes/SW-PSI.md` §8. Upstream (read-only, pinned `9e2bdd8f`):
`OnBytes/Iop/Cs.lean` (`switchLift` :241, `switchGenerators` :472-486), `OnBytes/Iop/Ground.lean`
(`addFormTo`: a member's form moved by `insertChoice a (k - a) (first / 2^a)` and scaled by the batch
weight χ^i), `OnBytes/Iop/Fold.lean` (`foldOutput`: `c := row.c.fixLow gamma eps`).

**What Ψ is here.** Under the Δ decision the cut carries the declared coins and BASE's running claim
`T`; a chunk adds Ψ(row) for each row it lays: the row's form pushed through every later step with
the declared coins. This file does the main generator row's FORM of a LINK switch n: the product
tensor `Tensor.product (f.take vars) s` moved by `switchLift` (`genF`), then per later link m = n..24
one closing (`closeF`: `onGroup`'s `insertChoice`, the batch weight, `fixLow γ_m ε_m`) and, between
closings, the next switch's `switchLift` (`laterF`). It ends after closing 24, the finish switch's
input (no K12 stage).

**The closed form** (`reads_psiMain`, `reads_psiMain_flat`): every entry of that pushed upstream
form reads as `psiScalar · wVal pairs`, with
`psiScalar = ms · χ_n^i · Π_{m=n..24} ε_m · eqK γ_m (rowVal (P m))` and the pairs the product's own
pairs `(1, z^(2^t))` followed by zero pairs `(1, 0)` (the switches' pads). The coins are a
`SwCoins` (a projection of Batch's `DeclC`), the layout a `LinkPlan` per link, and the batch row
index `i` a parameter: all plan facts (c), or the D chunk's `drawn = decl` check (a).

Reused from `FlashVerify.Lane.Batch.FormRecipe` (main): the recipe algebra `RT`/`RF`, `Reads`,
`Plain`, `reads_switchLift`, `reads_insertChoice`, `reads_scale`, `reads_fixLow`,
`readsT_product`, `choiceK`, `fixK`, `eqK`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Enc.SwPsi

open OnBytes
open OnBytes.Model (Reading)
open FlashVerify.Lane.Batch.FormRecipe

section Recipe

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- The same scalar, built link by link (the proof's form). -/
def psiS {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (ms : K) : Nat → K
  | 0 => ms * ρ.val (C.link n).chi ^ i * linkFactor ρ C P n
  | r + 1 => psiS C P n i ms r * linkFactor ρ C P (n + r + 1)

/-! ### Pair-list facts -/

theorem choiceK_append (n m v w : Nat) :
    choiceK (K := K) n v ++ choiceK m w = choiceK (n + m) (v % 2 ^ n + 2 ^ n * w) := by
  induction n generalizing v with
  | zero => simp [choiceK, Nat.mod_one]
  | succ n ih =>
    have e1 : n + 1 + m = (n + m) + 1 := by omega
    have hV : v % 2 ^ (n + 1) + 2 ^ (n + 1) * w = v % 2 + 2 * (v / 2 % 2 ^ n + 2 ^ n * w) := by
      rw [Nat.pow_succ', mod_two_mul]
      ring
    rw [e1, hV]
    simp only [choiceK, List.cons_append, ih]
    generalize v / 2 % 2 ^ n + 2 ^ n * w = q
    have h1 : (v % 2 + 2 * q) % 2 = v % 2 := by omega
    have h2 : (v % 2 + 2 * q) / 2 = q := by omega
    rw [h1, h2]

theorem fixK_choiceK (X : List (K × K)) : ∀ (g : List K) (v : Nat),
    fixK (choiceK g.length v ++ X) g = eqK g v
  | [], v => by cases X <;> rfl
  | x :: g, v => by
    rw [List.length_cons, eqK_cons]
    simp only [choiceK, List.cons_append, fixK, fixK_choiceK X g (v / 2)]
    by_cases h : v % 2 = 1
    · simp only [h, if_true]
      ring
    · simp only [h, if_false]
      ring

theorem choiceK_zero (m : Nat) : choiceK (K := K) m 0 = List.replicate m ((1 : K), (0 : K)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [choiceK, ih, List.replicate_succ]

theorem padZ_length (Q : List (K × K)) (v z : Nat) (h : v ≤ Q.length) :
    (padZ Q v z).length = Q.length + z := by
  simp only [padZ, List.length_append, List.length_take, List.length_drop, choiceK_length]
  omega

/-- A pad above the product's pairs only adds zero pairs. -/
theorem padZ_flat (fp : List (K × K)) (m v z : Nat) (h : fp.length ≤ v) :
    padZ (fp ++ choiceK m 0) v z = fp ++ choiceK (m + z) 0 := by
  simp only [padZ, choiceK_zero, List.take_append, List.drop_append,
    List.take_of_length_le h, List.drop_eq_nil_of_le h, List.nil_append, List.take_replicate,
    List.drop_replicate, List.append_assoc, List.replicate_append_replicate]
  congr 2
  omega

/-! ### The recipe step of one link -/

/-- `wPow` read. -/
theorem read_wPow (x : E) : ∀ i, ρ.val (wPow x i) = ρ.val x ^ i
  | 0 => by rw [wPow, ρ.one, pow_zero]
  | i + 1 => by rw [wPow, ρ.mul, read_wPow x i, pow_succ]

/-- The recipe tensor of one link (lift, `onGroup`, weight, fix) on `⟨S, Q⟩`. -/
theorem rt_link (S w t : K) (Q : List (K × K)) (p : LinkPlan) (g : List K)
    (hb : p.cut.bits = 0) (ha : p.a = p.trb) (hk : p.trb ≤ p.k) (hg : g.length = p.k) :
    ((((((⟨S, Q⟩ : RT K).insertChoice p.cut.bits (p.trb - p.cut.bits)
        (p.cut.firstRow / 2 ^ p.cut.bits)).insertChoice (p.vars + (p.trb - p.cut.bits))
        (p.tb - (p.vars + (p.trb - p.cut.bits))) 0).insertChoice p.a (p.k - p.a)
        (p.first / 2 ^ p.a)).scale w).fixLow g t) =
      ⟨S * w * (t * eqK g (rowVal p)), padZ Q p.vars (zc p)⟩ := by
  have hl : (choiceK (K := K) p.trb p.cut.firstRow).length = p.trb := choiceK_length _ _
  have hP : ((((⟨S, Q⟩ : RT K).insertChoice p.cut.bits (p.trb - p.cut.bits)
        (p.cut.firstRow / 2 ^ p.cut.bits)).insertChoice (p.vars + (p.trb - p.cut.bits))
        (p.tb - (p.vars + (p.trb - p.cut.bits))) 0).insertChoice p.a (p.k - p.a)
        (p.first / 2 ^ p.a)).pairs =
      choiceK p.k (rowVal p) ++ padZ Q p.vars (zc p) := by
    simp only [RT.insertChoice, hb, Nat.sub_zero, pow_zero, Nat.div_one, List.take_zero,
      List.drop_zero, List.nil_append, ha]
    have e : p.vars + p.trb - p.trb = p.vars := by omega
    have t2 : (choiceK (K := K) p.trb p.cut.firstRow ++ Q).take (p.vars + p.trb) =
        choiceK p.trb p.cut.firstRow ++ Q.take p.vars := by
      rw [List.take_append, List.take_of_length_le (by omega), hl, e]
    have d2 : (choiceK (K := K) p.trb p.cut.firstRow ++ Q).drop (p.vars + p.trb) =
        Q.drop p.vars := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hl, e, List.nil_append]
    rw [t2, d2]
    have e3 : choiceK (K := K) p.trb p.cut.firstRow ++ Q.take p.vars ++
        choiceK (p.tb - (p.vars + p.trb)) 0 ++ Q.drop p.vars =
        choiceK p.trb p.cut.firstRow ++ padZ Q p.vars (zc p) := by
      simp only [padZ, zc, List.append_assoc]
    rw [e3, List.take_left' hl, List.drop_left' hl, choiceK_append, rowVal, ha,
      Nat.add_sub_cancel' hk]
  simp only [RT.fixLow, RT.scale] at hP ⊢
  rw [hP, ← hg, fixK_choiceK, List.drop_left' (choiceK_length _ _)]
  congr 1
  simp only [RT.insertChoice]
  ring

/-- **One link keeps the tie**: a row reading as `⟨S, Q⟩`, lifted by switch m and closed at closing
m with batch index `i`, reads as `⟨S · χ_m^i · ε_m · eq(γ_m; rowVal), padZ Q⟩`. -/
theorem tie_link {G : Form} {S : K} {Q : List (K × K)} (hR : Reads ρ (RF.ofTensor ⟨S, Q⟩) G)
    (hG : Plain G Q.length) (p : LinkPlan) (c : SwCoin) (i : Nat) (hok : LinkOk p c)
    (hv : p.vars ≤ Q.length) :
    Reads ρ (RF.ofTensor ⟨S * ρ.val c.chi ^ i *
        (ρ.val c.eps * eqK (c.gamma.map ρ.val) (rowVal p)), padZ Q p.vars (zc p)⟩)
      (closeF c p i (liftF p G)) ∧
    Plain (closeF c p i (liftF p G)) (padZ Q p.vars (zc p)).length := by
  obtain ⟨hb, ha, hk, hg⟩ := hok
  have hr0 : (RF.ofTensor (⟨S, Q⟩ : RT K)).Vars Q.length := fun r hr => by
    simp only [RF.ofTensor, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [hr]
    rfl
  have hb' : p.cut.bits ≤ Q.length := by omega
  have h1 := reads_switchLift ρ hR hG hr0 p.vars p.cut p.trb p.tb hb' hv
  have hp1 := plain_switchLift hG p.vars p.cut p.trb p.tb hb' hv
  have hr1 := vars_switchLift hr0 p.vars p.cut p.trb p.tb hb' hv
  have hpos : p.a ≤ Q.length + (p.trb - p.cut.bits) + (p.tb - (p.vars + (p.trb - p.cut.bits))) := by
    omega
  have h2 := reads_insertChoice ρ h1 p.a (p.k - p.a) (p.first / 2 ^ p.a)
    (fun v hv' => by rw [(hp1 v hv').1]; exact hpos) (fun r hr => by rw [hr1 r hr]; exact hpos)
  have hp2 := plain_insertChoice hp1 hpos (p.k - p.a) (p.first / 2 ^ p.a)
  have hr2 := RF.vars_insertChoice hr1 hpos (p.k - p.a) (p.first / 2 ^ p.a)
  have h3 := reads_scale ρ h2 (wPow c.chi i)
  have hp3 := plain_scale hp2 (wPow c.chi i)
  have hr3 := RF.vars_scale hr2 (ρ.val (wPow c.chi i))
  have hlen : c.gamma.length ≤
      Q.length + (p.trb - p.cut.bits) + (p.tb - (p.vars + (p.trb - p.cut.bits))) + (p.k - p.a) := by
    omega
  have h4 := reads_fixLow ρ h3 c.gamma c.eps (hp3.le hlen) (fun r hr => by rw [hr3 r hr]; exact hlen)
  have hp4 := plain_fixLow hp3 c.gamma c.eps
  have hgl : (c.gamma.map ρ.val).length = p.k := by rw [List.length_map, hg]
  have hrt := rt_link S (ρ.val (wPow c.chi i)) (ρ.val c.eps) Q p (c.gamma.map ρ.val) hb ha hk hgl
  rw [read_wPow] at hrt
  have hn : Q.length + (p.trb - p.cut.bits) + (p.tb - (p.vars + (p.trb - p.cut.bits))) +
      (p.k - p.a) - c.gamma.length = (padZ Q p.vars (zc p)).length := by
    rw [padZ_length Q _ _ hv, zc]
    omega
  rw [hn] at hp4
  refine ⟨?_, hp4⟩
  have e : (RF.ofTensor (⟨S * ρ.val c.chi ^ i *
        (ρ.val c.eps * eqK (c.gamma.map ρ.val) (rowVal p)), padZ Q p.vars (zc p)⟩ : RT K)) =
      ((((RF.ofTensor (⟨S, Q⟩ : RT K)).switchLift p.vars p.cut p.trb p.tb).insertChoice p.a
        (p.k - p.a) (p.first / 2 ^ p.a)).scale (ρ.val (wPow c.chi i))).fixLow
        (c.gamma.map ρ.val) (ρ.val c.eps) := by
    rw [read_wPow, ← hrt]
    rfl
  rw [e]
  exact h4

/-! ## 4. The closed form -/

/-- The link-by-link scalar is the product form. -/
theorem psiS_eq {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (ms : K) :
    ∀ r, psiS ρ C P n i ms r = psiScalar ρ C P n i ms r
  | 0 => by simp [psiS, psiScalar]
  | r + 1 => by
    rw [psiS, psiS_eq C P n i ms r, psiScalar, psiScalar, @List.range_succ (r + 1), List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
    ring_nf

/-- **The tie at every closing** n + r ≤ n + R: upstream's pushed main generator form reads as
`⟨psiS r, padSteps r⟩`, has that many variables, and the column count is the plan's `cols r`. -/
theorem tie_later {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (f : List F)
    (s : E) (R : Nat) (hok : ∀ r ≤ R, LinkOk (P (n + r)) (C.link (n + r)))
    (hf : (P n).vars ≤ f.length) (hv : ∀ r < R, (P (n + r + 1)).vars ≤ cols P n r) :
    ∀ r ≤ R,
      Reads ρ (RF.ofTensor ⟨psiS ρ C P n i (ρ.val s) r,
          padSteps P n (fpairs ρ (f.take (P n).vars)) r⟩)
        (laterF C P n i (genF (P n) f s) r) ∧
      Plain (laterF C P n i (genF (P n) f s) r)
        (padSteps P n (fpairs ρ (f.take (P n).vars)) r).length ∧
      (padSteps P n (fpairs ρ (f.take (P n).vars)) r).length = cols P n r
  | 0, _ => by
    have hfl : (fpairs ρ (f.take (P n).vars)).length = (P n).vars := by
      rw [fpairs, List.length_map, List.length_take, Nat.min_eq_left hf]
    have h0 : Reads ρ (RF.ofTensor ⟨ρ.val s, fpairs ρ (f.take (P n).vars)⟩)
        (Form.ofTensor (Tensor.product (f.take (P n).vars) s)) :=
      reads_ofTensor ρ (readsT_product ρ _ s)
    have hp0 : Plain (Form.ofTensor (Tensor.product (f.take (P n).vars) s))
        (fpairs ρ (f.take (P n).vars)).length := by
      rw [fpairs, List.length_map]
      exact plain_ofTensor (product_shape _ s).1 (product_shape _ s).2
    have hok0 := hok 0 (Nat.zero_le _)
    rw [Nat.add_zero] at hok0
    obtain ⟨h1, h2⟩ := tie_link ρ h0 hp0 (P n) (C.link n) i hok0 (by rw [hfl])
    refine ⟨h1, h2, ?_⟩
    show (padZ _ _ _).length = _
    rw [padZ_length _ _ _ (by rw [hfl]), hfl]
    rfl
  | r + 1, hr => by
    obtain ⟨h1, h2, h3⟩ := tie_later C P n i f s R hok hf hv r (by omega)
    have hokr := hok (r + 1) hr
    rw [← Nat.add_assoc] at hokr
    have hvr : (P (n + r + 1)).vars ≤ (padSteps P n (fpairs ρ (f.take (P n).vars)) r).length := by
      rw [h3]
      exact hv r (by omega)
    obtain ⟨g1, g2⟩ := tie_link ρ h1 h2 (P (n + r + 1)) (C.link (n + r + 1)) 0 hokr hvr
    rw [pow_zero, mul_one] at g1
    refine ⟨g1, g2, ?_⟩
    show (padZ _ _ _).length = _
    rw [padZ_length _ _ _ hvr, h3]
    simp only [cols, zsum]
    omega

/-- **Theorem 1 (closed form, general columns).** Upstream's main generator form of link n, batch
index `i`, pushed through the later steps to closing 24, reads entry by entry as `psiMain`. -/
theorem reads_psiMain {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (f : List F)
    (s : E) (hok : ∀ r ≤ lastLink - n, LinkOk (P (n + r)) (C.link (n + r)))
    (hf : (P n).vars ≤ f.length)
    (hv : ∀ r < lastLink - n, (P (n + r + 1)).vars ≤ cols P n r) :
    Reads ρ (RF.ofTensor (psiMain ρ C P n i f (ρ.val s)))
      (laterF C P n i (genF (P n) f s) (lastLink - n)) := by
  have h := (tie_later ρ C P n i f s (lastLink - n) hok hf hv (lastLink - n) le_rfl).1
  rw [psiS_eq] at h
  exact h

/-- **Theorem 2 (the pairs, flat).** If no later code has fewer columns than link n's, the pairs are
the product's own pairs followed by zero pairs: the same product tensor on the first `vars_n`
variables. -/
theorem padSteps_flat (P : Nat → LinkPlan) (n : Nat) (fp : List (K × K)) (hfp : fp.length = (P n).vars)
    (R : Nat) (hw : ∀ r ≤ R, (P n).vars ≤ (P (n + r)).vars) :
    ∀ r ≤ R, padSteps P n fp r = fp ++ choiceK (zsum P n r) 0
  | 0, _ => by
    have e := padZ_flat fp 0 (P n).vars (zc (P n)) (by omega)
    rw [choiceK, List.append_nil, Nat.zero_add] at e
    exact e
  | r + 1, hr => by
    have ih := padSteps_flat P n fp hfp R hw r (by omega)
    have hw' := hw (r + 1) hr
    rw [← Nat.add_assoc] at hw'
    show padZ (padSteps P n fp r) _ _ = _
    rw [ih, padZ_flat fp _ _ _ (by omega)]
    rfl

/-- **Theorems 1 + 2**: with flat columns, Ψ is `psiScalar` times the product's pairs and zero pairs. -/
theorem reads_psiMain_flat {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat)
    (f : List F) (s : E) (hok : ∀ r ≤ lastLink - n, LinkOk (P (n + r)) (C.link (n + r)))
    (hf : (P n).vars ≤ f.length)
    (hv : ∀ r < lastLink - n, (P (n + r + 1)).vars ≤ cols P n r)
    (hw : ∀ r ≤ lastLink - n, (P n).vars ≤ (P (n + r)).vars) :
    Reads ρ (RF.ofTensor ⟨psiScalar ρ C P n i (ρ.val s) (lastLink - n),
        fpairs ρ (f.take (P n).vars) ++ choiceK (zsum P n (lastLink - n)) 0⟩)
      (laterF C P n i (genF (P n) f s) (lastLink - n)) := by
  have h := reads_psiMain ρ C P n i f s hok hf hv
  have hfl : (fpairs ρ (f.take (P n).vars)).length = (P n).vars := by
    rw [fpairs, List.length_map, List.length_take, Nat.min_eq_left hf]
  rw [psiMain, padSteps_flat P n _ hfl (lastLink - n) hw (lastLink - n) le_rfl] at h
  exact h

/-- **`MainPsiSpec` holds.** -/
theorem mainPsiSpec : MainPsiSpec ρ := fun _ C P n i f s hok hf hv =>
  reads_psiMain ρ C P n i f s hok hf hv


/-! ## 5. Sample rows (`SamplePsiSpec`)

A sample row puts on group g_n's `c` one tensor (the `Tensor.eq` term moved by `onGroup`, if the
message has a main table) and single entries (the main pad units). Upstream's later steps act on
tensors and single entries apart. Tensors: every step is a list operation on the pairs, so the
read tensor follows it exactly (`readT_*`). Single entries: an entry is not periodic, so the tie
holds on the first `2^c` entries only, with nothing above (`BR`). -/

/-! ### Read tensors follow upstream's tensor steps exactly -/

theorem read_choicePairs : ∀ (n value : Nat),
    (choicePairs n value).map (readP ρ) = choiceK (K := K) n value
  | 0, _ => rfl
  | n + 1, value => by
    simp only [choicePairs, List.map_cons, choiceK, read_choicePairs n (value / 2)]
    by_cases h : value % 2 = 1
    · simp [h, readP, ρ.zero, ρ.one]
    · simp [h, readP, ρ.zero, ρ.one]

theorem readT_insertChoice (v : Tensor) (pos count value : Nat) :
    readT ρ (v.insertChoice pos count value) = (readT ρ v).insertChoice pos count value := by
  simp only [readT, Tensor.insertChoice, RT.insertChoice, List.map_append, List.map_take,
    List.map_drop, read_choicePairs]

theorem readT_scale (v : Tensor) (x : E) : readT ρ (v.scale x) = (readT ρ v).scale (ρ.val x) := by
  unfold readT RT.scale
  rw [Tensor.pairs_scale, show (v.scale x).scalar = mulE v.scalar x from rfl, ρ.mul]

theorem read_fixPairs : ∀ (ps : List (E × E)) (g : List E) (s : E),
    ρ.val (fixPairs ps g s).1 = ρ.val s * fixK (ps.map (readP ρ)) (g.map ρ.val)
  | [], g, s => by
    rw [fixPairs_nil_left_fun]
    cases g <;> simp [fixK]
  | p :: ps, [], s => by
    rw [fixPairs_nil_right_fun]
    simp [fixK]
  | p :: ps, x :: xs, s => by
    rw [fixPairs_cons_fun]
    simp only [List.map_cons, fixK, read_fixPairs ps xs, ρ.mul, ρ.add, ρ.sub, readP]
    ring

theorem readT_fixLow (v : Tensor) (g : List E) (t : E) (h : v.denseVars = []) :
    readT ρ ((v.scale t).fixLow g) = (readT ρ v).fixLow (g.map ρ.val) (ρ.val t) := by
  have h' : (v.scale t).denseVars = [] := by rw [Tensor.denseVars_scale, h]
  have hs : ((v.scale t).fixLow g).scalar = (fixPairs (v.scale t).pairs g (v.scale t).scalar).1 := by
    unfold Tensor.fixLow Tensor.sliceIsCut
    simp [h']
  obtain ⟨_, hp⟩ := fixLow_plainT (v.scale t) g h'
  unfold readT RT.fixLow
  rw [hs, hp, fixPairs_drop, read_fixPairs, Tensor.pairs_scale, List.map_drop, List.length_map]
  simp only [Tensor.scale, ρ.mul]

theorem denseVars_insertChoice (v : Tensor) (pos count value : Nat) (h : v.denseVars = []) :
    (v.insertChoice pos count value).denseVars = [] := by
  simp [Tensor.insertChoice, h]

theorem denseF_insertChoice {F : Form} (h : ∀ v ∈ F.tensors, v.denseVars = [])
    (pos count value : Nat) : ∀ v ∈ (F.insertChoice pos count value).tensors, v.denseVars = [] := by
  intro v hv
  simp only [Form.insertChoice, List.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  exact denseVars_insertChoice _ _ _ _ (h w hw)

theorem denseF_scale {F : Form} (h : ∀ v ∈ F.tensors, v.denseVars = []) (x : E) :
    ∀ v ∈ (F.scale x).tensors, v.denseVars = [] := by
  intro v hv
  simp only [Form.scale, List.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [Tensor.denseVars_scale]
  exact h w hw

/-- One carried step (switch m's lift, closing m at batch index `i`) on a tensor. -/
def tStep (c : SwCoin) (p : LinkPlan) (i : Nat) (v : Tensor) : Tensor :=
  (((((v.insertChoice p.cut.bits (p.trb - p.cut.bits) (p.cut.firstRow / 2 ^ p.cut.bits)).insertChoice
    (p.vars + (p.trb - p.cut.bits)) (p.tb - (p.vars + (p.trb - p.cut.bits))) 0).insertChoice p.a
    (p.k - p.a) (p.first / 2 ^ p.a)).scale (wPow c.chi i)).scale c.eps).fixLow c.gamma

/-- The same step on a recipe tensor. -/
def rtStep (c : SwCoin) (p : LinkPlan) (i : Nat) (r : RT K) : RT K :=
  ((((r.insertChoice p.cut.bits (p.trb - p.cut.bits) (p.cut.firstRow / 2 ^ p.cut.bits)).insertChoice
    (p.vars + (p.trb - p.cut.bits)) (p.tb - (p.vars + (p.trb - p.cut.bits))) 0).insertChoice p.a
    (p.k - p.a) (p.first / 2 ^ p.a)).scale (ρ.val (wPow c.chi i))).fixLow (c.gamma.map ρ.val)
    (ρ.val c.eps)

theorem tStep_dense (c : SwCoin) (p : LinkPlan) (i : Nat) (v : Tensor) (h : v.denseVars = []) :
    (tStep c p i v).denseVars = [] := by
  unfold tStep
  refine (fixLow_plainT _ _ ?_).1
  rw [Tensor.denseVars_scale, Tensor.denseVars_scale]
  exact denseVars_insertChoice _ _ _ _ (denseVars_insertChoice _ _ _ _
    (denseVars_insertChoice _ _ _ _ h))

theorem readT_tStep (c : SwCoin) (p : LinkPlan) (i : Nat) (v : Tensor) (h : v.denseVars = []) :
    readT ρ (tStep c p i v) = rtStep ρ c p i (readT ρ v) := by
  unfold tStep rtStep
  rw [readT_fixLow ρ _ _ _ (by
      rw [Tensor.denseVars_scale]
      exact denseVars_insertChoice _ _ _ _ (denseVars_insertChoice _ _ _ _
        (denseVars_insertChoice _ _ _ _ h))),
    readT_scale, readT_insertChoice, readT_insertChoice, readT_insertChoice]

/-- On a form whose tensors have no written-out factor, a carried step maps each tensor. -/
theorem tensors_step (c : SwCoin) (p : LinkPlan) (i : Nat) (F : Form)
    (h : ∀ v ∈ F.tensors, v.denseVars = []) :
    (closeF c p i (liftF p F)).tensors = F.tensors.map (tStep c p i) := by
  unfold closeF liftF switchLift
  dsimp only
  rw [fixLow_tensors _ _ _ (denseF_scale (denseF_insertChoice (denseF_insertChoice
    (denseF_insertChoice h _ _ _) _ _ _) _ _ _) _)]
  simp only [Form.scale, Form.insertChoice, List.map_map]
  rfl

/-- The carried steps on a recipe tensor (closings n+1 .. n+r, batch index 0). -/
def rtCarry {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n : Nat) (r : RT K) : Nat → RT K
  | 0 => r
  | s + 1 => rtStep ρ (C.link (n + s + 1)) (P (n + s + 1)) 0 (rtCarry C P n r s)

/-- **Tensors, exactly**: after the carried steps the form's tensors read as the recipe's carry of
the read tensors. -/
theorem tensors_carry {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n : Nat) (G : Form)
    (hd : ∀ v ∈ G.tensors, v.denseVars = []) : ∀ r,
    (∀ v ∈ (carryF C P n G r).tensors, v.denseVars = []) ∧
    (carryF C P n G r).tensors.map (readT ρ) =
      G.tensors.map fun v => rtCarry ρ C P n (readT ρ v) r
  | 0 => ⟨hd, by simp [carryF, rtCarry]⟩
  | r + 1 => by
    obtain ⟨h1, h2⟩ := tensors_carry C P n G hd r
    have e := tensors_step (C.link (n + r + 1)) (P (n + r + 1)) 0 (carryF C P n G r) h1
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [carryF] at hv
      rw [e, List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact tStep_dense _ _ _ _ (h1 w hw)
    · simp only [carryF]
      rw [e, List.map_map]
      have e2 : (carryF C P n G r).tensors.map (readT ρ ∘ tStep (C.link (n + r + 1)) (P (n + r + 1)) 0) =
          ((carryF C P n G r).tensors.map (readT ρ)).map
            (rtStep ρ (C.link (n + r + 1)) (P (n + r + 1)) 0) := by
        rw [List.map_map]
        exact List.map_congr_left fun v hv => readT_tStep ρ _ _ _ v (h1 v hv)
      rw [e2, h2, List.map_map]
      rfl

/-- The carry's closed form (by `rt_link`). -/
theorem rtCarry_eq {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n : Nat) (S : K)
    (Q : List (K × K)) (R : Nat) (hl : ∀ r < R, LinkOk (P (n + r + 1)) (C.link (n + r + 1))) :
    ∀ r ≤ R, rtCarry ρ C P n ⟨S, Q⟩ r =
      ⟨S * ((List.range r).map fun r' => linkFactor ρ C P (n + r' + 1)).prod,
        (List.range r).foldl (fun Q r' => padZ Q (P (n + r' + 1)).vars (zc (P (n + r' + 1)))) Q⟩
  | 0, _ => by simp [rtCarry]
  | r + 1, hr => by
    rw [rtCarry, rtCarry_eq C P n S Q R hl r (by omega)]
    obtain ⟨hb, ha, hk, hg⟩ := hl r (by omega)
    have hgl : ((C.link (n + r + 1)).gamma.map ρ.val).length = (P (n + r + 1)).k := by
      rw [List.length_map, hg]
    unfold rtStep
    rw [rt_link _ _ _ _ _ _ hb ha hk hgl, List.range_succ, List.map_append, List.prod_append,
      List.foldl_append, List.map_singleton, List.prod_singleton, List.foldl_cons, List.foldl_nil,
      read_wPow, pow_zero, linkFactor]
    congr 1
    ring

/-- **One piece, pushed**: a recipe tensor on group g_n's table, weighted χ_n^i, fixed at closing n
and carried to closing 24, is the piece's `pushRT`. -/
theorem carry_piece {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat)
    (hl : ∀ r < lastLink - n, LinkOk (P (n + r + 1)) (C.link (n + r + 1))) (r : RT K) :
    rtCarry ρ C P n (((r.scale (ρ.val (wPow (C.link n).chi i))).fixLow
        ((C.link n).gamma.map ρ.val) (ρ.val (C.link n).eps))) (lastLink - n) =
      pushRT ρ C P n i r := by
  obtain ⟨s, Q⟩ := r
  simp only [RT.scale, RT.fixLow]
  rw [rtCarry_eq ρ C P n _ _ (lastLink - n) hl (lastLink - n) le_rfl]
  unfold pushRT laterScalar padFrom
  rw [read_wPow, List.length_map]
  congr 1
  ring

/-! ### Single entries: the bounded tie -/

/-- `R` is tied to the entries-only form `f` on the first `2^c` entries, and `f` is 0 above. -/
def BR (R : RF K) (f : Form) (c : Nat) : Prop :=
  f.tensors = [] ∧ R.Vars c ∧ (∀ j < 2 ^ c, R.val j = ρ.val (f.entry j)) ∧
    (∀ j, 2 ^ c ≤ j → ρ.val (f.entry j) = 0)

theorem unshift_lt (pos count c J : Nat) (hp : pos ≤ c) :
    unshift pos count J < 2 ^ c ↔ J < 2 ^ (c + count) := by
  unfold unshift
  have eA : 2 ^ c = 2 ^ pos * 2 ^ (c - pos) := by rw [← pow_add]; congr 1; omega
  have eB : 2 ^ (c + count) = 2 ^ (c - pos) * 2 ^ (pos + count) := by
    rw [← pow_add]; congr 1; omega
  have hA : 0 < 2 ^ pos := by positivity
  have hm : J % 2 ^ pos < 2 ^ pos := Nat.mod_lt _ hA
  rw [eA, eB]
  constructor
  · intro h
    have hq : J / 2 ^ (pos + count) < 2 ^ (c - pos) := by
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul_left (2 ^ pos) hc
      omega
    exact (Nat.div_lt_iff_lt_mul (by positivity)).1 hq
  · intro h
    have hq : J / 2 ^ (pos + count) < 2 ^ (c - pos) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).2 h
    have hq' : J / 2 ^ (pos + count) + 1 ≤ 2 ^ (c - pos) := hq
    have := Nat.mul_le_mul_left (2 ^ pos) hq'
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

theorem br_insertChoice {R : RF K} {f : Form} {c : Nat} (h : BR ρ R f c) (pos count value : Nat)
    (hp : pos ≤ c) :
    BR ρ (R.insertChoice pos count value) (f.insertChoice pos count value) (c + count) := by
  obtain ⟨h0, hv, hlo, hhi⟩ := h
  have hf : ∀ v ∈ f.tensors, pos ≤ v.vars := fun v hv' => by rw [h0] at hv'; cases hv'
  have hr : ∀ r ∈ R.tensors, pos ≤ r.vars := fun r hr' => by rw [hv r hr']; exact hp
  refine ⟨by simp [Form.insertChoice, h0], RF.vars_insertChoice hv hp count value, ?_, ?_⟩
  · intro J hJ
    rw [RF.val_insertChoice R pos count value J hr, Form.entry_insertChoice ρ f pos count value J hf,
      hlo _ ((unshift_lt pos count c J hp).2 hJ)]
  · intro J hJ
    rw [Form.entry_insertChoice ρ f pos count value J hf,
      hhi _ (Nat.le_of_not_lt fun h' => absurd ((unshift_lt pos count c J hp).1 h') (by omega)),
      mul_zero]

theorem br_scale {R : RF K} {f : Form} {c : Nat} (h : BR ρ R f c) (x : E) :
    BR ρ (R.scale (ρ.val x)) (f.scale x) c := by
  obtain ⟨h0, hv, hlo, hhi⟩ := h
  refine ⟨by simp [Form.scale, h0], RF.vars_scale hv _, fun j hj => ?_, fun j hj => ?_⟩
  · rw [RF.val_scale, Form.entry_scale, hlo j hj]
  · rw [Form.entry_scale, hhi j hj, zero_mul]

theorem br_fixLow {R : RF K} {f : Form} {c : Nat} (h : BR ρ R f c) (g : List E) (t : E)
    (hg : g.length ≤ c) :
    BR ρ (R.fixLow (g.map ρ.val) (ρ.val t)) (f.fixLow g t) (c - g.length) := by
  obtain ⟨h0, hv, hlo, hhi⟩ := h
  have hf : ∀ v ∈ f.tensors, g.length ≤ v.vars ∧ v.InOrder := fun v hv' => by
    rw [h0] at hv'; cases hv'
  have hr : ∀ r ∈ R.tensors, (g.map ρ.val).length ≤ r.vars := fun r hr' => by
    rw [hv r hr', List.length_map]; exact hg
  have hidx : ∀ p b, b < 2 ^ g.length → (p < 2 ^ (c - g.length) ↔ b + 2 ^ g.length * p < 2 ^ c) := by
    intro p b hb
    have e : 2 ^ c = 2 ^ g.length * 2 ^ (c - g.length) := by rw [← pow_add]; congr 1; omega
    rw [e]
    constructor
    · intro hp
      have : p + 1 ≤ 2 ^ (c - g.length) := hp
      have := Nat.mul_le_mul_left (2 ^ g.length) this
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · intro hp
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul_left (2 ^ g.length) hc
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fixLow_tensors f g t (fun v hv' => by rw [h0] at hv'; cases hv'), h0]
    rfl
  · have := RF.vars_fixLow hv (g.map ρ.val) (ρ.val t)
    rwa [List.length_map] at this
  · intro p hp
    rw [RF.val_fixLow R _ _ hr p, Form.fixLow_val ρ f g t hf p, lowSum_eq]
    congr 1
    unfold lowK
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    rw [List.length_map]
    rw [List.mem_range, List.length_map] at hb
    rw [hlo _ ((hidx p b hb).1 hp)]
  · intro p hp
    rw [Form.fixLow_val ρ f g t hf p, lowSum_eq]
    have e : lowK (g.map ρ.val) p (fun j => ρ.val (f.entry j)) =
        lowK (g.map ρ.val) p (fun _ => 0) := by
      unfold lowK
      refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
      rw [List.mem_range, List.length_map] at hb
      rw [List.length_map]
      dsimp only
      rw [hhi _ (Nat.le_of_not_lt fun h' => absurd ((hidx p b hb).2 h') (by omega))]
    rw [e, lowK_zero, zero_mul]

/-- One carried step keeps the bounded tie; the column count grows by the switch's zero pads. -/
theorem br_step {R : RF K} {f : Form} {c : Nat} (h : BR ρ R f c) (cc : SwCoin) (p : LinkPlan)
    (hok : LinkOk p cc) (hv : p.vars ≤ c) :
    BR ρ ⟨R.tensors.map (rtStep ρ cc p 0)⟩ (closeF cc p 0 (liftF p f)) (c + zc p) := by
  obtain ⟨hb, ha, hk, hg⟩ := hok
  unfold closeF liftF switchLift
  dsimp only
  have h1 := br_insertChoice ρ h p.cut.bits (p.trb - p.cut.bits) (p.cut.firstRow / 2 ^ p.cut.bits)
    (by omega)
  have h2 := br_insertChoice ρ h1 (p.vars + (p.trb - p.cut.bits))
    (p.tb - (p.vars + (p.trb - p.cut.bits))) 0 (by omega)
  have h3 := br_insertChoice ρ h2 p.a (p.k - p.a) (p.first / 2 ^ p.a) (by omega)
  have h4 := br_scale ρ h3 (wPow cc.chi 0)
  have h5 := br_fixLow ρ h4 cc.gamma cc.eps (by omega)
  have e : c + (p.trb - p.cut.bits) + (p.tb - (p.vars + (p.trb - p.cut.bits))) + (p.k - p.a) -
      cc.gamma.length = c + zc p := by
    unfold zc; omega
  rw [e] at h5
  have eR : (⟨R.tensors.map (rtStep ρ cc p 0)⟩ : RF K) =
      (((((R.insertChoice p.cut.bits (p.trb - p.cut.bits) (p.cut.firstRow / 2 ^ p.cut.bits)).insertChoice
        (p.vars + (p.trb - p.cut.bits)) (p.tb - (p.vars + (p.trb - p.cut.bits))) 0).insertChoice p.a
        (p.k - p.a) (p.first / 2 ^ p.a)).scale (ρ.val (wPow cc.chi 0))).fixLow (cc.gamma.map ρ.val)
        (ρ.val cc.eps)) := by
    simp only [RF.fixLow, RF.scale, RF.insertChoice, List.map_map]
    rfl
  rw [eR]
  exact h5

theorem zFrom_succ (P : Nat → LinkPlan) (n r : Nat) :
    zFrom P n (r + 1) = zFrom P n r + zc (P (n + r + 1)) := by
  simp [zFrom, List.range_succ, List.map_append, List.sum_append]

/-- **Single entries, bounded**: the carried steps keep the bounded tie. -/
theorem br_carry {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n : Nat) {R : RF K} {G : Form}
    {c0 : Nat} (h0 : BR ρ R G c0) (hl : LaterOk C P n c0) : ∀ r ≤ lastLink - n,
    BR ρ ⟨R.tensors.map fun x => rtCarry ρ C P n x r⟩ (carryF C P n G r) (c0 + zFrom P n r)
  | 0, _ => by
    have e : (⟨R.tensors.map fun x => rtCarry ρ C P n x 0⟩ : RF K) = R := by
      simp [rtCarry]
    rw [e]
    simpa [carryF, zFrom] using h0
  | r + 1, hr => by
    have ih := br_carry C P n h0 hl r (by omega)
    obtain ⟨hok, hv⟩ := hl r (by omega)
    have h := br_step ρ ih (C.link (n + r + 1)) (P (n + r + 1)) hok hv
    rw [zFrom_succ, ← Nat.add_assoc]
    simp only [List.map_map] at h
    exact h

/-- An entry is its tensors' part plus its single entries' part. -/
theorem entry_split (f : Form) (j : Nat) :
    ρ.val (f.entry j) = (f.tensors.map fun v => ρ.val (v.entry j)).sum +
      ρ.val (({ entries := f.entries } : Form).entry j) := by
  rw [Form.entry_val, Form.entry_val ρ { entries := f.entries }]
  simp

/-- The carried steps act on the single entries alone. -/
theorem entries_carry {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n : Nat) (G : Form) :
    ∀ r, ({ entries := (carryF C P n G r).entries } : Form) =
      carryF C P n ({ entries := G.entries } : Form) r
  | 0 => rfl
  | r + 1 => by
    simp only [carryF]
    rw [← entries_carry C P n G r]
    rfl

/-! ### The sample row on group g_n's `c` (`formMade`, `addToGroupRow`) -/

/-- `formMade`'s main-table term. -/
def onMainT (codes : Codes) (s : OracleShape) (seed : SampleSeed) : Tensor :=
  Tensor.eq (seed.z.take (Send.cube codes s).mainBits)
    (Send.front seed.z (Send.cube codes s) (Send.cube codes s).mainBits false)

/-- `formMade`'s mask-table term. -/
def onMaskT (codes : Codes) (s : OracleShape) (seed : SampleSeed) : Tensor :=
  Tensor.eq (seed.z.take (Send.cube codes s).maskBits)
    (Send.front seed.z (Send.cube codes s) (Send.cube codes s).maskBits true)

/-- `formMade`'s coefficient of a pad unit. -/
def unitCoeff (codes : Codes) (s : OracleShape) (seed : SampleSeed) (answer : Nat) (p : PadPlace) : E :=
  subE (if p.answer == answer then mulE seed.beta p.basis else zeroE)
    ((if p.part == .main then onMainT codes s seed else onMaskT codes s seed).entry p.index)

/-- `formMade`'s units. -/
def row0Of (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed) (answer : Nat)
    (places : List PadPlace) : Row :=
  places.foldl (fun (r : Row) p => r.addUnit o p.part p.index (unitCoeff codes s seed answer p))
    { kind := .sample }

/-- `formMade`'s row. -/
def rowOf (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed) (answer : Nat)
    (places : List PadPlace) : Row :=
  let row1 := if (Send.cube codes s).hasMain then
    (row0Of codes s o seed answer places).add o .main (onMainT codes s seed)
    else row0Of codes s o seed answer places
  if (Send.cube codes s).hasMask then row1.add o .mask (onMaskT codes s seed) else row1

theorem formMade_eq (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed) (answer : Nat)
    (places : List PadPlace) (h : VerifiableInference.Desc.Own.padMade codes s = some places) :
    VerifiableInference.Desc.Own.formMade codes s o seed answer =
      some (rowOf codes s o seed answer places) := by
  unfold VerifiableInference.Desc.Own.formMade
  rw [h]
  rfl

theorem foldl_addUnit (o : Nat) (cf : PadPlace → E) : ∀ (l : List PadPlace) (r : Row),
    (l.foldl (fun (r : Row) p => r.addUnit o p.part p.index (cf p)) r).terms = r.terms ∧
    (l.foldl (fun (r : Row) p => r.addUnit o p.part p.index (cf p)) r).runs = r.runs ∧
    (l.foldl (fun (r : Row) p => r.addUnit o p.part p.index (cf p)) r).forms = r.forms ∧
    (l.foldl (fun (r : Row) p => r.addUnit o p.part p.index (cf p)) r).units.toList =
      r.units.toList ++ l.map fun p => (⟨o, p.part, p.index, cf p⟩ : Single)
  | [], r => by simp
  | p :: l, r => by
    obtain ⟨h1, h2, h3, h4⟩ := foldl_addUnit o cf l (r.addUnit o p.part p.index (cf p))
    simp only [List.foldl_cons]
    refine ⟨h1, h2, h3, ?_⟩
    rw [h4]
    simp [Row.addUnit]

theorem rowOf_facts (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed) (answer : Nat)
    (places : List PadPlace) :
    (rowOf codes s o seed answer places).runs = #[] ∧ (rowOf codes s o seed answer places).forms = #[] ∧
    (rowOf codes s o seed answer places).units.toList =
      places.map (fun p => (⟨o, p.part, p.index, unitCoeff codes s seed answer p⟩ : Single)) ∧
    (rowOf codes s o seed answer places).terms.toList =
      (if (Send.cube codes s).hasMain then [(⟨o, .main, onMainT codes s seed⟩ : Term)] else []) ++
        (if (Send.cube codes s).hasMask then [(⟨o, .mask, onMaskT codes s seed⟩ : Term)] else []) := by
  obtain ⟨h1, h2, h3, h4⟩ := foldl_addUnit o (unitCoeff codes s seed answer) places { kind := .sample }
  have e1 : (row0Of codes s o seed answer places).terms = #[] := h1
  have e2 : (row0Of codes s o seed answer places).runs = #[] := h2
  have e3 : (row0Of codes s o seed answer places).forms = #[] := h3
  have e4 : (row0Of codes s o seed answer places).units.toList =
      places.map (fun p => (⟨o, p.part, p.index, unitCoeff codes s seed answer p⟩ : Single)) := by
    rw [show (row0Of codes s o seed answer places).units.toList = _ from h4]
    simp
  unfold rowOf
  cases (Send.cube codes s).hasMain <;> cases (Send.cube codes s).hasMask <;>
    simp [Row.add, e1, e2, e3, e4]

theorem addTermTo_main {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow}
    {o idx first : Nat} {v : Tensor} (hf : L.find o = some idx) (hk : L.kept.getD idx false = false)
    (hm : L.mainFirst.getD idx none = some first)
    (h : addTermTo S L x acc ⟨o, .main, v⟩ = some acc') :
    acc'.c = acc.c.add ((v.scale x).insertChoice (S.rowBits o .main) (L.k - S.rowBits o .main)
      (first / 2 ^ S.rowBits o .main)) := by
  unfold addTermTo at h
  simp only [hf, hk, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · cases h
    rfl

theorem addEntryTo_main {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow}
    {o idx first index : Nat} {coeff : E} (hf : L.find o = some idx)
    (hk : L.kept.getD idx false = false) (hm : L.mainFirst.getD idx none = some first)
    (h : addEntryTo S L x acc o .main index coeff = some acc') :
    acc'.c = acc.c.addEntry (groupIndex index (S.rowBits o .main) first L.k) (mulE x coeff) := by
  unfold addEntryTo at h
  simp only [hf, hk, hm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  rw [← h]

theorem units_c {S : Statement} {L : GroupLayout} {x : E} {o idx first : Nat}
    (hf : L.find o = some idx) (hk : L.kept.getD idx false = false)
    (hm : L.mainFirst.getD idx none = some first) (cf : PadPlace → E) :
    ∀ (l : List PadPlace) (acc acc' : GroupRow),
    (l.map fun p => (⟨o, p.part, p.index, cf p⟩ : Single)).foldlM
      (fun acc u => addEntryTo S L x acc u.oracle u.part u.index u.coeff) acc = some acc' →
    acc'.c.tensors = acc.c.tensors ∧ ∀ j,
      ρ.val (({ entries := acc'.c.entries } : Form).entry j) =
        ρ.val (({ entries := acc.c.entries } : Form).entry j) +
        ((l.filter fun p => p.part == .main).map fun p =>
          if groupIndex p.index (S.rowBits o .main) first L.k = j then ρ.val (mulE x (cf p))
          else 0).sum
  | [], acc, acc', h => by
    simp only [List.map_nil, List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | p :: l, acc, acc', h => by
    simp only [List.map_cons, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, h2⟩ := h
    obtain ⟨t2, e2⟩ := units_c hf hk hm cf l b acc' h2
    cases hp : p.part with
    | main =>
      rw [hp] at h1
      have eb := addEntryTo_main hf hk hm h1
      refine ⟨by rw [t2, eb]; rfl, fun j => ?_⟩
      rw [e2 j, eb]
      have e : ({ entries := (acc.c.addEntry (groupIndex p.index (S.rowBits o .main) first L.k)
          (mulE x (cf p))).entries } : Form) =
          ({ entries := acc.c.entries } : Form).addEntry
            (groupIndex p.index (S.rowBits o .main) first L.k) (mulE x (cf p)) := rfl
      rw [e, Form.entry_addEntry, List.filter_cons, hp]
      simp only [show (Part.main == Part.main) = true from rfl, if_true, List.map_cons,
        List.sum_cons]
      ring
    | mask =>
      rw [hp] at h1
      have eb := addEntryTo_c (Or.inl rfl) h1
      refine ⟨by rw [t2, eb], fun j => ?_⟩
      rw [e2 j, eb, List.filter_cons, hp]
      simp only [show (Part.mask == Part.main) = false from rfl, Bool.false_eq_true, if_false]

/-- **The sample row on group g_n's `c`**: the main term (if any) as one tensor moved by `onGroup`,
and the main units as single entries at their group indices. -/
theorem addToGroupRow_sample {S : Statement} {L : GroupLayout} {x : E} {o idx first : Nat}
    (hf : L.find o = some idx) (hk : L.kept.getD idx false = false)
    (hm : L.mainFirst.getD idx none = some first) (row : Row) (hb : Bool) (v : Tensor)
    (tk : List Term) (htk : ∀ t ∈ tk, t.part = .mask) (places : List PadPlace) (cf : PadPlace → E)
    (ht : row.terms.toList = (if hb then [(⟨o, .main, v⟩ : Term)] else []) ++ tk)
    (hu : row.units.toList = places.map fun p => (⟨o, p.part, p.index, cf p⟩ : Single))
    (hr : row.runs = #[]) (hfo : row.forms = #[]) {acc : GroupRow}
    (h : addToGroupRow S L row x {} = some acc) :
    acc.c.tensors = (if hb then [(v.scale x).insertChoice (S.rowBits o .main)
        (L.k - S.rowBits o .main) (first / 2 ^ S.rowBits o .main)] else []) ∧
    ∀ j, ρ.val (({ entries := acc.c.entries } : Form).entry j) =
      ((places.filter fun p => p.part == .main).map fun p =>
        if groupIndex p.index (S.rowBits o .main) first L.k = j then ρ.val (mulE x (cf p))
        else 0).sum := by
  unfold addToGroupRow at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, rfl⟩ := h
  rw [← Array.foldlM_toList] at h1 h2 h3 h4
  rw [hr] at h3
  rw [hfo] at h4
  simp only [List.foldlM_nil, pure, Option.some.injEq] at h3 h4
  subst h3 h4
  rw [ht, List.foldlM_append] at h1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨b1, h1a, h1b⟩ := h1
  have e1 := foldlM_c _ (fun t : Term => Quiet L t.oracle t.part)
    (fun _ _ _ hq' h' => addTermTo_c hq' h') tk _ _ (fun t ht' => Or.inl (htk t ht')) h1b
  have hb1 : b1.c = if hb then ({} : Form).add ((v.scale x).insertChoice (S.rowBits o .main)
      (L.k - S.rowBits o .main) (first / 2 ^ S.rowBits o .main)) else {} := by
    cases hb
    · simp only [Bool.false_eq_true, ↓reduceIte, List.foldlM_nil, pure, Option.some.injEq] at h1a
      rw [← h1a, ready_c]
      rfl
    · simp only [↓reduceIte, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff, pure, Option.some.injEq] at h1a
      obtain ⟨b0, hb0, rfl⟩ := h1a
      rw [addTermTo_main hf hk hm hb0, ready_c]
      rfl
  rw [hu] at h2
  obtain ⟨t2, e2⟩ := units_c ρ hf hk hm cf places a1 a2 h2
  refine ⟨?_, fun j => ?_⟩
  · show a2.c.tensors = _
    rw [t2, e1, hb1]
    cases hb <;> rfl
  · show ρ.val (({ entries := a2.c.entries } : Form).entry j) = _
    rw [e2 j, e1, hb1]
    have e0 : ρ.val (({ entries := (if hb then ({} : Form).add ((v.scale x).insertChoice
        (S.rowBits o .main) (L.k - S.rowBits o .main) (first / 2 ^ S.rowBits o .main))
        else {}).entries } : Form).entry j) = 0 := by
      cases hb <;> exact Form.entry_empty ρ j
    rw [e0, zero_add]

theorem part_main_of_beq {q : Part} (h : (q == .main) = true) : q = .main := by
  cases q
  · rfl
  · exact absurd h (by decide)

/-! ### Sample rows: the closed form -/

/-- **Sample row, closed form** (the proof of `SamplePsiSpec`'s conclusion, under `L.k ≤ nv`: the
group's row variables fit the units' table; the nv equation itself is not needed). -/
theorem samplePsi_core {SC : Type} (C : SwCoins SC) (P : Nat → LinkPlan) (n i : Nat) (S : Statement)
    (L : GroupLayout) (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed)
    (answer : Nat) (row : Row) (places : List PadPlace) (idx first nv : Nat) (G : Form)
    (hrow : VerifiableInference.Desc.Own.formMade codes s o seed answer = some row)
    (hpad : VerifiableInference.Desc.Own.padMade codes s = some places)
    (hf : L.find o = some idx) (hk : L.kept.getD idx false = false)
    (hm : L.mainFirst.getD idx none = some first)
    (hidx : ∀ p ∈ places, p.part = .main →
      groupIndex p.index (S.rowBits o .main) first L.k < 2 ^ nv)
    (hg : (C.link n).gamma.length = L.k) (hkn : L.k ≤ nv) (hl : LaterOk C P n (nv - L.k))
    (hG : psiRow S L C P n i row = some G) :
    ∀ j < 2 ^ (nv - L.k + zFrom P n (lastLink - n)),
      RF.val ⟨(samplePieces ρ codes s seed answer places (S.rowBits o .main) L.k first nv).map
        (pushRT ρ C P n i)⟩ j = ρ.val (G.entry j) := by
  intro j hj
  have hl' : ∀ r < lastLink - n, LinkOk (P (n + r + 1)) (C.link (n + r + 1)) :=
    fun r hr => (hl r hr).1
  rw [formMade_eq codes s o seed answer places hpad, Option.some.injEq] at hrow
  subst hrow
  obtain ⟨hr, hfo, hu, ht⟩ := rowOf_facts codes s o seed answer places
  unfold psiRow rowC at hG
  rw [Option.map_map, Option.map_eq_some_iff] at hG
  obtain ⟨acc, hacc, hGe⟩ := hG
  subst hGe
  simp only [Function.comp_apply]
  have htk : ∀ t ∈ (if (Send.cube codes s).hasMask then
      [(⟨o, .mask, onMaskT codes s seed⟩ : Term)] else []), t.part = .mask := by
    intro t ht'
    split at ht'
    · rw [List.mem_singleton] at ht'
      rw [ht']
    · cases ht'
  obtain ⟨htens, hent⟩ := addToGroupRow_sample ρ hf hk hm _ _ _ _ htk places _ ht hu hr hfo hacc
  -- the tensors, exactly
  have hdT : ((onMainT codes s seed).scale (wPow (C.link n).chi i)).denseVars = [] := by
    rw [Tensor.denseVars_scale]
    rfl
  have hd0 : ∀ v ∈ acc.c.tensors, v.denseVars = [] := by
    rw [htens]
    split
    · intro v hv
      rw [List.mem_singleton] at hv
      rw [hv]
      exact denseVars_insertChoice _ _ _ _ hdT
    · intro v hv
      cases hv
  have hG0t := fixLow_tensors acc.c (C.link n).gamma (C.link n).eps hd0
  have hd1 : ∀ v ∈ (acc.c.fixLow (C.link n).gamma (C.link n).eps).tensors, v.denseVars = [] := by
    rw [hG0t]
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact (fixLow_plainT _ _ (by rw [Tensor.denseVars_scale]; exact hd0 w hw)).1
  obtain ⟨hdF, hmapF⟩ := tensors_carry ρ C P n _ hd1 (lastLink - n)
  have hT : ((carryF C P n (acc.c.fixLow (C.link n).gamma (C.link n).eps) (lastLink - n)).tensors.map
      fun v => ρ.val (v.entry j)).sum =
      ((if (Send.cube codes s).hasMain then [pushRT ρ C P n i ((readT ρ (onMainT codes s seed)).insertChoice
        (S.rowBits o .main) (L.k - S.rowBits o .main) (first / 2 ^ S.rowBits o .main))] else []).map
        fun r => r.val j).sum := by
    have e1 : ((carryF C P n (acc.c.fixLow (C.link n).gamma (C.link n).eps) (lastLink - n)).tensors.map
        fun v => ρ.val (v.entry j)) =
        ((carryF C P n (acc.c.fixLow (C.link n).gamma (C.link n).eps) (lastLink - n)).tensors.map
          (readT ρ)).map fun r => r.val j := by
      rw [List.map_map]
      exact List.map_congr_left fun v hv => (readsT_read ρ v (hdF v hv) j).symm
    rw [e1, hmapF, hG0t, htens]
    split
    · simp only [List.map_cons, List.map_nil]
      rw [readT_fixLow ρ _ _ _ (denseVars_insertChoice _ _ _ _ hdT), readT_insertChoice, readT_scale,
        ← carry_piece ρ C P n i hl']
      rfl
    · rfl
  -- the single entries, bounded
  let up : PadPlace → RT K := fun p =>
    ⟨ρ.val (subE (if p.answer == answer then mulE seed.beta p.basis else zeroE)
        ((onMainT codes s seed).entry p.index)),
      choiceK nv (groupIndex p.index (S.rowBits o .main) first L.k)⟩
  let R0 : RF K := ⟨(places.filter fun p => p.part == .main).map fun p =>
    (up p).scale (ρ.val (wPow (C.link n).chi i))⟩
  have hB0 : BR ρ R0 ({ entries := acc.c.entries } : Form) nv := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro r hr'
      simp only [R0, List.mem_map] at hr'
      obtain ⟨p, _, rfl⟩ := hr'
      simp [RT.vars, RT.scale, up, choiceK_length]
    · intro j' hj'
      rw [hent j']
      simp only [RF.val, R0, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      rw [List.mem_filter] at hp
      have hpm := part_main_of_beq hp.2
      have hgi := hidx p hp.1 hpm
      simp only [Function.comp_apply, RT.val, RT.scale, up, wVal_choice, Nat.mod_eq_of_lt hj',
        Nat.mod_eq_of_lt hgi, unitCoeff, hpm, show (Part.main == Part.main) = true from rfl,
        if_true, ρ.mul]
      by_cases hq : groupIndex p.index (S.rowBits o .main) first L.k = j'
      · rw [if_pos hq, if_pos hq.symm]
        ring
      · rw [if_neg hq, if_neg (Ne.symm hq)]
        ring
    · intro j' hj'
      rw [hent j']
      apply List.sum_eq_zero
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      rw [List.mem_filter] at hp
      have hgi := hidx p hp.1 (part_main_of_beq hp.2)
      rw [if_neg (by omega)]
  have hB1 := br_fixLow ρ hB0 (C.link n).gamma (C.link n).eps (by rw [hg]; exact hkn)
  rw [hg] at hB1
  have e01 : ({ entries := acc.c.entries } : Form).fixLow (C.link n).gamma (C.link n).eps =
      ({ entries := (acc.c.fixLow (C.link n).gamma (C.link n).eps).entries } : Form) := rfl
  rw [e01] at hB1
  have hB2 := br_carry ρ C P n hB1 hl (lastLink - n) le_rfl
  rw [← entries_carry] at hB2
  have hE := hB2.2.2.1 j hj
  have hRU : (⟨(R0.fixLow ((C.link n).gamma.map ρ.val) (ρ.val (C.link n).eps)).tensors.map
      fun x => rtCarry ρ C P n x (lastLink - n)⟩ : RF K) =
      ⟨(places.filter fun p => p.part == .main).map fun p => pushRT ρ C P n i (up p)⟩ := by
    simp only [RF.fixLow, R0, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => carry_piece ρ C P n i hl' (up p)
  rw [hRU] at hE
  rw [entry_split ρ _ j, hT, ← hE]
  unfold samplePieces
  simp only [RF.val, List.map_append, List.sum_append, List.map_map]
  congr 1
  split <;> rfl

/-- **`SamplePsiSpec` holds.** The spec now carries the plan fact `rowBits o .main ≤ mainBits`
that it was missing when first published; without it the spec is false (`SW-PSI.md` §10). -/
theorem samplePsiSpec : SamplePsiSpec ρ :=
  fun _ C P n i S L codes s o seed answer row places idx first nv G hrow hpad hf hk hm hnv hfit
    hidx hg hl hG => samplePsi_core ρ C P n i S L codes s o seed answer row places idx first nv G
      hrow hpad hf hk hm hidx hg (by omega) hl hG

/-! ## 6. Kept members at closing n (`KeptClosePsiSpec`)

A kept member's parts go to `acc.kept` (`onKept`), not to `c`: not moved, not folded, and at the
fold scaled by `foldKeptFactor ε γ`. So the entries are tracked directly, with no bounded tie. -/

/-- A kept list that holds nothing, or one form on `o` only. -/
def OnlyO (o : Nat) (kept : Array KeptForm) : Prop := kept = #[] ∨ ∃ F, kept = #[⟨o, F⟩]

theorem onKept_only {o : Nat} {kept : Array KeptForm} (h : OnlyO o kept) (f : Form → Form) :
    OnlyO o (onKept kept o f) ∧ keptOf (onKept kept o f) o = f (keptOf kept o) := by
  rcases h with rfl | ⟨F, rfl⟩
  · have e : onKept #[] o f = #[⟨o, f {}⟩] := by simp [onKept]
    rw [e]
    exact ⟨Or.inr ⟨_, rfl⟩, by simp [keptOf]⟩
  · have e : onKept #[⟨o, F⟩] o f = #[⟨o, f F⟩] := by simp [onKept]
    rw [e]
    exact ⟨Or.inr ⟨_, rfl⟩, by simp [keptOf]⟩

theorem ready_kept (acc : GroupRow) (L : GroupLayout) : (acc.ready L).kept = acc.kept := by
  unfold GroupRow.ready
  split <;> rfl

theorem addTermTo_keptMain {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow}
    {o idx : Nat} {v : Tensor} (hf : L.find o = some idx) (hk : L.kept.getD idx false = true)
    (h : addTermTo S L x acc ⟨o, .main, v⟩ = some acc') :
    acc'.kept = onKept acc.kept o fun f => f.add (v.scale x) := by
  unfold addTermTo at h
  simp only [hf, hk, if_true, Option.some.injEq] at h
  rw [← h]

theorem addTermTo_mask_kept {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow}
    {t : Term} (hp : t.part = .mask) (h : addTermTo S L x acc t = some acc') :
    acc'.kept = acc.kept := by
  unfold addTermTo at h
  cases hf : L.find t.oracle with
  | none => simp only [hf] at h; cases h
  | some i =>
    simp only [hf, hp] at h
    cases hm : L.maskFirst.getD i none with
    | none => simp only [hm] at h; cases h
    | some first =>
      simp only [hm] at h
      split at h
      · cases h
      · cases h; rfl

theorem addEntryTo_keptMain {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow}
    {o idx index : Nat} {coeff : E} (hf : L.find o = some idx) (hk : L.kept.getD idx false = true)
    (h : addEntryTo S L x acc o .main index coeff = some acc') :
    acc'.kept = onKept acc.kept o fun f => f.addEntry index (mulE x coeff) := by
  unfold addEntryTo at h
  simp only [hf, hk, if_true, Option.some.injEq] at h
  rw [← h]

theorem addEntryTo_mask_kept {S : Statement} {L : GroupLayout} {x : E} {acc acc' : GroupRow}
    {o index : Nat} {coeff : E} (h : addEntryTo S L x acc o .mask index coeff = some acc') :
    acc'.kept = acc.kept := by
  unfold addEntryTo at h
  cases hf : L.find o with
  | none => simp only [hf] at h; cases h
  | some i =>
    simp only [hf] at h
    cases hm : L.maskFirst.getD i none with
    | none => simp only [hm] at h; cases h
    | some first =>
      simp only [hm] at h
      split at h
      · cases h; rfl
      · cases h

/-- A `foldlM` whose every step keeps `kept` keeps `kept`. -/
theorem foldlM_kept {α : Type} (step : GroupRow → α → Option GroupRow) (P : α → Prop)
    (hs : ∀ acc a acc', P a → step acc a = some acc' → acc'.kept = acc.kept) :
    ∀ (l : List α) (acc acc' : GroupRow), (∀ a ∈ l, P a) → l.foldlM step acc = some acc' →
      acc'.kept = acc.kept
  | [], acc, acc', _, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    rw [h]
  | a :: l, acc, acc', hl, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, h2⟩ := h
    rw [foldlM_kept step P hs l b acc' (fun a' h' => hl a' (by simp [h'])) h2,
      hs acc a b (hl a (by simp)) h1]

theorem units_kept {S : Statement} {L : GroupLayout} {x : E} {o idx : Nat}
    (hf : L.find o = some idx) (hk : L.kept.getD idx false = true) (cf : PadPlace → E) :
    ∀ (l : List PadPlace) (acc acc' : GroupRow), OnlyO o acc.kept →
    (l.map fun p => (⟨o, p.part, p.index, cf p⟩ : Single)).foldlM
      (fun acc u => addEntryTo S L x acc u.oracle u.part u.index u.coeff) acc = some acc' →
    OnlyO o acc'.kept ∧ ∀ j, ρ.val ((keptOf acc'.kept o).entry j) =
      ρ.val ((keptOf acc.kept o).entry j) +
      ((l.filter fun p => p.part == .main).map fun p =>
        if p.index = j then ρ.val (mulE x (cf p)) else 0).sum
  | [], acc, acc', ho, h => by
    simp only [List.map_nil, List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨ho, fun j => by simp⟩
  | p :: l, acc, acc', ho, h => by
    simp only [List.map_cons, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h1, h2⟩ := h
    cases hp : p.part with
    | main =>
      rw [hp] at h1
      have eb := addEntryTo_keptMain hf hk h1
      obtain ⟨hob, ekb⟩ := onKept_only ho (fun f => f.addEntry p.index (mulE x (cf p)))
      rw [← eb] at hob ekb
      obtain ⟨ho', e2⟩ := units_kept hf hk cf l b acc' hob h2
      refine ⟨ho', fun j => ?_⟩
      rw [e2 j, ekb, Form.entry_addEntry, List.filter_cons, hp]
      simp only [show (Part.main == Part.main) = true from rfl, if_true, List.map_cons,
        List.sum_cons]
      ring
    | mask =>
      rw [hp] at h1
      have eb := addEntryTo_mask_kept h1
      obtain ⟨ho', e2⟩ := units_kept hf hk cf l b acc' (by rw [eb]; exact ho) h2
      refine ⟨ho', fun j => ?_⟩
      rw [e2 j, eb, List.filter_cons, hp]
      simp only [show (Part.mask == Part.main) = false from rfl, Bool.false_eq_true, if_false]

/-- **The sample row on a kept member's own table**: the main term (if any) as one tensor, not
moved, and the main units as single entries at their own indices. -/
theorem addToGroupRow_keptSample {S : Statement} {L : GroupLayout} {x : E} {o idx : Nat}
    (hf : L.find o = some idx) (hk : L.kept.getD idx false = true) (row : Row) (hb : Bool)
    (v : Tensor) (tk : List Term) (htk : ∀ t ∈ tk, t.part = .mask) (places : List PadPlace)
    (cf : PadPlace → E)
    (ht : row.terms.toList = (if hb then [(⟨o, .main, v⟩ : Term)] else []) ++ tk)
    (hu : row.units.toList = places.map fun p => (⟨o, p.part, p.index, cf p⟩ : Single))
    (hr : row.runs = #[]) (hfo : row.forms = #[]) {acc : GroupRow}
    (h : addToGroupRow S L row x {} = some acc) :
    ∀ j, ρ.val ((keptOf acc.kept o).entry j) =
      (if hb then ρ.val ((v.scale x).entry j) else 0) +
      ((places.filter fun p => p.part == .main).map fun p =>
        if p.index = j then ρ.val (mulE x (cf p)) else 0).sum := by
  unfold addToGroupRow at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, rfl⟩ := h
  rw [← Array.foldlM_toList] at h1 h2 h3 h4
  rw [hr] at h3
  rw [hfo] at h4
  simp only [List.foldlM_nil, pure, Option.some.injEq] at h3 h4
  subst h3 h4
  rw [ht, List.foldlM_append] at h1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨b1, h1a, h1b⟩ := h1
  have e1 := foldlM_kept _ (fun t : Term => t.part = .mask)
    (fun _ _ _ hq' h' => addTermTo_mask_kept hq' h') tk _ _ htk h1b
  have hb1 : OnlyO o b1.kept ∧ ∀ j, ρ.val ((keptOf b1.kept o).entry j) =
      if hb then ρ.val ((v.scale x).entry j) else 0 := by
    cases hb
    · simp only [Bool.false_eq_true, ↓reduceIte, List.foldlM_nil, pure, Option.some.injEq] at h1a
      rw [← h1a, ready_kept]
      exact ⟨Or.inl rfl, fun j => Form.entry_empty ρ j⟩
    · simp only [↓reduceIte, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff, pure, Option.some.injEq] at h1a
      obtain ⟨b0, hb0, rfl⟩ := h1a
      rw [addTermTo_keptMain hf hk hb0, ready_kept]
      obtain ⟨ho, ek⟩ := onKept_only (o := o) (Or.inl rfl) (fun f => f.add (v.scale x))
      refine ⟨ho, fun j => ?_⟩
      rw [ek, Form.entry_add, show keptOf (#[] : Array KeptForm) o = {} from rfl, Form.entry_empty,
        zero_add]
      all_goals simp
  rw [hu] at h2
  obtain ⟨_, e2⟩ := units_kept ρ hf hk cf places a1 a2 (by rw [e1]; exact hb1.1) h2
  intro j
  show ρ.val ((keptOf a2.kept o).entry j) = _
  rw [e2 j, e1, hb1.2 j]

theorem read_foldKept : ∀ (g : List E) (e : E),
    ρ.val (g.foldl (fun s x => mulE s (subE oneE x)) e) =
      ρ.val e * (g.map fun x => 1 - ρ.val x).prod
  | [], e => by simp
  | x :: g, e => by
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [read_foldKept g, ρ.mul, ρ.sub, ρ.one]
    ring

/-- The kept factor reads as `keptFactorK`. -/
theorem keptFactor_read (c : SwCoin) : ρ.val (foldKeptFactor c.eps c.gamma) = keptFactorK ρ c := by
  unfold foldKeptFactor keptFactorK
  exact read_foldKept ρ _ _

/-- **`KeptClosePsiSpec` holds**: a kept member's sample row, at closing n. -/
theorem keptClosePsiSpec : KeptClosePsiSpec ρ := by
  intro S L c i codes s o seed answer row places idx G hrow hpad hf hk hidx hG j hj
  rw [formMade_eq codes s o seed answer places hpad, Option.some.injEq] at hrow
  subst hrow
  obtain ⟨hr, hfo, hu, ht⟩ := rowOf_facts codes s o seed answer places
  unfold rowK at hG
  rw [Option.map_eq_some_iff] at hG
  obtain ⟨acc, hacc, rfl⟩ := hG
  have htk : ∀ t ∈ (if (Send.cube codes s).hasMask then
      [(⟨o, .mask, onMaskT codes s seed⟩ : Term)] else []), t.part = .mask := by
    intro t ht'
    split at ht'
    · rw [List.mem_singleton] at ht'
      rw [ht']
    · cases ht'
  have hent := addToGroupRow_keptSample ρ hf hk _ _ _ _ htk places _ ht hu hr hfo hacc j
  rw [Form.entry_scale, hent, keptFactor_read, add_mul]
  unfold keptPieces
  simp only [RF.val, List.map_append, List.sum_append, List.map_map]
  congr 1
  · have hd : (onMainT codes s seed).denseVars = [] := rfl
    have hR := readsT_read ρ (onMainT codes s seed) hd j
    split
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply,
        add_zero]
      rw [Tensor.entry_scale, read_wPow, ← hR]
      simp only [keptRT, RT.val, onMainT]
      ring
    · simp
  · rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [List.mem_filter] at hp
    have hpm := part_main_of_beq hp.2
    have hpi := hidx p hp.1 hpm
    simp only [Function.comp_apply, keptRT, RT.val, wVal_choice, Nat.mod_eq_of_lt hj,
      Nat.mod_eq_of_lt hpi, unitCoeff, hpm, show (Part.main == Part.main) = true from rfl,
      if_true, ρ.mul, read_wPow]
    by_cases hq : p.index = j
    · rw [if_pos hq, if_pos hq.symm]
      unfold onMainT
      ring
    · rw [if_neg hq, if_neg (Ne.symm hq)]
      ring

end Recipe

end FlashVerify.Lane.Enc.SwPsi

