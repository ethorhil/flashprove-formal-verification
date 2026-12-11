import FlashVerify.Arm.Bind
import FlashVerify.Arm.Accept
import FlashVerify.Arm.StepRun
import FlashVerify.Arm.PiFile
import OnBytes.Maker.TypingTLaws
import OnBytes.Maker.TypingLine
import Fmt.Rules6Laws

/-!
# Arm ties, piece A4b: upstream's chain views are the witnesses' views

`accept_whole_of`'s conjunct 9 (FlashVerify/Arm/Accept.lean) hands `run` the three views
`viewOf C D y τ₁ τ₂ τ₃ (rvT C D.dsᵢ τᵢ) D.keyᵢ (wantsOf D.a D.depth D.dsᵢ Rᵢ)`
(upstream OnBytes/Maker/Whole.lean); `Compose.run_of_steps` takes the witnesses' views
`Compose.viewOf (bwOf wit vss 0) = ⟨vss.flatten, all leaves' columns⟩` (Arm/StepRun.lean). This
file shows the two equal, in three parts.

1. **Rounds** (`rvT_lo`, `rvT_sh`, `views_outsOf`, `readRounds_views`): upstream's rounds
   `rvT C ds τ` at the stretch `mkTr … R pl ρ f` are `ros.map ⟨noRoots vals, drawn⟩`
   (upstream `rvT_plainsT`), and at `ros = outsOf ws vs ops` that is the reader's `vs`.
2. **Column order** (`wantsOf_keys`, `cols_groups`): the wants list `(key, position)` in the order of
   `groupsOf` (per round: stored parts, then opened trees), under the public plan fact `PlanMatch`
   (typed rounds `RDT` vs declared rounds); and a run of `Compose.steps` hands columns whose
   `(key, position, width)` are `groupsOf`'s (`Block.step`'s "the columns" test).
3. **Assembly** (`viewOf_eq`, `viewOf_chain`): with the column VALUES as a named premise `ColsAt`
   (each want's `colOf` is the matching leaf's column), the views are equal.

Also `slot_widths`: the arm's `slotPlan` and `groupsOf` list the same widths, so the leaves of a
run that passes `Block.step` have `column.length = slot.sh.W`: `slot_bind`'s equal-width premise
is discharged by the block's own column test (no separate width refusal is needed for it).

4. **Column values** (`colOf_tree`, `colsAt_of`, `treesOf`, `tabRow_treesOf`, `mem_wantsOf`): a
   tree want `(j, x)` (j over the whole file) reads `tabs` under `j` (= stretch base `0`, `D.t₁`,
   `D.t₁ + D.t₂` plus the stretch's own number: upstream `colAtST_opensT`); `treesOf` builds the
   trees for `tabsOf` (Arm/PiFile.lean) from all chains' (want, leaf) pairs, so every tree want's
   column is in the tables.

Premises, by kind ((a) circuit check, (b) earlier guarantee, (c) public fact):
* `SentLo`/`SentSh` (rounds send their roots): (b), from `accept_whole_of`'s `SentK`;
  `plainsSL … = some pl`: (b) `pi_of_file`; `drawnSL … = ros.map drawn`: (b) `whole_line_whole`;
  `Forall₂ … ws vs`: (b) `readRounds_views` from the arm run.
* `RoundMatch` (typed vs declared rounds), `shapeAt D j` = the declared tree shape, chain 1's seal
  round opens nothing (`htl`): (c).
* widths: no separate refusal needed: `widths_of_run` from the block's own column test (a).
* TODO (open): `ReadsTabs` ×3 (the stretch's openings `opSᵢ π.opens` are `opensT C dsᵢ baseᵢ tabs`:
  from `toBPrfW` and upstream `read_lo`/`read_sh`); `hsame` of `tabRow_treesOf` (two leaves
  answering one want have one column: `slot_bind` ∨ collision; taken trees need `X.taken` = the
  sender's root); table wants (`WantHolds .table`: the stored leaf's column is `y`'s, a binding
  premise on the statement's stored roots); the one-theorem chain-level assembly of these.
-/

set_option autoImplicit false

namespace FlashVerify.Arm

open OnBytes.Maker
open TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Compile.Batch
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ
open _root_.Compile (Opening)
open FlashVerify.Contract (ChainCarry BlockWit OpenedLeaf blockStep)
open FlashVerify.Lane.Head.RoundChannel (readRound readRounds)
open VerifiableInference.Desc (Block OpenedColumn groupsOf roundsFit)

/-! ## 1. Rounds -/

/-- Head's round view drops the roots as upstream's `noRoots` does. -/
theorem filter_noRoot_eq : ∀ l : List Fmt.ItemValue,
    l.filter (fun v => match v with | .root _ => false | _ => true) = Fmt.noRoots l
  | [] => rfl
  | .root _ :: l => by simp [Fmt.noRoots, filter_noRoot_eq l]
  | .f _ :: l | .e _ :: l | .word _ :: l | .answer _ :: l => by
      simp [Fmt.noRoots, filter_noRoot_eq l]

theorem roundViewOf_eq (vals : List Fmt.ItemValue) (d : Fmt.Drawn) :
    FlashVerify.Contract.roundViewOf vals d = ⟨Fmt.noRoots vals, d⟩ := by
  unfold FlashVerify.Contract.roundViewOf
  congr 1
  induction vals with
  | nil => rfl
  | cons v l ih => cases v <;> simp [Fmt.noRoots, List.filter_cons, ih]

/-- **The reader's views are the round views of the items read**, round by round. -/
theorem readRounds_views (lab : ℕ) : ∀ (c c' : ChainCarry) (ds : List Fmt.DeclaredRound)
    (ws : List (List Fmt.ItemValue × ℕ)) (vs : List Fmt.RoundView),
    readRounds lab c ds ws = some (vs, c') →
      List.Forall₂ (fun w v => v = ⟨Fmt.noRoots w.1, v.drawn⟩) ws vs
  | c, c', [], [], vs, h => by
    simp only [readRounds, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact .nil
  | c, c', d :: ds, w :: ws, vs, h => by
    obtain ⟨v, c1, vs', h1, h2, rfl⟩ := readRounds_cons_some lab c c' d ds w ws vs h
    obtain ⟨k, ch, blocks, -, -, -, hv, -⟩ := readRound_some lab c d w v c1 h1
    refine .cons ?_ (readRounds_views lab c1 c' ds ws vs' h2)
    rw [hv, roundViewOf_eq]
  | _, _, [], _ :: _, _, h => by simp [readRounds] at h
  | _, _, _ :: _, [], _, h => by simp [readRounds] at h

/-- **The rounds as read, seen as views, are the reader's views** (given an opening list per round). -/
theorem views_outsOf : ∀ (ws : List (List Fmt.ItemValue × ℕ)) (vs : List Fmt.RoundView)
    (ops : List (List (Fmt.Shape × List ℕ × Fmt.OpenOut))),
    List.Forall₂ (fun w v => v = ⟨Fmt.noRoots w.1, v.drawn⟩) ws vs → ops.length = vs.length →
      (outsOf ws vs ops).map (fun r => (⟨Fmt.noRoots r.vals, r.drawn⟩ : Fmt.RoundView)) = vs
  | [], [], [], .nil, _ => rfl
  | w :: ws, v :: vs, op :: ops, .cons h hs, hl => by
    simp only [outsOf, List.map_cons, outOf]
    rw [views_outsOf ws vs ops hs (by simpa using hl), ← h]
  | _ :: _, _ :: _, [], .cons _ _, hl => by simp at hl
  | [], [], _ :: _, .nil, hl => by simp at hl

/-- The drawn values of the rounds as read are the reader's. -/
theorem drawn_outsOf : ∀ (ws : List (List Fmt.ItemValue × ℕ)) (vs : List Fmt.RoundView)
    (ops : List (List (Fmt.Shape × List ℕ × Fmt.OpenOut))),
    ws.length = vs.length → ops.length = vs.length →
      (outsOf ws vs ops).map (·.drawn) = vs.map (·.drawn)
  | [], [], [], _, _ => rfl
  | w :: ws, v :: vs, op :: ops, h1, h2 => by
    simp only [outsOf, List.map_cons, outOf]
    rw [drawn_outsOf ws vs ops (by simpa using h1) (by simpa using h2)]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _, _ :: _, [], _, h => by simp at h
  | [], [], _ :: _, _, h => by simp at h

section Rounds
variable (C : CK) (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)

/-- **Upstream's rounds at a local stretch** (chains 1 and 3): the rounds read, without roots. -/
theorem rvT_lo (ds : List RDT) (R : RootsOfChain 256 (uLT C ds)) (pl : Plains (uLT C ds))
    (ρ : Rho (uLT C ds)) (f : (p : OPos (uLT C ds)) → Option (Opening 256 (OSym (uLT C ds) p)))
    (ros : List Fmt.RoundOut) (hS : SentLo C ds R)
    (hpl : TypedOracleCompiler.Run.PQ.plainsSL C (toRDs ds) ros = some pl)
    (hdr : TypedOracleCompiler.Run.PQ.drawnSL C (toRDs ds) ρ = ros.map (·.drawn)) :
    rvT C ds (mkTr (uLT C ds) (RoundSplits.allLocal (uLT C ds)) (wiresLo C K chal ds) R pl ρ f) =
      ros.map fun r => ⟨Fmt.noRoots r.vals, r.drawn⟩ := by
  apply rvT_plainsT C ds ros
  · rw [plains_lo C K chal ds R pl ρ f hS, plainsT_line]; exact hpl
  · rw [mkTr_rho]; exact hdr

/-- The same at the shared stretch (chain 2). -/
theorem rvT_sh (ds : List RDT) (R : RootsOfChain 256 (uLT C ds)) (pl : Plains (uLT C ds))
    (ρ : Rho (uLT C ds)) (f : (p : OPos (uLT C ds)) → Option (Opening 256 (OSym (uLT C ds) p)))
    (ros : List Fmt.RoundOut) (hS : SentSh C ds R)
    (hpl : TypedOracleCompiler.Run.PQ.plainsSL C (toRDs ds) ros = some pl)
    (hdr : TypedOracleCompiler.Run.PQ.drawnSL C (toRDs ds) ρ = ros.map (·.drawn)) :
    rvT C ds (mkTr (uLT C ds) (RoundSplits.const (RAnn.ofShared .sh) (uLT C ds)) (wiresSh C K chal ds)
      R pl ρ f) = ros.map fun r => ⟨Fmt.noRoots r.vals, r.drawn⟩ := by
  apply rvT_plainsT C ds ros
  · rw [plains_sh C K chal ds R pl ρ f hS, plainsT_line]; exact hpl
  · rw [mkTr_rho]; exact hdr

end Rounds

/-! ## 2. Column order -/

/-- The groups of two stretches of rounds, one behind the other. -/
theorem groupsOf_append (ft : ℕ) : ∀ (ds₁ ds₂ : List Fmt.DeclaredRound) (R₁ R₂ : List Fmt.Drawn),
    ds₁.length = R₁.length →
      groupsOf ft (ds₁ ++ ds₂) (R₁ ++ R₂) = groupsOf ft ds₁ R₁ ++ groupsOf ft ds₂ R₂
  | [], _, [], _, _ => by simp [groupsOf]
  | d :: ds₁, ds₂, R :: R₁, R₂, h => by
    simp only [List.cons_append, groupsOf, List.append_assoc]
    rw [groupsOf_append ft ds₁ ds₂ R₁ R₂ (by simpa using h)]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

/-- **The columns a run of blocks takes are the groups' columns** in key, position and width
(`Block.step`'s "the columns" test, block by block). -/
theorem cols_groups {S Cl : Type} (ft : ℕ) : ∀ (bs : List (Block S Cl)) (ws : List Compose.BWit)
    (s s' : S), Compose.steps ft bs ws s = some s' →
      (Compose.colsOf ws).map (fun c => (c.1, c.2.1, c.2.2.length)) =
        (groupsOf ft (bs.flatMap (·.rounds)) ((Compose.roundsOf ws).map (·.drawn))).flatten
  | [], [], s, s', _ => by simp [Compose.colsOf, Compose.roundsOf, groupsOf]
  | b :: bs, w :: ws, s, s', h => by
    simp only [Compose.steps, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h1, h2⟩ := h
    have hl := Compose.rounds_length_of_step h1
    obtain ⟨-, hc, -, -⟩ := VerifiableInference.Desc.Block.step_ok.1 (Compose.blockStep_eq_some.1 h1)
    rw [List.take_length] at hc
    have ih := cols_groups ft bs ws s₁ s' h2
    simp only [Compose.colsOf, Compose.roundsOf, List.flatMap_cons, List.map_append] at ih ⊢
    rw [groupsOf_append ft _ _ _ _ (by simpa using hl.symm), List.flatten_append, hc]
    simp only [List.flatMap_id] at ih ⊢
    rw [ih]
  | [], _ :: _, _, _, h => by simp [Compose.steps] at h
  | _ :: _, [], _, _, h => by simp [Compose.steps] at h

/-- A want's key and position, as the view lists it. -/
def wantKey (key : ℕ → ℕ) : Want → ℕ × ℕ
  | .table item x => (Fmt.storedKey item, x)
  | .tree j x => (key j, x)

/-- **The plan fact for one round (public)**: the typed round `dT` and the declared round `dF` open
the same stored parts, each at the stored table's depth `a`; and the same trees in the same order:
the typed tree number `j` has depth `dep j = o.1.a` and key `key j = o.1.tree - ft`. -/
def RoundMatch (a : ℕ) (dep : ℕ → Option ℕ) (key : ℕ → ℕ) (ft : ℕ) (dT : RDT)
    (dF : Fmt.DeclaredRound) : Prop :=
  dT.stored = dF.stored ∧ (∀ s ∈ dF.stored, s.sh.a = a) ∧
    List.Forall₂ (fun (j : ℕ) (o : Fmt.Shape × Fmt.TreeSource) =>
      dep j = some o.1.a ∧ key j = o.1.tree - ft) dT.opens dF.opens

/-- **Wants and groups list the same (key, position)s, in the same order**, round by round. -/
theorem wantsOf_keys (a : ℕ) (dep : ℕ → Option ℕ) (key : ℕ → ℕ) (ft : ℕ) :
    ∀ (dsT : List RDT) (dsF : List Fmt.DeclaredRound) (R : List Fmt.Drawn),
      List.Forall₂ (RoundMatch a dep key ft) dsT dsF →
      (wantsOf a dep dsT R).map (wantKey key) =
        (groupsOf ft dsF R).flatten.map (fun g => (g.1, g.2.1))
  | [], [], R, .nil => by cases R <;> simp [wantsOf, groupsOf]
  | dT :: dsT, dF :: dsF, [], .cons _ _ => by simp [wantsOf, groupsOf]
  | dT :: dsT, dF :: dsF, r :: R, .cons ⟨hst, ha, hop⟩ hs => by
    simp only [wantsOf, groupsOf, List.map_append, List.flatten_append]
    rw [wantsOf_keys a dep key ft dsT dsF R hs]
    congr 1
    congr 1
    · rw [hst]
      clear hst hs hop
      generalize dF.stored = L at ha ⊢
      induction L with
      | nil => simp
      | cons s L ih =>
        simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, List.map_append] at ih ⊢
        rw [ih (fun t ht => ha t (List.mem_cons_of_mem _ ht)), ha s List.mem_cons_self]
        simp [Function.comp_def, wantKey]
    · clear hs hst ha
      generalize dT.opens = J at hop ⊢
      generalize dF.opens = O at hop ⊢
      induction hop with
      | nil => simp
      | cons h _ ih =>
        rename_i j o _ _
        obtain ⟨hd, hk⟩ := h
        simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, List.map_append, hd] at ih ⊢
        rw [ih]
        simp [Function.comp_def, wantKey, hk]

/-! ## Widths: `slot_bind`'s equal-width premise from the block's column test -/

/-- **The arm's slots and the block's groups list the same widths**, in the same order. -/
theorem slotPlan_widths (X : BCtx) (ft : ℕ) : ∀ (roots : List ByteArray) (ds : List Fmt.DeclaredRound)
    (R : List Fmt.Drawn) (ws : List (List Fmt.ItemValue × ℕ)), ws.length = ds.length →
      (slotPlan X roots ds R ws).map (·.sh.W) = (groupsOf ft ds R).flatten.map (·.2.2)
  | _, [], R, [], _ => by cases R <;> simp [slotPlan, groupsOf]
  | _, d :: ds, [], w :: ws, _ => by simp [slotPlan, groupsOf]
  | roots, d :: ds, r :: R, w :: ws, hl => by
    simp only [slotPlan, groupsOf, List.map_append, List.flatten_append]
    rw [slotPlan_widths X ft _ ds R ws (by simpa using hl)]
    congr 1
    congr 1
    · generalize d.stored = L
      induction L with
      | nil => simp
      | cons s L ih =>
        simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, List.map_append] at ih ⊢
        rw [ih]
        simp [Function.comp_def]
    · generalize d.opens = L
      induction L with
      | nil => simp
      | cons o L ih =>
        simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, List.map_append] at ih ⊢
        rw [ih]
        congr 1
        simp only [List.map_map, Function.comp_def]
        congr 1
        funext x
        split <;> rfl
  | _, [], _, _ :: _, hl => by simp at hl
  | _, _ :: _, _, [], hl => by simp at hl

theorem forall₂_of_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.map f = l₂.map g → List.Forall₂ (fun a b => f a = g b) l₁ l₂
  | [], [], _ => .nil
  | a :: l₁, b :: l₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (forall₂_of_map_eq h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The roots and columns of the block witnesses `bwOf`. -/
theorem roundsOf_bwOf (wit : ℕ → BlockWit) : ∀ (vss : List (List Fmt.RoundView)) (k : ℕ),
    Compose.roundsOf (bwOf wit vss k) = vss.flatten
  | [], _ => rfl
  | v :: vss, k => by
    simp only [bwOf, Compose.roundsOf, List.flatMap_cons, List.flatten_cons] at *
    rw [← roundsOf_bwOf wit vss (k + 1)]; rfl

theorem colsOf_bwOf (wit : ℕ → BlockWit) : ∀ (vss : List (List Fmt.RoundView)) (k : ℕ),
    Compose.colsOf (bwOf wit vss k) = ((witsFrom wit k vss.length).flatMap (·.leaves)).map colOfLeaf
  | [], _ => rfl
  | v :: vss, k => by
    simp only [bwOf, Compose.colsOf, List.flatMap_cons, List.length_cons, witsFrom,
      List.map_append] at *
    rw [← colsOf_bwOf wit vss (k + 1)]; rfl

/-- **Every leaf of an arm run has its slot's width** (`Block.step`'s "the columns" test checks
`column.length = W` group by group; the slots list the same widths). This discharges `slot_bind`'s
`l.column.length = p.sh.W` without a separate width refusal. -/
theorem widths_of_run {S Cl : Type} (X : BCtx) (lab ft : ℕ) (bs : List (Block S Cl))
    (wit : ℕ → BlockWit) (s s' : S) (c c' : ChainCarry) (vss : List (List Fmt.RoundView))
    (hsteps : Compose.steps ft bs (bwOf wit vss 0) s = some s')
    (hread : readRounds lab c (bs.flatMap (·.rounds)) ((witsFrom wit 0 bs.length).flatMap (·.rounds)) =
      some (vss.flatten, c')) :
    List.Forall₂ (fun p (l : OpenedLeaf) => l.column.length = p.sh.W)
      (slotPlan X c.roots (bs.flatMap (·.rounds)) (vss.flatten.map (·.drawn))
        ((witsFrom wit 0 bs.length).flatMap (·.rounds)))
      ((witsFrom wit 0 bs.length).flatMap (·.leaves)) := by
  have hg := cols_groups ft bs _ s s' hsteps
  have hlen : vss.length = bs.length := by
    have := Compose.steps_length hsteps
    rwa [show (bwOf wit vss 0).length = vss.length from by
      clear hsteps hread hg this; generalize 0 = k; induction vss generalizing k <;> simp_all [bwOf]] at this
  rw [roundsOf_bwOf, colsOf_bwOf, hlen] at hg
  have hw := slotPlan_widths X ft c.roots (bs.flatMap (·.rounds)) (vss.flatten.map (·.drawn))
    ((witsFrom wit 0 bs.length).flatMap (·.rounds)) (readRounds_length lab _ _ _ _ _ hread).1
  rw [← hg, List.map_map, List.map_map] at hw
  have := forall₂_of_map_eq (f := fun p : Slot => p.sh.W) (g := fun l : OpenedLeaf => l.column.length)
    (l₁ := slotPlan X c.roots (bs.flatMap (·.rounds)) (vss.flatten.map (·.drawn))
      ((witsFrom wit 0 bs.length).flatMap (·.rounds))) (by rw [hw]; rfl)
  exact this.imp fun _ _ h => h.symm

/-! ## 3. Assembly -/

/-- **The column values (premise, TODO)**: at each want, `colOf` on the transcript is the
matching witness column's words. Discharging it is the `tabsOf` / stored-table part of A4b. -/
def ColsAt (col : Want → Option (List UInt64)) (ws : List Want) (cs : List OpenedColumn) : Prop :=
  List.Forall₂ (fun w c => col w = some c.2.2) ws cs

theorem opened_eq (col : Want → Option (List UInt64)) (key : ℕ → ℕ)
    (out : Want → List UInt64 → ℕ × ℕ × List UInt64)
    (hout : ∀ w c, out w c = ((wantKey key w).1, (wantKey key w).2, c)) : ∀ (ws : List Want)
    (cs : List OpenedColumn), ws.map (wantKey key) = cs.map (fun c => (c.1, c.2.1)) →
      ColsAt col ws cs → (ws.filterMap fun w => (col w).map (out w)) = cs
  | [], [], _, _ => rfl
  | w :: ws, c :: cs, hk, .cons h hs => by
    simp only [List.map_cons, List.cons.injEq] at hk
    rw [List.filterMap_cons, h, Option.map_some, opened_eq col key out hout ws cs hk.2 hs, hout,
      hk.1]
  | [], _ :: _, hk, _ => by simp at hk
  | _ :: _, [], hk, _ => by simp at hk

section Assembly
variable (C : CK) (D : WholeD)

/-- **A4b, one chain, generic**: rounds equal, keys and positions in the same order, and the column
values (`ColsAt`) give upstream's view as the witnesses' rounds and columns. -/
theorem viewOf_eq (y : (oneExternalString (2 ^ D.a) SgX).Str) (τ₁ : Iop.Tr (uLT C D.ds₁))
    (τ₂ : Iop.Tr (uLT C D.ds₂)) (τ₃ : Iop.Tr (uLT C D.ds₃)) (rs : List RV) (key : ℕ → ℕ)
    (ws : List Want) (vs : List Fmt.RoundView) (cs : List OpenedColumn) (hr : rs = vs)
    (hk : ws.map (wantKey key) = cs.map (fun c => (c.1, c.2.1)))
    (hc : ColsAt (colOf C D y τ₁ τ₂ τ₃) ws cs) :
    OnBytes.Maker.viewOf C D y τ₁ τ₂ τ₃ rs key ws = ⟨vs, cs⟩ := by
  unfold OnBytes.Maker.viewOf
  rw [hr, opened_eq _ key _ (fun w c => by cases w <;> rfl) ws cs hk hc]

/-- **Keys from a run of blocks**: under the plan fact, the wants of a chain's typed rounds `ds`
at the run's draws list the (key, position)s of the run's columns. `tl`/`vtl`: trailing declared
rounds and views that open nothing (chain 1's seal; `[]` for chains 2 and 3). -/
theorem keys_of_steps {S Cl : Type} (a : ℕ) (dep : ℕ → Option ℕ) (key : ℕ → ℕ) (ft : ℕ)
    (bs : List (Block S Cl)) (ws : List Compose.BWit) (s s' : S) (ds : List RDT)
    (dsF tl : List Fmt.DeclaredRound) (vs vtl : List Fmt.RoundView)
    (hsteps : Compose.steps ft bs ws s = some s')
    (hbs : bs.flatMap (·.rounds) = dsF ++ tl) (hws : Compose.roundsOf ws = vs ++ vtl)
    (hlen : dsF.length = vs.length) (htl : (groupsOf ft tl (vtl.map (·.drawn))).flatten = [])
    (hplan : List.Forall₂ (RoundMatch a dep key ft) ds dsF) :
    (wantsOf a dep ds (vs.map (·.drawn))).map (wantKey key) =
      (Compose.colsOf ws).map (fun c => (c.1, c.2.1)) := by
  have hg := cols_groups ft bs ws s s' hsteps
  rw [hbs, hws, List.map_append, groupsOf_append ft _ _ _ _ (by simpa using hlen),
    List.flatten_append, htl, List.append_nil] at hg
  rw [wantsOf_keys a dep key ft ds dsF _ hplan, ← hg, List.map_map]
  rfl

end Assembly

/-! ## 4. Column values: the `tabsOf` tree numbering -/

section Values
variable (C : CK) (D : WholeD)

/-- The shape of the tree with the number `j` over the whole file (as `WholeD.depth`). -/
def shapeAt (j : ℕ) : Option Fmt.Shape :=
  if j < D.t₁ then treeShT D.ds₁ j
  else if j - D.t₁ < D.t₂ then treeShT D.ds₂ (j - D.t₁)
  else treeShT D.ds₃ (j - D.t₁ - D.t₂)

theorem depth_eq (j : ℕ) : D.depth j = (shapeAt D j).map (·.a) := by
  unfold WholeD.depth shapeAt
  split_ifs <;> rfl

/-- The tables hold the column `c` under tree `j` (its number over the whole file), place `x`. -/
def TabRow (tabs : List (ℕ × List (ℕ × Row3))) (j x : ℕ) (c : List UInt64) : Prop :=
  ∃ tab s pt, tabs.lookup j = some tab ∧ tab.lookup x = some (c, s, pt)

/-- A stretch's transcript answers with `opensT`'s openings; `base`: the number over the file of
the stretch's first tree (chain 1: `0`, chain 2: `D.t₁`, chain 3: `D.t₁ + D.t₂`). -/
def ReadsTabs (ds : List RDT) (base : ℕ) (tabs : List (ℕ × List (ℕ × Row3)))
    (τ : Iop.Tr (uLT C ds)) : Prop :=
  ∀ n x p op, posAtST C ds n x = some p → opensT C ds base tabs p = some op → τ.read p = op.sym

/-- **The column at a tree want is the table's**, under the tree's number over the whole file:
chain 1's trees at `0 + n`, chain 2's at `D.t₁ + n`, chain 3's at `D.t₁ + D.t₂ + n` (upstream
`colAtST_opensT`). The column must have the tree's width (`widths_of_run` and the plan). -/
theorem colOf_tree (y : (oneExternalString (2 ^ D.a) SgX).Str) (τ₁ : Iop.Tr (uLT C D.ds₁))
    (τ₂ : Iop.Tr (uLT C D.ds₂)) (τ₃ : Iop.Tr (uLT C D.ds₃)) (tabs : List (ℕ × List (ℕ × Row3)))
    (h₁ : ReadsTabs C D.ds₁ 0 tabs τ₁) (h₂ : ReadsTabs C D.ds₂ D.t₁ tabs τ₂)
    (h₃ : ReadsTabs C D.ds₃ (D.t₁ + D.t₂) tabs τ₃) (j x : ℕ) (sh : Fmt.Shape) (c : List UInt64)
    (hsh : shapeAt D j = some sh) (hx : x < 2 ^ sh.a) (hc : c.length = sh.W)
    (ht : TabRow tabs j x c) :
    colOf C D y τ₁ τ₂ τ₃ (.tree j x) = some c := by
  obtain ⟨tab, s, pt, ht, hl⟩ := ht
  show (if j < D.t₁ then colAtST C D.ds₁ τ₁ j x
    else if j - D.t₁ < D.t₂ then colAtST C D.ds₂ τ₂ (j - D.t₁) x
    else colAtST C D.ds₃ τ₃ (j - D.t₁ - D.t₂) x) = some c
  unfold shapeAt at hsh
  split_ifs at hsh ⊢ with e1 e2
  · exact colAtST_opensT C D.ds₁ 0 tabs τ₁ j x sh tab c s pt
      (fun p op hp ho => h₁ j x p op hp ho) hsh hx (by rw [Nat.zero_add]; exact ht) hl hc
  · exact colAtST_opensT C D.ds₂ D.t₁ tabs τ₂ (j - D.t₁) x sh tab c s pt
      (fun p op hp ho => h₂ _ x p op hp ho) hsh hx
      (by rw [show D.t₁ + (j - D.t₁) = j by omega]; exact ht) hl hc
  · exact colAtST_opensT C D.ds₃ (D.t₁ + D.t₂) tabs τ₃ (j - D.t₁ - D.t₂) x sh tab c s pt
      (fun p op hp ho => h₃ _ x p op hp ho) hsh hx
      (by rw [show D.t₁ + D.t₂ + (j - D.t₁ - D.t₂) = j by omega]; exact ht) hl hc

/-- What a want needs of its column `c`: a table want, `y`'s column at `x`; a tree want, the tree's
shape fits (`x` below its size, `c` its width) and the tables hold `c` there. -/
def WantHolds (y : (oneExternalString (2 ^ D.a) SgX).Str) (tabs : List (ℕ × List (ℕ × Row3))) :
    Want → List UInt64 → Prop
  | .table _ x, c => ∃ hx : x < 2 ^ D.a, (y ⟨x, hx⟩).2 = c
  | .tree j x, c => ∃ sh, shapeAt D j = some sh ∧ x < 2 ^ sh.a ∧ c.length = sh.W ∧ TabRow tabs j x c

/-- **`ColsAt` from the tables**: where each want's column holds (`WantHolds`) and the three
stretches read the tables, every want's `colOf` is its column. -/
theorem colsAt_of (y : (oneExternalString (2 ^ D.a) SgX).Str) (τ₁ : Iop.Tr (uLT C D.ds₁))
    (τ₂ : Iop.Tr (uLT C D.ds₂)) (τ₃ : Iop.Tr (uLT C D.ds₃)) (tabs : List (ℕ × List (ℕ × Row3)))
    (h₁ : ReadsTabs C D.ds₁ 0 tabs τ₁) (h₂ : ReadsTabs C D.ds₂ D.t₁ tabs τ₂)
    (h₃ : ReadsTabs C D.ds₃ (D.t₁ + D.t₂) tabs τ₃) (ws : List Want) (cs : List OpenedColumn)
    (h : List.Forall₂ (fun w (c : OpenedColumn) => WantHolds D y tabs w c.2.2) ws cs) :
    ColsAt (colOf C D y τ₁ τ₂ τ₃) ws cs := by
  refine h.imp ?_
  intro w c hw
  cases w with
  | table i x =>
    obtain ⟨hx, e⟩ := hw
    simp only [colOf, dif_pos hx, e]
  | tree j x =>
    obtain ⟨sh, hsh, hx, hc, ht⟩ := hw
    exact colOf_tree C D y τ₁ τ₂ τ₃ tabs h₁ h₂ h₃ j x sh _ hsh hx hc ht

/-! ### The tables from the leaves -/

/-- The leaves that answer tree wants of tree `j`, in order. -/
def leavesAt (j : ℕ) : List (Want × OpenedLeaf) → List OpenedLeaf
  | [] => []
  | (.tree j' _, l) :: ps => if j' = j then l :: leavesAt j ps else leavesAt j ps
  | (.table _ _, _) :: ps => leavesAt j ps

/-- **The trees for `tabsOf`** (Arm/PiFile.lean): tree `j < T` under its number over the whole
file, with the leaves of its wants (all three chains' wants, so a tree that chain 3 takes from an
earlier chain holds chain 3's leaves too). -/
def treesOf (T : ℕ) (ps : List (Want × OpenedLeaf)) : List (ℕ × List OpenedLeaf) :=
  (List.range T).map fun j => (j, leavesAt j ps)

theorem mem_leavesAt {j : ℕ} {l : OpenedLeaf} : ∀ {ps : List (Want × OpenedLeaf)},
    l ∈ leavesAt j ps ↔ ∃ x, (Want.tree j x, l) ∈ ps
  | [] => by simp [leavesAt]
  | (.tree j' x', l') :: ps => by
    by_cases e : j' = j
    · subst e
      have h0 : leavesAt j' ((Want.tree j' x', l') :: ps) = l' :: leavesAt j' ps := if_pos rfl
      rw [h0, List.mem_cons, mem_leavesAt]
      simp only [List.mem_cons, Prod.mk.injEq, Want.tree.injEq, true_and]
      constructor
      · rintro (rfl | ⟨x, h⟩)
        · exact ⟨x', Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨x, Or.inr h⟩
      · rintro ⟨x, (⟨-, rfl⟩ | h)⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, h⟩
    · simp only [leavesAt, if_neg e, mem_leavesAt, List.mem_cons, Prod.mk.injEq, Want.tree.injEq]
      constructor
      · rintro ⟨x, h⟩; exact ⟨x, Or.inr h⟩
      · rintro ⟨x, (⟨⟨rfl, -⟩, -⟩ | h)⟩
        · exact absurd rfl e
        · exact ⟨x, h⟩
  | (.table _ _, _) :: ps => by simp [leavesAt, mem_leavesAt]

theorem lookup_map_self {β : Type} (g : ℕ → β) (j : ℕ) : ∀ (l : List ℕ), j ∈ l →
    (l.map fun k => (k, g k)).lookup j = some (g j)
  | k :: l, h => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : j = k
    · subst e; simp
    · have : (j == k) = false := by simpa using e
      rw [this]
      exact lookup_map_self g j l (by simpa [e] using h)

theorem lookup_rows (r : ByteArray) (x : ℕ) : ∀ (L : List OpenedLeaf) (l : OpenedLeaf), l ∈ L →
    l.pos = x → ∃ l' ∈ L, l'.pos = x ∧ (L.map (rowOfLeaf r)).lookup x = some (rowOfLeaf r l').2
  | l₀ :: L, l, hl, hx => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : x = l₀.pos
    · refine ⟨l₀, List.mem_cons_self, e.symm, ?_⟩
      have : (x == (rowOfLeaf r l₀).1) = true := by simpa [rowOfLeaf] using e
      rw [this]
    · have : (x == (rowOfLeaf r l₀).1) = false := by simpa [rowOfLeaf] using e
      rw [this]
      rcases List.mem_cons.1 hl with rfl | hl
      · exact absurd hx.symm e
      obtain ⟨l', h1, h2, h3⟩ := lookup_rows r x L l hl hx
      exact ⟨l', List.mem_cons_of_mem _ h1, h2, h3⟩

/-- **The tables made from the leaves hold each tree want's column**, where the leaves sit at
their wants' places (`pos`) and two leaves answering one want have one column (`SamePlace`: from
`slot_bind`, up to a collision; TODO). -/
theorem tabRow_treesOf (f : ℕ → ByteArray) (T : ℕ) (ps : List (Want × OpenedLeaf)) (j x : ℕ)
    (l : OpenedLeaf) (hj : j < T) (hm : (Want.tree j x, l) ∈ ps)
    (hpos : ∀ j x l, (Want.tree j x, l) ∈ ps → l.pos = x)
    (hsame : ∀ j x l l', (Want.tree j x, l) ∈ ps → (Want.tree j x, l') ∈ ps → l.column = l'.column) :
    TabRow (tabsOf f (treesOf T ps)) j x l.column := by
  have ht : (tabsOf f (treesOf T ps)).lookup j = some ((leavesAt j ps).map (rowOfLeaf (f j))) := by
    unfold tabsOf treesOf
    rw [List.map_map]
    exact lookup_map_self (fun j => (leavesAt j ps).map (rowOfLeaf (f j))) j _ (List.mem_range.2 hj)
  obtain ⟨l', hl', hx', hr⟩ := lookup_rows (f j) x (leavesAt j ps) l (mem_leavesAt.2 ⟨x, hm⟩)
    (hpos j x l hm)
  obtain ⟨x'', hm'⟩ := mem_leavesAt.1 hl'
  have e : x'' = x := (hpos j x'' l' hm').symm.trans hx'
  subst e
  refine ⟨_, leafSalt (f j) l'.salt, l'.path.map bytesToDig, ht, ?_⟩
  rw [hr]
  simp only [rowOfLeaf, hsame j x'' l' l hm' hm]

/-- What membership in the wants gives: a table want's place is below the table's size, a tree
want's below its tree's (`dep`). -/
def WantFits (a : ℕ) (dep : ℕ → Option ℕ) : Want → Prop
  | .table _ x => x < 2 ^ a
  | .tree j x => ∃ b, dep j = some b ∧ x < 2 ^ b

theorem mem_wantsOf (a : ℕ) (dep : ℕ → Option ℕ) : ∀ (ds : List RDT) (R : List Fmt.Drawn)
    (w : Want), w ∈ wantsOf a dep ds R → WantFits a dep w
  | [], R, w, h => by cases R <;> simp [wantsOf] at h
  | _ :: _, [], w, h => by simp [wantsOf] at h
  | d :: ds, r :: R, w, h => by
    simp only [wantsOf, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with (⟨s, -, x, hx, rfl⟩ | ⟨j, -, hj⟩) | h
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 ((Fmt.listOf_mem _ x).1 hx)
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · revert hj
      cases e : dep j with
      | none => simp
      | some b =>
        intro hj
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 ((Fmt.listOf_mem _ x).1 hx)
        exact ⟨b, e, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    · exact mem_wantsOf a dep ds R w h

/-! ### One chain: the view from a run (conjunct 9's per-chain equation) -/

/-- **A4b for one chain**: the round views (`hr`, from `rvT_lo/sh` + `views_outsOf`: (b)), a run of
blocks (`hsteps`: (a)), the public plan facts `hplan`/`hbs`/`htl` ((c): `RoundMatch` per typed
round, the seal round opens nothing) and each want's column holding in the tables (`hw`: TODO for
the leaves, via `tabRow_treesOf`) and the three stretches reading the tables (`h₁–h₃`: TODO,
`ReadsTabs` from `toBPrfW`) give upstream's view as the run's rounds and columns. -/
theorem viewOf_chain {S Cl : Type} (y : (oneExternalString (2 ^ D.a) SgX).Str)
    (τ₁ : Iop.Tr (uLT C D.ds₁)) (τ₂ : Iop.Tr (uLT C D.ds₂)) (τ₃ : Iop.Tr (uLT C D.ds₃))
    (tabs : List (ℕ × List (ℕ × Row3)))
    (h₁ : ReadsTabs C D.ds₁ 0 tabs τ₁) (h₂ : ReadsTabs C D.ds₂ D.t₁ tabs τ₂)
    (h₃ : ReadsTabs C D.ds₃ (D.t₁ + D.t₂) tabs τ₃)
    (key : ℕ → ℕ) (ft : ℕ) (bs : List (Block S Cl)) (bw : List Compose.BWit) (s s' : S)
    (ds : List RDT) (dsF tl : List Fmt.DeclaredRound) (vs vtl : List Fmt.RoundView)
    (rs : List RV) (hr : rs = vs)
    (hsteps : Compose.steps ft bs bw s = some s')
    (hbs : bs.flatMap (·.rounds) = dsF ++ tl) (hws : Compose.roundsOf bw = vs ++ vtl)
    (hlen : dsF.length = vs.length) (htl : (groupsOf ft tl (vtl.map (·.drawn))).flatten = [])
    (hplan : List.Forall₂ (RoundMatch D.a D.depth key ft) ds dsF)
    (hw : List.Forall₂ (fun w (c : OpenedColumn) => WantHolds D y tabs w c.2.2)
      (wantsOf D.a D.depth ds (vs.map (·.drawn))) (Compose.colsOf bw)) :
    OnBytes.Maker.viewOf C D y τ₁ τ₂ τ₃ rs key (wantsOf D.a D.depth ds (vs.map (·.drawn))) =
      ⟨vs, Compose.colsOf bw⟩ :=
  viewOf_eq C D y τ₁ τ₂ τ₃ rs key _ vs _ hr
    (keys_of_steps D.a D.depth key ft bs bw s s' ds dsF tl vs vtl hsteps hbs hws hlen htl hplan)
    (colsAt_of C D y τ₁ τ₂ τ₃ tabs h₁ h₂ h₃ _ _ hw)

/-! ### `ReadsTabs` from upstream's typing of the file -/

/-- **The three stretches read the file's tables** (TODO (1) of the hand-off): at `π = toBPrfW … tabs …`
(b: `pi_of_file`), each stretch `trAtᵢ … π.plains π.opens` answers with `opensT C D.dsᵢ baseᵢ tabs`
(upstream `toBPrfW_parts`, `opA₁–₃`, `read_lo`/`read_sh`). `hs₁–hs₃`: every round sends its roots,
(b) from `accept_whole_of`'s `SentK`. -/
theorem readsTabs_of {TF TJ T3 Xi : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool) (K : ℕ)
    (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (pF : TF) (pJ : TJ) (p3 : T3)
    (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    (a : Out 256 (chainsOf C D tF tJ t3).c₁) (b : Out 256 (chainsOf C D tF tJ t3).c₂)
    (e : Out 256 (chainsOf C D tF tJ t3).c₃)
    (hs₁ : SentLo C D.ds₁ a.2.1.2) (hs₂ : SentSh C D.ds₂ b.2.1.2) (hs₃ : SentLo C D.ds₃ e.2.1.2) :
    ReadsTabs C D.ds₁ 0 tabs (trAt₁ C K chal D tF tJ t3 a π.plains π.opens) ∧
    ReadsTabs C D.ds₂ D.t₁ tabs (trAt₂ C K chal D tF tJ t3 b π.plains π.opens) ∧
    ReadsTabs C D.ds₃ (D.t₁ + D.t₂) tabs (trAt₃ C K chal D tF tJ t3 e π.plains π.opens) := by
  obtain ⟨_, _, _, _, _, _, -, hop⟩ :=
    toBPrfW_parts C D tF tJ t3 pF pJ p3 tabs silent run ext salt path r π hπ
  refine ⟨fun n x p op _ ho => ?_, fun n x p op _ ho => ?_, fun n x p op _ ho => ?_⟩
  · unfold trAt₁; rw [hop, opA₁]; exact read_lo C K chal _ _ _ _ _ p op hs₁ ho
  · unfold trAt₂; rw [hop, opA₂]; exact read_sh C K chal _ _ _ _ _ p op hs₂ ho
  · unfold trAt₃; rw [hop, opA₃]; exact read_lo C K chal _ _ _ _ _ p op hs₃ ho

/-- **`WantHolds` for every want, from the leaves**: each want `w` with column `c` is answered by
a leaf `(w, l) ∈ ps` with `l.column = c` (from the run, (a)); table wants carry `y`'s column
(`htab`: TODO, the binding of the stored leaf to the statement's stored root); tree wants sit in a
tree of the file (`hT`, `hsh`: (c) shapes, with the width from `widths_of_run`, (a)); leaves sit at
their places (`hpos`, (a)); two leaves of one tree want agree (`hsame`: TODO, `slot_bind` ∨
collision). The tables are `tabsOf f (treesOf T ps)`. -/
theorem wantHolds_of (y : (oneExternalString (2 ^ D.a) SgX).Str) (f : ℕ → ByteArray) (T : ℕ)
    (ps : List (Want × OpenedLeaf)) (ws : List Want) (cs : List OpenedColumn)
    (hz : List.Forall₂ (fun w (c : OpenedColumn) => ∃ l, (w, l) ∈ ps ∧ l.column = c.2.2) ws cs)
    (htab : ∀ i x l, (Want.table i x, l) ∈ ps → ∃ hx : x < 2 ^ D.a, (y ⟨x, hx⟩).2 = l.column)
    (hT : ∀ j x l, (Want.tree j x, l) ∈ ps → j < T)
    (hsh : ∀ j x l, (Want.tree j x, l) ∈ ps →
      ∃ sh, shapeAt D j = some sh ∧ x < 2 ^ sh.a ∧ l.column.length = sh.W)
    (hpos : ∀ j x l, (Want.tree j x, l) ∈ ps → l.pos = x)
    (hsame : ∀ j x l l', (Want.tree j x, l) ∈ ps → (Want.tree j x, l') ∈ ps →
      l.column = l'.column) :
    List.Forall₂ (fun w (c : OpenedColumn) => WantHolds D y (tabsOf f (treesOf T ps)) w c.2.2)
      ws cs := by
  refine hz.imp ?_
  intro w c ⟨l, hm, hc⟩
  rw [← hc]
  cases w with
  | table i x => exact htab i x l hm
  | tree j x =>
    obtain ⟨sh, h1, h2, h3⟩ := hsh j x l hm
    exact ⟨sh, h1, h2, h3, tabRow_treesOf f T ps j x l (hT j x l hm) hm hpos hsame⟩

end Values

/-! ## 5. `run` from the three chain views -/

/-- **Conjunct 9's `run` from the runs** (`Compose.run_of_steps`): where the three views are the
runs' (chain 1 without its seal round: `viewOf_chain` with `vtl = [sealRound]`; chains 2 and 3 with
`vtl = []`), the runs' fold ends give `run`. `h₁–h₃`, `he`: (a) the arm's block runs and their
ends; `hseal`: (a) chain 1's last block is the seal. -/
theorem run_of_views {Xi : Type} (F : VerifiableInference.Desc.FileDescription Xi) (x : Xi) (ws₁ ws₂ ws₃ : List Compose.BWit)
    (R₁ : List Fmt.RoundView) (hseal : Compose.roundsOf ws₁ = R₁ ++ [Compose.sealRound])
    {e₁ : F.S₁} {e₂ : F.S₂} {s₃ e₃ : F.S₃}
    (h₁ : Compose.steps 0 F.first.blocksInOrder ws₁ (F.start₁ (F.pub x)) = some e₁)
    (h₂ : Compose.steps 0 F.shared.blocksInOrder ws₂ (F.start₂ (F.pub x)) = some e₂)
    (h₃ : Compose.steps F.lastChainFirstTreeNumber F.second.blocksInOrder ws₃ s₃ = some e₃)
    (he : FlashVerify.Contract.ArmEnds F x e₁ e₂ s₃ e₃ ⟨R₁, Compose.colsOf ws₁⟩ (Compose.viewOf ws₂)
      (Compose.viewOf ws₃))
    (v₁ v₂ v₃ : Fmt.View) (hv₁ : v₁ = ⟨R₁, Compose.colsOf ws₁⟩)
    (hv₂ : v₂ = ⟨Compose.roundsOf ws₂, Compose.colsOf ws₂⟩)
    (hv₃ : v₃ = ⟨Compose.roundsOf ws₃, Compose.colsOf ws₃⟩) :
    F.run x v₁ v₂ v₃ = true := by
  subst hv₁ hv₂ hv₃
  exact Compose.run_of_steps F x ws₁ ws₂ ws₃ R₁ hseal h₁ h₂ h₃ he

/-! ## 6. `hsame` from one slot per tree -/

/-- **Two leaves of one tree want agree**, without a collision, where every tree `j`'s leaves pass
`slotOK` at one slot `slotOf j` (one root, shape and start for the tree: the reader's `slotPlan`,
with `X.taken` = the sender's root for chain 3's taken trees: TODO, (a)/(b)) and have the tree's
width `W j` (`widths_of_run`, (a)). The collision split stays at the top (`slot_bind`). -/
theorem hsame_of_slots (X : BCtx) (slotOf : ℕ → Slot) (W : ℕ → ℕ) (ps : List (Want × OpenedLeaf))
    (hnv : ¬ FlashVerify.Lane.Head.MerkleGrid.VertexCollision X.cfg)
    (hnb : ¬ FlashVerify.Contract.Blake2bCollision)
    (hpos : ∀ j x l, (Want.tree j x, l) ∈ ps → l.pos = x)
    (hok : ∀ j x l, (Want.tree j x, l) ∈ ps → slotOK X (slotOf j) l = true)
    (hW : ∀ j x l, (Want.tree j x, l) ∈ ps → l.column.length = W j) :
    ∀ j x l l', (Want.tree j x, l) ∈ ps → (Want.tree j x, l') ∈ ps → l.column = l'.column :=
  fun j x l l' h h' =>
    (slot_bind hnv hnb ((hpos j x l h).trans (hpos j x l' h').symm)
      ((hW j x l h).trans (hW j x l' h').symm) (hok j x l h) (hok j x l' h')).1

/-! ## 7. `armB_of_run`: the collision split at the top (start) -/

/-- **The top split for `armB_of_run`** (CompStark note, section 2): prove the arm's goal `P` under
`¬ Blake2bCollision` and get `P ∨ Blake2bCollision`. Every lemma below (`slot_bind`,
`hsame_of_slots`, A4b) takes `¬ …Collision` and returns a plain fact.
TODO: `armB_of_run` = this with `P := theArmB … = some true`, the body from `verifyBSX_of_parts`'s
six facts (A5b `whole_line` instance, strict, forests, `reqPart`, `accept` via `run_of_views`). -/
theorem or_collision_of {P : Prop} (h : ¬ FlashVerify.Contract.Blake2bCollision → P) :
    P ∨ FlashVerify.Contract.Blake2bCollision := by
  by_cases hc : FlashVerify.Contract.Blake2bCollision
  · exact .inr hc
  · exact .inl (h hc)

/-! ## 8. `htab`: a stored leaf is `y`'s column -/

/-- **Table wants read `y`** (`htab` of `wantHolds_of`), without a collision: every stored leaf
`(table i x, l)` passes `slotOK` at the stored item's slot `tabSlot i` (the reader's `slotPlan`:
root `itemRoot statement item`, (a)) at place `x < 2 ^ D.a` with the item's width (`widths_of_run`,
(a)); and the statement's stored tree opens `y`'s column there (`hy`: (c) a public-file fact, the
statement's item roots commit to `y`). Then `slot_bind` gives `y`'s column. -/
theorem htab_of_slots (D : WholeD) (X : BCtx) (tabSlot : ℕ → Slot) (W : ℕ → ℕ) (ps : List (Want × OpenedLeaf))
    (y : (oneExternalString (2 ^ D.a) SgX).Str)
    (hnv : ¬ FlashVerify.Lane.Head.MerkleGrid.VertexCollision X.cfg)
    (hnb : ¬ FlashVerify.Contract.Blake2bCollision)
    (hx : ∀ i x l, (Want.table i x, l) ∈ ps → x < 2 ^ D.a)
    (hpos : ∀ i x l, (Want.table i x, l) ∈ ps → l.pos = x)
    (hok : ∀ i x l, (Want.table i x, l) ∈ ps → slotOK X (tabSlot i) l = true)
    (hW : ∀ i x l, (Want.table i x, l) ∈ ps → l.column.length = W i)
    (hy : ∀ i x (h : x < 2 ^ D.a), ∃ l' : OpenedLeaf, l'.pos = x ∧ l'.column = (y ⟨x, h⟩).2 ∧
      slotOK X (tabSlot i) l' = true ∧ l'.column.length = W i) :
    ∀ i x l, (Want.table i x, l) ∈ ps → ∃ h : x < 2 ^ D.a, (y ⟨x, h⟩).2 = l.column := by
  intro i x l hm
  refine ⟨hx i x l hm, ?_⟩
  obtain ⟨l', hp', hc', hok', hW'⟩ := hy i x (hx i x l hm)
  rw [← hc']
  exact (slot_bind hnv hnb (hp'.trans (hpos i x l hm).symm) (hW'.trans (hW i x l hm).symm)
    hok' (hok i x l hm)).1

/-! ## 9. The slots of `slotPlan` -/

/-- Every slot of `slotPlan` is a stored item's slot, an own tree's slot (shape, the run, and a root
that is the chain's `n`-th root over ALL its rounds: roots only grow), or a taken tree's slot. With
the plan fact (c) that a tree number `j` is one `(o.1, own n)` or one `(o.1, taken ch s)`, this
gives `hsame_of_slots`'s one slot per tree (TODO: the zip of wants and slots). -/
theorem mem_slotPlan (X : BCtx) : ∀ (roots : List ByteArray) (ds : List Fmt.DeclaredRound)
    (R : List Fmt.Drawn) (ws : List (List Fmt.ItemValue × ℕ)) (p : Slot),
    p ∈ slotPlan X roots ds R ws →
    (∃ d ∈ ds, ∃ s ∈ d.stored, p = ⟨s.sh, X.cfg, Fmt.itemRoot X.statement s.item, s.salt⟩) ∨
    (∃ d ∈ ds, ∃ o ∈ d.opens, ∃ n, o.2 = .own n ∧ p.sh = o.1 ∧ p.start = X.run ∧
      p.saltB = X.saltB ∧ ∀ r, p.root = some r →
        (roots ++ ws.flatMap fun w => FlashVerify.Lane.Head.RoundChannel.rootsOf w.1)[n]? = some r) ∨
    (∃ d ∈ ds, ∃ o ∈ d.opens, ∃ ch s, o.2 = .taken ch s ∧
      p = ⟨o.1, ((X.taken ch s).map (·.1)).getD ByteArray.empty, (X.taken ch s).map (·.2), X.saltB⟩)
  | roots, d :: ds, r :: R, w :: ws, p, h => by
    simp only [slotPlan, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with (⟨s, hs, _, _, rfl⟩ | ⟨o, ho, _, _, rfl⟩) | h
    · exact .inl ⟨d, List.mem_cons_self, s, hs, rfl⟩
    · rcases e : o.2 with n | ⟨ch, sn⟩
      · refine .inr (.inl ⟨d, List.mem_cons_self, o, ho, n, e, ?_⟩)
        refine ⟨by simp [e], by simp [e], by simp [e], fun rt hr => ?_⟩
        simp only [e] at hr
        rw [List.flatMap_cons, ← List.append_assoc]
        have hl : n < (roots ++ FlashVerify.Lane.Head.RoundChannel.rootsOf w.1).length := by
          by_contra hn
          rw [List.getElem?_eq_none (by omega)] at hr
          cases hr
        rw [List.getElem?_append_left hl]
        exact hr
      · exact .inr (.inr ⟨d, List.mem_cons_self, o, ho, ch, sn, e, by simp [e]⟩)
    · rcases mem_slotPlan X _ ds R ws p h with h | h | h
      · obtain ⟨d', hd, h⟩ := h; exact .inl ⟨d', List.mem_cons_of_mem _ hd, h⟩
      · obtain ⟨d', hd, o, ho, n, e, h1, h2, h3, h4⟩ := h
        refine .inr (.inl ⟨d', List.mem_cons_of_mem _ hd, o, ho, n, e, h1, h2, h3, fun rt hr => ?_⟩)
        rw [List.flatMap_cons, ← List.append_assoc]
        exact h4 rt hr
      · obtain ⟨d', hd, h⟩ := h; exact .inr (.inr ⟨d', List.mem_cons_of_mem _ hd, h⟩)
  | _, [], _, _, _, h => by simp [slotPlan] at h
  | _, _ :: _, [], _, _, h => by simp [slotPlan] at h
  | _, _ :: _, _ :: _, [], _, h => by simp [slotPlan] at h

/-! ## 10. Wants zipped with `slotPlan`'s slots -/

theorem forall₂_map_same {α β γ : Type} (R : β → γ → Prop) (f : α → β) (g : α → γ) :
    ∀ L : List α, (∀ x ∈ L, R (f x) (g x)) → List.Forall₂ R (L.map f) (L.map g)
  | [], _ => .nil
  | x :: L, h => .cons (h x List.mem_cons_self)
      (forall₂_map_same R f g L fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem forall₂_append' {β γ : Type} {R : β → γ → Prop} :
    ∀ {A₁ B₁ : List β} {A₂ B₂ : List γ}, List.Forall₂ R A₁ A₂ → List.Forall₂ R B₁ B₂ →
      List.Forall₂ R (A₁ ++ B₁) (A₂ ++ B₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h hs, h' => .cons h (forall₂_append' hs h')

theorem forall₂_flatMap {α α' β γ : Type} {S : α → α' → Prop} {R : β → γ → Prop}
    (f : α → List β) (g : α' → List γ) (h : ∀ a b, S a b → List.Forall₂ R (f a) (g b)) :
    ∀ {A : List α} {B : List α'}, List.Forall₂ S A B →
      List.Forall₂ R (A.flatMap f) (B.flatMap g)
  | _, _, .nil => .nil
  | _, _, .cons hab hs => by
    simp only [List.flatMap_cons]
    exact forall₂_append' (h _ _ hab) (forall₂_flatMap f g h hs)

theorem forall₂_flatMap_mem {α β γ : Type} {R : β → γ → Prop} (f : α → List β)
    (g : α → List γ) : ∀ {A : List α}, (∀ a ∈ A, List.Forall₂ R (f a) (g a)) →
      List.Forall₂ R (A.flatMap f) (A.flatMap g)
  | [], _ => .nil
  | a :: A, h => by
    simp only [List.flatMap_cons]
    exact forall₂_append' (h a List.mem_cons_self)
      (forall₂_flatMap_mem f g fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The slot of a declared open at the chain's final roots `F`. -/
def srcSlot (X : BCtx) (F : List ByteArray) (o : Fmt.Shape × Fmt.TreeSource) : Slot :=
  match o.2 with
  | .own n => ⟨o.1, X.run, F[n]?, X.saltB⟩
  | .taken ch s => ⟨o.1, ((X.taken ch s).map (·.1)).getD ByteArray.empty, (X.taken ch s).map (·.2),
      X.saltB⟩

/-- **The plan fact for one round, with slots (public, (c))**: `RoundMatch`'s order facts, and a
slot per want, `slotFor`: a stored part's slot for its item, an open's `srcSlot` for its tree. -/
def RoundSlots (X : BCtx) (F : List ByteArray) (a : ℕ) (dep : ℕ → Option ℕ)
    (slotFor : Want → Slot) (dT : RDT) (dF : Fmt.DeclaredRound) : Prop :=
  dT.stored = dF.stored ∧
    (∀ s ∈ dF.stored, s.sh.a = a ∧
      ∀ x, slotFor (.table s.item x) = ⟨s.sh, X.cfg, Fmt.itemRoot X.statement s.item, s.salt⟩) ∧
    List.Forall₂ (fun (j : ℕ) (o : Fmt.Shape × Fmt.TreeSource) =>
      dep j = some o.1.a ∧ ∀ x, slotFor (.tree j x) = srcSlot X F o) dT.opens dF.opens

/-- A leaf that passes its planned slot passes the want's slot. -/
def SlotTo (X : BCtx) (slotFor : Want → Slot) (w : Want) (p : Slot) : Prop :=
  ∀ l, slotOK X p l = true → slotOK X (slotFor w) l = true

theorem slotOK_root {X : BCtx} {p q : Slot} {l : OpenedLeaf} (hsh : p.sh = q.sh)
    (hst : p.start = q.start) (hsb : p.saltB = q.saltB)
    (hr : ∀ r, p.root = some r → q.root = some r) (h : slotOK X p l = true) :
    slotOK X q l = true := by
  unfold slotOK at h ⊢
  cases e : p.root with
  | none => rw [e] at h; exact absurd h (by simp)
  | some r => rw [e] at h; rw [hr r e, ← hsh, ← hst, ← hsb]; exact h

/-- **The zip**: under the plan fact `RoundSlots` round by round, `slotPlan`'s slots and the wants
pair up, each planned slot's check implying the want's (`SlotTo`). `F`: the chain's roots over all
its rounds (`hF`: the roots read so far are a prefix of `F`). -/
theorem wants_slots (X : BCtx) (F : List ByteArray) (a : ℕ) (dep : ℕ → Option ℕ)
    (slotFor : Want → Slot) : ∀ (roots : List ByteArray) (dsT : List RDT)
    (dsF : List Fmt.DeclaredRound) (R : List Fmt.Drawn) (ws : List (List Fmt.ItemValue × ℕ)),
    R.length ≤ ws.length →
    (roots ++ ws.flatMap fun w => FlashVerify.Lane.Head.RoundChannel.rootsOf w.1) <+: F →
    List.Forall₂ (RoundSlots X F a dep slotFor) dsT dsF →
    List.Forall₂ (SlotTo X slotFor) (wantsOf a dep dsT R) (slotPlan X roots dsF R ws)
  | _, [], [], R, ws, _, _, .nil => by cases R <;> cases ws <;> simp [wantsOf, slotPlan]
  | _, _ :: _, _ :: _, [], ws, _, _, .cons _ _ => by cases ws <;> simp [wantsOf, slotPlan]
  | _, _ :: _, _ :: _, _ :: _, [], hl, _, .cons _ _ => by simp at hl
  | roots, dT :: dsT, dF :: dsF, r :: R, w :: ws, hl, hF, .cons ⟨hst, hs, hop⟩ hrest => by
    simp only [wantsOf, slotPlan]
    have hF' : (roots ++ FlashVerify.Lane.Head.RoundChannel.rootsOf w.1) ++
        (ws.flatMap fun w => FlashVerify.Lane.Head.RoundChannel.rootsOf w.1) <+: F := by
      simpa [List.flatMap_cons, List.append_assoc] using hF
    refine forall₂_append' (forall₂_append' ?_ ?_)
      (wants_slots X F a dep slotFor _ dsT dsF R ws (by simpa using hl) hF' hrest)
    · rw [hst]
      refine forall₂_flatMap_mem _ _ fun s hm => ?_
      obtain ⟨ha, hslot⟩ := hs s hm
      rw [ha]
      exact forall₂_map_same _ _ _ _ fun x _ l h => by rw [hslot x]; exact h
    · refine forall₂_flatMap _ _ (fun j o ⟨hd, hslot⟩ => ?_) hop
      simp only [hd]
      refine forall₂_map_same _ _ _ _ fun x _ l h => ?_
      rw [hslot x]
      unfold srcSlot
      rcases e : o.2 with n | ⟨ch, sn⟩
      · simp only [e] at h ⊢
        refine slotOK_root (p := ⟨o.1, X.run, (roots ++
          FlashVerify.Lane.Head.RoundChannel.rootsOf w.1)[n]?, X.saltB⟩) rfl rfl rfl
          (fun rt hr => ?_) h
        obtain ⟨t, ht⟩ := hF'
        change (roots ++ FlashVerify.Lane.Head.RoundChannel.rootsOf w.1)[n]? = some rt at hr
        have hlt : n < (roots ++ FlashVerify.Lane.Head.RoundChannel.rootsOf w.1).length := by
          by_contra hn
          rw [List.getElem?_eq_none (by omega)] at hr
          cases hr
        show F[n]? = some rt
        rw [← ht, List.append_assoc, List.getElem?_append_left hlt]
        exact hr
      · simp only [e] at h ⊢
        exact h
  | _, [], _ :: _, _, _, _, _, h => by cases h
  | _, _ :: _, [], _, _, _, _, h => by cases h

/-! ## 11. `accept` (h6 of `verifyBSX_of_parts`) from the runs -/

section AcceptRuns
open Rom TypedOracleCompiler.Joined TypedOracleCompiler.Joined.K _root_.Compile.Joined
open TypedOracleCompiler.Run.PQ (passSL drawnSL)

/-- **The whole file's `accept` from the arm's runs**: conjuncts 1–8 of `accept_whole_of` as given,
and conjunct 9 from `run_of_views`: the three chain views are the witnesses' (`hv₁–hv₃`, each from
`viewOf_chain`), and the three block runs end in `ArmEnds` (a). -/
theorem accept_of_runs (C : CK) (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (D : WholeD)
    {TF TJ T3 Xi : Type} (tF : TF) (tJ : TJ) (t3 : T3) (silent : Xi → TF → TJ → T3 → Bool)
    (F : VerifiableInference.Desc.FileDescription Xi)
    (a : Out 256 (chainsOf C D tF tJ t3).c₁)
    (b : Out 256 (chainsOf C D tF tJ t3).c₂) (e : Out 256 (chainsOf C D tF tJ t3).c₃)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent F.run).batch)
    (y : (oneExternalString (2 ^ D.a) SgX).Str) (x : Xi)
    (hK : SentK (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann (glue a b e).2.1)
    (h1 : passSL C (toRDs D.ds₁) a.1.2 = true) (h2 : passSL C (toRDs D.ds₂) b.1.2 = true)
    (h3 : passSL C (toRDs D.ds₃) e.1.2 = true)
    (h4 : fullOf D.ds₁ (drawnSL C (toRDs D.ds₁) a.1.2) = true)
    (h5 : fullOf D.ds₂ (drawnSL C (toRDs D.ds₂) b.1.2) = true)
    (h6 : fullOf D.ds₃ (drawnSL C (toRDs D.ds₃) e.1.2) = true)
    (h7 : carriesOf D y (wantsOf D.a D.depth D.ds₁ (drawnSL C (toRDs D.ds₁) a.1.2) ++
        (wantsOf D.a D.depth D.ds₂ (drawnSL C (toRDs D.ds₂) b.1.2) ++
          wantsOf D.a D.depth D.ds₃ (drawnSL C (toRDs D.ds₃) e.1.2))) = true)
    (h8 : silent x ((chainsOf C D tF tJ t3).plF π.plains) ((chainsOf C D tF tJ t3).plJ π.plains)
        ((chainsOf C D tF tJ t3).pl3 π.plains) = true)
    (ws₁ ws₂ ws₃ : List Compose.BWit) (R₁ : List Fmt.RoundView)
    (hseal : Compose.roundsOf ws₁ = R₁ ++ [Compose.sealRound])
    {e₁ : F.S₁} {e₂ : F.S₂} {s₃ e₃ : F.S₃}
    (hs₁ : Compose.steps 0 F.first.blocksInOrder ws₁ (F.start₁ (F.pub x)) = some e₁)
    (hs₂ : Compose.steps 0 F.shared.blocksInOrder ws₂ (F.start₂ (F.pub x)) = some e₂)
    (hs₃ : Compose.steps F.lastChainFirstTreeNumber F.second.blocksInOrder ws₃ s₃ = some e₃)
    (he : FlashVerify.Contract.ArmEnds F x e₁ e₂ s₃ e₃ ⟨R₁, Compose.colsOf ws₁⟩
      (Compose.viewOf ws₂) (Compose.viewOf ws₃))
    (hv₁ : OnBytes.Maker.viewOf C D y (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)
          (trAt₂ C K chal D tF tJ t3 b π.plains π.opens) (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)
          (rvT C D.ds₁ (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)) D.key₁
          (wantsOf D.a D.depth D.ds₁ (drawnSL C (toRDs D.ds₁) a.1.2)) = ⟨R₁, Compose.colsOf ws₁⟩)
    (hv₂ : OnBytes.Maker.viewOf C D y (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)
          (trAt₂ C K chal D tF tJ t3 b π.plains π.opens) (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)
          (rvT C D.ds₂ (trAt₂ C K chal D tF tJ t3 b π.plains π.opens)) D.key₂
          (wantsOf D.a D.depth D.ds₂ (drawnSL C (toRDs D.ds₂) b.1.2)) =
        ⟨Compose.roundsOf ws₂, Compose.colsOf ws₂⟩)
    (hv₃ : OnBytes.Maker.viewOf C D y (trAt₁ C K chal D tF tJ t3 a π.plains π.opens)
          (trAt₂ C K chal D tF tJ t3 b π.plains π.opens) (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)
          (rvT C D.ds₃ (trAt₃ C K chal D tF tJ t3 e π.plains π.opens)) D.key₃
          (wantsOf D.a D.depth D.ds₃ (drawnSL C (toRDs D.ds₃) e.1.2)) =
        ⟨Compose.roundsOf ws₃, Compose.colsOf ws₃⟩) :
    (wholeDesc C D tF tJ t3 silent F.run).batch.loc.accept x y
        (mkTrX (wholeDesc C D tF tJ t3 silent F.run).batch.loc.shape
          (wholeDesc C D tF tJ t3 silent F.run).batch.ann (lessWhole C K chal D tF tJ t3)
          (glue a b e).2.1 π.plains (glue a b e).1 π.opens) = true :=
  accept_whole_of C K chal D tF tJ t3 silent F.run a b e π y x hK h1 h2 h3 h4 h5 h6 h7 h8
    (run_of_views F x ws₁ ws₂ ws₃ R₁ hseal hs₁ hs₂ hs₃ he _ _ _ hv₁ hv₂ hv₃)

end AcceptRuns

end FlashVerify.Arm
