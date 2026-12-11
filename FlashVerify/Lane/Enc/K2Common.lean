import FlashVerify.Lane.Enc.K2Step
import FlashVerify.Lane.Enc.Rows
import Johnson.Top.H0.Tw.K2C.AsksWhole

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-3..5, shared part: what the three variants of `K2C/Kind.lean:139 decideWith` have in common

* `locRows`: S3 (`(par9 p).eLoc.rows = 0`) is a plan constant: `rfl` at every place.
* `plan1_iff`: the plan test `planOk1` at `par9 p` is one equation, `p.nonZero = answersMax` of the
  record's notices; `answersMax_switch_mask`: the fresh mask's notice (no answers) drops out.
* `fits_iff`, `shape_of_roundsFit`: the round fit `fits` (and G34 `inRange`) follow from
  `Block.step`'s own `roundsFit (rounds p)` (the call site), at the views `decide` is shown
  (`noDigest`).
* `allTaken_iff`, `rightGroup_iff`: B1 and G35 both ways; `Grp.circuit`: G35 as one row (one
  equality), `rightGroup_of_cells`.
* `Rest`: what stays of K2-1's `K2Step.Rows` once `settled`, `locRows`, `plan1`, `fits` are
  discharged here (`behind` is upstream `switchBehind … = .ok w`, K2-2's hypothesis);
  `rows_of_rest`, `switchE_of_rest`, `rest_of_switchE`.
-/

namespace FlashVerify.Lane.Enc.K2Common
open OnBytes
open Tw.K2 (Par9 S9 Front Sent SwIn SwOut switchE switchNotices sendByL8 switchBehind)
open VerifiableInference.Desc (roundsFit noDigest)
open VerifiableInference.Desc.First.K2 (P2 par9 rounds inRange allTaken rightGroup flat behindArgs
  inRange_two allTaken_of rightGroup_of)
open VerifiableInference.Desc.First.Send (planOk1)
open FlashVerify.Draw (P P_eq)

/-! ## The plan constants -/

/-- **S3 at every place**: the entry LOC counts no rows. -/
theorem locRows (p : P2) : (par9 p).eLoc.rows = 0 := rfl

/-- **The plan test of the sending** is one equation on the record's notices. -/
theorem plan1_iff (p : P2) (ns : Array OracleNotice) :
    planOk1 none ns (par9 p).eSeed = true ↔ p.nonZero = Desc.Plain.answersMax ns := by
  show (Option.all (· == 0) none && ("SEND seed" == "SEND seed") &&
      (p.nonZero == Desc.Plain.answersMax ns) && ((0 : Nat) == 0)) = true ↔ _
  simp

/-- The fresh mask's notice has no answers: it drops out of `answersMax`. -/
theorem answersMax_mask (A : Array OracleNotice) (F : FoldShape) :
    Desc.Plain.answersMax (A ++ #[foldMaskNotice F]) = Desc.Plain.answersMax A := by
  simp [Desc.Plain.answersMax, foldMaskNotice]

theorem answersMax_switch_mask (T : SwitchTarget) (X : Array OracleNotice) (F : FoldShape) :
    Desc.Plain.answersMax (switchNotices T (X ++ #[foldMaskNotice F])) =
      Desc.Plain.answersMax (switchNotices T X) := by
  unfold switchNotices
  rw [← Array.append_assoc, answersMax_mask]

/-! ## The round fit, from `Block.step`'s `roundsFit` -/

/-- **`fits` at the seed entry** is three counts. -/
theorem fits_iff (p : P2) (r : Fmt.RoundView) :
    Desc.Plain.fits (par9 p).eSeed r = true ↔
      r.drawn.elems.length = p.seeds ∧ r.drawn.poss.length = 0 ∧ r.drawn.trits.length = 0 := by
  show (r.drawn.elems.length == p.seeds && r.drawn.poss.length == 0 &&
      r.drawn.trits.length == 0) = true ↔ _
  simp [and_assoc]

theorem roundsFit_cons {d : Fmt.DeclaredRound} {ds : List Fmt.DeclaredRound} {r : Fmt.RoundView}
    {rs : List Fmt.RoundView} (h : roundsFit (d :: ds) (r :: rs) = true) :
    r.drawn.elems.length = d.entry.drawE ∧ r.drawn.poss.length = d.entry.poss ∧
      r.drawn.trits.length = d.entry.trits ∧ (∀ q ∈ r.drawn.poss, q < 2 ^ d.entry.logN) ∧
      roundsFit ds rs = true := by
  simp only [roundsFit, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, _⟩, _⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **The round fit and G34 from `Block.step`'s `roundsFit`**: two rounds, the first fits the seed
entry, every position of the second lies below `2 ^ logN`. -/
theorem shape_of_roundsFit {p : P2} {rs : List Fmt.RoundView} (h : roundsFit (rounds p) rs = true) :
    ∃ r₁ r₂, rs = [r₁, r₂] ∧ Desc.Plain.fits (par9 p).eSeed r₁ = true ∧
      ∀ q ∈ r₂.drawn.poss, q < 2 ^ p.logN := by
  rcases rs with _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩
  · simp [rounds, roundsFit] at h
  · obtain ⟨-, -, -, -, h5⟩ := roundsFit_cons h
    simp [roundsFit] at h5
  · obtain ⟨a1, a2, a3, -, h5⟩ := roundsFit_cons h
    obtain ⟨-, -, -, b4, h6⟩ := roundsFit_cons h5
    cases rest with
    | cons _ _ => simp [roundsFit] at h6
    | nil =>
      refine ⟨r₁, r₂, rfl, (fits_iff p r₁).2 ⟨a1, a2, a3⟩, b4⟩

/-- The same at the views that `decide` is shown (`Block.step` hands it `rs.map noDigest`). -/
theorem shape_noDigest {p : P2} {r₁ r₂ : Fmt.RoundView} (h : roundsFit (rounds p) [r₁, r₂] = true) :
    Desc.Plain.fits (par9 p).eSeed (noDigest r₁) = true ∧
      ∀ q ∈ (noDigest r₂).drawn.poss, q < 2 ^ p.logN := by
  obtain ⟨a, b, e, h1, h2⟩ := shape_of_roundsFit h
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨h1, h2⟩

/-! ## B1 and G35 -/

/-- **B1** both ways. -/
theorem allTaken_iff (p : P2) (gs : List (List (Nat × List UInt64))) (left : List Tw.K2.Col) :
    allTaken p gs left = .ok () ↔ left = [] ∧ gs.length = p.read.length :=
  ⟨fun h => ⟨VerifiableInference.Desc.First.K2.allTaken_left h, by
      unfold allTaken at h; split at h
      · rename_i c; simp at c; exact c.2
      · cases h⟩, allTaken_of⟩

/-- **G35** both ways. -/
theorem rightGroup_iff (p : P2) (g : Nat) : rightGroup p g = .ok () ↔ g = p.grp :=
  ⟨VerifiableInference.Desc.First.K2.rightGroup_eq, rightGroup_of⟩

/-- G35's cells: the opened group's number and the plan's. -/
structure GrpC (F : Type) where
  g : F
  grp : F
deriving ProvableStruct

def grpMain (t : Var GrpC (F P)) : Circuit (F P) Unit := assertZero (t.g - t.grp)

instance grpElaborated : ElaboratedCircuit (F P) GrpC unit grpMain := by
  elaborate_circuit

/-- **G35 as a row** (one equality). Spec: the two cells are equal. -/
def Grp.circuit : FormalAssertion (F P) GrpC where
  main := grpMain
  Assumptions _ := True
  Spec t := t.g = t.grp
  soundness := by
    circuit_proof_start [grpMain]
    exact sub_eq_zero.1 h_holds
  completeness := by
    circuit_proof_start [grpMain]
    exact sub_eq_zero.2 h_spec

/-- **G35 from its row**, at cells holding the opened group's number and the plan's. -/
theorem rightGroup_of_cells {p : P2} {g : Nat} {t : GrpC (F P)} (h : t.g = t.grp)
    (e1 : t.g = ((g : ℕ) : F P)) (e2 : t.grp = ((p.grp : ℕ) : F P)) (hg : g < P) (hq : p.grp < P) :
    rightGroup p g = .ok () :=
  rightGroup_of (Rows.cast_inj hg hq (e1.symm.trans (h.trans e2)))

/-! ## What stays of K2-1's rows -/

/-- **K2-1's `Rows` without the four fields discharged here** (`settled` is the record's flag,
`locRows`/`plan1`/`fits` are plan facts). `behind` is upstream `switchBehind … = .ok w` (K2-2). -/
structure Rest (Q : Par9) (s : S9) (x : Front) (rS rL : Fmt.RoundView) (cols : List Tw.K2.Col)
    (w : SwOut) (roots : Nat) (K : ℕ) where
  ids : Array Nat
  sd : List E
  an : List E
  took : Nat
  d : Desc.Plain.DState Unit
  keptK : (switchKept x.f.rows).size = K
  target : Target.Spec K (Target.view K x.st x.f.rows x.T)
  send : Nonempty (Send.Spec Desc.Plain.groundG (K2Step.gp Q) false (K2Step.dIn x.st s.book s.roots)
    (switchNotices x.T x.others) rS rL (ids, sd, an, took, d))
  took_le : took ≤ rL.vals.length
  trees : d.roots = s.roots + Q.eSeed.roots
  behind : switchBehind (behindArgs Q x ⟨d.st, d.book, d.roots, ids, took⟩ rL cols) = .ok w
  roots_eq : roots = d.roots

/-- The rest plus the four discharged facts are K2-1's rows. -/
def rows_of_rest {p : P2} {s : S9} {x : Front} {rS rL : Fmt.RoundView} {cols : List Tw.K2.Col}
    {w : SwOut} {roots : Nat} {K : ℕ} (hs : s.settled = true)
    (hnz : p.nonZero = Desc.Plain.answersMax (switchNotices x.T x.others))
    (hf : Desc.Plain.fits (par9 p).eSeed rS = true) (r : Rest (par9 p) s x rS rL cols w roots K) :
    K2Step.Rows switchBehind (par9 p) s x rS rL cols w roots K :=
  ⟨r.ids, r.sd, r.an, r.took, r.d, hs, locRows p, r.keptK, r.target, (plan1_iff _ _).2 hnz, hf,
    r.send, r.took_le, r.trees, r.behind, r.roots_eq⟩

/-- **The switch step from the rest** (laid sending). -/
theorem switchE_of_rest {p : P2} {s : S9} {x : Front} {rS rL : Fmt.RoundView}
    {cols : List Tw.K2.Col} {w : SwOut} {roots : Nat} {K : ℕ} (hs : s.settled = true)
    (hnz : p.nonZero = Desc.Plain.answersMax (switchNotices x.T x.others))
    (hf : Desc.Plain.fits (par9 p).eSeed rS = true) (r : Rest (par9 p) s x rS rL cols w roots K) :
    switchE switchBehind (par9 p) sendByL8 s x rS rL cols = .ok (w, roots) :=
  K2Step.switchE_of_rows (rows_of_rest hs hnz hf r)

/-- **Back**: a yes of the switch step gives the rest and the four facts (kept count `K`, old
message length below 2^32). -/
theorem rest_of_switchE {p : P2} {s : S9} {x : Front} {rS rL : Fmt.RoundView}
    {cols : List Tw.K2.Col} {w : SwOut} {roots : Nat} {K : ℕ}
    (hK : (switchKept x.f.rows).size = K)
    (hell : (x.st.codes.base.getD x.f.rows.code default).ell < 2 ^ 32)
    (h : switchE switchBehind (par9 p) sendByL8 s x rS rL cols = .ok (w, roots)) :
    s.settled = true ∧ p.nonZero = Desc.Plain.answersMax (switchNotices x.T x.others) ∧
      Desc.Plain.fits (par9 p).eSeed rS = true ∧ Nonempty (Rest (par9 p) s x rS rL cols w roots K) := by
  obtain ⟨r⟩ := K2Step.rows_of_switchE hK hell h
  exact ⟨r.settled, (plan1_iff _ _).1 r.plan1, r.fits, ⟨⟨r.ids, r.sd, r.an, r.took, r.d, r.keptK,
    r.target, r.send, r.took_le, r.trees, r.behind, r.roots_eq⟩⟩⟩

end FlashVerify.Lane.Enc.K2Common
