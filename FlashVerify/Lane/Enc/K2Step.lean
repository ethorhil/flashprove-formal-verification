import Johnson.Top.H0.Tw.K2C.SendsOpen
import Johnson.Top.H0.Tw.K2C.Closed
import FlashVerify.Lane.Enc.Send
import FlashVerify.Lane.Enc.Target

/-!
# K2-1: the switch's step (`Tw/K2/Step.lean:99 switchE`)

`switchE behind Q send s x rS rL cols` runs the guards S4 (`s.settled`), S3 (`eLoc.rows = 0`),
G0 (`switchGuard = targetOk`), the sending, S5 (`took ≤ |rL.vals|`), S6
(`roots' = roots + eSeed.roots`) and then `behind` (K2-2's `switchBehind`).

* `switchE_iff`: `switchE = .ok (w, roots)` iff upstream's `SwitchIs` holds for some sent record
  (sound: upstream `switchE_inv`; complete: `switchE_of`).
* `sendByL8_iff_spec`: the laid sending (`sendByL8` = `sendOpen` = `sendP` at own := false) says
  `y` iff the plan test `planOk1`, `fits`, and the K1-1 gadget's `Send.Spec … false …` hold.
* `Tail.circuit`: S5 and S6 as rows (one 32-bit range check, one equality), sound and complete.
* `Rows`: what the rows give: the state bit (S4), the plan constant (S3), SW-4's `Target.Spec` at
  the view (G0, via `targetOk_of_spec`), `planOk1`/`fits`, the K1-1 `Send.Spec` (state-side fields
  are the gadget's interface), the tail (S5, S6), and the step behind (hypothesis, K2-2).
* `switchE_of_rows` (sound) and `rows_of_switchE` (complete, for an old message length below
  2^32, the hypothesis that `spec_of_targetOk` needs).
-/

namespace FlashVerify.Lane.Enc.K2Step
open OnBytes
open Tw.K2 (Par9 S9 Front Sent SendFn SwIn SwOut switchE switchGuard switchNotices sendByL8
  targetOk)
open VerifiableInference.Desc.First.K2 (SwitchIs behindArgs switchE_inv sendByL8_iff sendOpen_iff)
open VerifiableInference.Desc.First.Send (planOk1)
open FlashVerify.Draw (P P_eq)

/-! ## The step, cut into its parts -/

/-- **Completeness of the cut**: the parts give the step's yes. -/
theorem switchE_of {behind : SwIn → Except String SwOut} {Q : Par9} {send : SendFn} {s : S9}
    {x : Front} {rS rL : Fmt.RoundView} {cols : List Tw.K2.Col} {w : SwOut} {roots : Nat}
    {y : Sent} (k : SwitchIs behind Q send s x rS rL cols w roots y) :
    switchE behind Q send s x rS rL cols = .ok (w, roots) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩ := k
  have h5' : ¬ rL.vals.length < y.took := by omega
  rw [h1] at h4
  unfold behindArgs at h7
  simp [switchE, h1, h2, h3, h4, h5', h6, h7, bind, Except.bind, pure, Except.pure]

/-- **The step is its parts**, both ways. -/
theorem switchE_iff (behind : SwIn → Except String SwOut) (Q : Par9) (send : SendFn) (s : S9)
    (x : Front) (rS rL : Fmt.RoundView) (cols : List Tw.K2.Col) (w : SwOut) (roots : Nat) :
    switchE behind Q send s x rS rL cols = .ok (w, roots) ↔
      ∃ y, SwitchIs behind Q send s x rS rL cols w roots y :=
  ⟨switchE_inv, fun ⟨_, k⟩ => switchE_of k⟩

/-! ## The sending through the K1-1 gadget (own := false) -/

/-- The plain ground's state that the laid sending starts from. -/
abbrev dIn (S : Statement) (B : TreeBook) (roots : Nat) : Desc.Plain.DState Unit :=
  ⟨S, B, roots, [], ()⟩

/-- The sending's numbers. -/
abbrev gp (Q : Par9) : Desc.Plain.GPar := ⟨Q.samples, Q.firstTree⟩

/-- **The laid sending is the K1-1 gadget at own := false**, behind the plan test and `fits`. -/
theorem sendByL8_iff_spec (Q : Par9) (S : Statement) (B : TreeBook) (roots : Nat) (settled : Bool)
    (notices : Array OracleNotice) (rS rL : Fmt.RoundView) (y : Sent) :
    sendByL8 Q S B roots settled notices rS rL = .ok y ↔
      planOk1 (if settled then none else some 1) notices Q.eSeed = true ∧
        Desc.Plain.fits Q.eSeed rS = true ∧
        ∃ ids sd an d, Nonempty (Send.Spec Desc.Plain.groundG (gp Q) false (dIn S B roots) notices
            rS rL (ids, sd, an, y.took, d)) ∧ y = ⟨d.st, d.book, d.roots, ids, y.took⟩ := by
  rw [sendByL8_iff]
  constructor
  · rintro ⟨ids, took, d, hs, rfl⟩
    obtain ⟨h1, h2, sd, an, hx⟩ := (sendOpen_iff _ _ _ _ _ _ _ _ _ _ _).1 hs
    exact ⟨h1, h2, ids, sd, an, d, (Send.spec_iff _ _ _ _ _ _ _ _).2 hx, rfl⟩
  · rintro ⟨h1, h2, ids, sd, an, d, ⟨hs⟩, hy⟩
    refine ⟨ids, y.took, d, ?_, hy⟩
    exact (sendOpen_iff _ _ _ _ _ _ _ _ _ _ _).2
      ⟨h1, h2, sd, an, (Send.spec_iff _ _ _ _ _ _ _ _).1 ⟨hs⟩⟩

/-! ## Rows: S5 and S6 -/

/-- The tail's cells: what the sending took, the second message's length, the roots before, the
roots after, the entry's roots. -/
structure TailC (F : Type) where
  took : F
  len : F
  roots : F
  roots' : F
  eRoots : F
deriving ProvableStruct

/-- Every cell below `2^32`. -/
def TailC.Small (t : TailC (F P)) : Prop :=
  t.took.val < 2 ^ 32 ∧ t.len.val < 2 ^ 32 ∧ t.roots.val < 2 ^ 32 ∧ t.roots'.val < 2 ^ 32 ∧
    t.eRoots.val < 2 ^ 32

/-- S5 and S6 on the cells' numbers. -/
def TailC.Ok (t : TailC (F P)) : Prop :=
  t.took.val ≤ t.len.val ∧ t.roots'.val = t.roots.val + t.eRoots.val

instance : Fact (P > 2) := FlashVerify.Transcript.Positions.factP2

def tailMain (t : Var TailC (F P)) : Circuit (F P) Unit := do
  Target.r32 (t.len - t.took)
  assertZero (t.roots' - t.roots - t.eRoots)

instance tailElaborated : ElaboratedCircuit (F P) TailC unit tailMain := by
  elaborate_circuit

theorem sum_val {a b : F P} (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    (a + b).val = a.val + b.val := by
  have h := Target.h63
  have e : (2:ℕ) ^ 63 = 9223372036854775808 := by norm_num
  exact ZMod.val_add_of_lt (by omega)

theorem tail_sound (t : TailC (F P)) (hs : t.Small) (h1 : (t.len - t.took).val < 2 ^ 32)
    (h2 : t.roots' - t.roots - t.eRoots = 0) : t.Ok := by
  obtain ⟨a, -, c, -, e⟩ := hs
  have hP := Target.P_num
  refine ⟨Target.le_of_r h1 (by omega), ?_⟩
  have : t.roots' = t.roots + t.eRoots := by
    rw [sub_sub, sub_eq_zero] at h2; exact h2
  rw [this, sum_val c e]

theorem tail_complete (t : TailC (F P)) (hs : t.Small) (h : t.Ok) :
    (t.len - t.took).val < 2 ^ 32 ∧ t.roots' - t.roots - t.eRoots = 0 := by
  obtain ⟨-, b, c, -, e⟩ := hs
  refine ⟨Target.r_of_le h.1 b, ?_⟩
  rw [sub_sub, sub_eq_zero]
  apply ZMod.val_injective P
  rw [h.2, sum_val c e]

/-- **S5 and S6 as rows** (one 32-bit range check, one equality). Spec: `took ≤ len` and
`roots' = roots + eRoots` on the numbers, for cells below 2^32. -/
def Tail.circuit : FormalAssertion (F P) TailC where
  main := tailMain
  Assumptions := TailC.Small
  Spec := TailC.Ok
  soundness := by
    circuit_proof_start [tailMain, Target.r32, Gadgets.ToBits.rangeCheck]
    obtain ⟨h1, h2⟩ := h_holds
    exact tail_sound _ h_assumptions h1 (by simpa using h2)
  completeness := by
    circuit_proof_start [tailMain, Target.r32, Gadgets.ToBits.rangeCheck]
    obtain ⟨h1, h2⟩ := tail_complete _ h_assumptions h_spec
    exact ⟨h1, by simpa using h2⟩

/-- The tail's numbers at cells holding `took, len, roots, roots', eRoots`. -/
theorem tail_nat {t : TailC (F P)} {took len roots roots' eRoots : ℕ} (h : t.Ok)
    (e1 : t.took.val = took) (e2 : t.len.val = len) (e3 : t.roots.val = roots)
    (e4 : t.roots'.val = roots') (e5 : t.eRoots.val = eRoots) :
    took ≤ len ∧ roots' = roots + eRoots := by
  subst e1 e2 e3 e4 e5; exact h

/-! ## What the rows give, and the step -/

/-- **The switch step's rows** (for the laid sending `sendByL8`), with `K` kept members. The
fields name the gadget each comes from:
* `settled`: the state bit S4 (the caller's carried flag);
* `locRows`: S3, a plan constant (`decide` at the stored entry);
* `keptK`, `target`: G0 by SW-4's `Target.circuit` at the view (`targetOk_of_spec`);
* `plan1`, `fits`: the first entry's plan test and the round fit (`sendOpen`'s guards);
* `send`: the K1-1 gadget's `Send.Spec … false …` (its state-side fields are the gadget's
  interface);
* `took_le`, `trees`: S5 and S6 (`Tail.circuit`, `tail_nat`);
* `behind`: the step behind the sending (K2-2's `switchBehind`, a hypothesis here). -/
structure Rows (behind : SwIn → Except String SwOut) (Q : Par9) (s : S9) (x : Front)
    (rS rL : Fmt.RoundView) (cols : List Tw.K2.Col) (w : SwOut) (roots : Nat) (K : ℕ) where
  ids : Array Nat
  sd : List E
  an : List E
  took : Nat
  d : Desc.Plain.DState Unit
  settled : s.settled = true
  locRows : Q.eLoc.rows = 0
  keptK : (switchKept x.f.rows).size = K
  target : Target.Spec K (Target.view K x.st x.f.rows x.T)
  plan1 : planOk1 none (switchNotices x.T x.others) Q.eSeed = true
  fits : Desc.Plain.fits Q.eSeed rS = true
  send : Nonempty (Send.Spec Desc.Plain.groundG (gp Q) false (dIn x.st s.book s.roots)
    (switchNotices x.T x.others) rS rL (ids, sd, an, took, d))
  took_le : took ≤ rL.vals.length
  trees : d.roots = s.roots + Q.eSeed.roots
  behind : behind (behindArgs Q x ⟨d.st, d.book, d.roots, ids, took⟩ rL cols) = .ok w
  roots_eq : roots = d.roots

/-- **Soundness against upstream**: the rows give `switchE`'s yes with that result. -/
theorem switchE_of_rows {behind : SwIn → Except String SwOut} {Q : Par9} {s : S9} {x : Front}
    {rS rL : Fmt.RoundView} {cols : List Tw.K2.Col} {w : SwOut} {roots : Nat} {K : ℕ}
    (r : Rows behind Q s x rS rL cols w roots K) :
    switchE behind Q sendByL8 s x rS rL cols = .ok (w, roots) := by
  apply switchE_of (y := ⟨r.d.st, r.d.book, r.d.roots, r.ids, r.took⟩)
  have hg : switchGuard x.st x.f.rows x.T = true := Target.targetOk_of_spec r.keptK r.target
  refine ⟨r.settled, r.locRows, hg, ?_, r.took_le, r.trees, r.behind, r.roots_eq⟩
  refine (sendByL8_iff_spec _ _ _ _ _ _ _ _ _).2 ⟨?_, r.fits, r.ids, r.sd, r.an, r.d, r.send, rfl⟩
  rw [r.settled]; exact r.plan1

/-- **Completeness against upstream**: a yes of `switchE` (laid sending) gives rows, when the
old message length is below 2^32 (`spec_of_targetOk`) and `K` is the kept count. -/
theorem rows_of_switchE {behind : SwIn → Except String SwOut} {Q : Par9} {s : S9} {x : Front}
    {rS rL : Fmt.RoundView} {cols : List Tw.K2.Col} {w : SwOut} {roots : Nat} {K : ℕ}
    (hK : (switchKept x.f.rows).size = K)
    (hell : (x.st.codes.base.getD x.f.rows.code default).ell < 2 ^ 32)
    (h : switchE behind Q sendByL8 s x rS rL cols = .ok (w, roots)) :
    Nonempty (Rows behind Q s x rS rL cols w roots K) := by
  obtain ⟨⟨yst, yb, yr, yids, ytook⟩, k⟩ := switchE_inv h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := k
  obtain ⟨p1, p2, ids, sd, an, d, hs, hy⟩ := (sendByL8_iff_spec _ _ _ _ _ _ _ _ _).1 h4
  cases hy
  rw [h1] at p1
  exact ⟨⟨_, sd, an, _, d, h1, h2, hK, Target.spec_of_targetOk hK hell h3, p1, p2, hs, h5, h6,
    h7, h8⟩⟩

/-- **Rows ⇔ the step** (laid sending), with the kept count and the old length bound. -/
theorem rows_iff {behind : SwIn → Except String SwOut} {Q : Par9} {s : S9} {x : Front}
    {rS rL : Fmt.RoundView} {cols : List Tw.K2.Col} {w : SwOut} {roots : Nat} {K : ℕ}
    (hK : (switchKept x.f.rows).size = K)
    (hell : (x.st.codes.base.getD x.f.rows.code default).ell < 2 ^ 32) :
    Nonempty (Rows behind Q s x rS rL cols w roots K) ↔
      switchE behind Q sendByL8 s x rS rL cols = .ok (w, roots) :=
  ⟨fun ⟨r⟩ => switchE_of_rows r, rows_of_switchE hK hell⟩

end FlashVerify.Lane.Enc.K2Step
