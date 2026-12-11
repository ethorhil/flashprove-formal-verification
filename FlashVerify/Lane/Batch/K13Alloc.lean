import FlashVerify.Lane.Batch.K13Statement

/-!
# Numerical mask-index search rows

There are separate hit and skip rows. Each checks the residue against the
authenticated ledger's real-row count. `Search` chains these facts with the
executable fuel counter; it includes the fuel-zero return, which must not be
mistaken for a successful real-row test. No number of rows is unrolled.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13Alloc

open FlashVerify.Contract FlashVerify.Pilot
open FlashVerify.Lane.Batch.K13Effects
open FlashVerify.Lane.Batch.K13Statement
open FlashVerify.Lane.Batch.K10ShapeRow (Le LeSpec)
open FlashVerify.Lane.Enc.Rows (Lt LtSpec)
open FlashVerify.Transcript.Positions (pow_lt_P)
open VerifiableInference.Desc

structure SearchIn (F : Type) where
  next : F
  rows : F
deriving ProvableStruct

def hitMain (k : Nat) (hk : k ≤ 32) (x : Var SearchIn (F P)) : Circuit (F P) Unit := do
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.next
  let r ← FlashVerify.Transcript.Positions.circuit k hk ⟨x.next, 0⟩
  Lt ⟨r, x.rows⟩

def skipMain (k : Nat) (hk : k ≤ 32) (x : Var SearchIn (F P)) : Circuit (F P) Unit := do
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.next
  let r ← FlashVerify.Transcript.Positions.circuit k hk ⟨x.next, 0⟩
  Le ⟨x.rows, r⟩

instance hitElaborated (k : Nat) (hk : k ≤ 32) :
    ElaboratedCircuit (F P) SearchIn unit (hitMain k hk) := by elaborate_circuit

instance skipElaborated (k : Nat) (hk : k ≤ 32) :
    ElaboratedCircuit (F P) SearchIn unit (skipMain k hk) := by elaborate_circuit

def Spec (k : Nat) (hit : Bool) (x : SearchIn (F P)) : Prop :=
  x.next.val < 2 ^ 32 ∧
    if hit then x.next.val % 2 ^ k < x.rows.val else x.rows.val ≤ x.next.val % 2 ^ k

theorem hit_soundness (k : Nat) (hk : k ≤ 32) :
    GeneralFormalCircuit.Soundness (Input := SearchIn) (Output := unit) (F P) (hitMain k hk)
      (fun _ _ => True) (fun x _ _ => Spec k true x) := by
  circuit_proof_start [hitMain, FlashVerify.Transcript.Positions.circuit,
    Gadgets.ToBits.rangeCheck, Lt]
  obtain ⟨hn, hmod, htest⟩ := h_holds
  have hw : (⟨input_next, (0 : F P)⟩ : FlashVerify.Narrow.Word (F P)).Ok := ⟨hn, by norm_num⟩
  have hm := hmod hw
  dsimp only [FlashVerify.Transcript.Positions.Spec] at hm
  rw [FlashVerify.Transcript.Query.toU_mod hw hk] at hm
  exact ⟨hn, by simpa only [← hm] using htest.2⟩

theorem skip_soundness (k : Nat) (hk : k ≤ 32) :
    GeneralFormalCircuit.Soundness (Input := SearchIn) (Output := unit) (F P) (skipMain k hk)
      (fun _ _ => True) (fun x _ _ => Spec k false x) := by
  circuit_proof_start [skipMain, FlashVerify.Transcript.Positions.circuit,
    Gadgets.ToBits.rangeCheck, Le]
  obtain ⟨hn, hmod, htest⟩ := h_holds
  have hw : (⟨input_next, (0 : F P)⟩ : FlashVerify.Narrow.Word (F P)).Ok := ⟨hn, by norm_num⟩
  have hm := hmod hw
  dsimp only [FlashVerify.Transcript.Positions.Spec] at hm
  rw [FlashVerify.Transcript.Query.toU_mod hw hk] at hm
  exact ⟨hn, by simpa only [← hm] using htest.2⟩

theorem hit_completeness (k : Nat) (hk : k ≤ 32) :
    GeneralFormalCircuit.Completeness (Input := SearchIn) (Output := unit) (F P) (hitMain k hk)
      (fun x _ _ => Spec k true x ∧ x.rows.val < 2 ^ 32) (fun x _ _ => Spec k true x) := by
  circuit_proof_start [hitMain, FlashVerify.Transcript.Positions.circuit,
    Gadgets.ToBits.rangeCheck, Lt]
  obtain ⟨⟨hn, htest⟩, hr⟩ := h_assumptions
  have hw : (⟨input_next, (0 : F P)⟩ : FlashVerify.Narrow.Word (F P)).Ok := ⟨hn, by norm_num⟩
  have hm := (h_env.1 hw).2
  dsimp only [FlashVerify.Transcript.Positions.Spec] at hm
  rw [FlashVerify.Transcript.Query.toU_mod hw hk] at hm
  have hsmall : (env.get (i₀ + 32)).val < 2 ^ 32 := by
    rw [hm]
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by norm_num) hk)
  exact ⟨⟨hn, hw, ⟨hsmall, by simpa only [← hm] using htest⟩, hr.le⟩, hn, htest⟩

theorem skip_completeness (k : Nat) (hk : k ≤ 32) :
    GeneralFormalCircuit.Completeness (Input := SearchIn) (Output := unit) (F P) (skipMain k hk)
      (fun x _ _ => Spec k false x ∧ x.rows.val < 2 ^ 32) (fun x _ _ => Spec k false x) := by
  circuit_proof_start [skipMain, FlashVerify.Transcript.Positions.circuit,
    Gadgets.ToBits.rangeCheck, Le]
  obtain ⟨⟨hn, htest⟩, hr⟩ := h_assumptions
  have hw : (⟨input_next, (0 : F P)⟩ : FlashVerify.Narrow.Word (F P)).Ok := ⟨hn, by norm_num⟩
  have hm := (h_env.1 hw).2
  dsimp only [FlashVerify.Transcript.Positions.Spec] at hm
  rw [FlashVerify.Transcript.Query.toU_mod hw hk] at hm
  have hsmall : (env.get (i₀ + 32)).val < 2 ^ 32 := by
    rw [hm]
    exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by norm_num) hk)
  exact ⟨⟨hn, hw, ⟨hr, by simpa only [← hm] using htest⟩, hsmall⟩, hn, htest⟩

def hitCircuit (k : Nat) (hk : k ≤ 32) :
    GeneralFormalCircuit (F P) SearchIn unit where
  main := hitMain k hk
  elaborated := hitElaborated k hk
  Spec x _ _ := Spec k true x
  ProverAssumptions x _ _ := Spec k true x ∧ x.rows.val < 2 ^ 32
  ProverSpec x _ _ := Spec k true x
  soundness := hit_soundness k hk
  completeness := hit_completeness k hk

def skipCircuit (k : Nat) (hk : k ≤ 32) :
    GeneralFormalCircuit (F P) SearchIn unit where
  main := skipMain k hk
  elaborated := skipElaborated k hk
  Spec x _ _ := Spec k false x
  ProverAssumptions x _ _ := Spec k false x ∧ x.rows.val < 2 ^ 32
  ProverSpec x _ _ := Spec k false x
  soundness := skip_soundness k hk
  completeness := skip_completeness k hk

def circuit (k : Nat) (hk : k ≤ 32) (hit : Bool) :
    GeneralFormalCircuit (F P) SearchIn unit := if hit then hitCircuit k hk else skipCircuit k hk

/-- A generic table chain, including the executable fuel-zero case. -/
inductive Search (rows k : Nat) : Nat → Nat → Nat → Prop
  | exhausted (n) : Search rows k 0 n n
  | hit {fuel n} (h : n % 2 ^ k < rows) : Search rows k (fuel + 1) n n
  | skip {fuel n out} (h : rows ≤ n % 2 ^ k)
      (tail : Search rows k fuel (n + 1) out) : Search rows k (fuel + 1) n out

theorem Search.exec {rows k fuel n out : Nat} (h : Search rows k fuel n out) :
    OnBytes.Blk.nextRealRow rows k fuel n = out := by
  induction h with
  | exhausted => rfl
  | hit h => rw [OnBytes.Blk.nextRealRow, if_pos h]
  | skip h _ ih => rw [OnBytes.Blk.nextRealRow, if_neg (by omega)]; exact ih

theorem search_of_exec (rows k : Nat) : ∀ (fuel n out : Nat),
    OnBytes.Blk.nextRealRow rows k fuel n = out → Search rows k fuel n out
  | 0, n, out, h => by cases h; exact .exhausted n
  | fuel + 1, n, out, h => by
    rw [OnBytes.Blk.nextRealRow] at h
    split at h
    next ht => cases h; exact .hit ht
    next ht => exact .skip (by omega) (search_of_exec rows k fuel (n + 1) out h)

theorem search_iff {rows k fuel n out : Nat} :
    Search rows k fuel n out ↔ OnBytes.Blk.nextRealRow rows k fuel n = out :=
  ⟨Search.exec, search_of_exec rows k fuel n out⟩

theorem maskIndex_of_search {l : OnBytes.Ledger} {out : Nat}
    (h : Search l.rows l.logRows (2 ^ l.logRows) l.next out) : maskIndex l = out := h.exec

theorem hit_of_spec {k : Nat} {x : SearchIn (F P)} (h : Spec k true x) (fuel : Nat) :
    Search x.rows.val k (fuel + 1) x.next.val x.next.val := .hit h.2

theorem skip_of_spec {k fuel out : Nat} {x : SearchIn (F P)} (h : Spec k false x)
    (tail : Search x.rows.val k fuel (x.next.val + 1) out) :
    Search x.rows.val k (fuel + 1) x.next.val out := .skip h.2 tail

theorem takeMask_numerical {L : Type} {x : MaskCore (F P)} {d : Desc.Plain.DState L}
    {o out : Nat} (hb : absMask x = maskView d.st o) (hc : MaskSpec x)
    (hs : Search x.rows.val x.logRows.val (2 ^ x.logRows.val) x.next.val out) :
    Ground.takeMaskP d o = some (out, maskAfter d o (ledgerOf x)) := by
  have hi : maskIndex (ledgerOf x) = out := hs.exec
  rw [takeMask_step hb hc, hi]

/-- Each allocation reads the statement left by the preceding allocation.
The numerical search is checked for that same ledger, not an independent one. -/
inductive AllocRun {L : Type} (o : Nat) :
    Nat → Desc.Plain.DState L → List Nat → Desc.Plain.DState L → Prop
  | nil (d) : AllocRun o 0 d [] d
  | cons {count d ids d' out} (x : MaskCore (F P))
      (binding : absMask x = maskView d.st o) (checked : MaskSpec x)
      (search : Search x.rows.val x.logRows.val (2 ^ x.logRows.val) x.next.val out)
      (tail : AllocRun o count (maskAfter d o (ledgerOf x)) ids d') :
      AllocRun o (count + 1) d (out :: ids) d'

theorem AllocRun.into {L : Type} {o count : Nat} {d d' : Desc.Plain.DState L}
    {ids : List Nat} (h : AllocRun o count d ids d') : MaskRun o count d ids d' := by
  induction h with
  | nil d => exact .nil d
  | @cons count d ids d' out x hb hc hs tail ih =>
    obtain ⟨q, hq, hl⟩ := mask_ledger hb hc
    have hi : maskIndex (ledgerOf x) = out := hs.exec
    rw [← hi]
    exact .cons ⟨q, ledgerOf x, hq, hl, Vector.replicate 4 1,
      (fun _ => by simp), mask_tests hb hc⟩ ih

theorem takeMasks_read {L : Type} {o count : Nat} {d d' : Desc.Plain.DState L}
    {ids : List Nat} (h : AllocRun o count d ids d') :
    Ground.takeMasksP d o count = some (ids, d') := takeMasks_of_trace h.into

end FlashVerify.Lane.Batch.K13Alloc
