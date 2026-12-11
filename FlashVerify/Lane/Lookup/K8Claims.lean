import FlashVerify.Lane.Batch.Claims
import FlashVerify.Lane.Lookup.K8Consumer
import Johnson.Desc.First.TailClaims.K8Claims
import Johnson.Desc.First.Batch.Add
import Johnson.Desc.First.K8.Whole
import Johnson.Desc.First.TailClaims.EquationsTotal

/-! K8-7: the claim bypass and the two after sites, inside the door chunk.
The semantic interface uses upstream's executables. It does not replace the
equations' guards or assume that the other claim/after runs commute. In particular
the digits' claims are gathered before K8, but added only after K8 is gathered.
`middle` retains any after runs between lsTail and tests (K4.free-slot on layers).
The arithmetic bridge proves that the same column sum serves foldSums and
tieWeightsHeld; no second hash pass or cross-cut gamma stream is needed. -/
namespace FlashVerify.Lane.Lookup.K8Claims

open OnBytes OnBytes.Model OnBytes.Model.HTailF2
open VerifiableInference.Desc VerifiableInference.Desc.First.TailClaims
open FlashVerify.Lane.Batch FlashVerify.Contract FlashVerify.E3

set_option maxRecDepth 8000
set_option maxHeartbeats 40000
set_option Elab.async false

def claimRun (front : Nat) (p : K8Part) : Except String (List Claim × K8Part) :=
  (equations (p.F.nClaim + front) p.tl p.funs p.F).map fun x =>
    (x.2.2, { p with tl := x.1, F := x.2.1 })

theorem claim_lookup : k8Claims.lookup "K8.equations" = some claimRun := rfl

/-- The actual run, its ordered position, and the caller's `each` check.
No success of a claim generator is inferred just from its name. -/
theorem runFact (each : Nat × String → List Claim → K8Part → Except String Unit)
    (bs : List (Block K8Part Claim)) (order : List (Nat × String))
    (m : ClaimAppend) (p : K8Part) (tl : HTailF2) (F : Fork) (ys : List Claim) (b : Nat)
    (ho : order[m.run]? = some (b, "K8.equations"))
    (hb : (bs[b]?).bind (fun x => x.claims.lookup "K8.equations") = some claimRun)
    (he : equations (p.F.nClaim + m.base) p.tl p.funs p.F = .ok (tl, F, ys))
    (hc : each (b, "K8.equations") ys { p with tl := tl, F := F } = .ok ()) :
    m.RunFact each bs order p ys { p with tl := tl, F := F } := by
  exact ⟨(b, "K8.equations"), ho, claimRun, hb, by simp [claimRun, he, Except.map], hc⟩

/-- Bypassing claims need no serialization or canonical-word assumption.
The number still counts every claim, including these claims. -/
theorem bypass_fact {S : Type}
    {each : Nat × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (Nat × String)}
    {m : ClaimAppend} {s s' : S} {ys : List Claim}
    (hr : m.RunFact each bs order s ys s') (hk : m.k = ys.length) :
    m.FactB false each bs order s ys s' :=
  ClaimAppend.FactB.ofDec hr hk (by intro h; cases h)

theorem bypass_no_cells (L : ClaimLedger) (m : ClaimAppend) :
    (L.pushB false m).log = L.log ∧ (L.pushB false m).nCl = L.nCl + m.k ∧
      (L.pushB false m).run = L.run + 1 := ⟨rfl, rfl, rfl⟩

/-- ClaimPos version of holds_invR: only three in-chunk cells, no log digest. -/
theorem pos_holds_invR {S : Type} {logged : Nat → Bool} {ys : Nat → List Claim}
    {x : ClaimPos (ZMod Code.pGold)} {L : ClaimLedger} {s : List Claim × S}
    (hx : x.Holds L) (hi : L.InvR logged ys s) :
    (encClaims (loggedUpTo logged ys L.run)).length = x.off.val ∧
      s.1.length = x.nCl.val ∧ L.run = x.run.val := by
  exact ⟨by rw [← hi.2.2.1]; exact hx.1, by rw [← hi.2.2.2]; exact hx.2.1, hx.2.2⟩

theorem bypass_step {S : Type}
    {each : Nat × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (Nat × String)}
    {logged : Nat → Bool} {ys : Nat → List Claim} {L : ClaimLedger}
    {s : List Claim × S} {s' : S} {m : ClaimAppend}
    (hi : L.InvR logged ys s) (ha : L.accepts m) (hb : logged L.run = false)
    (hr : m.RunFact each bs order s.2 (ys L.run) s') (hk : m.k = (ys L.run).length) :
    claimStep each bs order L.run s = some (s.1 ++ ys L.run, s') ∧
      (L.pushB false m).InvR logged ys (s.1 ++ ys L.run, s') := by
  have hf : m.FactB (logged L.run) each bs order s.2 (ys L.run) s' := by
    rw [hb]; exact bypass_fact hr hk
  have h := append_stepR hi ha hf
  rw [hb] at h
  exact ⟨h.2.1, h.2.2.1⟩

/-- Other runs arrive through the in-chunk position channel. Decode the entire
stream, not an untrusted claim count. K8 contributes no pushes to that stream. -/
theorem channel_claims {S : Type} {logged : Nat → Bool} {ys : Nat → List Claim}
    {L : ClaimLedger} {s : List Claim × S} {w : List (ZMod Code.pGold)}
    (hi : L.InvR logged ys s) (hb : w.zipIdx.Perm L.log.zipIdx) :
    decAllClaims w = some (loggedUpTo logged ys L.run) := by
  rw [hi.2.2.1] at hb
  exact claimRead_channel hi.2.1 hb

theorem bypass_completes {S : Type}
    {each : Nat × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (Nat × String)}
    {logged : Nat → Bool} {ys : Nat → List Claim} {L : ClaimLedger}
    {s last : List Claim × S} {s' : S} {m : ClaimAppend}
    (hi : L.InvR logged ys s) (ha : L.accepts m) (hb : logged L.run = false)
    (hr : m.RunFact each bs order s.2 (ys L.run) s') (hk : m.k = (ys L.run).length)
    (hc : (claimSeq each bs order).Completes (L.run + 1) (s.1 ++ ys L.run, s') last) :
    (claimSeq each bs order).Completes L.run s last := by
  apply append_completesR hi ha _ hc
  rw [hb]
  exact bypass_fact hr hk

/-- Mixed claim runs, in upstream's order. Logged runs prove a full decode;
bypassed runs only count their claims. Both prove the actual run and each check. -/
theorem claim_phase {S : Type}
    (each : Nat × String → List Claim → S → Except String Unit)
    (bs : List (Block S Claim)) (order : List (Nat × String))
    (logged : Nat → Bool) (ms : Nat → ClaimAppend) (rec : Nat → S) (ys : Nat → List Claim)
    (ha : ∀ k, k < order.length → (ClaimLedger.afterB logged ms k).accepts (ms k))
    (hr : ∀ k, k < order.length → (ms k).RunFact each bs order (rec k) (ys k) (rec (k+1)))
    (hk : ∀ k, k < order.length → (ms k).k = (ys k).length)
    (hd : ∀ k, k < order.length → logged k = true →
      decClaims (ms k).k (ms k).items = some (ys k, [])) :
    claimsInBy each bs order (rec 0) = .ok (claimsUpTo ys order.length, rec order.length) ∧
      (ClaimLedger.afterB logged ms order.length).InvR logged ys
        (claimsUpTo ys order.length, rec order.length) ∧
      (ClaimLedger.afterB logged ms order.length).run = order.length :=
  claimsInBy_of_appendsR logged ms rec ys ha
    (fun k h => ClaimAppend.FactB.ofDec (hr k h) (hk k h) (hd k h))

/-- An ordinary (non-bypassed) run's canonical items can be checked by decoding.
This is also the interface for a caller that elects to encode a K8 test fixture. -/
theorem decoded_fact {S : Type}
    {each : Nat × String → List Claim → S → Except String Unit}
    {bs : List (Block S Claim)} {order : List (Nat × String)}
    {m : ClaimAppend} {s s' : S} {ys : List Claim}
    (hr : m.RunFact each bs order s ys s')
    (hd : decClaims m.k m.items = some (ys, [])) :
    m.FactB true each bs order s ys s' :=
  (ClaimAppend.Fact.ofDec hr hd).factB true

def layTail (p : K8Part) : K8Part :=
  { p with tl := { p.tl with lsTail := p.F.LS.extract p.tl.slotA p.tl.slotB } }

theorem lsTail_run (p : K8Part) : k8LsTail.2 p = .ok (layTail p) := rfl

theorem lsTail_recipe (p : K8Part) : (layTail p).tl.cfF = p.tl.cfF := rfl

theorem tests_run (nU : Array Nat) (p : K8Part) (G : Fork)
    (h : testsP nU p.tl p.F = .ok G) :
    (k8Tests nU).2 p = .ok { p with F := G } := by simp [k8Tests, h, Except.map]

theorem lsTail_fact (bs : List (Block K8Part Claim)) (order : List (Nat × String))
    (k b : Nat) (p : K8Part) (ho : order[k]? = some (b, "K8.lsTail"))
    (hb : (bs[b]?).bind (fun x => x.after.lookup "K8.lsTail") = some k8LsTail.2) :
    AfterFact bs order k p (layTail p) :=
  ⟨(b, "K8.lsTail"), ho, k8LsTail.2, hb, lsTail_run p⟩

theorem tests_fact (bs : List (Block K8Part Claim)) (order : List (Nat × String))
    (k b : Nat) (nU : Array Nat) (p : K8Part) (G : Fork)
    (ho : order[k]? = some (b, "K8.tests"))
    (hb : (bs[b]?).bind (fun x => x.after.lookup "K8.tests") = some (k8Tests nU).2)
    (ht : testsP nU p.tl p.F = .ok G) :
    AfterFact bs order k p { p with F := G } :=
  ⟨(b, "K8.tests"), ho, (k8Tests nU).2, hb, tests_run nU p G ht⟩

/-- All whole-K8 instances install exactly this claim run and these two
after runs. The first-chain lift uses the actual k8PartP lens. -/
theorem whole_sites (p : VerifiableInference.Desc.First.K8.ParW) :
    ((VerifiableInference.Desc.First.K8.whole p).claims.map Prod.fst) = ["K8.equations"] ∧
    ((VerifiableInference.Desc.First.K8.whole p).after.map Prod.fst) = ["K8.lsTail", "K8.tests"] :=
  ⟨rfl, rfl⟩

theorem atRecord_run {α : Type} (f : K8Part → Except String (α × K8Part))
    (s : VerifiableInference.Desc.First.S) (p q : K8Part) (a : α)
    (hp : k8PartP.get? s = some p) (hf : f p = .ok (a, q)) :
    VerifiableInference.Desc.First.K8.atRecord f s = .ok (a, k8PartP.set s q) := by
  simp [VerifiableInference.Desc.First.K8.atRecord, hp, hf, Except.map]

/-- Gather K8 before adding the preceding digit claims. `suffix` is gathered
by the caller before this function; no reordering of addList is permitted. -/
def gatherAdd (pre post : List Claim) (p : K8Part) : Except String K8Part := do
  let (ys, q) ← claimRun pre.length p
  let G ← K9.addList q.F (pre ++ ys ++ post)
  pure { q with F := G }

/-- Add the bypass claims at their exact positions in the full list. -/
theorem gatherAdd_eq (pre post ys : List Claim) (p : K8Part) (tl : HTailF2)
    (F G : Fork)
    (he : equations (p.F.nClaim + pre.length) p.tl p.funs p.F = .ok (tl, F, ys))
    (ha : K9.addList F (pre ++ ys ++ post) = .ok G) :
    gatherAdd pre post p = .ok { p with tl := tl, F := G } := by
  simp only [gatherAdd, claimRun, he, Except.map, bind, Except.bind, pure, Except.pure]
  rw [ha]

/-- Split addList without moving any claims across one another. -/
theorem addList_append (F : Fork) (xs ys : List Claim) :
    K9.addList F (xs ++ ys) = (K9.addList F xs).bind (fun G => K9.addList G ys) := by
  simp only [K9.addList, List.foldlM_append]
  rfl

/-- No cut occurs in this executable segment. The actual intervening after
runs are a parameter, rather than silently replaced by identity. -/
def finish (nU : Array Nat) (middle : K8Part → Except String K8Part)
    (p : K8Part) : Except String K8Part := do
  let q ← k8LsTail.2 p
  let r ← middle q
  (k8Tests nU).2 r

theorem finish_eq (nU : Array Nat) (middle : K8Part → Except String K8Part)
    (p q : K8Part) (G : Fork) (hm : middle (layTail p) = .ok q)
    (ht : testsP nU q.tl q.F = .ok G) :
    finish nU middle p = .ok { q with F := G } := by
  simp [finish, lsTail_run, hm, k8Tests, ht, Except.map, bind, Except.bind]

/-- The whole local schedule, with no serialization boundary. This is a
semantic executable; its equation, addList and non-column test row proofs
remain explicit inputs to the enclosing chunk. -/
def consume (pre post : List Claim) (nU : Array Nat)
    (middle : K8Part → Except String K8Part) (p : K8Part) : Except String K8Part := do
  let q ← gatherAdd pre post p
  finish nU middle q

theorem consume_eq (pre post ys : List Claim) (nU : Array Nat)
    (middle : K8Part → Except String K8Part) (p q : K8Part) (tl : HTailF2) (F G H : Fork)
    (he : equations (p.F.nClaim + pre.length) p.tl p.funs p.F = .ok (tl, F, ys))
    (ha : K9.addList F (pre ++ ys ++ post) = .ok G)
    (hm : middle (layTail { p with tl := tl, F := G }) = .ok q)
    (ht : testsP nU q.tl q.F = .ok H) :
    consume pre post nU middle p = .ok { q with F := H } := by
  unfold consume
  rw [gatherAdd_eq pre post ys p tl F G he ha]
  dsimp only [bind, Except.bind]
  exact finish_eq nU middle _ q H hm ht

/-- Explicit success decomposition of the real tests (all guards retained). -/
theorem tests_iff (nU : Array Nat) (tl : HTailF2) (F G : Fork) :
    testsP nU tl F = .ok G ↔ selfTestP tl nU F = .ok () ∧
      coefficientsP tl F = .ok G ∧ rkSelfTestP tl G = .ok () := by
  unfold testsP
  cases hs : selfTestP tl nU F with
  | error e => simp [bind, Except.bind]
  | ok u =>
    cases u
    cases hc : coefficientsP tl F with
    | error e => simp [bind, Except.bind]
    | ok H =>
      cases hr : rkSelfTestP tl H with
      | error e => simp [hr, bind, Except.bind]; aesop
      | ok u => cases u; simp [hr, bind, Except.bind,
          pure, Except.pure]; aesop

theorem if_error_ok {α : Type} {p : Prop} [Decidable p]
    {x : Except String α} {e : String} {a : α}
    (h : (if p then x else .error e) = .ok a) : p ∧ x = .ok a := by
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- Success includes the actual tieWeightsHeld test, after coefficientsP.
The preceding and following guards are not erased by the refinement. -/
theorem rkSelfTest_ties (tl : HTailF2) (F : Fork) (h : rkSelfTestP tl F = .ok ()) :
    ∃ nbW W, tl.wants = some (nbW, W) ∧
      (List.range tl.NM).all (tl.tieWeightsHeld F
        (((F.trees.getD tl.ix.ZZ {}).rows.getD (2 * nbW + 1) {}).L)) = true := by
  unfold rkSelfTestP at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  rename_i g hg jo hjo nbW W hw
  refine ⟨nbW, W, hw, ?_⟩
  simp only [bind, Except.bind, pure, Except.pure] at h
  have h1 := (if_error_ok h).2
  have h2 := (if_error_ok h1).2
  have h3 := (if_error_ok h2).2
  have h4 := (if_error_ok h3).2
  have h5 := (if_error_ok h4).2
  have h6 := (if_error_ok h5).1
  simp only [Bool.and_eq_true] at h6
  exact h6.1.2

/-! The second computation: equality requires signed trits. For an invalid
entry 2, foldColumn adds the weight but sumAgain ignores it. -/

def Trit (t : Int) : Prop := t = -1 ∨ t = 0 ∨ t = 1

theorem tritAt_trit (w : UInt64) (j : Nat) : Trit (Fmt.tritAt w j) := by
  unfold Fmt.tritAt Trit
  split
  · split <;> simp
  · simp

theorem matrix_trit (p : K8Consumer.Schedule) (rho : K8Consumer.Cut (ZMod Code.pGold))
    (t : Nat) (ht : t < p.count) : Trit ((K8Consumer.matrix p rho).getD t 0) := by
  rw [K8Consumer.matrix_get p rho t ht]
  exact tritAt_trit _ _

theorem sumAgain_eq (cf : Array Int) (base : Nat) (v : Array E) (n u : Nat) (s : E)
    (ht : ∀ j, j < n → Trit (cf.getD (base + (u + j)) 0)) :
    K8Word.readE (sumAgain cf base v n u s) = K8Word.readE s +
      ∑ j ∈ Finset.range n, (K8Word.signCoeff (cf.getD (base + (u + j)) 0) : Cb.Gl.F) •
        K8Word.readE (v.getD (u + j) zeroE) := by
  induction n generalizing u s with
  | zero => simp [sumAgain]
  | succ n ih =>
    rw [sumAgain, ih (u + 1) _ (fun j hj => by
      simpa only [Nat.add_assoc, Nat.add_comm 1] using ht (j + 1) (by omega)), Finset.sum_range_succ']
    have h0 := ht 0 (by omega)
    simp only [Nat.add_zero] at h0 ⊢
    have he : K8Word.readE (if cf.getD (base + u) 0 == 1 then addE s (v.getD u zeroE)
        else if cf.getD (base + u) 0 == -1 then subE s (v.getD u zeroE) else s) =
        K8Word.readE s + (K8Word.signCoeff (cf.getD (base + u) 0) : Cb.Gl.F) •
          K8Word.readE (v.getD u zeroE) := by
      rcases h0 with h | h | h <;>
        simp [h, K8Word.signCoeff, K8Word.readE, OnBytes.addE_triple, OnBytes.subE_triple,
          OnBytes.Slice.toE_addE, OnBytes.Slice.toE_subE, sub_eq_add_neg]
    rw [he]
    simp only [Nat.add_assoc, Nat.add_comm 1]
    rw [add_assoc, add_comm ((K8Word.signCoeff (cf.getD (base + u) 0) : Cb.Gl.F) •
      K8Word.readE (v.getD u zeroE))]

theorem sumAgain_foldColumn (cf : Array Int) (base n : Nat) (v : Array E)
    (hv : v.size = n) (ht : ∀ j, j < n → Trit (cf.getD (base + j) 0)) :
    K8Word.readE (sumAgain cf base v n 0 zeroE) =
      K8Word.readE (foldColumn cf base n v) := by
  rw [sumAgain_eq cf base v n 0 zeroE (by simpa using ht), K8Word.foldColumn_eq cf base n v hv]
  simp [K8Word.readE, OnBytes.zeroE_triple, OnBytes.Slice.toE_zeroE]

/-- The same authenticated K8 column output serves the after-check. No
call to the hash function is added by this theorem. -/
theorem sumAgain_recipe (p : K8Consumer.Schedule) (rho : K8Consumer.Cut (ZMod Code.pGold))
    (c : Nat) (hc : 128 * (c + 1) ≤ p.count) (v : Array E) (x : Cb.Gl.E)
    (hv : v.size = 128) (hx : ∀ u, u < 128 → K8Word.readE (v.getD u zeroE) = x ^ u) :
    K8Word.readE (sumAgain (K8Consumer.matrix p rho) (c * 128) v 128 0 zeroE) =
      K8Call.tritsValue (K8Consumer.columnWords p rho c).toList x := by
  rw [sumAgain_foldColumn _ _ _ _ hv (fun j hj => matrix_trit p rho _ (by omega))]
  exact K8Consumer.column_fold p rho c hc v x hv hx

/-! The arithmetic row used while writing the dense L cells. One call to
MAdd writes an entry/slot/constant, or a run entry after its shared factor
has been computed once. These rows have no hash or lookup messages. -/

abbrev addCell := E3.MAdd

theorem addCell_words {i : Triple (ZMod Code.pGold)} {o : Ext (ZMod Code.pGold)}
    (h : maddSpec i o) :
    OnBytes.Slice.ofE (toE o) = Fmt.Fld.two.addE (OnBytes.Slice.ofE (toE i.a))
      (Fmt.Fld.two.mulE (OnBytes.Slice.ofE (toE i.s)) (OnBytes.Slice.ofE (toE i.x))) :=
  E3.madd_words h

/-- One symbol-column check, using the already computed gamma. -/
structure Column (F : Type) where
  gam : Ext F
  gamX : Ext F
  gamV : Ext F
  minusKa : Ext F
  rowL : Ext F
deriving ProvableStruct

def columnMain (i : Var Column (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) := do
  let expected ← E3.Mul ⟨i.minusKa, i.gam⟩
  i.gamX.c0 === i.gam.c0
  i.gamX.c1 === i.gam.c1
  i.gamX.c2 === i.gam.c2
  i.gamV.c0 === i.gam.c0
  i.gamV.c1 === i.gam.c1
  i.gamV.c2 === i.gam.c2
  i.rowL.c0 === expected.c0
  i.rowL.c1 === expected.c1
  i.rowL.c2 === expected.c2
  return expected

instance columnElaborated : ElaboratedCircuit (ZMod Code.pGold) Column Ext columnMain := by
  elaborate_circuit

def ColumnOK (i : Column (ZMod Code.pGold)) : Prop :=
  toE i.gamX = toE i.gam ∧ toE i.gamV = toE i.gam ∧
    toE i.rowL = toE i.minusKa * toE i.gam

theorem column_soundness : GeneralFormalCircuit.Soundness (ZMod Code.pGold) columnMain
    (fun _ _ => True) (fun i o _ => ColumnOK i ∧ toE o = toE i.rowL) := by
  circuit_proof_start [columnMain, E3.Mul]
  obtain ⟨hm, hx0, hx1, hx2, hv0, hv1, hv2, hl0, hl1, hl2⟩ := h_holds
  have hl : toE ⟨input_rowL_c0, input_rowL_c1, input_rowL_c2⟩ =
      toE ⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ :=
    Code.Cubic.ext hl0 hl1 hl2
  exact ⟨⟨Code.Cubic.ext hx0 hx1 hx2, Code.Cubic.ext hv0 hv1 hv2, hl.trans hm⟩, hl.symm⟩

theorem column_completeness : GeneralFormalCircuit.Completeness (ZMod Code.pGold) columnMain
    (fun i _ _ => ColumnOK i) (fun _ _ _ => True) := by
  circuit_proof_start [columnMain, E3.Mul]
  obtain ⟨hx, hv, hl⟩ := h_assumptions
  have hm := h_env
  have he := hl.trans hm.symm
  exact ⟨congrArg Code.Cubic.c0 hx, congrArg Code.Cubic.c1 hx, congrArg Code.Cubic.c2 hx,
    congrArg Code.Cubic.c0 hv, congrArg Code.Cubic.c1 hv, congrArg Code.Cubic.c2 hv,
    congrArg Code.Cubic.c0 he, congrArg Code.Cubic.c1 he, congrArg Code.Cubic.c2 he⟩

def columnCircuit : GeneralFormalCircuit (ZMod Code.pGold) Column Ext where
  main := columnMain
  Spec i o _ := ColumnOK i ∧ toE o = toE i.rowL
  ProverAssumptions i _ _ := ColumnOK i
  soundness := column_soundness
  completeness := column_completeness

theorem canonE_ok (x : E) (h : FlashVerify.Log.canonE x) : okE x = true := by
  simpa [okE, okF, pW, UInt64.lt_iff_toNat_lt, FlashVerify.Log.canonE, Code.pGold_eq,
    and_assoc] using h

theorem sumAgain_canon (cf : Array Int) (base : Nat) (v : Array E) (n u : Nat) (s : E)
    (hs : FlashVerify.Log.canonE s) : FlashVerify.Log.canonE (sumAgain cf base v n u s) := by
  induction n generalizing u s with
  | zero => exact hs
  | succ n ih =>
    unfold sumAgain
    apply ih
    split
    · exact canonE_addE _ _
    · split
      · exact canonE_subE _ _
      · exact hs

/-- Circuit equalities imply the actual word comparisons of tieWeightsHeld.
Canonical words are essential: equality modulo p alone is insufficient. -/
theorem column_words (i : Column (ZMod Code.pGold)) (gx gv row minus gam : E)
    (h : ColumnOK i) (hx : K8Word.readE gx = toE i.gamX)
    (hv : K8Word.readE gv = toE i.gamV) (hl : K8Word.readE row = toE i.rowL)
    (hm : K8Word.readE minus = toE i.minusKa) (hg : K8Word.readE gam = toE i.gam)
    (cx : FlashVerify.Log.canonE gx) (cv : FlashVerify.Log.canonE gv)
    (cl : FlashVerify.Log.canonE row) (cg : FlashVerify.Log.canonE gam) :
    (gx == gam && gv == gam && row == mulE minus gam) = true := by
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply (OnBytes.Slice.beq_iff_readE gx gam (canonE_ok _ cx) (canonE_ok _ cg)).2
    exact hx.trans (h.1.trans hg.symm)
  · apply (OnBytes.Slice.beq_iff_readE gv gam (canonE_ok _ cv) (canonE_ok _ cg)).2
    exact hv.trans (h.2.1.trans hg.symm)
  · apply (OnBytes.Slice.beq_iff_readE row (mulE minus gam) (canonE_ok _ cl)
      (canonE_ok _ (canonE_mulE _ _))).2
    change K8Word.readE row = _
    rw [hl, h.2.2, ← hm, ← hg]
    exact (OnBytes.Slice.readE_mul minus gam).symm

theorem allFrom_iff (f : Nat → Bool) (n a : Nat) :
    allFrom f n a = true ↔ ∀ j, j < n → f (a + j) = true := by
  induction n generalizing a with
  | zero => simp [allFrom]
  | succ n ih =>
    rw [allFrom, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j => simpa only [Nat.add_assoc, Nat.add_comm 1] using hs j (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun j hj => by
        simpa only [Nat.add_assoc, Nat.add_comm 1] using h (j+1) (by omega)⟩

/-- The non-column conditions of tieWeightsHeld. These still have to be
checked; sharing the gamma computation does not discharge them. -/
def TieOther (tl : HTailF2) (F : Fork) (L5 : Array E) (mu : Nat) : Bool :=
  let s := tl.shp.getD mu {}
  let row := (F.trees.getD (tl.gtTree.getD mu 0) {}).rows.getD 0 {}
  let ka := powE F.theta (F.planClaimsF + tl.firstAgain mu)
  let hi := powersAgain F.theta (pow2Again tl.tau) s.mS
  let c0 := tl.off.getD mu 0
  let c1 := tl.mz + c0
  (tl.loX.getD mu #[]).getD 0 zeroE == oneE &&
    (allBelow s.R fun R => row.coef.getD R zeroE == hi.getD R zeroE &&
      !isZeroE (row.coef.getD R zeroE)) &&
    neighboursDiffer (row.coef.toList.mergeSort leE) && decide (s.m ≤ 3 * s.mS) &&
    (allBelow s.mS fun R =>
      let x := mulE ka (hi.getD R zeroE)
      let xB := scaleE (fOfNat radb) x
      let xBB := scaleE (fOfNat radb) xB
      allFrom (fun i =>
        let v := if i % 3 == 0 then x else if i % 3 == 1 then xB else xBB
        !isZeroE v && L5.getD (c0+i) zeroE == v &&
          L5.getD (c1+i) zeroE == scaleNat v (2^t2D0)) (min 3 (s.m-3*R)) (3*R))

def again (tl : HTailF2) (F : Fork) (mu c : Nat) : E :=
  let before := (List.range mu).foldl (fun n nu => n + (tl.mats.getD nu {}).k) 0
  sumAgain tl.cfF ((before+c)*tl.tau)
    ((Array.range tl.tau).map fun u => powE F.theta u) tl.tau 0 zeroE

/-- The offset used by the after-test is recomputed from all preceding
matrix widths; its agreement with cfFirst is an explicit shape obligation. -/
theorem again_recipe (p : K8Consumer.Schedule) (rho : K8Consumer.Cut (ZMod Code.pGold))
    (tl : HTailF2) (F : Fork) (mu c : Nat)
    (hr : K8Consumer.recipeRel p rho tl.cfF) (ht : tl.tau = 128)
    (hc : 128 * (((List.range mu).foldl (fun n nu => n + (tl.mats.getD nu {}).k) 0) + c + 1)
      ≤ p.count) :
    K8Word.readE (again tl F mu c) = K8Call.tritsValue
      (K8Consumer.columnWords p rho
        (((List.range mu).foldl (fun n nu => n + (tl.mats.getD nu {}).k) 0) + c)).toList
      (K8Word.readE F.theta) := by
  unfold again
  rw [hr, ht]
  apply sumAgain_recipe _ _ _ hc
  · simp
  · intro u hu
    simpa [Array.getD, hu] using OnBytes.Slice.readE_pow F.theta u

/-- Connect the second computation directly to the authenticated consumer
output, including its nonzero check. The matrix prefix, query block offset,
and theta all stay explicit; a caller cannot substitute a different draw. -/
theorem consumer_again (p : K8Consumer.Schedule) (rho : K8Consumer.Cut (ZMod Code.pGold))
    (theta : Ext (ZMod Code.pGold)) (tl : HTailF2) (F : Fork) (mu c : Nat)
    (hr : K8Consumer.recipeRel p rho tl.cfF) (ht : tl.tau = 128)
    (hx : K8Word.readE F.theta = toE theta)
    (hc : 128 * (((List.range mu).foldl (fun n nu => n + (tl.mats.getD nu {}).k) 0) + c + 1)
      ≤ p.count) (hn : p.nonce < 2^64) (o : K8Call.Output (ZMod Code.pGold))
    (hs : let b := Fmt.firstBlock p.work +
        (((List.range mu).foldl (fun n nu => n + (tl.mats.getD nu {}).k) 0) + c)
      K8Consumer.Spec p.lab (p.round + 1) p.work (b / 2)
        (K8Consumer.used p (b / 2) 0) (K8Consumer.used p (b / 2) 1)
        (K8Consumer.callInput p rho theta) o) :
    let b := Fmt.firstBlock p.work +
      (((List.range mu).foldl (fun n nu => n + (tl.mats.getD nu {}).k) 0) + c)
    K8Word.readE (again tl F mu c) = toE (K8Consumer.select o b) ∧
      K8Word.readE (again tl F mu c) ≠ 0 := by
  dsimp only at hs ⊢
  have he := K8Consumer.call_column p rho theta
    (((List.range mu).foldl (fun n nu => n + (tl.mats.getD nu {}).k) 0) + c) o hn hs.1
  have hz := K8Consumer.spec_nonzero p rho theta
    (((List.range mu).foldl (fun n nu => n + (tl.mats.getD nu {}).k) 0) + c) hc o hs
  have ha := again_recipe p rho tl F mu c hr ht hc
  rw [hx, ← he] at ha
  exact ⟨ha, fun h => hz (ha.symm.trans h)⟩

/-- Complete tie check from its non-column conditions and the per-column
circuit word comparisons. Includes the recomputed offset, not cfFirst alone. -/
theorem tieWeightsHeld_of_columns (tl : HTailF2) (F : Fork) (L5 : Array E) (mu : Nat)
    (ho : TieOther tl F L5 mu = true)
    (hc : ∀ c, c < (tl.shp.getD mu {}).k →
      ((tl.gamX.getD mu #[]).getD c zeroE == again tl F mu c &&
        (tl.gamV.getD mu #[]).getD c zeroE == again tl F mu c &&
        (((F.trees.getD (tl.gtTree.getD mu 0) {}).rows.getD 0 {}).L.getD c zeroE) ==
          mulE (subE zeroE (powE F.theta (F.planClaimsF + tl.firstAgain mu)))
            (again tl F mu c)) = true) : tl.tieWeightsHeld F L5 mu = true := by
  change (TieOther tl F L5 mu && allBelow (tl.shp.getD mu {}).k _) = true
  rw [Bool.and_eq_true]
  refine ⟨ho, ?_⟩
  rw [allBelow, allFrom_iff]
  simpa only [Nat.zero_add] using hc

/-- Exact arithmetic-kernel counts for an already generated claim list.
These exclude weight exponentiation, address routing, and other K8 tests. -/
def claimUpdates (c : Claim) : Nat :=
  1 + c.form.ents.size + c.form.slots.size + (c.runs.toList.map (·.n)).sum

def addKernelCells (xs : List Claim) : Nat :=
  3 * (xs.map fun c => claimUpdates c + c.runs.size).sum

theorem column_size : ProvableType.size Column = 15 ∧
    columnCircuit.localLength (varFromOffset Column 0) = 3 :=
  ⟨rfl, rfl⟩

/-! The K9-2 splice contract. `doorBase` is the existing in-chunk counter,
not a new cut cell and not Fork.nClaim (claims have not been added yet). -/

def doorBase (x : ClaimPos (ZMod Code.pGold)) : Nat := x.nCl.val

/-- Batch's exact indexed interface. The generated list is identified by
determinism, rather than assumed equal to `ys j`. The same cell supplies the
equations' front and the message base. No restriction on a suffix is imposed. -/
theorem k8_factB_part
    (each : Nat × String → List Claim → K8Part → Except String Unit)
    (bs : List (Block K8Part Claim)) (order : List (Nat × String))
    (ms : Nat → ClaimAppend) (rec : Nat → K8Part) (ys : Nat → List Claim)
    (j i : Nat) (x : ClaimPos (ZMod Code.pGold)) (L : ClaimLedger)
    (tl : HTailF2) (F : Fork) (k8 : List Claim)
    (hx : x.Holds L) (ha : L.accepts (ms j)) (hj : L.run = j)
    (ho : order[j]? = some (i, "K8.equations"))
    (hb : (bs[i]?).bind (fun z => z.claims.lookup "K8.equations") = some claimRun)
    (hr : (ms j).RunFact each bs order (rec j) (ys j) (rec (j+1)))
    (hk : (ms j).k = k8.length)
    (he : equations ((rec j).F.nClaim + doorBase x) (rec j).tl (rec j).funs
      (rec j).F = .ok (tl, F, k8)) :
    (ms j).FactB false each bs order (rec j) (ys j) (rec (j+1)) ∧
      ys j = k8 ∧ (ms j).base = doorBase x := by
  have hbase : (ms j).base = doorBase x := ha.2.trans hx.2.1
  have hrun : (ms j).run = j := ha.1.trans hj
  have hfact := hr
  obtain ⟨o, ho', run, hb', he', _⟩ := hr
  rw [hrun, ho] at ho'
  have heq : (i, "K8.equations") = o := Option.some.inj ho'
  subst o
  have heq : run = claimRun := Option.some.inj (hb'.symm.trans hb)
  subst run
  rw [hbase] at he'
  have hg : claimRun (doorBase x) (rec j) =
      .ok (k8, { rec j with tl := tl, F := F }) := by
    simp [claimRun, he, Except.map]
  have hy : ys j = k8 := congrArg Prod.fst (Except.ok.inj (he'.symm.trans hg))
  exact ⟨bypass_fact hfact (hk.trans (congrArg List.length hy).symm), hy, hbase⟩

def claimRunAtS (front : Nat) : VerifiableInference.Desc.First.S →
    Except String (List Claim × VerifiableInference.Desc.First.S) :=
  VerifiableInference.Desc.First.K8.atRecord (claimRun front)

theorem whole_claim_lookup (p : VerifiableInference.Desc.First.K8.ParW) :
    (VerifiableInference.Desc.First.K8.whole p).claims.lookup "K8.equations" =
      some claimRunAtS := rfl

/-- Construct the whole-record RunFact from the generated equations and
the caller's actual each-check; no pre-existing RunFact is needed here. -/
theorem runFactAtS
    (each : Nat × String → List Claim → VerifiableInference.Desc.First.S → Except String Unit)
    (bs : List (Block VerifiableInference.Desc.First.S Claim)) (order : List (Nat × String))
    (m : ClaimAppend) (s : VerifiableInference.Desc.First.S) (p : K8Part)
    (i : Nat) (tl : HTailF2) (F : Fork) (k8 : List Claim)
    (ho : order[m.run]? = some (i, "K8.equations"))
    (hb : (bs[i]?).bind (fun z => z.claims.lookup "K8.equations") = some claimRunAtS)
    (hp : k8PartP.get? s = some p)
    (he : equations (p.F.nClaim + m.base) p.tl p.funs p.F = .ok (tl, F, k8))
    (hc : each (i, "K8.equations") k8 (k8PartP.set s { p with tl := tl, F := F }) = .ok ()) :
    m.RunFact each bs order s k8 (k8PartP.set s { p with tl := tl, F := F }) := by
  refine ⟨(i, "K8.equations"), ho, claimRunAtS, hb, ?_, hc⟩
  apply atRecord_run _ _ p _ k8 hp
  simp [claimRun, he, Except.map]

/-- The export for Batch's actual whole-record claim phase. `k8` is the
equations' output, evaluated with the *same* door counter used in addList.
The lens, actual named run, order, and each-check are not omitted. -/
theorem k8_factB
    (each : Nat × String → List Claim → VerifiableInference.Desc.First.S → Except String Unit)
    (bs : List (Block VerifiableInference.Desc.First.S Claim)) (order : List (Nat × String))
    (ms : Nat → ClaimAppend) (rec : Nat → VerifiableInference.Desc.First.S)
    (ys : Nat → List Claim) (j i : Nat)
    (x : ClaimPos (ZMod Code.pGold)) (L : ClaimLedger)
    (p : K8Part) (tl : HTailF2) (F : Fork) (k8 : List Claim)
    (hx : x.Holds L) (ha : L.accepts (ms j)) (hj : L.run = j)
    (ho : order[j]? = some (i, "K8.equations"))
    (hb : (bs[i]?).bind (fun z => z.claims.lookup "K8.equations") = some claimRunAtS)
    (hr : (ms j).RunFact each bs order (rec j) (ys j) (rec (j+1)))
    (hk : (ms j).k = k8.length) (hp : k8PartP.get? (rec j) = some p)
    (he : equations (p.F.nClaim + doorBase x) p.tl p.funs p.F = .ok (tl, F, k8)) :
    (ms j).FactB false each bs order (rec j) (ys j) (rec (j+1)) ∧
      ys j = k8 ∧ (ms j).base = doorBase x := by
  have hbase : (ms j).base = doorBase x := ha.2.trans hx.2.1
  have hrun : (ms j).run = j := ha.1.trans hj
  have hfact := hr
  obtain ⟨o, ho', run, hb', he', _⟩ := hr
  rw [hrun, ho] at ho'
  have heq : (i, "K8.equations") = o := Option.some.inj ho'
  subst o
  have heq : run = claimRunAtS := Option.some.inj (hb'.symm.trans hb)
  subst run
  rw [hbase] at he'
  have hg : claimRunAtS (doorBase x) (rec j) =
      .ok (k8, k8PartP.set (rec j) { p with tl := tl, F := F }) := by
    apply atRecord_run _ _ p _ k8 hp
    simp [claimRun, he, Except.map]
  have hy : ys j = k8 := congrArg Prod.fst (Except.ok.inj (he'.symm.trans hg))
  exact ⟨bypass_fact hfact (hk.trans (congrArg List.length hy).symm), hy, hbase⟩

/-- The base is also the length of the preceding gathered list, including
any earlier bypassed claims. `off` counts serialized cells and is not this base. -/
theorem doorBase_prefix {S : Type} {logged : Nat → Bool} {ys : Nat → List Claim}
    {x : ClaimPos (ZMod Code.pGold)} {L : ClaimLedger} {s : List Claim × S}
    (hx : x.Holds L) (hi : L.InvR logged ys s) : doorBase x = s.1.length :=
  hx.2.1.symm.trans hi.2.2.2

theorem k8_logged_false (order : List (Nat × String)) (j i : Nat)
    (h : order[j]? = some (i, "K8.equations")) :
    decide (order[j]? ≠ some (i, "K8.equations")) = false := by simp [h]

/-! Guard interfaces: exact predicates on upstream data. These are semantic
refinements, not claims that arbitrary arrays have already been routed into
circuit rows. In particular every guard in both self tests is retained. -/

theorem guard_next_iff {α : Type} (p : Prop) [Decidable p] (e : String)
    (x : Except String α) (a : α) :
    (if p then x else .error e) = .ok a ↔
      p ∧ x = .ok a := by
  by_cases hp : p
  · simp [hp]
  · simp only [hp, false_and, iff_false]
    intro h; cases h

theorem guard_last_iff (p : Prop) [Decidable p] (e : String) :
    (if p then pure PUnit.unit else throw e : Except String PUnit) = .ok () ↔ p := by
  by_cases hp : p
  · simp [hp, pure, Except.pure]
  · simp only [hp, iff_false]
    intro h; cases h

def SelfOK (tl : HTailF2) (nU : Array Nat) (F : Fork) : Prop :=
  nU = tl.nUF ∧
  (selfUnits tl nU F && selfDigits tl F && selfLinked tl F && selfPlanes tl F &&
    selfSymbols tl F) = true ∧
  tl.lsTail.size = tl.slotB - tl.slotA ∧ selfSlots tl F = true

theorem selfTest_ok_iff (tl : HTailF2) (nU : Array Nat) (F : Fork) :
    selfTestP tl nU F = .ok () ↔ SelfOK tl nU F := by
  unfold selfTestP SelfOK
  simp only [bind, Except.bind, pure, Except.pure, beq_iff_eq]
  simp only [guard_next_iff]
  simp

def RkOK (tl : HTailF2) (F : Fork) : Prop :=
  ∃ g jo nbW W, tl.heard = some g ∧ tl.joinObj9 = some jo ∧ tl.wants = some (nbW, W) ∧
    ((F.trees.getD tl.ix.ZZ {}).rows.size == 2 * nbW + 2 &&
      tl.forestHeld g && [0, 1].all (tl.callHeld g nbW)) = true ∧
    tl.piecesTile F W = true ∧ tl.pointsHeld g = true ∧
    W.all (tl.pieceWeightsHeld F g (t2fKappaByText F.theta jo)) = true ∧
    (let T := F.trees.getD tl.ix.ZZ {}
     (T.rows.getD (2 * nbW) {}).coef.size == tl.tau &&
      (T.rows.getD (2 * nbW + 1) {}).coef.size == tl.tau &&
      (T.rows.getD (2 * nbW + 1) {}).L.size == 2 * tl.mz &&
      tl.gamX.size == tl.NM && tl.gamV.size == tl.NM &&
      (List.range tl.NM).all (tl.tieShapeHeld F) &&
      tl.shp.foldl (fun n s => n + s.m) 0 == tl.mz && tl.planesShapeHeld F g) = true ∧
    (let T := F.trees.getD tl.ix.ZZ {}
     let c4 := (T.rows.getD (2 * nbW) {}).coef
     let c5 := (T.rows.getD (2 * nbW + 1) {}).coef
     let L5 := (T.rows.getD (2 * nbW + 1) {}).L
     ((List.range tl.tau).all fun u => c4.getD u zeroE == powE F.theta u &&
       c5.getD u zeroE == c4.getD u zeroE) &&
       (List.range tl.NM).all (tl.tieWeightsHeld F L5) && tl.planesWeightsHeld F g jo) = true ∧
    tl.readShapeHeld ((F.trees.getD tl.ix.ZZ {}).rows.getD (2 * nbW) {}).L = true ∧
    tl.readWeightsHeld F ((F.trees.getD tl.ix.ZZ {}).rows.getD (2 * nbW) {}).L = true

theorem rkSelfTest_ok_iff (tl : HTailF2) (F : Fork) :
    rkSelfTestP tl F = .ok () ↔ RkOK tl F := by
  unfold rkSelfTestP RkOK
  cases hg : tl.heard
  · simp
  cases hj : tl.joinObj9
  · simp
  cases hw : tl.wants
  · simp
  rename_i g jo pair
  obtain ⟨nbW, W⟩ := pair
  simp only [bind, Except.bind, pure, Except.pure]
  simp only [guard_next_iff]
  simp

theorem coefficients_ok_iff (tl : HTailF2) (F G : Fork) :
    coefficientsP tl F = .ok G ↔ ∃ g, tl.heard = some g ∧ G = coefBody tl g F := by
  cases h : tl.heard <;> simp [coefficientsP, h, eq_comm]

theorem tests_guards_iff (tl : HTailF2) (nU : Array Nat) (F G : Fork) :
    testsP nU tl F = .ok G ↔ SelfOK tl nU F ∧
      (∃ g, tl.heard = some g ∧ G = coefBody tl g F) ∧ RkOK tl G := by
  rw [tests_iff, selfTest_ok_iff, coefficients_ok_iff, rkSelfTest_ok_iff]

/-- The emitted tie, with the exact run order and deferred exponent. -/
def tieClaim (tl : HTailF2) (mu : Nat) (wl wr : Array E) (c0 c1 : Nat) : Claim :=
  let s := tl.shp.getD mu {}
  { eqFirst := some (tl.eqFirst.getD mu 0)
    form := lessBeta (mulE oneE (mulE (sumE tl.vp) (sumE wl)))
    runs := #[{ tree := tl.ix.ZZ, row := tl.zzRowTies, first := c0, coef := oneE,
                w := wl, n := s.m },
              { tree := tl.ix.ZZ, row := tl.zzRowTies, first := c1, coef := highDigit oneE,
                w := wl, n := s.m },
              { tree := tl.gtTree.getD mu 0, row := 0, first := 0,
                coef := subE zeroE oneE, w := wr, n := s.J * s.k }] }

/-- No equation-success premise: all four fallible reads are explicit. -/
theorem eqTie_of_guards (tl : HTailF2) (mu front : Nat) (F : Fork) (cs : Array Claim)
    (wl wr : Array E) (c0 c1 : Nat)
    (hl : tieLeft (tl.shp.getD mu {}) (tl.rowX.getD mu #[]) (tl.loX.getD mu #[]) = some wl)
    (hr : tieRight (tl.shp.getD mu {}) (tl.loX.getD mu #[]) (tl.gamX.getD mu #[]) = some wr)
    (h0 : tl.zzCol mu 0 0 = some c0) (h1 : tl.zzCol mu 1 0 = some c1) :
    eqTie tl mu front (F, cs) = .ok ((), F, cs.push (tieClaim tl mu wl wr c0 c1)) := by
  simp only [eqTie, tieClaim, EqM.get, EqM.liftF, ForkM.get, EqM.emit,
    hl, hr, h0, h1, bind, pure, ReaderT.bind, StateT.bind, StateT.pure,
    Except.bind, Except.pure]

def readClaim (tl : HTailF2) (fn : HFun) (laid : Nat) (sums : E)
    (ents : Array Ent) (c0 c1 : Nat) : Claim :=
  { eqFirst := some (tl.eqFirst.getD tl.NM 0 + laid * tl.stepF)
    form := { lessBeta (mulE oneE sums) with ents := ents }
    runs := #[{ tree := tl.ix.ZZ, row := tl.zzRowReads, first := c0, coef := oneE,
                w := fn.phi, n := fn.len },
              { tree := tl.ix.ZZ, row := tl.zzRowReads, first := c1, coef := highDigit oneE,
                w := fn.phi, n := fn.len }] }

/-- Read equation, including row range and every nonzero column. `hnz` is
provided by K8Consumer/K8Col; `readEnts` still has to resolve its addresses. -/
theorem eqRead_of_guards (tl : HTailF2) (fn : HFun) (sg laid front : Nat)
    (sums : E) (F : Fork) (cs : Array Claim) (tU cols c0 c1 : Nat)
    (ents : Array Ent) (flag : Bool)
    (hu : tl.ix.U.getD fn.tree none = some tU)
    (hcols : (((F.trees[tU]?).map (·.K)).getD 0) = cols)
    (hrow : (cols != 0 && ((tl.tabAt fn ((tl.mats.getD fn.mat {}).k - 1) sg).all
      fun last => decide (last / cols < 2^32))) = true)
    (hents : tl.readEnts fn sg tU cols (subE zeroE oneE) (tl.gamV.getD fn.mat #[])
      (tl.mats.getD fn.mat {}).k 0 (Array.emptyWithCapacity (tl.mats.getD fn.mat {}).k) true =
        some (ents, flag))
    (hnz : ∀ j, j < (tl.mats.getD fn.mat {}).k →
      K8Word.readE ((tl.gamV.getD fn.mat #[]).getD j zeroE) ≠ 0)
    (h0 : tl.zzCol fn.mat 0 (sg * fn.len) = some c0)
    (h1 : tl.zzCol fn.mat 1 (sg * fn.len) = some c1) :
    eqRead tl fn sg laid sums front (F, cs) =
      .ok ((), F, cs.push (readClaim tl fn laid sums ents c0 c1)) := by
  have hf : flag = true := K8Col.readEnts_noneIsZero tl fn sg tU cols _ _ _ 0 _ ents flag
    hents (by simpa using hnz)
  subst flag
  simp only [eqRead, readClaim, EqM.get, EqM.ask, EqM.mustAs, EqM.testAs, EqM.liftF,
    ForkM.get, ForkM.ask, ForkM.mustAs, ForkM.testAs, EqM.emit,
    hu, hcols, hrow, hents, h0, h1, bind, pure, ReaderT.bind,
    StateT.bind, StateT.pure, Except.bind, Except.pure, ↓reduceIte]

/-- The five outer equation guards. The named upstream remainder contains
keys, counts, column weights, tie/read loops and their final coverage checks;
its success is still an explicit obligation, not delegated to BatchRows. -/
theorem equations_of_head (front : Nat) (tl out : HTailF2) (funs : Array HFun)
    (F G : Fork) (g : Forest.Heard) (cs : Array Claim)
    (hclosed : tl.funClosed = true) (hsize : funs.size = tl.funs.size)
    (hheld : tl.funsHeld funs = true)
    (hslots : (F.LS.extract tl.slotA tl.slotB).all isZeroE = true)
    (hg : tl.heard = some g) (hrows : g.rows.size = lookRows tl)
    (hrest : Law.eqRest tl funs front (F, #[]) = .ok (out, G, cs)) :
    equations front tl funs F = .ok (out, G, cs.toList) := by
  simp only [equations, Law.eqAll_split, EqM.mustAs, EqM.testAs, EqM.ask, EqM.get,
    EqM.liftF, ForkM.mustAs, ForkM.testAs, ForkM.ask, ForkM.get,
    hclosed, hsize, hheld, hslots, hg, hrows, beq_self_eq_true, Bool.and_self,
    bind, pure, ReaderT.bind, StateT.bind, StateT.pure, Except.bind, Except.pure,
    ↓reduceIte, hrest, Except.map]

/-- **A SPEC-LAYER interface, not an obligation.** A relation sound and complete for
`K9.addList`.

**CORRECTED 15 Nov (Lookup, ruling 87).** This docstring used to read *"the one external Batch
obligation … Batch must instantiate it from its row gadgets, including powers, addresses, guards
and state effects"*. **That overstated what the three fields require.** They are satisfied by the
identity instance
```
Adds := fun F cs G => K9.addList F cs = .ok G,  sound := fun h => h,  complete := fun h => h
```
— no row gadgets, no `K9AddRows`. **So the structure carries NO gadget content**, and an instance of
it rules nothing out: it says only that some relation is extensionally `addList`. A consumer here
uses `sound` alone (`addList_at_base`), so a trivial instance makes every K8 door theorem typecheck
and prove nothing new.

**The real obligation is at the CIRCUIT layer and is Batch's, recorded as its own register row:**
*"K9-C has no chunk exit: no theorem concludes `addList F cs = .ok G` from K9-C acceptance at the
door cut."* That is what must supply `hp`/`hk`/`hs` to the door theorems below. **Discharging
`BatchRows` does not discharge it**, and the two must not be conflated — the structure is kept
spec-layer deliberately, since tightening it would mix layers in a shared file.

There are no K8-equation or K8-test assumptions hidden in this structure. -/
structure BatchRows where
  Adds : Fork → List Claim → Fork → Prop
  sound : ∀ {F cs G}, Adds F cs G → K9.addList F cs = .ok G
  complete : ∀ {F cs G}, K9.addList F cs = .ok G → Adds F cs G

/-- Add prefix, K8, suffix, using the base cell for the actual split. This
also covers attention's empty suffix (`logged.drop (doorBase x) = []`). -/
theorem addList_at_base (B : BatchRows) (x : ClaimPos (ZMod Code.pGold))
    (logged k8 : List Claim) (F P Q G : Fork)
    (hp : B.Adds F (logged.take (doorBase x)) P)
    (hk : B.Adds P k8 Q) (hs : B.Adds Q (logged.drop (doorBase x)) G) :
    K9.addList F (logged.take (doorBase x) ++ k8 ++ logged.drop (doorBase x)) = .ok G := by
  rw [addList_append, addList_append, B.sound hp]
  change (K9.addList P k8).bind (fun H => K9.addList H (logged.drop (doorBase x))) = _
  rw [B.sound hk]
  exact B.sound hs

theorem addList_at_base_iff (B : BatchRows) (x : ClaimPos (ZMod Code.pGold))
    (logged k8 : List Claim) (F G : Fork) :
    K9.addList F (logged.take (doorBase x) ++ k8 ++ logged.drop (doorBase x)) = .ok G ↔
      ∃ P Q, B.Adds F (logged.take (doorBase x)) P ∧ B.Adds P k8 Q ∧
        B.Adds Q (logged.drop (doorBase x)) G := by
  constructor
  · intro h
    rw [addList_append, addList_append] at h
    cases hp : K9.addList F (logged.take (doorBase x)) with
    | error e => simp [hp, Except.bind] at h
    | ok P =>
      cases hk : K9.addList P k8 with
      | error e => simp [hp, hk, Except.bind] at h
      | ok Q =>
        have hs : K9.addList Q (logged.drop (doorBase x)) = .ok G := by
          simpa only [hp, hk, Except.bind] using h
        exact ⟨P, Q, B.complete hp, B.complete hk, B.complete hs⟩
  · rintro ⟨P, Q, hp, hk, hs⟩
    exact addList_at_base B x logged k8 F P Q G hp hk hs

/-- Same-pass composition with all three Batch row segments explicit, and
the self-test guards stated as data predicates instead of a testsP-success
premise. No permutation or global splice theorem is asserted here. -/
theorem consume_of_rows (B : BatchRows) (x : ClaimPos (ZMod Code.pGold))
    (logged k8 : List Claim) (nU : Array Nat) (middle : K8Part → Except String K8Part)
    (p q : K8Part) (tl : HTailF2) (F P Q G H : Fork)
    (hb : doorBase x ≤ logged.length)
    (he : equations (p.F.nClaim + doorBase x) p.tl p.funs p.F = .ok (tl, F, k8))
    (hp : B.Adds F (logged.take (doorBase x)) P) (hk : B.Adds P k8 Q)
    (hs : B.Adds Q (logged.drop (doorBase x)) G)
    (hm : middle (layTail { p with tl := tl, F := G }) = .ok q)
    (hself : SelfOK q.tl nU q.F)
    (hcoef : ∃ g, q.tl.heard = some g ∧ H = coefBody q.tl g q.F)
    (hrk : RkOK q.tl H) :
    consume (logged.take (doorBase x)) (logged.drop (doorBase x)) nU middle p =
      .ok { q with F := H } := by
  apply consume_eq _ _ k8 _ _ _ _ tl F G H
  · simpa only [List.length_take, Nat.min_eq_left hb] using he
  · exact addList_at_base B x logged k8 F P Q G hp hk hs
  · exact hm
  · exact (tests_guards_iff _ _ _ _).2 ⟨hself, hcoef, hrk⟩

/-! Two remaining scalar guard kernels. The enclosing table must bind
their inputs to the power/weight arrays; these rows do not authenticate
array addresses or implement sorting. -/

def nonzeroEqMain (i : Var Pair (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) := do
  let inv ← K8Col.circuit i.a
  i.a.c0 === i.b.c0
  i.a.c1 === i.b.c1
  i.a.c2 === i.b.c2
  return inv

instance nonzeroEqElaborated :
    ElaboratedCircuit (ZMod Code.pGold) Pair Ext nonzeroEqMain := by elaborate_circuit

def NonzeroEq (i : Pair (ZMod Code.pGold)) : Prop := toE i.a = toE i.b ∧ toE i.a ≠ 0

theorem nonzeroEq_soundness : GeneralFormalCircuit.Soundness (ZMod Code.pGold)
    nonzeroEqMain (fun _ _ => True) (fun i _ _ => NonzeroEq i) := by
  circuit_proof_start [nonzeroEqMain, K8Col.circuit]
  obtain ⟨hi, h0, h1, h2⟩ := h_holds
  exact ⟨Code.Cubic.ext h0 h1 h2, hi.1⟩

theorem nonzeroEq_completeness : GeneralFormalCircuit.Completeness (ZMod Code.pGold)
    nonzeroEqMain (fun i _ _ => NonzeroEq i) (fun _ _ _ => True) := by
  circuit_proof_start [nonzeroEqMain, K8Col.circuit]
  obtain ⟨he, hn⟩ := h_assumptions
  exact ⟨hn, congrArg Code.Cubic.c0 he, congrArg Code.Cubic.c1 he,
    congrArg Code.Cubic.c2 he⟩

def nonzeroEqCircuit : GeneralFormalCircuit (ZMod Code.pGold) Pair Ext where
  main := nonzeroEqMain
  Spec i _ _ := NonzeroEq i
  ProverAssumptions i _ _ := NonzeroEq i
  soundness := nonzeroEq_soundness
  completeness := nonzeroEq_completeness

def differentMain (i : Var Pair (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) := do
  K8Col.circuit ⟨i.a.c0 - i.b.c0, i.a.c1 - i.b.c1, i.a.c2 - i.b.c2⟩

instance differentElaborated :
    ElaboratedCircuit (ZMod Code.pGold) Pair Ext differentMain := by elaborate_circuit

theorem different_soundness : GeneralFormalCircuit.Soundness (ZMod Code.pGold)
    differentMain (fun _ _ => True) (fun i _ _ => toE i.a ≠ toE i.b) := by
  circuit_proof_start [differentMain, K8Col.circuit]
  have h := h_holds.1
  change toE ⟨input_a_c0, input_a_c1, input_a_c2⟩ -
    toE ⟨input_b_c0, input_b_c1, input_b_c2⟩ ≠ 0 at h
  exact sub_ne_zero.mp h

theorem different_completeness : GeneralFormalCircuit.Completeness (ZMod Code.pGold)
    differentMain (fun i _ _ => toE i.a ≠ toE i.b) (fun _ _ _ => True) := by
  circuit_proof_start [differentMain, K8Col.circuit]
  exact sub_ne_zero.mpr h_assumptions

def differentCircuit : GeneralFormalCircuit (ZMod Code.pGold) Pair Ext where
  main := differentMain
  Spec i _ _ := toE i.a ≠ toE i.b
  ProverAssumptions i _ _ := toE i.a ≠ toE i.b
  soundness := different_soundness
  completeness := different_completeness

theorem nonzeroEq_words {i : Pair (ZMod Code.pGold)} (h : NonzeroEq i)
    (a b : E) (ha : K8Word.readE a = toE i.a) (hb : K8Word.readE b = toE i.b)
    (ca : FlashVerify.Log.canonE a) (cb : FlashVerify.Log.canonE b) :
    (a == b && !isZeroE a) = true := by
  have hz := K8Col.isZeroE_false a (by rw [ha]; exact h.2)
  have he := (OnBytes.Slice.beq_iff_readE a b (canonE_ok _ ca) (canonE_ok _ cb)).2
    (ha.trans (h.1.trans hb.symm))
  simp only [he, hz, Bool.not_false, Bool.and_self]

theorem different_words {i : Pair (ZMod Code.pGold)} (h : toE i.a ≠ toE i.b)
    (a b : E) (ha : K8Word.readE a = toE i.a) (hb : K8Word.readE b = toE i.b) :
    a ≠ b := by
  intro he
  exact h (ha.symm.trans ((congrArg K8Word.readE he).trans hb))

/-- Adjacent pairs on the actual sorted word list, to be supplied by
differentCircuit rows. No assertion that an unrelated permutation was sorted. -/
def AdjacentDifferent : List E → Prop
  | a :: b :: xs => K8Word.readE a ≠ K8Word.readE b ∧ AdjacentDifferent (b :: xs)
  | _ => True

theorem neighboursDiffer_of_rows : ∀ xs : List E,
    AdjacentDifferent xs → neighboursDiffer xs = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: xs, h => by
    have hn : a ≠ b := fun he => h.1 (congrArg K8Word.readE he)
    simpa only [neighboursDiffer, Bool.and_eq_true, bne_iff_ne] using
      And.intro hn (neighboursDiffer_of_rows (b :: xs) h.2)

theorem noneZero_of_rows (L : Array E) (first count : Nat)
    (hlen : first + count ≤ L.size)
    (hn : ∀ a ∈ L.extract first (first + count), K8Word.readE a ≠ 0) :
    noneZero L first count = true := by
  simp only [noneZero, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true]
  exact ⟨hlen, fun j hj => by
    simp only [K8Col.isZeroE_false _ (hn _ (Array.getElem_mem hj)), Bool.not_false]⟩

theorem coefficients_of_rows (actual expected : Array E) (n : Nat)
    (rows : Nat → Pair (ZMod Code.pGold))
    (hs : ∀ j, j < n → NonzeroEq (rows j))
    (ha : ∀ j, j < n → K8Word.readE (actual.getD j zeroE) = toE (rows j).a)
    (hb : ∀ j, j < n → K8Word.readE (expected.getD j zeroE) = toE (rows j).b)
    (ca : ∀ j, j < n → FlashVerify.Log.canonE (actual.getD j zeroE))
    (cb : ∀ j, j < n → FlashVerify.Log.canonE (expected.getD j zeroE)) :
    allBelow n (fun j => actual.getD j zeroE == expected.getD j zeroE &&
      !isZeroE (actual.getD j zeroE)) = true := by
  rw [allBelow, allFrom_iff]
  intro j hj
  simpa only [Nat.zero_add] using nonzeroEq_words (hs j hj)
    (actual.getD j zeroE) (expected.getD j zeroE) (ha j hj) (hb j hj) (ca j hj) (cb j hj)

#guard (nonzeroEqMain (varFromOffset Pair 0)).localLength = 3
#guard ((nonzeroEqMain (varFromOffset Pair 0)).operations 6).constraints.length = 6
#guard ((nonzeroEqMain (varFromOffset Pair 0)).operations 6).constraints.all
  (fun e => e.degreeBound ≤ 3)
#guard (differentMain (varFromOffset Pair 0)).localLength = 3
#guard ((differentMain (varFromOffset Pair 0)).operations 6).constraints.length = 3
#guard ((differentMain (varFromOffset Pair 0)).operations 6).constraints.all
  (fun e => e.degreeBound ≤ 3)

end FlashVerify.Lane.Lookup.K8Claims
