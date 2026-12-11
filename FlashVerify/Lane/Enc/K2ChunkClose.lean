import FlashVerify.Lane.Enc.K2ChunkSeq
import FlashVerify.Lane.Enc.K2ChainFirst
import FlashVerify.Lane.Enc.K2HeadSwitch
import FlashVerify.Lane.Enc.K2FinishSwitch
import FlashVerify.Lane.Enc.K2Join
import Johnson.Desc.RunLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 5: the close position of chunk A (spec side)

The close (position `m + 1` of `K2ChunkSeq.seq`) is upstream's `Block.step` of the K2 block on the
rounds and the gathered columns. This file is what the close chunk's row must establish, in the
terms of the K2 lemma rows, so the circuit only has to meet these premises:

* `RestPre` + `rest_of_behind` / `rest_of_behindRows`: K2-2b's `behind_of_rows` plugged into
  `K2Common.Rest.behind` (the switch's behind part at `behindArgs …`). `behind_of_rows` keeps
  `staticOk`/`g16Ok` (tests on the live record at the switch, not decidable at the stored files;
  card SW-3d, `Lane/Enc/ReadOldLive.lean` on lane/enc-sw, will discharge them),
  `hTie` and the join rows' `JTie`s as its explicit premises; they stay explicit here.
* `ColsOk`: `Block.step`'s column test (key, position, width of every column) read on the cells.
* `close_link`: at a link (`chainFirstEW`, 23 of the 25 instances), K2-3's `LinkRows`, the round
  fit, the column test and the regrouped columns give the close step of the sequence, to upstream's
  record behind the switch; `close_head`, `close_finish` the same at the head and the finish; all
  three through `close_of_decide`.
-/

namespace FlashVerify.Lane.Enc.K2ChunkClose

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Lane.Enc.K2ChunkSeq
open OnBytes
open Tw.K2 (Par9 S9 Front SwOut switchNotices sendByL8 switchBehind)
open VerifiableInference.Desc.First.K2 (P2 par9 rounds flat behindArgs codeSwitchKind)

/-! ## `behind_of_rows` into `Rest.behind` -/

/-- **K2-1's rest without its behind part** (what the sending gives; `behind` comes from K2-2b). -/
structure RestPre (Q : Par9) (s : S9) (x : Front) (rS rL : Fmt.RoundView) (roots : Nat) (K : ℕ) where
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
  roots_eq : roots = d.roots

/-- The switch's behind part's input at the sending's state. -/
abbrev RestPre.args {Q : Par9} {s : S9} {x : Front} {rS rL : Fmt.RoundView} {roots : Nat} {K : ℕ}
    (r : RestPre Q s x rS rL roots K) (cols : List Tw.K2.Col) : Tw.K2.SwIn :=
  behindArgs Q x ⟨r.d.st, r.d.book, r.d.roots, r.ids, r.took⟩ rL cols

/-- **The plug**: the pre-rest and a yes of the behind part give K2-1's rest. -/
def rest_of_behind {Q : Par9} {s : S9} {x : Front} {rS rL : Fmt.RoundView} {roots : Nat} {K : ℕ}
    (r : RestPre Q s x rS rL roots K) (cols : List Tw.K2.Col) {w : SwOut}
    (hb : switchBehind (r.args cols) = .ok w) : K2Common.Rest Q s x rS rL cols w roots K :=
  ⟨r.ids, r.sd, r.an, r.took, r.d, r.keptK, r.target, r.send, r.took_le, r.trees, hb, r.roots_eq⟩

/-- **The plug at `behind_of_rows`'s conclusion** (`∃ y rows, swRows … = some rows ∧ switchBehind i =
.ok (out rows)`, at `i = r.args cols`): there is a rest, behind the record `out rows`. -/
theorem rest_of_behindRows {Q : Par9} {s : S9} {x : Front} {rS rL : Fmt.RoundView} {roots : Nat}
    {K : ℕ} (r : RestPre Q s x rS rL roots K) (cols : List Tw.K2.Col) {Y Rw : Type}
    {made : Y → Rw → Prop} {out : Rw → SwOut}
    (hb : ∃ y rows, made y rows ∧ switchBehind (r.args cols) = .ok (out rows)) :
    ∃ y rows, made y rows ∧ Nonempty (K2Common.Rest Q s x rS rL cols (out rows) roots K) := by
  obtain ⟨y, rows, hm, h⟩ := hb
  exact ⟨y, rows, hm, ⟨rest_of_behind r cols h⟩⟩

/-! ## The close step at a link -/

/-- `Block.step`'s column test on the gathered cells. -/
def ColsOk (ft : ℕ) (p : P2) (rs : List Fmt.RoundView) (lay : List K2ChunkSeq.Slot) (acc : List (List (F P))) :
    Prop :=
  ((colsOf lay acc).map fun c => (c.1, c.2.1, c.2.2.length)) =
    (groupsOf ft (rounds p) (rs.map (·.drawn))).flatMap id

open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Enc.K2ChainFirst (LinkRows linkOut step_of_rows)

/-- **The block step from `decide`**: the round fit, the column test, the columns regrouped as
`Block.step` hands them (`gs`), and a yes of K2's `decide` give upstream's block step. -/
theorem block_of_decide {Cl : Type} {ft : ℕ} {p : P2} {lay : List K2ChunkSeq.Slot} {s s' : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))} {gs : List (List (Nat × List UInt64))}
    (hfit : roundsFit (rounds p) [r₁, r₂] = true) (hcols : ColsOk ft p [r₁, r₂] lay acc)
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (hd : VerifiableInference.Desc.First.K2.decideWith sendByL8 p s ([r₁, r₂].map noDigest) gs = .ok s') :
    blockStep ft (codeSwitchKind (Cl := Cl) p) s ([r₁, r₂], colsOf lay acc) = some s' := by
  have hlen : (colsOf lay acc).length = ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).flatMap id).length := by
    rw [← hcols, List.length_map]
  have hstep : (codeSwitchKind (Cl := Cl) p).step ft s [r₁, r₂] (colsOf lay acc) =
      .ok (s', (colsOf lay acc).length) := by
    refine Block.step_ok.2 ⟨hfit, ?_, ?_, hlen⟩
    · rw [List.take_length]; exact hcols
    · rw [List.take_length, show (codeSwitchKind (Cl := Cl) p).rounds = rounds p from rfl, hgs]
      exact hd
  unfold blockStep
  rw [hstep]
  simp

/-- **The close from `decide`**: as `block_of_decide`, and the block's words below the prime
(`Arm.wordsOK`, which the sequence's close checks) give the sequence's close step. -/
theorem close_of_decide {Cl : Type} {ft : ℕ} {p : P2} {lay : List K2ChunkSeq.Slot} {m : ℕ} {s s' : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))} {gs : List (List (Nat × List UInt64))}
    (hfit : roundsFit (rounds p) [r₁, r₂] = true) (hcols : ColsOk ft p [r₁, r₂] lay acc)
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (hd : VerifiableInference.Desc.First.K2.decideWith sendByL8 p s ([r₁, r₂].map noDigest) gs = .ok s')
    (hwd : FlashVerify.Arm.wordsOK [r₁, r₂] (colsOf lay acc) = true)
    (wit : List Fmt.RoundView × List (F P)) :
    (k2Seq (Cl' := Cl) ft p lay m).step (m + 1) (.opened s [r₁, r₂] acc) wit = some (.post s') := by
  rw [step_close _ _ _ _ rfl _ _ _ _ hwd, block_of_decide (Cl := Cl) hfit hcols hgs hd]
  rfl

/-- **The close at a link** (`chainFirstEW`, K2-3's rows). -/
theorem close_link {Cl : Type} {ft : ℕ} {p : P2} {lay : List K2ChunkSeq.Slot} {m : ℕ} {s : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))} {gs : List (List (Nat × List UInt64))}
    {x : Front} {w : SwOut} {roots : Nat} {S' : Statement} {f : ReqFrame} {mine : Array Nat} {K : ℕ}
    (hfit : roundsFit (rounds p) [r₁, r₂] = true) (hcols : ColsOk ft p [r₁, r₂] lay acc)
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (r : LinkRows p s (noDigest r₁) (noDigest r₂) gs x w roots S' f mine K)
    (hwd : FlashVerify.Arm.wordsOK [r₁, r₂] (colsOf lay acc) = true)
    (wit : List Fmt.RoundView × List (F P)) :
    (k2Seq (Cl' := Cl) ft p lay m).step (m + 1) (.opened s [r₁, r₂] acc) wit =
      some (.post (linkOut s S' w roots f)) :=
  close_of_decide hfit hcols hgs (step_of_rows hfit r) hwd wit

/-- **The close at the head** (`headSwitchEW`, K2-4's rows; instance `H:2`). -/
theorem close_head {Cl : Type} {ft : ℕ} {p : P2} {lay : List K2ChunkSeq.Slot} {m : ℕ} {s : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))} {gs : List (List (Nat × List UInt64))}
    {a : VerifiableInference.Desc.First.HeadOwn} {G : ReqGroup} {w : SwOut} {roots : Nat} {K : ℕ}
    (hfit : roundsFit (rounds p) [r₁, r₂] = true) (hcols : ColsOk ft p [r₁, r₂] lay acc)
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (r : K2HeadSwitch.HeadRows p s (noDigest r₁) (noDigest r₂) gs a G w roots K)
    (hwd : FlashVerify.Arm.wordsOK [r₁, r₂] (colsOf lay acc) = true)
    (wit : List Fmt.RoundView × List (F P)) :
    (k2Seq (Cl' := Cl) ft p lay m).step (m + 1) (.opened s [r₁, r₂] acc) wit =
      some (.post (K2HeadSwitch.headOut s a w roots)) :=
  close_of_decide hfit hcols hgs (K2HeadSwitch.step_of_rows hfit r) hwd wit

/-- **The close at the finish** (`finishSwitchEW`, K2-5's rows; instance `F:1`). -/
theorem close_finish {Cl : Type} {ft : ℕ} {p : P2} {lay : List K2ChunkSeq.Slot} {m : ℕ} {s : S}
    {r₁ r₂ : Fmt.RoundView} {acc : List (List (F P))} {gs : List (List (Nat × List UInt64))}
    {a : VerifiableInference.Desc.First.FinOwn} {G : ReqGroup} {w : SwOut} {roots : Nat} {K : ℕ}
    (hfit : roundsFit (rounds p) [r₁, r₂] = true) (hcols : ColsOk ft p [r₁, r₂] lay acc)
    (hgs : regroup ((groupsOf ft (rounds p) ([r₁, r₂].map (·.drawn))).map (·.length))
      (colsOf lay acc) = gs)
    (r : K2FinishSwitch.FinRows p s (noDigest r₁) (noDigest r₂) gs a G w roots K)
    (hwd : FlashVerify.Arm.wordsOK [r₁, r₂] (colsOf lay acc) = true)
    (wit : List Fmt.RoundView × List (F P)) :
    (k2Seq (Cl' := Cl) ft p lay m).step (m + 1) (.opened s [r₁, r₂] acc) wit =
      some (.post (K2FinishSwitch.finOut s a w roots)) :=
  close_of_decide hfit hcols hgs (K2FinishSwitch.step_of_rows hfit r) hwd wit

end FlashVerify.Lane.Enc.K2ChunkClose
