import FlashVerify.Lane.Lookup.K3Entry3
import FlashVerify.Lane.Lookup.K3LayRoom
import FlashVerify.Lane.Lookup.K3HeadPlan
import Johnson.Top.H.Keep.PutsMore

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3-lay's exit: the ledger's slot count is the head plan's `X.H.ns` (class (b), for Head's K6 entry)

Head's K6 entry (`K6HearRead`, link (ii) of `hG`) needs `(L.ledger s).ns = X.H.ns` at K3's exit. Composed
here from facts already proved:

* **Entry**: the ledger K3's decide opens on has `F.ns = p3.ns` (`Entry3.left`, upstream `LeftQ p3.ns`;
  produced by `headOpenQ`: `K3HeadPlan.open_ns`, bridged by `entry_ns_of_open`), and `p3.ns = X.H.ns`
  (`K3HeadPlan.calls_ns_in_scope`).
* **The lay step keeps `ns`**: K3's decide lays `hearVia`'s ledger; its course keeps `ns` of a sized,
  free-above ledger (`course_ns`, the `ns` half of `K3LayRoom.course_room`'s proof; `hearVia_ns`,
  `decide_ns`). This is **not** `Frame4`: the decide goes through `seat.put` and `hearVia`, which
  `PutsMore` does not cover.
* **Exit**: `exit_ns` (the ledger of the head seat at the decide's exit).
* **After the lay, the block's `objects` run** (any `PutsMore` run) keeps it:
  `putsMore_frame4`, `exit_ns_run`, from upstream `Frame4`/`PutsMore`
  (`Top/H/Keep/PutsMore.lean`) and `Frame4.trans`. Limits as upstream: that the run a link states at an
  entry *is* the bare run is another file's obligation; `setFork` and the `mark` functions are not
  covered.
-/

namespace FlashVerify.Lane.Lookup.K3ExitNs

open OnBytes.Model (Fork)
open OnBytes.Model.Forest (Heard)
open OnBytes.PscRun (Sized FreeAbove)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K3 (Face HeardV seatCalls)
open VerifiableInference.Desc.K3.Law (hearVia decideVia)
open VerifiableInference.OnPublicFiles (Frame4 PutsMore)
open FlashVerify.Lane.Lookup.K3LayRoom (drawV_fa drawsV_fa tieV_fa partsV_fa keys_fa run_fa openV_fa
  sumV_fa freeAbove_of_leftQ)
open FlashVerify.Lane.Lookup.K3LayOwes (Entry3)
open FlashVerify.Lane.Lookup.K3LaySeat (decideVia_calls put_calls)

/-! ## 1. K3's hearing keeps the ledger's `ns` -/

/-- **K3's course keeps `ns`**: from a sized ledger, free from `next` on, the course returns a ledger of
the same number of slots (the `ns` half of `K3LayRoom.course_room`; no room premise). -/
theorem course_ns {f : Face} {F G : Fork} {rs : List Fmt.RoundView} {g : HeardV}
    (hc : K3Place.Course f F rs g G []) (hS : Sized F) (hA : FreeAbove F) : G.ns = F.ns := by
  obtain ⟨theta, F4, rs4, h4, alpha, F5, rs5, h5, tie, F6, rs6, h6, pr, F7, rs7, h7, rho, F8, rs8,
    h8, ks, F9, rs9, hks, -, table, F10, rs10, htab, -, leaves, F11, rs11, hop, r5, F12, rs12, hdr,
    bits, F13, rs13, hsum, hnext, -, -, hG, -⟩ := hc
  have s3 : Sized (K3Place.F3 F) := hS
  have a3 : FreeAbove (K3Place.F3 F) := hA
  have k4 : Sized F4 ∧ FreeAbove F4 ∧ F4.ns = (K3Place.F3 F).ns := by
    split at h4
    · exact drawV_fa _ _ _ _ _ s3 a3 h4
    · simp only [Option.some.injEq, Prod.mk.injEq] at h4
      obtain ⟨-, rfl, -⟩ := h4
      exact ⟨s3, a3, rfl⟩
  obtain ⟨a4, b4, c4⟩ := k4
  obtain ⟨a5, b5, c5⟩ := drawV_fa _ _ _ _ _ a4 b4 h5
  obtain ⟨a6, b6, c6⟩ := tieV_fa _ _ _ _ _ _ _ a5 b5 h6
  obtain ⟨a7, b7, c7⟩ := partsV_fa _ _ _ _ _ _ _ _ a6 b6 h7
  obtain ⟨a8, b8, c8⟩ := drawsV_fa _ _ _ _ _ _ a7 b7 h8
  obtain ⟨a9, b9, c9⟩ := keys_fa ((K3Keys.keysV_iff _ _ _ _ _ _ _ _ _).1 hks) a8 b8
  obtain ⟨a10, b10, c10⟩ := run_fa _ _ _ _ _ _ _ _ _ a9 b9 htab
  obtain ⟨a11, b11, c11⟩ := openV_fa _ _ _ _ _ _ _ a10 b10 hop
  obtain ⟨a12, b12, c12⟩ := drawsV_fa _ _ _ _ _ _ a11 b11 hdr
  obtain ⟨a13, b13, c13⟩ := sumV_fa _ _ _ _ _ _ _ _ a12 b12 hsum
  subst hG
  rw [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4]
  rfl

/-- **`hearVia` keeps `ns`.** -/
theorem hearVia_ns {p : VerifiableInference.Desc.First.Look.P} {F G : Fork}
    {rs : List Fmt.RoundView} {fo : Heard} (hv : hearVia p F rs = some (fo, G))
    (hS : Sized F) (hA : FreeAbove F) : G.ns = F.ns := by
  obtain ⟨h', -, -, -, g, hc, -⟩ := (K3Place.hearVia_iff p F rs fo G).1 hv
  exact course_ns hc hS hA

/-- **K3's decide at the calls' seat keeps `ns`**: the record it lays has a ledger `G` with `F`'s count. -/
theorem decide_ns {Cl : Type} (claim : OnBytes.Model.Aff → Cl)
    {p : VerifiableInference.Desc.First.Look.P} {s s' : S} {rs : List Fmt.RoundView}
    (hd : decideVia (seatCalls claim) p s rs = .ok s') {F : Fork} (hF : s.fork? = some F)
    (hS : Sized F) (hA : FreeAbove F) : ∃ G, s'.fork? = some G ∧ G.ns = F.ns := by
  obtain ⟨F', G, fo, hF', hn, -, -, hv, rfl⟩ := decideVia_calls claim p s s' rs hd
  have e : F' = F := Option.some.inj (hF'.symm.trans hF)
  subst e
  exact ⟨G, (put_calls s F' G fo hF' hn).1, hearVia_ns hv hS hA⟩

/-! ## 2. The entry half and the exit -/

/-- **Entry, from the opening**: the ledger `headOpenQ HP` lays has the head plan's `X.H.ns`
(`K3HeadPlan.open_ns` and `calls_ns_in_scope`; `hn` is `K3HeadPlan.head_ns_in_scope` /`head_ns_open`). -/
theorem entry_ns_of_open {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    {X : OnBytes.Model.Verify.Public} {p3 : VerifiableInference.Desc.First.Look.P}
    {HP : VerifiableInference.Desc.First.K2.HeadPar} {s0 s1 : S}
    (hZ : VerifierAndGoals.InScope Z = true)
    (h : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (ho : VerifiableInference.Desc.First.K2.headOpenQ HP s0 = .ok s1) (hn : p3.ns = HP.hp.ns) :
    ∀ F, s1.fork? = some F → F.ns = X.H.ns := fun F hF =>
  (K3HeadPlan.open_ns ho hn F hF).trans (K3HeadPlan.calls_ns_in_scope hZ h hp)

/-- **`(L.ledger s).ns = X.H.ns` at K3-lay's exit**, `L` the stored head seat: K3's decide at the head
calls place `p3`, from a record whose ledger is the link's opened one (`Entry3`; its `left` conjunct,
produced by the opening: `entry_ns_of_open`). -/
theorem exit_ns {Cl : Type} (claim : OnBytes.Model.Aff → Cl) {Z : VerifierAndGoals.PublicFiles}
    {lay : Option ByteArray} {X : OnBytes.Model.Verify.Public}
    {p3 : VerifiableInference.Desc.First.Look.P} (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ)
    (hZ : VerifierAndGoals.InScope Z = true)
    (h : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    {s s' : S} {rs : List Fmt.RoundView} (he : Entry3 p3 s)
    (hd : decideVia (seatCalls claim) p3 s rs = .ok s') :
    ((VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3).ledger s').ns = X.H.ns := by
  obtain ⟨F, -, -, hF, -, -, -, -, -⟩ := decideVia_calls claim p3 s s' rs hd
  have hL := he.left F hF
  obtain ⟨G, hG, hns⟩ := decide_ns claim hd hF hL.1 (freeAbove_of_leftQ hL)
  have hl : (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3).ledger s' = G := by
    show s'.fork?.getD {} = G
    rw [hG]
    rfl
  rw [hl, hns, hL.2.1]
  exact K3HeadPlan.calls_ns_in_scope hZ h hp

/-! ## 3. After the lay: the block's `objects` run keeps it (upstream `Frame4`, `PutsMore`) -/

/-- **A `PutsMore` run** from a state with an open ledger `F` leaves one, `Frame4` of `F`. -/
theorem putsMore_frame4 {run : ℕ → S → Except String (List VerifiableInference.Desc.Claim × S)}
    (hr : PutsMore run) {n : ℕ} {s s' : S} {cl : List VerifiableInference.Desc.Claim} {F : Fork}
    (hF : s.fork? = some F) (h : run n s = .ok (cl, s')) : ∃ G, s'.fork? = some G ∧ Frame4 F G := by
  obtain ⟨F', G, hF', rfl, fr⟩ := hr n s cl s' h
  have e : F' = F := Option.some.inj (hF'.symm.trans hF)
  subst e
  exact ⟨G, VerifiableInference.OnPublicFiles.fork_putFork s F' G hF', fr⟩

/-- **`exit_ns` after the block's `objects` run** (any `PutsMore` run; `objects_more` at an `AtS2` seat
is the instance; K3's block has two claims, `objects` and `guests`, and `guests` leaves the state
alone): whatever ledger the record then has still has the head plan's slot count. -/
theorem exit_ns_run {Cl : Type} (claim : OnBytes.Model.Aff → Cl)
    {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray} {X : OnBytes.Model.Verify.Public}
    {p3 : VerifiableInference.Desc.First.Look.P}
    (hZ : VerifierAndGoals.InScope Z = true)
    (h : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    {s s' s₁ : S} {rs : List Fmt.RoundView} (he : Entry3 p3 s)
    (hd : decideVia (seatCalls claim) p3 s rs = .ok s')
    {r : ℕ → S → Except String (List VerifiableInference.Desc.Claim × S)} (hr : PutsMore r)
    {n : ℕ} {c : List VerifiableInference.Desc.Claim} (e : r n s' = .ok (c, s₁)) :
    ∃ G, s₁.fork? = some G ∧ G.ns = X.H.ns := by
  obtain ⟨F, -, -, hF, -, -, -, -, -⟩ := decideVia_calls claim p3 s s' rs hd
  have hL := he.left F hF
  obtain ⟨G, hG, hns⟩ := decide_ns claim hd hF hL.1 (freeAbove_of_leftQ hL)
  obtain ⟨G', hG', fr⟩ := putsMore_frame4 hr hG e
  exact ⟨G', hG', fr.2.1.trans (hns.trans (hL.2.1.trans (K3HeadPlan.calls_ns_in_scope hZ h hp)))⟩

end FlashVerify.Lane.Lookup.K3ExitNs
