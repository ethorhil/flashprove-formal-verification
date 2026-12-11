import FlashVerify.Lane.Batch.Claims
import FlashVerify.Census.Proof
import Johnson.Desc.First.Look.K3Stated

/-!
# Lane Lookup, card K3-8: K3's 113 claim-list sites through CL-1's channel

The proof file's K3 block at an address `a` is upstream's `K3.theStated claim readers X codes shape a`
(Johnson/Desc/First/Look/K3Stated.lean): `Law.blockVia` with no guests (`theOwn`), a roundless block
behind it (`theWhole`, no claims), and at the calls' piece of a link with readers the run "planes"
behind (`withCaller`). So it states three runs of claims:

* **"objects"**: the heard rows, each as a claim; the ledger marks the objects debt paid.
* **"guests"**: no guest, so no claim; the record is unturned.
* **"planes"** (calls' piece only, where `readers i` gives readers): `planesRun`, three claims on the
  counts' bits' planes, behind the unpaid planes debt.

No run reads the claim count it is handed.

Exported:
* `theStated_claims`: the block's claims are `[objects, guests] ++ planesAt …`.
* `objects_ok_iff`, `guests_ok_iff`, `planes_ok_iff`: each run's yes, test by test.
* `Spec`: what the run `nm` at address `a` claims; **`site_spec`**: one iff for every name, every
  address, every count handed in (the run exists and says yes iff `Spec`).
* `linkAt_hear`, `linkAt_order`, `linkAt_each`: the link's block number `h` is the block of its
  address (claims unchanged); its order is `orderOf sub`.
* CL-1 glue (`Lane/Batch/Claims.lean`, b = true: K3's claims are logged): **`site_runFact`**
  (`ClaimAppend.RunFact`), **`site_factB`** (by `FactB.ofDec`: the items decode to the run's claims),
  `site_factB_enc` (items are the claims' cells, canonical), **`site_stepR`** (`append_stepR` at a
  logged K3 run).
* Census: `k3Sites` (from `Census.proofParts` and upstream `orderOf`/`kindsBeforeBatching`),
  **`k3Sites_count`** (113, the count of `Lane.Prep.Kinds.sites_K3`), **`k3Sites_ok`** (every site is
  "objects", "guests", or "planes" at the calls' piece of a non-layers link; one `decide +kernel`),
  `k3Sites_complete` (every K3 site of a census link is listed), **`census_factB`** (each of the 113:
  CL-1's `FactB true` from `Spec`, the link's test, the count and the decode).

No claim crosses a cut (step4-status.md, CL-1 (d)): the channel is `ClaimPos` / `claimRead_channel`
(Batch); a K3 site supplies only the value-level fact above.
-/

set_option autoImplicit false

namespace FlashVerify.Lane.Lookup.K3Claims

open OnBytes OnBytes.Model OnBytes.K.Kc
open VerifiableInference.Desc (Block Place Link KindName Claim named need roundlessBlock)
open VerifiableInference.Desc.First (S ModelPart orderOf kindsBeforeBatching linkAt Blocks blockAt
  addresses)
open VerifiableInference.Desc.K3 (Seat seatCalls seatDigits planesRun Readers withCaller unpaid
  theStated theWhole theOwn pieceAt)
open FlashVerify.Lane.Batch

section
variable {Cl : Type}

/-! ## 1. The runs -/

/-- "objects", as `Law.blockVia` states it. -/
def objectsR (seat : Seat S Cl) (_ : ℕ) (s : S) : Except String (List Cl × S) := do
  let F ← named "K3 objects: no sub-proof is open" (seat.fork s)
  let g ← named "K3 objects: nothing was heard" (seat.heard s)
  pure (g.rows.toList.map seat.claim, seat.mark s (F.paid g.owedObjects))

/-- "guests", as `Law.blockVia` states it with no guests (`theOwn`). -/
def guestsR (_ : ℕ) (s : S) : Except String (List Cl × S) :=
  named "K3 guests: a guest refuses"
    (((([] : List (VerifiableInference.Desc.First.Look.Guest S Cl)).mapM
      fun (g : VerifiableInference.Desc.First.Look.Guest S Cl) => g.form s)).map fun l => (l, s))

/-- The seat of the lookup on the calls (`false`) or on the digits (`true`). -/
def seatOf (claim : Aff → Cl) (d : Bool) : Seat S Cl := if d then seatDigits claim else seatCalls claim

/-- "planes" behind the calls' lookup of link `i`, where `readers i` gives readers. -/
def planesAt (claim : Aff → Cl) (readers : ℕ → Option (Readers S)) (X : Verify.Public) (i piece : ℕ) :
    List (String × (ℕ → S → Except String (List Cl × S))) :=
  if piece = pieceAt X i false then
    match readers i, VerifiableInference.Desc.First.Look.placeAt X i false with
    | some r, some p => [("planes", planesRun (seatCalls claim) p.lm r)]
    | _, _ => []
  else []

theorem pieceAt_ne (X : Verify.Public) (i : ℕ) : pieceAt X i false ≠ pieceAt X i true := by
  unfold pieceAt; split <;> decide

/-- The block of `theOwn` states "objects" and "guests" (`Law.blockVia`, no guests). -/
theorem theOwn_claims {claim : Aff → Cl} {X : Verify.Public} {codes : Codes}
    {shape : Params.ReqShape} {a : Place} {b : Block S Cl}
    (h : theOwn claim true X codes shape a = some b) :
    ∃ i d, a.link = some i ∧ a.piece = pieceAt X i d ∧
      b.claims = [("objects", objectsR (seatOf claim d)), ("guests", guestsR)] := by
  unfold theOwn at h
  split at h
  · exact nomatch h
  · obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨d, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · exact nomatch h
    · rename_i hp
      obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨sent, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨laid, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨key, -, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨i, d, hi, by simpa using hp, ?_⟩
      cases d <;> rfl

/-- `theWhole`'s roundless block behind adds no claims. -/
theorem theWhole_claims {claim : Aff → Cl} {X : Verify.Public} {codes : Codes}
    {shape : Params.ReqShape} {a : Place} {b : Block S Cl}
    (h : theWhole claim true X codes shape a = some b) :
    ∃ b0, theOwn claim true X codes shape a = some b0 ∧ b.claims = b0.claims := by
  unfold theWhole at h
  obtain ⟨b0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨b0, h0, ?_⟩
  split
  · simp [Block.andThen, roundlessBlock]
  · rfl

/-- **The proof file's K3 block states** "objects", "guests", then "planes" where `planesAt` says. -/
theorem theStated_claims {claim : Aff → Cl} {readers : ℕ → Option (Readers S)} {X : Verify.Public}
    {codes : Codes} {shape : Params.ReqShape} {a : Place} {b : Block S Cl}
    (h : theStated claim readers X codes shape a = some b) :
    ∃ i d, a.link = some i ∧ a.piece = pieceAt X i d ∧
      b.claims = [("objects", objectsR (seatOf claim d)), ("guests", guestsR)] ++
        planesAt claim readers X i a.piece := by
  unfold theStated at h
  obtain ⟨b1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b0, h0, hc1⟩ := theWhole_claims h1
  obtain ⟨i, d, hi, hp, hc0⟩ := theOwn_claims h0
  refine ⟨i, d, hi, hp, ?_⟩
  rw [hi] at h
  simp only at h
  unfold planesAt
  by_cases hq : a.piece = pieceAt X i false
  · simp only [hq, bne_self_eq_false, Bool.false_eq_true, if_false, if_true] at h ⊢
    cases hr : readers i with
    | none =>
      rw [hr] at h
      cases h
      simp [hc1, hc0]
    | some r =>
      rw [hr] at h
      cases hpa : VerifiableInference.Desc.First.Look.placeAt X i false with
      | none => rw [hpa] at h; cases h
      | some p =>
        rw [hpa] at h
        cases h
        simp [withCaller, hc1, hc0]
  · have : (a.piece != pieceAt X i false) = true := by simpa using hq
    rw [if_pos this] at h
    cases h
    simp [hq, hc1, hc0]

/-! ## 2. Each run's yes -/

theorem named_ok_iff {α : Type} (nm : String) (o : Option α) (x : α) :
    named nm o = .ok x ↔ o = some x := by
  cases o <;> simp [named]

/-- What "objects" claims at seat `seat`. -/
def ObjectsSpec (seat : Seat S Cl) (s : S) (ys : List Cl) (s' : S) : Prop :=
  ∃ F g, seat.fork s = some F ∧ seat.heard s = some g ∧ ys = g.rows.toList.map seat.claim ∧
    s' = seat.mark s (F.paid g.owedObjects)

theorem objects_ok_iff (seat : Seat S Cl) (n : ℕ) (s : S) (ys : List Cl) (s' : S) :
    objectsR seat n s = .ok (ys, s') ↔ ObjectsSpec seat s ys s' := by
  unfold objectsR ObjectsSpec
  cases hF : seat.fork s with
  | none => simp [named, bind, Except.bind]
  | some F =>
    cases hg : seat.heard s with
    | none => simp [named, bind, Except.bind]
    | some g =>
      simp only [named, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨F, g, rfl, rfl, rfl, rfl⟩
      · rintro ⟨_, _, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem guests_ok_iff (n : ℕ) (s : S) (ys : List Cl) (s' : S) :
    guestsR n s = .ok (ys, s') ↔ ys = [] ∧ s' = s := by
  simp [guestsR, named, eq_comm]

/-- What "planes" computes behind its tests (K3Runs.lean:86). -/
def planesAll (g : Forest.Heard) (lm : ℕ)
    (r : (ℕ → ℕ → Option Aff) × (ℕ → Option Aff)) : Fl (Array Aff) := do
  let fs ← VerifiableInference.Desc.First.Look.planeClaimsOwn g lm (fun e col => Fl.need (r.1 e col))
    fun col => Fl.need (r.2 col)
  VerifiableInference.Desc.First.Look.planesAddedF g
  pure fs

/-- What "planes" claims at seat `seat`, matrix size `lm`, readers `readers`. -/
def PlanesSpec (seat : Seat S Cl) (lm : ℕ) (readers : Readers S) (s : S) (ys : List Cl) (s' : S) :
    Prop :=
  ∃ F g r x, seat.fork s = some F ∧ seat.heard s = some g ∧ unpaid F g.owedPlanes = true ∧
    readers s = some r ∧ planesAll g lm r F [] = some x ∧ ys = x.1.toList.map seat.claim ∧
    s' = seat.mark s x.2.1

/-- `planesRun`, with its computation named `planesAll`. -/
theorem planesRun_eq (seat : Seat S Cl) (lm : ℕ) (readers : Readers S) (n : ℕ) (s : S) :
    planesRun seat lm readers n s = (do
      let F ← named "K3 planes: no sub-proof is open" (seat.fork s)
      let g ← named "K3 planes: nothing was heard" (seat.heard s)
      need "K3 planes: they are made once" (unpaid F g.owedPlanes)
      let r ← named "K3 planes: the caller's readers" (readers s)
      let x ← named "K3 planes: the matrix, the caller's forms or the leaves' claim"
        (planesAll g lm r F [])
      pure (x.1.toList.map seat.claim, seat.mark s x.2.1) : Except String (List Cl × S)) := rfl

theorem planes_ok_iff (seat : Seat S Cl) (lm : ℕ) (readers : Readers S) (n : ℕ) (s : S)
    (ys : List Cl) (s' : S) :
    planesRun seat lm readers n s = .ok (ys, s') ↔ PlanesSpec seat lm readers s ys s' := by
  rw [planesRun_eq]
  unfold PlanesSpec
  cases hF : seat.fork s with
  | none => simp [named, bind, Except.bind]
  | some F =>
    cases hg : seat.heard s with
    | none => simp [named, bind, Except.bind]
    | some g =>
      cases hu : unpaid F g.owedPlanes with
      | false => simp_all [named, need, bind, Except.bind]
      | true =>
        cases hr : readers s with
        | none => simp_all [named, need, bind, Except.bind]
        | some r =>
          cases hx : planesAll g lm r F [] with
          | none => simp_all [named, need, bind, Except.bind]
          | some x =>
            simp only [named, need, bind, Except.bind, hu, hx, if_true, pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]
            constructor
            · rintro ⟨rfl, rfl⟩; exact ⟨F, g, r, x, rfl, rfl, hu, rfl, hx, rfl, rfl⟩
            · rintro ⟨_, _, _, _, h1, h2, -, h4, h5, rfl, rfl⟩
              cases h1; cases h2; cases h4; rw [hx] at h5; cases h5; exact ⟨rfl, rfl⟩

/-! ## 3. One statement for every site -/

/-- **What the run `nm` of the K3 block at address `a` claims**, from state `s`. The seat is the
digits' where `a.piece` is the digits' piece; "planes" only at the calls' piece, with readers. -/
def Spec (claim : Aff → Cl) (readers : ℕ → Option (Readers S)) (X : Verify.Public) (a : Place)
    (nm : String) (s : S) (ys : List Cl) (s' : S) : Prop :=
  match a.link with
  | none => False
  | some i =>
    if nm = "objects" then ObjectsSpec (seatOf claim (a.piece == pieceAt X i true)) s ys s'
    else if nm = "guests" then ys = [] ∧ s' = s
    else if nm = "planes" then
      ∃ r p, a.piece = pieceAt X i false ∧ readers i = some r ∧
        VerifiableInference.Desc.First.Look.placeAt X i false = some p ∧
        PlanesSpec (seatCalls claim) p.lm r s ys s'
    else False

theorem digits_eq {X : Verify.Public} {i piece : ℕ} {d : Bool} (h : piece = pieceAt X i d) :
    (piece == pieceAt X i true) = d := by
  subst h
  cases d
  · simpa using pieceAt_ne X i
  · simp

/-- **Every site of a K3 block, at once**: for every name, the block states a run that says yes
(at any count handed in) exactly where `Spec` holds. -/
theorem site_spec {claim : Aff → Cl} {readers : ℕ → Option (Readers S)} {X : Verify.Public}
    {codes : Codes} {shape : Params.ReqShape} {a : Place} {b : Block S Cl}
    (h : theStated claim readers X codes shape a = some b) (nm : String) (n : ℕ) (s : S)
    (ys : List Cl) (s' : S) :
    (∃ run, b.claims.lookup nm = some run ∧ run n s = .ok (ys, s')) ↔
      Spec claim readers X a nm s ys s' := by
  obtain ⟨i, d, hi, hp, hc⟩ := theStated_claims h
  have hd := digits_eq hp
  rw [hc]
  unfold Spec
  rw [hi]
  simp only [hd]
  by_cases h1 : nm = "objects"
  · subst h1
    simp only [List.cons_append, List.lookup, if_true, beq_self_eq_true, Option.some.injEq,
      exists_eq_left']
    exact objects_ok_iff _ n s ys s'
  · by_cases h2 : nm = "guests"
    · subst h2
      simp only [List.cons_append, List.lookup, if_true, if_false, beq_self_eq_true, h1]
      simp only [show ("guests" == "objects") = false from rfl]
      simpa using guests_ok_iff (Cl := Cl) n s ys s'
    · have hl : ([("objects", objectsR (seatOf claim d)), ("guests", guestsR)] ++
          planesAt claim readers X i a.piece).lookup nm =
          (planesAt claim readers X i a.piece).lookup nm := by
        simp only [List.cons_append, List.nil_append, List.lookup]
        have e1 : (nm == "objects") = false := by simpa using h1
        have e2 : (nm == "guests") = false := by simpa using h2
        rw [e1, e2]
      rw [hl, if_neg h1, if_neg h2]
      unfold planesAt
      by_cases h3 : nm = "planes"
      · subst h3
        rw [if_pos rfl]
        by_cases hq : a.piece = pieceAt X i false
        · rw [if_pos hq]
          cases hr : readers i with
          | none => simp
          | some r =>
            cases hpa : VerifiableInference.Desc.First.Look.placeAt X i false with
            | none => simp
            | some p =>
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq, exists_eq_left']
              rw [planes_ok_iff]
              constructor
              · intro hs; exact ⟨r, p, hq, rfl, rfl, hs⟩
              · rintro ⟨r', p', -, h1', h2', hs⟩
                cases h1'; cases h2'; exact hs
        · rw [if_neg hq]
          simp [hq]
      · rw [if_neg h3]
        constructor
        · rintro ⟨run, hl', -⟩
          split at hl'
          · split at hl'
            · simp only [List.lookup] at hl'
              have e3 : (nm == "planes") = false := by simpa using h3
              rw [e3] at hl'
              cases hl'
            · cases hl'
          · cases hl'
        · exact False.elim

/-! ## 4. The link's blocks -/

theorem mapM_getElem? {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ∀ i : ℕ, ys[i]? = (xs[i]?).bind f
  | [], ys, h, i => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp
  | x :: xs, ys, h, i => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [pure, Option.some.injEq] at h
    subst h
    cases i with
    | zero => simp [hy]
    | succ i => simpa using mapM_getElem? f xs zs hz i

theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [pure, Option.some.injEq] at h
    subst h
    simp [mapM_length f xs zs hz]

variable {H : Blocks S Cl} {l : ℕ} {sub : ModelPart} {Lk : Link S Cl}

theorem linkAt_parts (hL : linkAt H l sub = some Lk) :
    (addresses (some l) (kindsBeforeBatching sub (l == 0))).mapM (blockAt H) = some Lk.hear ∧
      Lk.order = orderOf sub ∧ Lk.each = H.each l := by
  unfold linkAt at hL
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hL
  obtain ⟨hear, hh, batch, -, close, -, rfl⟩ := hL
  exact ⟨hh, rfl, rfl⟩

theorem linkAt_order (hL : linkAt H l sub = some Lk) : Lk.order = orderOf sub := (linkAt_parts hL).2.1

theorem linkAt_each (hL : linkAt H l sub = some Lk) : Lk.each = H.each l := (linkAt_parts hL).2.2

/-- **The link's block number `h`** is the block of its address (with the address written in; same
claims). -/
theorem linkAt_hear (hL : linkAt H l sub = some Lk) {h : ℕ} {k : KindName}
    (hk : (kindsBeforeBatching sub (l == 0))[h]? = some k) :
    ∃ b b', Lk.hear[h]? = some b ∧ H.block ⟨1, some l, h + 1, k⟩ = some b' ∧ b.claims = b'.claims := by
  have hm := mapM_getElem? (blockAt H) _ _ (linkAt_parts hL).1 h
  have ha : (addresses (some l) (kindsBeforeBatching sub (l == 0)))[h]? =
      some ⟨1, some l, h + 1, k⟩ := by
    simp [addresses, List.getElem?_zipIdx, hk]
  rw [ha] at hm
  simp only [Option.bind_some, blockAt] at hm
  cases hb : H.block ⟨1, some l, h + 1, k⟩ with
  | none =>
    rw [hb] at hm
    have hlen := mapM_length (blockAt H) _ _ (linkAt_parts hL).1
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    simp at hm
    omega
  | some b' =>
    rw [hb] at hm
    exact ⟨_, b', hm, rfl, rfl⟩

end

/-! ## 5. Through CL-1 (claims typed at upstream's `Claim`, as CL-1's ledger is) -/

variable {H : Blocks S Claim} {l : ℕ} {sub : ModelPart} {Lk : Link S Claim} {h : ℕ}
  {claim : Aff → Claim} {readers : ℕ → Option (Readers S)} {X : Verify.Public} {codes : Codes}
  {shape : Params.ReqShape}

/-- The K3 address of block number `h` of link `l`. -/
def addr (l h : ℕ) : Place := ⟨1, some l, h + 1, .K3⟩

/-- **CL-1's run part at a K3 site**: the order's entry `m.run` is `(h, nm)`, block `h` is K3 (the
proof file's `theStated`), the run says what `Spec` says and the link's test behind it passes. -/
theorem site_runFact (hL : linkAt H l sub = some Lk)
    (hB : H.block (addr l h) = theStated claim readers X codes shape (addr l h))
    (hk : (kindsBeforeBatching sub (l == 0))[h]? = some KindName.K3) {m : ClaimAppend} {nm : String}
    (ho : (orderOf sub)[m.run]? = some (h, nm)) {s s' : S} {ys : List Claim}
    (hS : Spec claim readers X (addr l h) nm s ys s') (he : H.each l (h, nm) ys s' = .ok ()) :
    m.RunFact Lk.each Lk.hear Lk.order s ys s' := by
  obtain ⟨b, b', hb, hb', hc⟩ := linkAt_hear hL hk
  have hst : theStated claim readers X codes shape (addr l h) = some b' := by
    rw [← hB]; exact hb'
  obtain ⟨run, hl, hr⟩ := (site_spec hst nm m.base s ys s').2 hS
  refine ⟨(h, nm), by rw [linkAt_order hL]; exact ho, run, ?_, hr, by rw [linkAt_each hL]; exact he⟩
  rw [hb]
  show b.claims.lookup nm = some run
  rw [hc]; exact hl

/-- **CL-1's fact at a K3 site** (logged, b = true), canonicity by decoding (`FactB.ofDec`). -/
theorem site_factB (hL : linkAt H l sub = some Lk)
    (hB : H.block (addr l h) = theStated claim readers X codes shape (addr l h))
    (hk : (kindsBeforeBatching sub (l == 0))[h]? = some KindName.K3) {m : ClaimAppend} {nm : String}
    (ho : (orderOf sub)[m.run]? = some (h, nm)) {s s' : S} {ys : List Claim}
    (hS : Spec claim readers X (addr l h) nm s ys s') (he : H.each l (h, nm) ys s' = .ok ())
    (hn : m.k = ys.length) (hd : decClaims m.k m.items = some (ys, [])) :
    m.FactB true Lk.each Lk.hear Lk.order s ys s' :=
  ClaimAppend.FactB.ofDec (site_runFact hL hB hk ho hS he) hn fun _ => hd

/-- The same where the items are the claims' cells and the claims are canonical. -/
theorem site_factB_enc (hL : linkAt H l sub = some Lk)
    (hB : H.block (addr l h) = theStated claim readers X codes shape (addr l h))
    (hk : (kindsBeforeBatching sub (l == 0))[h]? = some KindName.K3) {m : ClaimAppend} {nm : String}
    (ho : (orderOf sub)[m.run]? = some (h, nm)) {s s' : S} {ys : List Claim}
    (hS : Spec claim readers X (addr l h) nm s ys s') (he : H.each l (h, nm) ys s' = .ok ())
    (hn : m.k = ys.length) (hc : canonCls ys) (hi : m.items = encClaims ys) :
    m.FactB true Lk.each Lk.hear Lk.order s ys s' :=
  ⟨site_runFact hL hB hk ho hS he, hn, fun _ => ⟨hc, hi⟩⟩

/-- **A logged K3 run on the ledger** (`append_stepR`): upstream's claim step, and the pushed ledger
keeps the per-run invariant. -/
theorem site_stepR {logged : ℕ → Bool} {yss : ℕ → List Claim} {L : ClaimLedger} {x : List Claim × S}
    {m : ClaimAppend} {s' : S} (hI : L.InvR logged yss x) (ha : L.accepts m)
    (hlog : logged L.run = true) (hf : m.FactB true Lk.each Lk.hear Lk.order x.2 (yss L.run) s') :
    L.run < Lk.order.length ∧
      FlashVerify.Contract.claimStep Lk.each Lk.hear Lk.order L.run x = some (x.1 ++ yss L.run, s') ∧
      (L.pushB true m).InvR logged yss (x.1 ++ yss L.run, s') ∧ (L.pushB true m).run = L.run + 1 := by
  have := append_stepR hI ha (by rw [hlog]; exact hf)
  rw [hlog] at this
  exact this

/-! ## 6. The census: the 113 sites -/

/-- K3's claim-list sites on the proof file's first chain: (link, part, order index, block, name). -/
def k3Sites : List (ℕ × ModelPart × ℕ × ℕ × String) :=
  FlashVerify.Census.proofParts.zipIdx.flatMap fun (p, l) =>
    ((orderOf p).zipIdx.filter fun x => (kindsBeforeBatching p (l == 0))[x.1.1]? == some KindName.K3).map
      fun x => (l, p, x.2, x.1.1, x.1.2)

/-- The calls' piece minus one: 2 at the head's link, 1 elsewhere (`pieceAt … false`). -/
def callsAt (p : ModelPart) : ℕ := if p = .head then 2 else 1

/-- What each census site is, as one test. -/
def siteOk (x : ℕ × ModelPart × ℕ × ℕ × String) : Bool :=
  FlashVerify.Census.proofParts[x.1]? == some x.2.1 &&
    (orderOf x.2.1)[x.2.2.1]? == some (x.2.2.2.1, x.2.2.2.2) &&
    (kindsBeforeBatching x.2.1 (x.1 == 0))[x.2.2.2.1]? == some KindName.K3 &&
    (x.2.2.2.2 == "objects" || x.2.2.2.2 == "guests" ||
      (x.2.2.2.2 == "planes" && x.2.1 != .layers && x.2.2.2.1 == callsAt x.2.1))

theorem k3Sites_count : k3Sites.length = 113 := by decide +kernel

/-- **Every one of the 113 sites**: its link's part, order entry and K3 block are as listed, and its
name is "objects" or "guests", or "planes" at the calls' block of an attention or head link. -/
theorem k3Sites_ok : k3Sites.all siteOk = true := by decide +kernel

/-- Every K3 site of a census link is listed. -/
theorem k3Sites_complete {l j h : ℕ} {p : ModelPart} {nm : String}
    (hp : FlashVerify.Census.proofParts[l]? = some p) (ho : (orderOf p)[j]? = some (h, nm))
    (hk : (kindsBeforeBatching p (l == 0))[h]? = some KindName.K3) : (l, p, j, h, nm) ∈ k3Sites := by
  simp only [k3Sites, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists]
  refine ⟨p, l, List.mem_zipIdx_iff_getElem?.2 hp, h, nm, j, ⟨List.mem_zipIdx_iff_getElem?.2 ho, ?_⟩,
    rfl⟩
  simp [hk]

theorem siteOk_of_mem {x : ℕ × ModelPart × ℕ × ℕ × String} (hx : x ∈ k3Sites) : siteOk x = true :=
  List.all_eq_true.1 k3Sites_ok x hx

/-- **The census instance**: at each of the 113 sites `(l, p, j, h, nm)`, a message for run `j` of
link `l` with `Spec`'s claims, the link's test, the count and the decode carries CL-1's `FactB true`. -/
theorem census_factB {x : ℕ × ModelPart × ℕ × ℕ × String} (hx : x ∈ k3Sites)
    (hL : linkAt H x.1 x.2.1 = some Lk)
    (hB : H.block (addr x.1 x.2.2.2.1) = theStated claim readers X codes shape (addr x.1 x.2.2.2.1))
    {m : ClaimAppend} (hm : m.run = x.2.2.1) {s s' : S} {ys : List Claim}
    (hS : Spec claim readers X (addr x.1 x.2.2.2.1) x.2.2.2.2 s ys s')
    (he : H.each x.1 (x.2.2.2.1, x.2.2.2.2) ys s' = .ok ())
    (hn : m.k = ys.length) (hd : decClaims m.k m.items = some (ys, [])) :
    m.FactB true Lk.each Lk.hear Lk.order s ys s' := by
  have hok := siteOk_of_mem hx
  simp only [siteOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨-, ho⟩, hk⟩, -⟩ := hok
  exact site_factB hL hB hk (by rw [hm]; exact ho) hS he hn hd

end FlashVerify.Lane.Lookup.K3Claims
