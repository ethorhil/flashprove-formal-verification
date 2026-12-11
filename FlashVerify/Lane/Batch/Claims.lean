import FlashVerify.Log.Split
import FlashVerify.Lane.Batch.Codec
import FlashVerify.Compose.Laws
import Johnson.Desc.Claim

/-!
# CL-1: the shared claim ledger (docs/lane-notes/CL-0.md, section 4; review 8 Nov, step4-status.md)

The pending claims of a link's claim phase (`Contract.claimSeq`, state `List Cl × S`, `Cl` =
upstream's `Desc.Claim`) go from the claim runs (K3, K4, K5, K6, K8, K11) to one reader (K9's
`addList`). Everything is generic in the record `S`, the blocks `bs`, the order and the test `each`;
the link instance is `claimsInBy L.each L.hear L.order`. Readers, the generic `Codec` and the
`canonE` lemmas for upstream's field operations are in `Lane/Batch/Codec.lean`.

**Transport (review item (d)), corrected by CL-1e:** the pending list never crosses a cut (the
claim phase runs inside K9's batching block, contract 16.2 rule 0, so `x.1 = []` at every cut),
and the in-chunk channel (`ClaimPos`, `channel_read`) carries it inside chunk C. **But claim data
does cross B/C:** K3a's claims are built at its hearing (`Heard.rows`, chunk B), and K4-front's
are a function of chunk-B state (`Own`, `vp`). Under the lead's option (b) these 532 claims cross
as a plan skeleton plus a value blob (`Lane/Batch/ClaimSplit.lean`: `skel`/`vals`/`rebuild`,
`ValCut`, `valRead`, `skeleton_of_plan`). The hash-chained log (`ClaimCut`, `ClaimLog`,
`withClaimsState`) stays for a schedule that cuts the claim phase; `valLog_read` is its value-only
form, and its pieces are what K13's pile log reuses.

## Exported names and guarantees

**1. Encoding** (flat, self-delimiting; counts in the heads; `Codec Cl` = `claimCodec`):
* `encClaim c`: head `[eqFirst', #ents, #slots, #runs] ++ cellsE const` (7 cells), then per `Ent`
  `[tree,row,idx] ++ cellsE coef` (6), per slot `[slot] ++ cellsE coef` (4), per `Run2`
  `[tree,row,first,w0,n,#w] ++ cellsE coef ++ w.flatMap cellsE` (9 + 3·#w). `eqFirst' = 0` for
  `none`, `f + 1` for `some f`. `encClaims xs = xs.flatMap encClaim` (`= claimCodec.encL`).
* `canonCl` / `canonCls`: every number and count below `P`, every `E` canonical. Decidable.
* `decClaim_enc` (`canonCl c → decClaim (encClaim c ++ r) = some (c, r)`), `decClaims_enc`;
  **`decClaim_dec`** / `dec_canon` (what decodes is canonical and the stream starts with its
  cells), `decClaims_dec`; `decAllClaims` (decode to the end, no count) with `decAllClaims_enc`,
  `decAllClaims_dec`; `encClaim_prefix`, `encClaims_inj`, `encClaims_append`.

**2. Cut cells (log transport)**: `ClaimCut` (21 cells), `ClaimCut.Holds`, `holds_unique`;
`ClaimLog` (22, in-chunk, with `run`); `withClaimsSplit`, `withClaimsState`, `withClaimsState_rel`;
`claimSplit` (m = 1).

**3. `ClaimAppend`** (lane → ledger), `{run, base, k, items}`, cells `ClaimAppendC`:
* `ClaimLedger {log, nCl, run}`, `accepts` (run = counter, base = nCl), `push`.
* **Per run, with a `logged` flag** (K8-7's bypass; upstream's `orderOf` puts `K8.equations`
  mid-order): `pushB b` (a bypassing run counts its claims and moves the counter, appends nothing),
  `ClaimLedger.InvR logged ys L x` (`x.1 = claimsUpTo ys L.run`, `L.log = encClaims (loggedUpTo …)`,
  canonical, `L.nCl = x.1.length`), `ClaimAppend.RunFact` (the run part), `FactB b`,
  **`append_stepR`**, `append_completesR`, `afterB`, **`claimsInBy_of_appendsR`**, `holds_invR`.
* All runs logged (the first interface, kept): `Inv`, `Fact`, `append_step`, `append_completes`,
  `after`, `claimsInBy_of_appends`, `link_claims_of_appends`, `holds_inv`; `InvR.inv`,
  `Fact.factB`, `afterB_all`, `pushB_true` tie them to the per-run forms.
* **`Fact.ofDec`** / `FactB.ofDec`: the lane proves the run part and that its items decode to the
  run's claims; canonicity comes from decoding.
* The ledger part of a chunk: `LedgerSpec`/`LedgerSpecB` (log), `PosSpecB` (channel);
  `accepts_of_cells`, **`ClaimLog.holds_push`**, `ClaimPos.holds_push`; the one-shot glue
  **`claim_chunk_step`** / `claim_chunk_completes`.

**4. `ClaimRead`** (K9): `read_step`, `read_end`; channel: `ClaimAppend.posCells`,
`pushB_zipIdx`, **`channel_read`** (pulls balancing the pushes give the log), **`claimRead_channel`**;
log: `readDigest`, `claimRead`.

**5. After-checks**: only the counter `AfterCounter.runAfter` (1 cell). `AfterFact`,
`afterStep_of_fact`, `after_completes`, **`afterIn_of_facts`**.
-/

namespace FlashVerify.Lane.Batch

open FlashVerify.Contract
open FlashVerify.Compose (claimSeq_runs_iff afterSeq_runs_iff)
open FlashVerify.Log (chunks10 blockBytes canonE cellsE streamOf_inj splitOf readSeq
  readSeq_runs_iff logDigestC_eq)
open FlashVerify.Narrow (Word)
open OnBytes (E)
open OnBytes.Model (Ent Aff Run2)
open VerifiableInference.Desc (Block Link claimsInStep claimsInBy afterIn named)

/-- Upstream's claim (`Johnson/Desc/Claim.lean:44`). -/
abbrev Cl : Type := VerifiableInference.Desc.Claim

/-! ## 1. The encoding -/

/-- `eqFirst` as a number: 0 for `none`, `f + 1` for `some f`. -/
def encOpt : Option ℕ → ℕ
  | none => 0
  | some f => f + 1

def encEnt (e : Ent) : List (F P) :=
  [(e.tree : F P), (e.row : F P), (e.idx : F P)] ++ cellsE e.coef

def encSlot (s : ℕ × E) : List (F P) := (s.1 : F P) :: cellsE s.2

def encRun (r : Run2) : List (F P) :=
  [(r.tree : F P), (r.row : F P), (r.first : F P), (r.w0 : F P), (r.n : F P), (r.w.size : F P)] ++
    cellsE r.coef ++ r.w.toList.flatMap cellsE

/-- **One claim as cells**: head (7 cells), entries, slots, runs. -/
def encClaim (c : Cl) : List (F P) :=
  [(encOpt c.eqFirst : F P), (c.form.ents.size : F P), (c.form.slots.size : F P),
      (c.runs.size : F P)] ++ cellsE c.form.const ++ c.form.ents.toList.flatMap encEnt ++
    c.form.slots.toList.flatMap encSlot ++ c.runs.toList.flatMap encRun

/-- **The claim stream**: the claims' cells one after the other. -/
def encClaims (xs : List Cl) : List (F P) := xs.flatMap encClaim

def canonEnt (e : Ent) : Prop := e.tree < P ∧ e.row < P ∧ e.idx < P ∧ canonE e.coef

def canonSlot (s : ℕ × E) : Prop := s.1 < P ∧ canonE s.2

def canonRun (r : Run2) : Prop :=
  r.tree < P ∧ r.row < P ∧ r.first < P ∧ r.w0 < P ∧ r.n < P ∧ r.w.size < P ∧ canonE r.coef ∧
    ∀ e ∈ r.w.toList, canonE e

/-- **A canonical claim**: every number below `P`, every element canonical. -/
def canonCl (c : Cl) : Prop :=
  encOpt c.eqFirst < P ∧ c.form.ents.size < P ∧ c.form.slots.size < P ∧ c.runs.size < P ∧
    canonE c.form.const ∧ (∀ e ∈ c.form.ents.toList, canonEnt e) ∧
    (∀ s ∈ c.form.slots.toList, canonSlot s) ∧ ∀ r ∈ c.runs.toList, canonRun r

def canonCls (xs : List Cl) : Prop := ∀ c ∈ xs, canonCl c

instance (e : Ent) : Decidable (canonEnt e) := by unfold canonEnt; infer_instance
instance (s : ℕ × E) : Decidable (canonSlot s) := by unfold canonSlot; infer_instance
instance (r : Run2) : Decidable (canonRun r) := by unfold canonRun; infer_instance
instance (c : Cl) : Decidable (canonCl c) := by unfold canonCl; infer_instance
instance (xs : List Cl) : Decidable (canonCls xs) := by unfold canonCls; infer_instance

/-! ### The decoder -/

def decOpt (n : ℕ) : Option ℕ := if n = 0 then none else some (n - 1)

def rdEnt : Rd Ent := fun l =>
  (rdN l).bind fun a => (rdN a.2).bind fun b => (rdN b.2).bind fun c => (rdE c.2).map fun d =>
    ({ tree := a.1, row := b.1, idx := c.1, coef := d.1 }, d.2)

def rdSlot : Rd (ℕ × E) := fun l =>
  (rdN l).bind fun a => (rdE a.2).map fun b => ((a.1, b.1), b.2)

def rdRun : Rd Run2 := fun l =>
  (rdN l).bind fun t => (rdN t.2).bind fun rw => (rdN rw.2).bind fun f => (rdN f.2).bind fun w0 =>
  (rdN w0.2).bind fun n => (rdN n.2).bind fun nw => (rdE nw.2).bind fun co =>
  (rdList rdE nw.1 co.2).map fun ws =>
    ({ tree := t.1, row := rw.1, first := f.1, coef := co.1, w := Array.mk ws.1, w0 := w0.1,
       n := n.1 }, ws.2)

/-- **The claim decoder.** -/
def decClaim : Rd Cl := fun l =>
  (rdN l).bind fun q => (rdN q.2).bind fun ne => (rdN ne.2).bind fun ns => (rdN ns.2).bind fun nr =>
  (rdE nr.2).bind fun k => (rdList rdEnt ne.1 k.2).bind fun es =>
  (rdList rdSlot ns.1 es.2).bind fun ss => (rdList rdRun nr.1 ss.2).map fun rs =>
    ({ form := { ents := Array.mk es.1, slots := Array.mk ss.1, const := k.1 },
       runs := Array.mk rs.1, eqFirst := decOpt q.1 }, rs.2)

/-- `n` claims. -/
def decClaims (n : ℕ) : Rd (List Cl) := rdList decClaim n

theorem rdEnt_enc {e : Ent} (h : canonEnt e) (r : List (F P)) : rdEnt (encEnt e ++ r) = some (e, r) := by
  obtain ⟨tree, row, idx, coef⟩ := e
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [encEnt, rdEnt, List.cons_append, List.nil_append, rdN_cons h1,
    rdN_cons h2, rdN_cons h3, Option.bind_some, rdE_cellsE h4, Option.map_some]

theorem rdSlot_enc {s : ℕ × E} (h : canonSlot s) (r : List (F P)) :
    rdSlot (encSlot s ++ r) = some (s, r) := by
  obtain ⟨a, b⟩ := s
  obtain ⟨h1, h2⟩ := h
  simp only [encSlot, rdSlot, List.cons_append, rdN_cons h1, Option.bind_some, rdE_cellsE h2,
    Option.map_some]

theorem rdRun_enc {x : Run2} (h : canonRun x) (r : List (F P)) : rdRun (encRun x ++ r) = some (x, r) := by
  obtain ⟨tree, row, first, coef, ⟨wl⟩, w0, n⟩ := x
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hw := rdList_enc rdE cellsE wl (fun e he r => rdE_cellsE (h8 e he) r) r
  simp only [encRun, rdRun, List.cons_append, List.nil_append, List.append_assoc, rdN_cons h1,
    rdN_cons h2, rdN_cons h3, rdN_cons h4, rdN_cons h5, rdN_cons h6, Option.bind_some,
    rdE_cellsE h7]
  simp only [size_mk'] at *
  rw [hw]
  rfl

theorem decOpt_encOpt (q : Option ℕ) : decOpt (encOpt q) = q := by
  cases q <;> simp [encOpt, decOpt]

/-- **One claim decodes from the front of any stream** (prefix-free). -/
theorem decClaim_enc {c : Cl} (h : canonCl c) (r : List (F P)) :
    decClaim (encClaim c ++ r) = some (c, r) := by
  obtain ⟨⟨⟨es⟩, ⟨ss⟩, k⟩, ⟨rs⟩, q⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have he := rdList_enc rdEnt encEnt es (fun e he r => rdEnt_enc (h6 e he) r)
  have hs := rdList_enc rdSlot encSlot ss (fun e he r => rdSlot_enc (h7 e he) r)
  have hr := rdList_enc rdRun encRun rs (fun e he r => rdRun_enc (h8 e he) r)
  simp only [size_mk'] at h2 h3 h4
  simp only [encClaim, decClaim, List.cons_append, List.nil_append, List.append_assoc,
    size_mk', rdN_cons h1, rdN_cons h2, rdN_cons h3, rdN_cons h4, Option.bind_some,
    rdE_cellsE h5]
  rw [he, Option.bind_some, hs, Option.bind_some, hr, Option.map_some, decOpt_encOpt]

/-- `n` claims decode from the front of the stream. -/
theorem decClaims_enc {xs : List Cl} (h : canonCls xs) (r : List (F P)) :
    decClaims xs.length (encClaims xs ++ r) = some (xs, r) :=
  rdList_enc decClaim encClaim xs (fun c hc r => decClaim_enc (h c hc) r) r

/-- One claim's cells fix the claim and the rest of the stream. -/
theorem encClaim_prefix {c c' : Cl} (h : canonCl c) (h' : canonCl c') {r r' : List (F P)}
    (he : encClaim c ++ r = encClaim c' ++ r') : c = c' ∧ r = r' := by
  have := (decClaim_enc h r).symm.trans ((congrArg decClaim he).trans (decClaim_enc h' r'))
  simpa only [Option.some.injEq, Prod.mk.injEq] using this

theorem encClaims_append (xs ys : List Cl) : encClaims (xs ++ ys) = encClaims xs ++ encClaims ys :=
  List.flatMap_append

theorem encClaims_nil : encClaims [] = [] := rfl

/-- **The stream fixes the claims** (canonical lists). -/
theorem encClaims_inj : ∀ (xs ys : List Cl), canonCls xs → canonCls ys →
    encClaims xs = encClaims ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [encClaims, encClaim] at h
  | _ :: _, [], _, _, h => by simp [encClaims, encClaim] at h
  | c :: xs, c' :: ys, h1, h2, h => by
    simp only [encClaims, List.flatMap_cons] at h
    obtain ⟨e1, e2⟩ := encClaim_prefix (h1 c List.mem_cons_self) (h2 c' List.mem_cons_self) h
    rw [e1, encClaims_inj xs ys (fun x hx => h1 x (List.mem_cons_of_mem c hx))
      (fun x hx => h2 x (List.mem_cons_of_mem c' hx)) e2]

theorem canonCls_append {xs ys : List Cl} (h1 : canonCls xs) (h2 : canonCls ys) :
    canonCls (xs ++ ys) := fun c hc => (List.mem_append.1 hc).elim (h1 c) (h2 c)

/-! ### What decodes is canonical (review item (c)) -/

theorem rdEnt_dec {l : List (F P)} {e : Ent} {r : List (F P)} (h : rdEnt l = some (e, r)) :
    canonEnt e ∧ l = encEnt e ++ r := by
  simp only [rdEnt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
  obtain ⟨a, l1, h1, b, l2, h2, c, l3, h3, d, l4, h4, he⟩ := h
  obtain ⟨a1, rfl⟩ := rdN_dec h1
  obtain ⟨b1, rfl⟩ := rdN_dec h2
  obtain ⟨c1, rfl⟩ := rdN_dec h3
  obtain ⟨d1, rfl⟩ := rdE_dec h4
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨⟨a1, b1, c1, d1⟩, by simp [encEnt]⟩

theorem rdSlot_dec {l : List (F P)} {s : ℕ × E} {r : List (F P)} (h : rdSlot l = some (s, r)) :
    canonSlot s ∧ l = encSlot s ++ r := by
  simp only [rdSlot, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
  obtain ⟨a, l1, h1, b, l2, h2, he⟩ := h
  obtain ⟨a1, rfl⟩ := rdN_dec h1
  obtain ⟨b1, rfl⟩ := rdE_dec h2
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨⟨a1, b1⟩, by simp [encSlot]⟩

theorem rdRun_dec {l : List (F P)} {x : Run2} {r : List (F P)} (h : rdRun l = some (x, r)) :
    canonRun x ∧ l = encRun x ++ r := by
  simp only [rdRun, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
  obtain ⟨t, l1, h1, rw, l2, h2, f, l3, h3, w0, l4, h4, n, l5, h5, nw, l6, h6, co, l7, h7,
    ws, l8, h8, he⟩ := h
  obtain ⟨t1, rfl⟩ := rdN_dec h1
  obtain ⟨r1, rfl⟩ := rdN_dec h2
  obtain ⟨f1, rfl⟩ := rdN_dec h3
  obtain ⟨w1, rfl⟩ := rdN_dec h4
  obtain ⟨n1, rfl⟩ := rdN_dec h5
  obtain ⟨nw1, rfl⟩ := rdN_dec h6
  obtain ⟨co1, rfl⟩ := rdE_dec h7
  obtain ⟨ws1, rfl, hlen⟩ := rdList_dec rdE cellsE canonE (fun _ _ _ h => rdE_dec h) _ _ _ _ h8
  subst hlen
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨⟨t1, r1, f1, w1, n1, nw1, co1, ws1⟩, by simp [encRun]⟩

theorem encOpt_decOpt (q : ℕ) : encOpt (decOpt q) = q := by
  unfold decOpt
  split
  · rename_i h; simp [encOpt, h]
  · rename_i h; simp only [encOpt]; omega

/-- **What the claim decoder returns is canonical**, and the stream starts with its cells. -/
theorem decClaim_dec {l : List (F P)} {c : Cl} {r : List (F P)} (h : decClaim l = some (c, r)) :
    canonCl c ∧ l = encClaim c ++ r := by
  simp only [decClaim, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
  obtain ⟨q, l1, h1, ne, l2, h2, ns, l3, h3, nr, l4, h4, k, l5, h5, es, l6, h6, ss, l7, h7,
    rs, l8, h8, he⟩ := h
  obtain ⟨q1, rfl⟩ := rdN_dec h1
  obtain ⟨ne1, rfl⟩ := rdN_dec h2
  obtain ⟨ns1, rfl⟩ := rdN_dec h3
  obtain ⟨nr1, rfl⟩ := rdN_dec h4
  obtain ⟨k1, rfl⟩ := rdE_dec h5
  obtain ⟨es1, rfl, hes⟩ := rdList_dec rdEnt encEnt canonEnt (fun _ _ _ h => rdEnt_dec h) _ _ _ _ h6
  obtain ⟨ss1, rfl, hss⟩ := rdList_dec rdSlot encSlot canonSlot (fun _ _ _ h => rdSlot_dec h) _ _ _ _ h7
  obtain ⟨rs1, rfl, hrs⟩ := rdList_dec rdRun encRun canonRun (fun _ _ _ h => rdRun_dec h) _ _ _ _ h8
  subst hes hss hrs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨⟨by rw [encOpt_decOpt]; exact q1, ne1, ns1, nr1, k1, es1, ss1, rs1⟩, ?_⟩
  simp [encClaim, encOpt_decOpt]

/-- The decoder's image is canonical. -/
theorem dec_canon {l : List (F P)} {c : Cl} {r : List (F P)} (h : decClaim l = some (c, r)) :
    canonCl c :=
  (decClaim_dec h).1

/-- **The claims' codec** (`Codec`): the generic list laws apply (`encClaims = claimCodec.encL`,
`decClaims = claimCodec.decL`). -/
def claimCodec : Codec Cl where
  enc := encClaim
  dec := decClaim
  canon := canonCl
  dec_enc := fun _ h r => decClaim_enc h r
  dec_canon := fun _ _ _ h => decClaim_dec h
  enc_ne := fun _ => by simp [encClaim]

theorem encClaims_eq : encClaims = claimCodec.encL := rfl

theorem decClaims_eq : decClaims = claimCodec.decL := rfl

/-- `n` claims decoded: canonical, and the stream starts with their cells. -/
theorem decClaims_dec {n : ℕ} {l : List (F P)} {xs : List Cl} {r : List (F P)}
    (h : decClaims n l = some (xs, r)) : canonCls xs ∧ l = encClaims xs ++ r ∧ xs.length = n :=
  claimCodec.decL_dec h

/-- The whole stream decoded, with no count. -/
def decAllClaims (l : List (F P)) : Option (List Cl) := claimCodec.decAll l.length l

theorem decAllClaims_enc {xs : List Cl} (h : canonCls xs) : decAllClaims (encClaims xs) = some xs :=
  claimCodec.decAll_self h

theorem decAllClaims_dec {l : List (F P)} {xs : List Cl} (h : decAllClaims l = some xs) :
    canonCls xs ∧ l = encClaims xs :=
  claimCodec.decAll_dec _ _ _ h

/-! ## 2. The state part -/

/-- The closed blocks of a stream as bytes (the log's input). -/
def blocksOf (log : List (F P)) : List ByteArray := (chunks10 log).1.map blockBytes

/-- **The claim log at a cut** (21 cells): the digest as four words, the closed-block count, the
open block and its length, the claim count. -/
structure ClaimCut (F : Type) where
  dig : Vector (Word F) 4
  cnt : F
  tail : Vector F 10
  tlen : F
  nCl : F
deriving ProvableStruct

theorem claimCut_size : ProvableType.size ClaimCut = 21 := rfl

def ClaimCut.digB (x : ClaimCut (F P)) : ByteArray :=
  Transcript.Call.wordsBA (x.dig.toList.map Word.toU)

def ClaimCut.tailL (x : ClaimCut (F P)) : List (F P) := x.tail.toList.take x.tlen.val

/-- **The cells stand for the stream `log` and the count `n`** (in `logRel`'s order). -/
def ClaimCut.Holds (x : ClaimCut (F P)) (log : List (F P)) (n : ℕ) : Prop :=
  x.digB = logDigest (blocksOf log) ∧ (blocksOf log).length = x.cnt.val ∧
    (chunks10 log).2 = x.tailL ∧ n = x.nCl.val

/-- One cell state, one stream and count, or a collision. -/
theorem ClaimCut.holds_unique {x : ClaimCut (F P)} {l l' : List (F P)} {n n' : ℕ}
    (h : x.Holds l n) (h' : x.Holds l' n') : (l = l' ∧ n = n') ∨ HashCollision := by
  rcases logDigest_inj_or_collision (h.2.1.trans h'.2.1.symm) (h.1.symm.trans h'.1) with he | hc
  · exact Or.inl ⟨streamOf_inj he (h.2.2.1.trans h'.2.2.1.symm), h.2.2.2.trans h'.2.2.2.symm⟩
  · exact Or.inr hc

/-- **The claim log inside a chunk** (22 cells): the cut cells and the order counter. -/
structure ClaimLog (F : Type) where
  cut : ClaimCut F
  run : F
deriving ProvableStruct

theorem claimLog_size : ProvableType.size ClaimLog = 22 := rfl

variable {S C : Type} {m : ℕ}

/-- **A record split plus the claim log** (log index 0). Non-canonical claim lists keep the whole
state as core (as `Log.splitOf`), so the split is one to one on all states. -/
def withClaimsSplit (sp : LogSplit S C m) : LogSplit (List Cl × S) ((C × ℕ) ⊕ (List Cl × S)) (m + 1) where
  core x := if canonCls x.1 then .inl (sp.core x.2, x.1.length) else .inr x
  closed x := Fin.cons (blocksOf (encClaims x.1)) (sp.closed x.2)
  tail x := Fin.cons (chunks10 (encClaims x.1)).2 (sp.tail x.2)
  inj x x' hc hcl ht := by
    obtain ⟨xs, s⟩ := x
    obtain ⟨xs', s'⟩ := x'
    dsimp only at hc hcl ht
    obtain ⟨hcl1, hcl2⟩ := Fin.cons_inj.1 hcl
    obtain ⟨ht1, ht2⟩ := Fin.cons_inj.1 ht
    by_cases h1 : canonCls xs <;> by_cases h2 : canonCls xs'
    · rw [if_pos h1, if_pos h2] at hc
      have hs := sp.inj s s' (Prod.mk.inj (Sum.inl.inj hc)).1 hcl2 ht2
      rw [encClaims_inj xs xs' h1 h2 (streamOf_inj hcl1 ht1), hs]
    · rw [if_pos h1, if_neg h2] at hc; cases hc
    · rw [if_neg h1, if_pos h2] at hc; cases hc
    · rw [if_neg h1, if_neg h2] at hc; exact Sum.inr.inj hc

/-- The cells' view of the logs, the claim log at index 0. -/
def withClaimsView (v : LogView m) (x : ClaimCut (F P)) : LogView (m + 1) :=
  ⟨Fin.cons x.digB v.dig, Fin.cons x.cnt.val v.cnt, Fin.cons x.tailL v.tail⟩

/-- **The claim phase's logged state**: the record's cells and the claim cut cells. -/
def withClaimsState (ls : Ledger.LogStateFor S C m) :
    Ledger.LogStateFor (List Cl × S) ((C × ℕ) ⊕ (List Cl × S)) (m + 1) where
  Cells := ProvablePair ls.Cells ClaimCut
  abs x := .inl (ls.abs x.1, x.2.nCl.val)
  view x := withClaimsView (ls.view x.1) x.2
  split := withClaimsSplit ls.split

/-- **What the claim phase's relation says**: canonical claims, the record by its own relation, and
the claim cells standing for the claims' stream and count. -/
theorem withClaimsState_rel (ls : Ledger.LogStateFor S C m) (c : ls.Cells (F P))
    (cc : ClaimCut (F P)) (xs : List Cl) (s : S) :
    (withClaimsState ls).rel.Rel ((c, cc) : ProvablePair ls.Cells ClaimCut (F P)) (xs, s) ↔
      canonCls xs ∧ ls.rel.Rel c s ∧ cc.Holds (encClaims xs) xs.length := by
  simp only [Ledger.LogStateFor.rel, StateRelR.ofLogs]
  unfold logRel
  simp only [withClaimsState, withClaimsSplit, withClaimsView, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, ClaimCut.Holds]
  by_cases h : canonCls xs
  · simp only [h, if_true, Sum.inl.injEq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h4⟩, h3.1, h3.2.1, h3.2.2, h2⟩
    · rintro ⟨⟨h1, h4⟩, h3a, h3b, h3c, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨h3a, h3b, h3c⟩, h4⟩
  · simp only [h, if_false, reduceCtorEq, false_and]

/-- The record with a compact core only (`Log.splitOf`, one log): core the record's compact core
and the claim count. -/
def claimCompact (compact : S → Option C) (x : List Cl × S) : Option (C × ℕ) :=
  if canonCls x.1 then (compact x.2).map fun c => (c, x.1.length) else none

theorem claimCompact_inj (compact : S → Option C)
    (hinj : ∀ s s' c, compact s = some c → compact s' = some c → s = s') :
    ∀ x x' c, claimCompact compact x = some c → claimCompact compact x' = some c →
      encClaims x.1 = encClaims x'.1 → x = x' := by
  rintro ⟨xs, s⟩ ⟨xs', s'⟩ ⟨c, n⟩ h h' he
  unfold claimCompact at h h'
  by_cases h1 : canonCls xs
  · by_cases h2 : canonCls xs'
    · rw [if_pos h1] at h
      rw [if_pos h2] at h'
      obtain ⟨c1, hc1, e1⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨c2, hc2, e2⟩ := Option.map_eq_some_iff.1 h'
      simp only [Prod.mk.injEq] at e1 e2
      rw [e1.1] at hc1
      rw [e2.1] at hc2
      rw [encClaims_inj xs xs' h1 h2 he, hinj s s' c hc1 hc2]
    · rw [if_neg h2] at h'; cases h'
  · rw [if_neg h1] at h; cases h

/-- **The claim phase's split from a compact record core** (m = 1). -/
def claimSplit (compact : S → Option C)
    (hinj : ∀ s s' c, compact s = some c → compact s' = some c → s = s') :
    LogSplit (List Cl × S) ((C × ℕ) ⊕ (List Cl × S)) 1 :=
  splitOf (claimCompact compact) (fun x => encClaims x.1) (claimCompact_inj compact hinj)

/-! ## 3. `ClaimAppend`: a claim run's message -/

/-- The ledger's value: the stream so far, the claim count, the order counter. -/
structure ClaimLedger where
  log : List (F P)
  nCl : ℕ
  run : ℕ

/-- The empty ledger at the start of the claim phase. -/
def ClaimLedger.init : ClaimLedger := ⟨[], 0, 0⟩

/-- **The message of one claim run**: its index in the order, the claim count it was handed, its
number of claims, and its claims' cells (witness). -/
structure ClaimAppend where
  run : ℕ
  base : ℕ
  k : ℕ
  items : List (F P)

/-- The ledger takes a message for its own counter and count. -/
def ClaimLedger.accepts (L : ClaimLedger) (m : ClaimAppend) : Prop := m.run = L.run ∧ m.base = L.nCl

/-- **The ledger after a message**: the items appended, the count grown by `k`, the counter on. -/
def ClaimLedger.push (L : ClaimLedger) (m : ClaimAppend) : ClaimLedger :=
  ⟨L.log ++ m.items, L.nCl + m.k, L.run + 1⟩

/-- The ledger stands for the claims so far. -/
def ClaimLedger.Inv (L : ClaimLedger) (x : List Cl × S) : Prop :=
  canonCls x.1 ∧ L.log = encClaims x.1 ∧ L.nCl = x.1.length

theorem ClaimLedger.init_inv (s : S) : ClaimLedger.init.Inv (([] : List Cl), s) :=
  ⟨fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩

/-- **What a claim lane proves for its message** (chunk-local): its run is `order[m.run]`; that
run, handed the count `m.base`, goes from `s` to claims `ys` and record `s'`; the test behind it
passes; the items are `ys`'s cells and `k` its length; `ys` is canonical. -/
def ClaimAppend.Fact (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (m : ClaimAppend) (s : S) (ys : List Cl)
    (s' : S) : Prop :=
  (∃ o, order[m.run]? = some o ∧ ∃ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run ∧
    run m.base s = .ok (ys, s') ∧ each o ys s' = .ok ()) ∧
  canonCls ys ∧ m.items = encClaims ys ∧ m.k = ys.length

variable {each : ℕ × String → List Cl → S → Except String Unit} {bs : List (Block S Cl)}
  {order : List (ℕ × String)}

/-- **One message**: the ledger's acceptance and the lane's fact give upstream's claim step, and
the pushed ledger stands for the longer list. -/
theorem append_step {L : ClaimLedger} {x : List Cl × S} {m : ClaimAppend} {ys : List Cl} {s' : S}
    (hI : L.Inv x) (ha : L.accepts m) (hf : m.Fact each bs order x.2 ys s') :
    L.run < order.length ∧ claimStep each bs order L.run x = some (x.1 ++ ys, s') ∧
      (L.push m).Inv (x.1 ++ ys, s') ∧ (L.push m).run = L.run + 1 := by
  obtain ⟨⟨o, ho, run, hl, hr, he⟩, hc, hi, hk⟩ := hf
  obtain ⟨hc0, hlog, hn⟩ := hI
  rw [ha.1] at ho
  refine ⟨(List.getElem?_eq_some_iff.1 ho).1, ?_, ⟨canonCls_append hc0 hc, ?_, ?_⟩, rfl⟩
  · unfold claimStep
    rw [ho]
    show (claimsInStep each bs x o).toOption = _
    unfold claimsInStep
    rw [hl, show x.1.length = m.base by rw [ha.2, hn]]
    simp only [named, Except.bind, hr, he]
    rfl
  · show L.log ++ m.items = _
    rw [hlog, hi, encClaims_append]
  · show L.nCl + m.k = _
    rw [hn, hk, List.length_append]

/-- `append_step` as a row rule on `claimSeq` (`SeqSpec.completes_step`). -/
theorem append_completes {L : ClaimLedger} {x : List Cl × S} {m : ClaimAppend} {ys : List Cl}
    {s' : S} {xEnd : List Cl × S} (hI : L.Inv x) (ha : L.accepts m) (hf : m.Fact each bs order x.2 ys s')
    (h : (claimSeq each bs order).Completes (L.run + 1) (x.1 ++ ys, s') xEnd) :
    (claimSeq each bs order).Completes L.run x xEnd :=
  let hs := append_step hI ha hf
  SeqSpec.completes_step _ (w := ()) hs.1 hs.2.1 h

/-- A sequence whose every step from `k` on goes `st k → st (k + 1)` completes from `k`. -/
theorem completes_of_steps (Q : SeqSpec) (st : ℕ → Q.σ) (w : ∀ k, Q.ω k)
    (h : ∀ k, k < Q.len → Q.step k (st k) (w k) = some (st (k + 1))) :
    ∀ n k, k + n = Q.len → Q.Completes k (st k) (st Q.len)
  | 0, k, hk => by
    rw [Nat.add_zero] at hk
    subst hk
    exact SeqSpec.completes_end Q _
  | n + 1, k, hk => SeqSpec.completes_step Q (by omega) (h k (by omega))
      (completes_of_steps Q st w h n (k + 1) (by omega))

/-- The ledger after the first `k` messages. -/
def ClaimLedger.after (ms : ℕ → ClaimAppend) : ℕ → ClaimLedger
  | 0 => ClaimLedger.init
  | k + 1 => (ClaimLedger.after ms k).push (ms k)

/-- The claims of the first `k` runs. -/
def claimsUpTo (ys : ℕ → List Cl) (k : ℕ) : List Cl := ((List.range k).map ys).flatten

theorem claimsUpTo_succ (ys : ℕ → List Cl) (k : ℕ) :
    claimsUpTo ys (k + 1) = claimsUpTo ys k ++ ys k := by
  simp only [claimsUpTo, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- **The claim phase from its messages.** Messages accepted in order, each with its lane's fact
at the records `rec k`, give upstream's gatherer: `claimsInBy` returns the concatenated claims and
the last record; the final ledger stands for them, its counter at the order's length. -/
theorem claimsInBy_of_appends (ms : ℕ → ClaimAppend) (rec : ℕ → S) (ys : ℕ → List Cl)
    (ha : ∀ k, k < order.length → (ClaimLedger.after ms k).accepts (ms k))
    (hf : ∀ k, k < order.length → (ms k).Fact each bs order (rec k) (ys k) (rec (k + 1))) :
    claimsInBy each bs order (rec 0) = .ok (claimsUpTo ys order.length, rec order.length) ∧
      (ClaimLedger.after ms order.length).Inv (claimsUpTo ys order.length, rec order.length) ∧
      (ClaimLedger.after ms order.length).run = order.length := by
  have inv : ∀ k, k ≤ order.length →
      (ClaimLedger.after ms k).Inv (claimsUpTo ys k, rec k) ∧ (ClaimLedger.after ms k).run = k := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨ClaimLedger.init_inv (rec 0), rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hI, hr⟩ := ih (by omega)
      have hs := append_step hI (ha k (by omega)) (hf k (by omega))
      rw [claimsUpTo_succ]
      refine ⟨hs.2.2.1, ?_⟩
      show ((ClaimLedger.after ms k).push (ms k)).run = k + 1
      rw [hs.2.2.2, hr]
  have hstep : ∀ k, k < (claimSeq each bs order).len →
      (claimSeq each bs order).step k (claimsUpTo ys k, rec k) () =
        some (claimsUpTo ys (k + 1), rec (k + 1)) := by
    intro k hk
    obtain ⟨hI, hr⟩ := inv k (le_of_lt hk)
    have hs := append_step hI (ha k hk) (hf k hk)
    rw [hr] at hs
    rw [claimsUpTo_succ]
    exact hs.2.1
  have hc := completes_of_steps (claimSeq each bs order) (fun k => (claimsUpTo ys k, rec k))
    (fun _ => ()) hstep order.length 0 (by simp [claimSeq])
  exact ⟨(claimSeq_runs_iff each bs order (rec 0) _).1 hc, inv order.length le_rfl⟩

/-- **At a link**: the gatherer the batching block is handed. -/
theorem link_claims_of_appends (L : Link S Cl) (ms : ℕ → ClaimAppend) (rec : ℕ → S)
    (ys : ℕ → List Cl)
    (ha : ∀ k, k < L.order.length → (ClaimLedger.after ms k).accepts (ms k))
    (hf : ∀ k, k < L.order.length → (ms k).Fact L.each L.hear L.order (rec k) (ys k) (rec (k + 1))) :
    claimsInBy L.each L.hear L.order (rec 0) = .ok (claimsUpTo ys L.order.length, rec L.order.length) :=
  (claimsInBy_of_appends ms rec ys ha hf).1

/-! ### Per run, with a `logged` flag

`logged k`: run `k` of the order writes its claims to the log. A run that bypasses the log (K8-7:
`K8.equations`, which upstream's `orderOf` puts mid-order; its consumer adds them itself) still
counts its claims, so `nCl` grows and later runs' `base` stays `x.1.length`, and it moves the
counter; it appends nothing. The invariant is stated per run: the claims so far are the runs'
claims `ys 0 ++ … ++ ys (run - 1)`, the log is the logged runs' part. With every run logged this is
`ClaimLedger.Inv` (`ClaimLedger.InvR.inv`). -/

/-- The run part of a lane's fact: `order[m.run]` names a run that, handed `m.base`, goes from `s`
to `(ys, s')`, and the test behind it passes. -/
def ClaimAppend.RunFact (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (m : ClaimAppend) (s : S) (ys : List Cl)
    (s' : S) : Prop :=
  ∃ o, order[m.run]? = some o ∧ ∃ run, ((bs[o.1]?).bind fun b => b.claims.lookup o.2) = some run ∧
    run m.base s = .ok (ys, s') ∧ each o ys s' = .ok ()

/-- **The lane's fact for a run with flag `b`**: the run part and the count; the items are the
claims' cells (and the claims canonical) only if the run is logged. -/
def ClaimAppend.FactB (b : Bool) (each : ℕ × String → List Cl → S → Except String Unit)
    (bs : List (Block S Cl)) (order : List (ℕ × String)) (m : ClaimAppend) (s : S) (ys : List Cl)
    (s' : S) : Prop :=
  m.RunFact each bs order s ys s' ∧ m.k = ys.length ∧ (b = true → canonCls ys ∧ m.items = encClaims ys)

/-- A full fact serves a run of either flag. -/
theorem ClaimAppend.Fact.factB {m : ClaimAppend} {s s' : S} {ys : List Cl} (b : Bool)
    (h : m.Fact each bs order s ys s') : m.FactB b each bs order s ys s' :=
  ⟨h.1, h.2.2.2, fun _ => ⟨h.2.1, h.2.2.1⟩⟩

/-- **The lane's fact by decoding** (review item (c)): if the message's items decode to the run's
claims, nothing is left over, the claims are canonical and the items are their cells. The lane
proves only the run part and the decode; `canonCls` comes from `decClaim_dec`. -/
theorem ClaimAppend.Fact.ofDec {m : ClaimAppend} {s s' : S} {ys : List Cl}
    (hR : m.RunFact each bs order s ys s') (hd : decClaims m.k m.items = some (ys, [])) :
    m.Fact each bs order s ys s' := by
  obtain ⟨hc, he, hl⟩ := decClaims_dec hd
  exact ⟨hR, hc, by rw [he, List.append_nil], hl.symm⟩

/-- The same for a run with flag `b` (a bypassing run needs no decode). -/
theorem ClaimAppend.FactB.ofDec {b : Bool} {m : ClaimAppend} {s s' : S} {ys : List Cl}
    (hR : m.RunFact each bs order s ys s') (hk : m.k = ys.length)
    (hd : b = true → decClaims m.k m.items = some (ys, [])) : m.FactB b each bs order s ys s' :=
  ⟨hR, hk, fun hb => let h := decClaims_dec (hd hb); ⟨h.1, by rw [h.2.1, List.append_nil]⟩⟩

/-- The logged runs' claims at run `j`. -/
def loggedYs (logged : ℕ → Bool) (ys : ℕ → List Cl) (j : ℕ) : List Cl :=
  if logged j then ys j else []

/-- The logged claims of the first `k` runs. -/
def loggedUpTo (logged : ℕ → Bool) (ys : ℕ → List Cl) (k : ℕ) : List Cl :=
  claimsUpTo (loggedYs logged ys) k

theorem loggedUpTo_all (ys : ℕ → List Cl) (k : ℕ) : loggedUpTo (fun _ => true) ys k = claimsUpTo ys k :=
  rfl

/-- The ledger after a message of a run with flag `b`. -/
def ClaimLedger.pushB (b : Bool) (L : ClaimLedger) (m : ClaimAppend) : ClaimLedger :=
  ⟨if b then L.log ++ m.items else L.log, L.nCl + m.k, L.run + 1⟩

theorem ClaimLedger.pushB_true (L : ClaimLedger) (m : ClaimAppend) : L.pushB true m = L.push m := rfl

/-- **The per-run invariant**: the claims so far are the runs' claims, the log is the logged runs'
part (canonical), the count is all of them. -/
def ClaimLedger.InvR (logged : ℕ → Bool) (ys : ℕ → List Cl) (L : ClaimLedger) (x : List Cl × S) :
    Prop :=
  x.1 = claimsUpTo ys L.run ∧ canonCls (loggedUpTo logged ys L.run) ∧
    L.log = encClaims (loggedUpTo logged ys L.run) ∧ L.nCl = x.1.length

theorem ClaimLedger.init_invR (logged : ℕ → Bool) (ys : ℕ → List Cl) (s : S) :
    ClaimLedger.init.InvR logged ys (([] : List Cl), s) :=
  ⟨rfl, fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩

/-- With every run logged, the per-run invariant is `Inv`. -/
theorem ClaimLedger.InvR.inv {ys : ℕ → List Cl} {L : ClaimLedger} {x : List Cl × S}
    (h : L.InvR (fun _ => true) ys x) : L.Inv x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [loggedUpTo_all, ← h1] at h2 h3
  exact ⟨h2, h3, h4⟩

/-- **Upstream's claim step from the run part** and the count it was handed. -/
theorem claimStep_of_runFact {x : List Cl × S} {m : ClaimAppend} {ys : List Cl} {s' : S} {k : ℕ}
    (hk : m.run = k) (hb : x.1.length = m.base) (hf : m.RunFact each bs order x.2 ys s') :
    k < order.length ∧ claimStep each bs order k x = some (x.1 ++ ys, s') := by
  obtain ⟨o, ho, run, hl, hr, he⟩ := hf
  rw [hk] at ho
  refine ⟨(List.getElem?_eq_some_iff.1 ho).1, ?_⟩
  unfold claimStep
  rw [ho]
  show (claimsInStep each bs x o).toOption = _
  unfold claimsInStep
  rw [hl, hb]
  simp only [named, Except.bind, hr, he]
  rfl

/-- **One message, per run**: the ledger's acceptance and the lane's fact (flag `logged L.run`)
give upstream's claim step, and the pushed ledger keeps the per-run invariant. -/
theorem append_stepR {logged : ℕ → Bool} {ys : ℕ → List Cl} {L : ClaimLedger} {x : List Cl × S}
    {m : ClaimAppend} {s' : S} (hI : L.InvR logged ys x) (ha : L.accepts m)
    (hf : m.FactB (logged L.run) each bs order x.2 (ys L.run) s') :
    L.run < order.length ∧ claimStep each bs order L.run x = some (x.1 ++ ys L.run, s') ∧
      (L.pushB (logged L.run) m).InvR logged ys (x.1 ++ ys L.run, s') ∧
      (L.pushB (logged L.run) m).run = L.run + 1 := by
  obtain ⟨hR, hk, hb⟩ := hf
  obtain ⟨h1, hc, hlog, hn⟩ := hI
  have hs := claimStep_of_runFact ha.1 (by rw [ha.2, hn]) hR
  refine ⟨hs.1, hs.2, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · show x.1 ++ ys L.run = claimsUpTo ys (L.run + 1)
    rw [claimsUpTo_succ, h1]
  · show canonCls (loggedUpTo logged ys (L.run + 1))
    unfold loggedUpTo
    rw [claimsUpTo_succ]
    refine canonCls_append hc ?_
    unfold loggedYs
    cases hl : logged L.run
    · exact fun _ h => absurd h List.not_mem_nil
    · exact (hb hl).1
  · show (if logged L.run then L.log ++ m.items else L.log) = encClaims (loggedUpTo logged ys (L.run + 1))
    unfold loggedUpTo
    rw [claimsUpTo_succ, encClaims_append]
    unfold loggedYs
    cases hl : logged L.run
    · simp only [Bool.false_eq_true, if_false, encClaims_nil, List.append_nil]
      exact hlog
    · simp only [if_true]
      rw [hlog, (hb hl).2]
      rfl
  · show L.nCl + m.k = (x.1 ++ ys L.run).length
    rw [hn, hk, List.length_append]

/-- `append_stepR` as a row rule on `claimSeq`. -/
theorem append_completesR {logged : ℕ → Bool} {ys : ℕ → List Cl} {L : ClaimLedger}
    {x : List Cl × S} {m : ClaimAppend} {s' : S} {xEnd : List Cl × S} (hI : L.InvR logged ys x)
    (ha : L.accepts m) (hf : m.FactB (logged L.run) each bs order x.2 (ys L.run) s')
    (h : (claimSeq each bs order).Completes (L.run + 1) (x.1 ++ ys L.run, s') xEnd) :
    (claimSeq each bs order).Completes L.run x xEnd :=
  let hs := append_stepR hI ha hf
  SeqSpec.completes_step _ (w := ()) hs.1 hs.2.1 h

/-- The ledger after the first `k` messages, run `j` with flag `logged j`. -/
def ClaimLedger.afterB (logged : ℕ → Bool) (ms : ℕ → ClaimAppend) : ℕ → ClaimLedger
  | 0 => ClaimLedger.init
  | k + 1 => (ClaimLedger.afterB logged ms k).pushB (logged k) (ms k)

theorem ClaimLedger.afterB_all (ms : ℕ → ClaimAppend) :
    ∀ k, ClaimLedger.afterB (fun _ => true) ms k = ClaimLedger.after ms k
  | 0 => rfl
  | k + 1 => by
    show (ClaimLedger.afterB (fun _ => true) ms k).pushB true (ms k) = (ClaimLedger.after ms k).push (ms k)
    rw [ClaimLedger.afterB_all ms k]
    rfl

/-- **The claim phase from its messages, per run.** Messages accepted in order, each with its
lane's fact for its flag, give upstream's gatherer; the final ledger keeps the per-run invariant
(its log the logged runs' claims), its counter at the order's length. -/
theorem claimsInBy_of_appendsR (logged : ℕ → Bool) (ms : ℕ → ClaimAppend) (rec : ℕ → S)
    (ys : ℕ → List Cl)
    (ha : ∀ k, k < order.length → (ClaimLedger.afterB logged ms k).accepts (ms k))
    (hf : ∀ k, k < order.length →
      (ms k).FactB (logged k) each bs order (rec k) (ys k) (rec (k + 1))) :
    claimsInBy each bs order (rec 0) = .ok (claimsUpTo ys order.length, rec order.length) ∧
      (ClaimLedger.afterB logged ms order.length).InvR logged ys
        (claimsUpTo ys order.length, rec order.length) ∧
      (ClaimLedger.afterB logged ms order.length).run = order.length := by
  have inv : ∀ k, k ≤ order.length →
      (ClaimLedger.afterB logged ms k).InvR logged ys (claimsUpTo ys k, rec k) ∧
        (ClaimLedger.afterB logged ms k).run = k := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨ClaimLedger.init_invR logged ys (rec 0), rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hI, hr⟩ := ih (by omega)
      have hs := append_stepR hI (ha k (by omega)) (by rw [hr]; exact hf k (by omega))
      rw [hr] at hs
      rw [claimsUpTo_succ]
      exact ⟨hs.2.2.1, hs.2.2.2⟩
  have hstep : ∀ k, k < (claimSeq each bs order).len →
      (claimSeq each bs order).step k (claimsUpTo ys k, rec k) () =
        some (claimsUpTo ys (k + 1), rec (k + 1)) := by
    intro k hk
    obtain ⟨hI, hr⟩ := inv k (le_of_lt hk)
    have hs := append_stepR hI (ha k hk) (by rw [hr]; exact hf k hk)
    rw [hr] at hs
    rw [claimsUpTo_succ]
    exact hs.2.1
  have hc := completes_of_steps (claimSeq each bs order) (fun k => (claimsUpTo ys k, rec k))
    (fun _ => ()) hstep order.length 0 (by simp [claimSeq])
  exact ⟨(claimSeq_runs_iff each bs order (rec 0) _).1 hc, inv order.length le_rfl⟩

/-! ### The message on cells -/

/-- The message's cells (the items are witness cells beside them). -/
structure ClaimAppendC (F : Type) where
  run : F
  base : F
  k : F
deriving ProvableStruct

def ClaimAppendC.msg (c : ClaimAppendC (F P)) (items : List (F P)) : ClaimAppend :=
  ⟨c.run.val, c.base.val, c.k.val, items⟩

/-- The in-chunk cells stand for a ledger value. -/
def ClaimLog.Holds (x : ClaimLog (F P)) (L : ClaimLedger) : Prop :=
  x.cut.Holds L.log L.nCl ∧ L.run = x.run.val

/-- **The ledger's acceptance on cells**: equal `run` and `base` cells. -/
theorem accepts_of_cells {x : ClaimLog (F P)} {L : ClaimLedger} (hx : x.Holds L)
    (c : ClaimAppendC (F P)) (items : List (F P)) (hr : c.run = x.run) (hb : c.base = x.cut.nCl) :
    L.accepts (c.msg items) :=
  ⟨by rw [ClaimAppendC.msg, hr, hx.2], by rw [ClaimAppendC.msg, hb, hx.1.2.2.2]⟩

/-- **What the ledger part of a chunk proves** (forward form): it took the message for its counter
and count, and whatever ledger the old cells stand for, the new cells stand for it pushed. -/
def ClaimLedger.LedgerSpec (x : ClaimLog (F P)) (c : ClaimAppendC (F P)) (items : List (F P))
    (x' : ClaimLog (F P)) : Prop :=
  c.run = x.run ∧ c.base = x.cut.nCl ∧ ∀ L, x.Holds L → x'.Holds (L.push (c.msg items))

/-- The in-chunk cells and the ledger invariant give the claim phase's cut relation's claim part. -/
theorem ClaimLog.holds_inv {x : ClaimLog (F P)} {L : ClaimLedger} {y : List Cl × S}
    (hx : x.Holds L) (hI : L.Inv y) : x.cut.Holds (encClaims y.1) y.1.length := by
  rw [← hI.2.1, ← hI.2.2]
  exact hx.1

/-- The per-run form: the cells stand for the logged claims' stream and the count of all claims. -/
theorem ClaimLog.holds_invR {logged : ℕ → Bool} {ys : ℕ → List Cl} {x : ClaimLog (F P)}
    {L : ClaimLedger} {y : List Cl × S} (hx : x.Holds L) (hI : L.InvR logged ys y) :
    x.cut.Holds (encClaims (loggedUpTo logged ys L.run)) y.1.length := by
  rw [← hI.2.2.1, ← hI.2.2.2]
  exact hx.1

/-- `LedgerSpec` for a run with flag `b` (a bypassing run's cells keep the log). -/
def ClaimLedger.LedgerSpecB (b : Bool) (x : ClaimLog (F P)) (c : ClaimAppendC (F P))
    (items : List (F P)) (x' : ClaimLog (F P)) : Prop :=
  c.run = x.run ∧ c.base = x.cut.nCl ∧ ∀ L, x.Holds L → x'.Holds (L.pushB b (c.msg items))

theorem ClaimLedger.LedgerSpec.specB {x x' : ClaimLog (F P)} {c : ClaimAppendC (F P)}
    {items : List (F P)} (h : ClaimLedger.LedgerSpec x c items x') :
    ClaimLedger.LedgerSpecB true x c items x' := h

/-- **The ledger's spec at a ledger value**: the message is accepted and the new cells stand for
the pushed ledger. -/
theorem ClaimLog.holds_push {b : Bool} {x x' : ClaimLog (F P)} {c : ClaimAppendC (F P)}
    {items : List (F P)} {L : ClaimLedger} (hs : ClaimLedger.LedgerSpecB b x c items x')
    (hx : x.Holds L) : L.accepts (c.msg items) ∧ x'.Holds (L.pushB b (c.msg items)) :=
  ⟨accepts_of_cells hx c items hs.1 hs.2.1, hs.2.2 L hx⟩

/-- **One claim run inside a chunk, in one step** (review item (a)): the ledger part's spec, the
lane's fact and the per-run invariant give upstream's claim step, new cells standing for the pushed
ledger, the invariant kept, the counter on, and the new cells' claim part
(`holds_push` → `accepts_of_cells` → `append_stepR` → `holds_invR`). -/
theorem claim_chunk_step {logged : ℕ → Bool} {ys : ℕ → List Cl} {x x' : ClaimLog (F P)}
    {L : ClaimLedger} {y : List Cl × S} {c : ClaimAppendC (F P)} {items : List (F P)} {s' : S}
    (hx : x.Holds L) (hI : L.InvR logged ys y)
    (hs : ClaimLedger.LedgerSpecB (logged L.run) x c items x')
    (hf : (c.msg items).FactB (logged L.run) each bs order y.2 (ys L.run) s') :
    claimStep each bs order L.run y = some (y.1 ++ ys L.run, s') ∧
      x'.Holds (L.pushB (logged L.run) (c.msg items)) ∧
      (L.pushB (logged L.run) (c.msg items)).InvR logged ys (y.1 ++ ys L.run, s') ∧
      (L.pushB (logged L.run) (c.msg items)).run = L.run + 1 ∧
      x'.cut.Holds (encClaims (loggedUpTo logged ys (L.run + 1))) (y.1 ++ ys L.run).length := by
  obtain ⟨ha, hx'⟩ := ClaimLog.holds_push hs hx
  obtain ⟨-, hstep, hI', hr⟩ := append_stepR hI ha hf
  refine ⟨hstep, hx', hI', hr, ?_⟩
  have := ClaimLog.holds_invR hx' hI'
  rwa [hr] at this

/-- `claim_chunk_step` as a row rule on `claimSeq`. -/
theorem claim_chunk_completes {logged : ℕ → Bool} {ys : ℕ → List Cl} {x x' : ClaimLog (F P)}
    {L : ClaimLedger} {y : List Cl × S} {c : ClaimAppendC (F P)} {items : List (F P)} {s' : S}
    {yEnd : List Cl × S} (hx : x.Holds L) (hI : L.InvR logged ys y)
    (hs : ClaimLedger.LedgerSpecB (logged L.run) x c items x')
    (hf : (c.msg items).FactB (logged L.run) each bs order y.2 (ys L.run) s')
    (h : (claimSeq each bs order).Completes (L.run + 1) (y.1 ++ ys L.run, s') yEnd) :
    (claimSeq each bs order).Completes L.run y yEnd :=
  append_completesR hI (ClaimLog.holds_push hs hx).1 hf h

/-! ### The in-chunk channel (review item (d))

The pending claim list crosses no chunk cut (contract 16.2, rule 0: the claim phase runs inside K9's
batching block, after θ and before the door, and `addList` is never cut; chunk-B state the claim
runs read crosses B/C as CL-1e's skeleton plus value blob, `Lane/Batch/ClaimSplit.lean`). So the claims can go from the
claim rows to K9's reader through an in-chunk channel of `(cell, position)` pairs instead of the
hash-chained log: each logged message pushes its items at positions `off, off + 1, …` with `off`
the cells so far; the reader pulls `(w[p], p)` for every position of its stream `w`. The channel's
balance (the pulls are the pushes, as a multiset) gives `w` = the log (`channel_read`). The ledger
part carries 3 cells (`ClaimPos`) instead of `ClaimLog`'s 22. -/

/-- The ledger's cells for the channel: the cells pushed so far, the claim count, the counter. -/
structure ClaimPos (F : Type) where
  off : F
  nCl : F
  run : F
deriving ProvableStruct

theorem claimPos_size : ProvableType.size ClaimPos = 3 := rfl

def ClaimPos.Holds (x : ClaimPos (F P)) (L : ClaimLedger) : Prop :=
  L.log.length = x.off.val ∧ L.nCl = x.nCl.val ∧ L.run = x.run.val

/-- What a message pushes on the channel, starting at position `off`. -/
def ClaimAppend.posCells (m : ClaimAppend) (off : ℕ) : List (F P × ℕ) := m.items.zipIdx off

/-- The channel's pushes so far are the log, position by position. -/
theorem pushB_zipIdx (b : Bool) (L : ClaimLedger) (m : ClaimAppend) :
    (L.pushB b m).log.zipIdx = L.log.zipIdx ++ (if b then m.posCells L.log.length else []) := by
  cases b
  · simp [ClaimLedger.pushB]
  · simp [ClaimLedger.pushB, ClaimAppend.posCells, List.zipIdx_append]

/-- **The ledger part's spec on the channel**: the message taken for the counter and count, the
new cells standing for the pushed ledger; its pushes are `m.posCells x.off`. -/
def ClaimLedger.PosSpecB (b : Bool) (x : ClaimPos (F P)) (c : ClaimAppendC (F P))
    (items : List (F P)) (x' : ClaimPos (F P)) : Prop :=
  c.run = x.run ∧ c.base = x.nCl ∧ ∀ L, x.Holds L → x'.Holds (L.pushB b (c.msg items))

theorem ClaimPos.holds_push {b : Bool} {x x' : ClaimPos (F P)} {c : ClaimAppendC (F P)}
    {items : List (F P)} {L : ClaimLedger} (hs : ClaimLedger.PosSpecB b x c items x')
    (hx : x.Holds L) : L.accepts (c.msg items) ∧ x'.Holds (L.pushB b (c.msg items)) :=
  ⟨⟨by rw [ClaimAppendC.msg, hs.1, hx.2.2], by rw [ClaimAppendC.msg, hs.2.1, hx.2.1]⟩, hs.2.2 L hx⟩

/-- **The reader's stream from the channel**: pulls `(w[p], p)` for all positions balancing the
pushes give the log. -/
theorem channel_read {w log : List (F P)} (h : w.zipIdx.Perm log.zipIdx) : w = log := by
  have hl : w.length = log.length := by simpa using h.length_eq
  apply List.ext_getElem?
  intro i
  cases hi : log[i]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hi ⊢
    omega
  | some a =>
    have hm : (a, i) ∈ log.zipIdx := List.mem_zipIdx_iff_getElem?.2 hi
    exact List.mem_zipIdx_iff_getElem?.1 (h.mem_iff.2 hm)

/-- **The read through the channel**: the reader's stream decodes to the logged claims, all of
them, with no count and no hash. -/
theorem claimRead_channel {xs : List Cl} {w : List (F P)} (hx : canonCls xs)
    (h : w.zipIdx.Perm (encClaims xs).zipIdx) : decAllClaims w = some xs := by
  rw [channel_read h]
  exact decAllClaims_enc hx

/-! ## 4. `ClaimRead`: K9 reads the claims back -/

theorem encClaims_drop (xs : List Cl) (i : ℕ) (hi : i < xs.length) :
    encClaims (xs.drop i) = encClaim xs[i] ++ encClaims (xs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi]
  rfl

/-- **Reading claim `i`**: from the stream's rest after `i` claims, the decoder gives `xs[i]` and
the rest after `i + 1`. -/
theorem read_step {xs : List Cl} (h : canonCls xs) (i : ℕ) (hi : i < xs.length) :
    decClaim (encClaims (xs.drop i)) = some (xs[i], encClaims (xs.drop (i + 1))) := by
  rw [encClaims_drop xs i hi]
  exact decClaim_enc (h _ (List.getElem_mem hi)) _

/-- At `i = nCl` nothing is left. -/
theorem read_end (xs : List Cl) : encClaims (xs.drop xs.length) = [] := by
  rw [List.drop_length]
  rfl

/-- **The reader's absorb run** over its witness stream's blocks ends at that stream's log digest
(`Log.readSeq_runs_iff`). -/
theorem readDigest (w : List (F P)) (d : ByteArray) :
    (readSeq ((chunks10 w).1.map (List.map ZMod.val))).Runs (Fmt.zeroBytes 32) d ↔
      d = logDigest (blocksOf w) := by
  rw [readSeq_runs_iff, logDigestC_eq, List.map_map]
  rfl

/-- **The read**: a reader's stream `w` (its count `n`) behind the writer's cut cells decodes to the
writer's claims, all of them, nothing left; or a collision. -/
theorem claimRead {cc : ClaimCut (F P)} {xs : List Cl} {w : List (F P)} {n : ℕ} (hx : canonCls xs)
    (hW : cc.Holds (encClaims xs) xs.length) (hR : cc.Holds w n) :
    (decClaims n w = some (xs, []) ∧ n = xs.length) ∨ HashCollision := by
  rcases ClaimCut.holds_unique hR hW with ⟨rfl, rfl⟩ | hc
  · left
    refine ⟨?_, rfl⟩
    have := decClaims_enc hx []
    rwa [List.append_nil] at this
  · exact Or.inr hc

/-! ## 5. After-checks: only an order counter -/

/-- The counter of the runs behind the batching (1 cell, value = position). -/
structure AfterCounter (F : Type) where
  runAfter : F
deriving ProvableStruct

/-- What an after-check lane proves at position `k`: `order[k]` names a run behind the batching
that takes `s` to `s'`. -/
def AfterFact (bs : List (Block S Cl)) (order : List (ℕ × String)) (k : ℕ) (s s' : S) : Prop :=
  ∃ o, order[k]? = some o ∧ ∃ run, ((bs[o.1]?).bind fun b => b.after.lookup o.2) = some run ∧
    run s = .ok s'

theorem afterStep_of_fact {k : ℕ} {s s' : S} (h : AfterFact bs order k s s') :
    k < order.length ∧ afterStep bs order k s = some s' := by
  obtain ⟨o, ho, run, hl, hr⟩ := h
  refine ⟨(List.getElem?_eq_some_iff.1 ho).1, ?_⟩
  unfold afterStep
  rw [ho]
  simp only [hl, hr]
  rfl

/-- The after fact as a row rule on `afterSeq`. -/
theorem after_completes {k : ℕ} {s s' e : S} (h : AfterFact bs order k s s')
    (hc : (afterSeq bs order).Completes (k + 1) s' e) : (afterSeq bs order).Completes k s e :=
  SeqSpec.completes_step _ (w := ()) (afterStep_of_fact h).1 (afterStep_of_fact h).2 hc

/-- **The runs behind the batching from their facts**, in the order. -/
theorem afterIn_of_facts (rec : ℕ → S)
    (hf : ∀ k, k < order.length → AfterFact bs order k (rec k) (rec (k + 1))) :
    afterIn bs order (rec 0) = .ok (rec order.length) :=
  (afterSeq_runs_iff bs order _ _).1
    (completes_of_steps (afterSeq bs order) rec (fun _ => ())
      (fun k hk => (afterStep_of_fact (hf k hk)).2) order.length 0 (by simp [afterSeq]))

end FlashVerify.Lane.Batch
