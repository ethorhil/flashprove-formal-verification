import FlashVerify.Lane.Head.K11Merge
import FlashVerify.Lane.Head.RoundChannel.Reader

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11-W (1): K11's 22 rounds as RC-1 reader rows (the concrete `Rounds`)

`K11Chunk.Rounds lab (rounds mp)` asks for a circuit on the carry cells whose spec gives
`readRounds` of K11's rounds from the carry. Here it is built (`wired`) from RC-1's round reader
(`RoundChannel.readerCircuit`, counter as a cell), one reader per round, all on the step row:

* the batching round (`B`), the epsilon round (`E`), the `lk` plain rounds (`P`, one
  `Circuit.forEach`), the closing round (`Y`), the values round (`V`);
* the rows are chained by the carry: each reader's carry in is the carry the reader before it gives
  (`⟨r + 1, next⟩`); in the plain loop, reader `k` starts from `⟨r₀ + k, next of row k - 1⟩`
  (`carryAt`), which is the same carry;
* the row's own cells (`RdC`) are each reader's message words, nonce, next chain value, drawn cells
  and inverse cell (`RC`): the counter and chain value in are not cells of their own.

`rounds_sound`: the circuit's spec is `ReadChain` over K11's rounds (`rounds_split`), so RC-1's
`readsOfChain` gives `readRounds`; K11's items have no root (`rootsOf_noRoot`), so the roots stay.
`wired : Rounds lab (rounds mp)` (for `lab < P`).
-/

namespace FlashVerify.Lane.Head.K11Wire

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.K11Chunk (Rounds RdIn rounds rounds_eq)
open Johnson.Desc.First.ForkMerge (HeadMergeP mergeEntries)
open OnBytes.Model (RoundName)

/-! ## 1. K11's rounds -/

section Plan

variable (mp : HeadMergeP)

/-- The batching round: draws rho, one row, no message. -/
def dB : Fmt.DeclaredRound :=
  { entry := { name := RoundName.batSigma.name, work := mp.work, drawE := 1, rows := 1 } }
/-- The epsilon round: sends mu, draws eps. -/
def dE : Fmt.DeclaredRound :=
  { entry := { name := RoundName.pscEpsilon.name, work := mp.work, msg := 24, drawE := 1 } }
/-- A plain round: sends two coefficients, draws the challenge. -/
def dP : Fmt.DeclaredRound :=
  { entry := { name := RoundName.pscRound.name, work := mp.work, msg := 48, drawE := 1 } }
/-- The closing round: sends one coefficient, draws beta (not zero). -/
def dY : Fmt.DeclaredRound :=
  { entry := { name := RoundName.pscY.name, work := mp.work, msg := 24, drawE := 1, drawNZ := 1 } }
/-- The values round: sends the end value. -/
def dV : Fmt.DeclaredRound := { entry := { name := RoundName.pscValues.name, msg := 24 } }

/-- **K11's rounds, split by shape.** -/
theorem rounds_split : rounds mp =
    dB mp :: dE mp :: (List.replicate mp.lay.lk (dP mp) ++ [dY mp, dV]) := by
  rw [rounds_eq]
  simp [mergeEntries, List.map_replicate, dB, dE, dP, dY, dV]

theorem kB : KindOf (dB mp) .elems := by
  show Fmt.kindOf RoundName.batSigma.name = some .elems; decide
theorem kE : KindOf (dE mp) .join := by
  show Fmt.kindOf RoundName.pscEpsilon.name = some .join; decide
theorem kP : KindOf (dP mp) .elems := by
  show Fmt.kindOf RoundName.pscRound.name = some .elems; decide
theorem kY : KindOf (dY mp) .elems := by
  show Fmt.kindOf RoundName.pscY.name = some .elems; decide
theorem kV : KindOf dV .nothing := by
  show Fmt.kindOf RoundName.pscValues.name = some .nothing; decide

theorem wB : itemWords (dB mp).items = msgWords (dB mp) := by
  simp [itemWords, msgWords, dB, Fmt.DeclaredRound.items, Fmt.Entry.cut]
theorem wE : itemWords (dE mp).items = msgWords (dE mp) := by
  simp [itemWords, msgWords, dE, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wP : itemWords (dP mp).items = msgWords (dP mp) := by
  simp [itemWords, msgWords, dP, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wY : itemWords (dY mp).items = msgWords (dY mp) := by
  simp [itemWords, msgWords, dY, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]
theorem wV : itemWords dV.items = msgWords dV := by
  simp [itemWords, msgWords, dV, Fmt.DeclaredRound.items, Fmt.Entry.cut, itemW]

end Plan

/-! ## 2. The row's cells -/

/-- **One reader's own cells**: the message words, nonce, next chain value, drawn cells and the
counter's inverse cell (the carry in comes from the reader before). -/
structure RC (n : ℕ) (e : Fmt.Entry) (sealed : Bool) (F : Type) where
  msg : Vector (Word F) n
  nonce : Word F
  next : Vector (Word F) 4
  drawn : DrawnCells e sealed F
  z : F
deriving ProvableStruct

/-- A reader's own cells at round `d`. -/
abbrev RCd (d : Fmt.DeclaredRound) : TypeMap := RC (msgWords d) d.entry (sealedOf d)

/-- **The rounds gadget's cells** (generic in the readers' cell types): one reader's cells per
round. -/
structure RdG (B E Q Y V : TypeMap) (lk : ℕ) (F : Type) where
  b : B F
  e : E F
  p : Vector (Q F) lk
  y : Y F
  v : V F
deriving ProvableStruct

/-- K11's rounds gadget's cells. -/
abbrev RdC (mp : HeadMergeP) : TypeMap :=
  RdG (RCd (dB mp)) (RCd (dE mp)) (RCd (dP mp)) (RCd (dY mp)) (RCd dV) mp.lay.lk

/-! ## 3. Values: a reader's input, items, view; the plain carries -/

section Values

variable {d : Fmt.DeclaredRound}

/-- A reader's input from the carry and its own cells. -/
def rinV (c : CarryC (F P)) (x : RCd d (F P)) : RIn (msgWords d) d.entry (sealedOf d) (F P) :=
  ⟨c.r, c.rho, x.msg, x.nonce, x.next, x.drawn, x.z⟩

/-- The items and nonce a reader's cells hand the value-level read. -/
def wOf (x : RCd d (F P)) : List Fmt.ItemValue × ℕ :=
  (decodeItems d.items (x.msg.toList.map wordOf), (wordOf x.nonce).toNat)

/-- The view a reader's cells give. -/
def vOf (x : RCd d (F P)) : Fmt.RoundView :=
  roundViewOf (decodeItems d.items (x.msg.toList.map wordOf)) (drawnOf x.drawn)

/-- The chain value before plain round `k`: the carry's for `k = 0`, else row `k - 1`'s next. -/
def rhoBV {lk : ℕ} (c : CarryC (F P)) (p : Vector (RCd d (F P)) lk) :
    ℕ → Vector (Word (F P)) 4
  | 0 => c.rho
  | k + 1 => if h : k < lk then p[k].next else c.rho

/-- The carry before plain round `k`. -/
def carryAtV {lk : ℕ} (c : CarryC (F P)) (p : Vector (RCd d (F P)) lk) (k : ℕ) : CarryC (F P) :=
  ⟨c.r + ((k : ℕ) : F P), rhoBV c p k⟩

/-- What a reader row's constraints say: the round fact at the carry, no wrap. -/
def RowOK (lab : ℕ) (d : Fmt.DeclaredRound) (k : Fmt.Kind) (c : CarryC (F P)) (x : RCd d (F P)) :
    Prop :=
  RoundOKOf d k (rmsg lab d (rinV c x)) ∧ c.r + 1 ≠ 0

/-- The next carry of a row. -/
def nextV (c : CarryC (F P)) (x : RCd d (F P)) : CarryC (F P) := ⟨c.r + 1, x.next⟩

/-- **One row as a chain link.** -/
theorem link (lab : ℕ) {k : Fmt.Kind} (hk : KindOf d k) (hlab : lab < P)
    (hw : itemWords d.items = msgWords d) (c : CarryC (F P)) (x : RCd d (F P)) (h : RowOK lab d k c x)
    {ds : List Fmt.DeclaredRound} {ws : List (List Fmt.ItemValue × ℕ)} {rs : List Fmt.RoundView}
    {x'' : CarryC (F P)} (hch : ReadChain lab (nextV c x) ds ws rs x'') :
    ReadChain lab c (d :: ds) (wOf x :: ws) (vOf x :: rs) x'' :=
  chain_cons lab (reader_sound lab d k hk hlab hw (rinV c x) (nextV c x) ⟨h.1, rfl, h.2⟩) hch

theorem carryAtV_succ {lk : ℕ} (c : CarryC (F P)) (p : Vector (RCd d (F P)) lk) (k : ℕ)
    (hk : k < lk) : nextV (carryAtV c p k) p[k] = carryAtV c p (k + 1) := by
  simp only [nextV, carryAtV, rhoBV, dif_pos hk, Nat.cast_add, Nat.cast_one, add_assoc]

theorem carryAtV_zero {lk : ℕ} (c : CarryC (F P)) (p : Vector (RCd d (F P)) lk) :
    carryAtV c p 0 = c := by
  simp only [carryAtV, rhoBV, Nat.cast_zero, add_zero]

/-- **The plain rows as a chain** (`lk` rows of one shape, row `k` from `carryAtV c p k`). -/
theorem plain_chain (lab : ℕ) {k : Fmt.Kind} (hk : KindOf d k) (hlab : lab < P)
    (hw : itemWords d.items = msgWords d) {lk : ℕ} (c : CarryC (F P)) (p : Vector (RCd d (F P)) lk)
    (h : ∀ j (hj : j < lk), RowOK lab d k (carryAtV c p j) p[j])
    {ds : List Fmt.DeclaredRound} {ws : List (List Fmt.ItemValue × ℕ)} {rs : List Fmt.RoundView}
    {x'' : CarryC (F P)} (hch : ReadChain lab (carryAtV c p lk) ds ws rs x'') :
    ReadChain lab c (List.replicate lk d ++ ds) (p.toList.map wOf ++ ws) (p.toList.map vOf ++ rs)
      x'' := by
  have key : ∀ j, j ≤ lk → ReadChain lab (carryAtV c p (lk - j)) (List.replicate j d ++ ds)
      ((p.toList.drop (lk - j)).map wOf ++ ws) ((p.toList.drop (lk - j)).map vOf ++ rs) x'' := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa [List.drop_of_length_le] using hch
    | succ j ih =>
      intro hj
      have hm : lk - (j + 1) < lk := by omega
      have hd : p.toList.drop (lk - (j + 1)) = p[lk - (j + 1)] :: p.toList.drop (lk - j) := by
        rw [List.drop_eq_getElem_cons (by simpa using hm)]
        simp only [Vector.getElem_toList]
        congr 2
        omega
      rw [hd, List.map_cons, List.map_cons, List.replicate_succ, List.cons_append, List.cons_append,
        List.cons_append]
      refine link lab hk hlab hw _ _ (h _ hm) ?_
      rw [carryAtV_succ c p _ hm, show lk - (j + 1) + 1 = lk - j by omega]
      exact ih (by omega)
  have := key lk le_rfl
  simpa [carryAtV_zero] using this

end Values


/-! ## 4. The rows' items, views and chain (values) -/

section Chain

variable (lab : ℕ) (mp : HeadMergeP)

/-- The items and nonces the rows hand the value-level read, in K11's round order. -/
def wsOf (h : RdC mp (F P)) : List (List Fmt.ItemValue × ℕ) :=
  wOf h.b :: wOf h.e :: (h.p.toList.map wOf ++ [wOf h.y, wOf h.v])

/-- The rows' views, in K11's round order. -/
def viewsOf (h : RdC mp (F P)) : List Fmt.RoundView :=
  vOf h.b :: vOf h.e :: (h.p.toList.map vOf ++ [vOf h.y, vOf h.v])

/-- The carry after the epsilon round. -/
def c2V (c : CarryC (F P)) (h : RdC mp (F P)) : CarryC (F P) := nextV (nextV c h.b) h.e

/-- The carry after the closing round. -/
def c3V (c : CarryC (F P)) (h : RdC mp (F P)) : CarryC (F P) :=
  nextV (carryAtV (c2V mp c h) h.p mp.lay.lk) h.y

/-- What the rows' constraints say, in K11's order. -/
structure RowsOK (c : CarryC (F P)) (h : RdC mp (F P)) : Prop where
  b : RowOK lab (dB mp) .elems c h.b
  e : RowOK lab (dE mp) .join (nextV c h.b) h.e
  p : ∀ j (hj : j < mp.lay.lk), RowOK lab (dP mp) .elems (carryAtV (c2V mp c h) h.p j) h.p[j]
  y : RowOK lab (dY mp) .elems (carryAtV (c2V mp c h) h.p mp.lay.lk) h.y
  v : RowOK lab dV .nothing (c3V mp c h) h.v

/-- **The rows are a chain over K11's rounds.** -/
theorem chain_of_rows (hlab : lab < P) (c : CarryC (F P)) (h : RdC mp (F P)) (hr : RowsOK lab mp c h) :
    ReadChain lab c (rounds mp) (wsOf mp h) (viewsOf mp h) (nextV (c3V mp c h) h.v) := by
  rw [rounds_split]
  refine link lab (kB mp) hlab (wB mp) _ _ hr.b ?_
  refine link lab (kE mp) hlab (wE mp) _ _ hr.e ?_
  refine plain_chain lab (kP mp) hlab (wP mp) _ _ hr.p ?_
  refine link lab (kY mp) hlab (wY mp) _ _ hr.y ?_
  refine link lab kV hlab wV _ _ hr.v ?_
  rfl

/-- No root among the items of a cut without roots. -/
theorem rootsOf_noRoot : ∀ (ts : List Fmt.Item) (ws : List UInt64), Fmt.Item.root ∉ ts →
    rootsOf (decodeItems ts ws) = []
  | [], _, _ => rfl
  | t :: ts, ws, h => by
    have ht : t ≠ .root := fun e => h (e ▸ List.mem_cons_self ..)
    have hts : Fmt.Item.root ∉ ts := fun e => h (List.mem_cons_of_mem _ e)
    have ih := rootsOf_noRoot ts (ws.drop (itemW t)) hts
    unfold rootsOf at ih ⊢
    rw [decodeItems, List.filterMap_cons, ih]
    cases t <;> first | exact absurd rfl ht | rfl

theorem roots_wsOf (h : RdC mp (F P)) : (wsOf mp h).flatMap (fun w => rootsOf w.1) = [] := by
  have hB : Fmt.Item.root ∉ (dB mp).items := by
    simp [dB, Fmt.DeclaredRound.items, Fmt.Entry.cut]
  have hE : Fmt.Item.root ∉ (dE mp).items := by
    simp [dE, Fmt.DeclaredRound.items, Fmt.Entry.cut]
  have hP : Fmt.Item.root ∉ (dP mp).items := by
    simp [dP, Fmt.DeclaredRound.items, Fmt.Entry.cut]
  have hY : Fmt.Item.root ∉ (dY mp).items := by
    simp [dY, Fmt.DeclaredRound.items, Fmt.Entry.cut]
  have hV : Fmt.Item.root ∉ dV.items := by
    simp [dV, Fmt.DeclaredRound.items, Fmt.Entry.cut]
  simp only [wsOf, wOf, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    rootsOf_noRoot _ _ hB, rootsOf_noRoot _ _ hE, rootsOf_noRoot _ _ hY, rootsOf_noRoot _ _ hV,
    rootsOf_noRoot _ _ hP, List.flatMap_nil, List.nil_append, List.append_nil]
  simp

end Chain

/-! ## 5. The circuit -/

section Circuit

variable (lab : ℕ) (mp : HeadMergeP)

variable {d : Fmt.DeclaredRound}

/-- A reader's input (expressions) from the carry and its own cells. -/
def rin (c : Var CarryC (F P)) (x : Var (RCd d) (F P)) :
    Var (RIn (msgWords d) d.entry (sealedOf d)) (F P) :=
  ⟨c.r, c.rho, x.msg, x.nonce, x.next, x.drawn, x.z⟩

/-- The chain value before plain round `k` (expressions). -/
def rhoB {lk : ℕ} (c : Var CarryC (F P)) (p : Vector (Var (RCd d) (F P)) lk) :
    ℕ → Vector (Word (Expression (F P))) 4
  | 0 => c.rho
  | k + 1 => if h : k < lk then p[k].next else c.rho

/-- The carry before plain round `k` (expressions). -/
def carryAt {lk : ℕ} (c : Var CarryC (F P)) (p : Vector (Var (RCd d) (F P)) lk) (k : ℕ) :
    Var CarryC (F P) :=
  ⟨c.r + Expression.const ((k : ℕ) : F P), rhoB c p k⟩

/-- The plain readers' inputs. -/
def pIns {lk : ℕ} (c : Var CarryC (F P)) (p : Vector (Var (RCd d) (F P)) lk) :
    Vector (Var (RIn (msgWords d) d.entry (sealedOf d)) (F P)) lk :=
  Vector.ofFn fun k => rin (carryAt c p k.val) p[k.val]

instance instInhRIn {n : ℕ} {e : Fmt.Entry} {s : Bool} :
    Inhabited (Var (RIn n e s) (F P)) := ⟨varFromOffset (RIn n e s) 0⟩

/-- **The rounds row**: the five readers chained by the carry (the plain ones in a loop). -/
def roundsMain (i : Var (RdIn (RdC mp)) (F P)) : Circuit (F P) (Var CarryC (F P)) := do
  let c1 ← readerCircuit lab (dB mp) .elems (rin i.carry i.h.b)
  let c2 ← readerCircuit lab (dE mp) .join (rin c1 i.h.e)
  Circuit.forEach (pIns c2 i.h.p) fun x => do
    let _ ← readerCircuit lab (dP mp) .elems x
  let c3 ← readerCircuit lab (dY mp) .elems (rin (carryAt c2 i.h.p mp.lay.lk) i.h.y)
  readerCircuit lab dV .nothing (rin c3 i.h.v)

instance roundsElaborated : ElaboratedCircuit (F P) (RdIn (RdC mp)) CarryC (roundsMain lab mp) := by
  elaborate_circuit

theorem ev_p (env : Environment (F P)) (iv : Var (RdIn (RdC mp)) (F P)) (k : ℕ)
    (hk : k < mp.lay.lk) :
    ProvableStruct.eval env (iv.h.p[k]'hk) = (ProvableStruct.eval env iv).h.p[k]'hk := by
  rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]
  simp only [circuit_norm]

theorem ev_rho (env : Environment (F P)) (iv : Var (RdIn (RdC mp)) (F P)) (k : ℕ) :
    (eval env (rhoB ⟨iv.carry.r + 1 + 1, iv.h.e.next⟩ iv.h.p k) : Vector (Word (F P)) 4) =
      rhoBV (c2V mp (ProvableStruct.eval env iv).carry (ProvableStruct.eval env iv).h)
        (ProvableStruct.eval env iv).h.p k := by
  cases k with
  | zero =>
    simp only [rhoB, rhoBV, c2V, nextV]
    simp only [circuit_norm]
  | succ k =>
    by_cases hk : k < mp.lay.lk
    · simp only [rhoB, rhoBV, dif_pos hk]
      rw [← ev_p mp env iv k hk]
      simp only [circuit_norm]
    · simp only [rhoB, rhoBV, dif_neg hk, c2V, nextV]
      simp only [circuit_norm]

theorem roundsSoundness :
    GeneralFormalCircuit.Soundness (Input := RdIn (RdC mp)) (Output := CarryC) (F P)
      (roundsMain lab mp) (fun _ _ => True)
      (fun i o _ => RowsOK lab mp i.carry i.h ∧ o = nextV (c3V mp i.carry i.h) i.h.v) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, roundsMain, readerCircuit, ReaderSpec, rin, carryAt, pIns,
    Vector.getElem_ofFn] at h_holds ⊢
  obtain ⟨⟨b1, b2⟩, ⟨e1, e2⟩, hp, ⟨y1, y2⟩, ⟨v1, v2⟩⟩ := h_holds
  refine ⟨⟨⟨b1, b2⟩, ⟨e1, e2⟩, fun j hj => ?_, ?_, ⟨v1, v2⟩⟩, rfl⟩
  · obtain ⟨p1, p2⟩ := hp ⟨j, hj⟩
    simp only [ev_p, ev_rho] at p1 p2
    exact ⟨p1, p2⟩
  · simp only [ev_rho] at y1
    exact ⟨y1, y2⟩

/-- What an honest prover's row is: the inverse cell inverts `r + 1`, the round fact holds. -/
def RowPre (lab : ℕ) (d : Fmt.DeclaredRound) (k : Fmt.Kind) (c : CarryC (F P)) (x : RCd d (F P)) :
    Prop :=
  (c.r + 1) * x.z = 1 ∧ RoundOKOf d k (rmsg lab d (rinV c x))

/-- An honest prover's rows, in K11's order. -/
structure RowsPre (c : CarryC (F P)) (h : RdC mp (F P)) : Prop where
  b : RowPre lab (dB mp) .elems c h.b
  e : RowPre lab (dE mp) .join (nextV c h.b) h.e
  p : ∀ j (hj : j < mp.lay.lk), RowPre lab (dP mp) .elems (carryAtV (c2V mp c h) h.p j) h.p[j]
  y : RowPre lab (dY mp) .elems (carryAtV (c2V mp c h) h.p mp.lay.lk) h.y
  v : RowPre lab dV .nothing (c3V mp c h) h.v

theorem roundsCompleteness :
    GeneralFormalCircuit.Completeness (Input := RdIn (RdC mp)) (Output := CarryC) (F P)
      (roundsMain lab mp) (fun i _ _ => RowsPre lab mp i.carry i.h) (fun _ _ _ => True) := by
  circuit_proof_start_core
  subst h_input
  simp only [circuit_norm, roundsMain, readerCircuit, rin, carryAt, pIns,
    Vector.getElem_ofFn] at h_env ⊢
  simp only [circuit_norm] at h_assumptions
  obtain ⟨hb, he, hp, hy, hv⟩ := h_assumptions
  refine ⟨hb, he, fun i => ?_, ?_, hv⟩
  · have hi := hp i.val i.isLt
    simp only [ev_p, ev_rho]
    exact hi
  · simp only [ev_rho]
    exact hy

/-- **K11's rounds row** (five readers on the carry; no cells of its own but the readers'). -/
def roundsC : GeneralFormalCircuit (F P) (RdIn (RdC mp)) CarryC where
  main := roundsMain lab mp
  elaborated := roundsElaborated lab mp
  Spec i o _ := RowsOK lab mp i.carry i.h ∧ o = nextV (c3V mp i.carry i.h) i.h.v
  ProverAssumptions i _ _ := RowsPre lab mp i.carry i.h
  soundness := roundsSoundness lab mp
  completeness := roundsCompleteness lab mp

/-- **K11's concrete `Rounds`** (RC-1's readers, counter as a cell; `lab < P`). -/
def wired (hlab : lab < P) : Rounds lab (rounds mp) where
  Hr := RdC mp
  wsOf := wsOf mp
  viewsOf := viewsOf mp
  circuit := roundsC lab mp
  assume _ _ := trivial
  sound i o _ h c hc := by
    obtain ⟨hr, rfl⟩ := h
    obtain ⟨c', h1, h2, h3, h4⟩ :=
      readsOfChain lab _ _ _ _ _ c (chain_of_rows lab mp hlab _ _ hr) hc
    exact ⟨c', h1, h2, by rw [h3, roots_wsOf, List.append_nil], h4⟩

end Circuit

end FlashVerify.Lane.Head.K11Wire
