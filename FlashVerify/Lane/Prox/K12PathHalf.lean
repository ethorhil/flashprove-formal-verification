import FlashVerify.Lane.Prox.K12ChunkBaseReadG
import FlashVerify.Lane.Prox.K12OpensBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

/-! # Route (A), base part: the guarded step's path half, assembled MODULO NAMED OBLIGATIONS

(prox-6, 14 Nov; the lead approved doing this at proof level, with no circuit edits. Re-typed onto
the run stack with route (i) for the run value, Gate C, 15 Nov.)

`basePart_guarded` joins `commit_read` (the reader's after-carry roots), `hroot_of_cut` (built on
`K12ChunkRead.own_root`), `opens_of_open` (Head's start-from-cells tree reader `treeSC`'s spec gives
the leaves and the path check) and `commit_readG` (the guarded step). The guard is checked at
`Arm.BCtx.of K Rc`: `K : Arm.BCfg` static, `Rc : Arm.RunCtx` the chain's per-proof context read from
the state (`K12ChunkSeqG.seqGR`). **It does NOT close the guarded step.** It assembles the step from
the cells, given the obligations below, each named with its kind and its payer:

| hypothesis | kind | who discharges it |
|---|---|---|
| `hxc : ∀ c', o.after.Holds c' → x.Holds c'`, `hroots : x.roots = roots`, `hxa : slot < x.nRoots` | **COMPOSITION OBLIGATION** | the base-chunk composition that feeds the tree reader's `roots` from the after-carry cut cells. **That composition does not exist**: nothing composes `treeSC` (or the old `openCircuit`) into a K12 chunk yet. |
| `ht : TreeSpecS … ⟨openInput slot (openSaved o roots tree), st⟩` | **COMPOSITION OBLIGATION** | the same chunk calls Head's `treeSC` on those cells (its spec is this). |
| `hrun : Rc.run = wordsBA (st.toList.map wordOf)` | **class (b)**: the cut carries the run value (`StartTie`) | route (i), ruled (188 Q2 / 231): the start `st` is CELLS, never a static circuit parameter, and `Rc.run` is per proof (R4.5 case (a)). The chunk must take `st` from cells tied to the chain's context (`ArmCut.RunCtxH`); owner Prox, with the Front run stack for the handle. |
| `hcfg : K.cfg = baOf cv`, `hsalt : K.saltB = 8 * s8` | **INSTANTIATION OBLIGATIONS**, unverified in Lean | the instance construction sets the static parameter to the public value and cites it. Public by the format spec: the configuration's digest is "computed from the public files" (FORMAT.md:64, R4.9); the salt width is the plan's third word (FORMAT.md:885, R4.3). |
| `hob : WordsObligation o sl` | **the CIRCUIT'S obligation** | `canonicalWord` instances: Head's reader (message words), Prox's open circuit (column words). |
| `hdrawn` | Head's half | the draw rules. |

**`StartTie` (ruling 252 Q3): `hrun : Rc.run = wordsBA (st.toList.map wordOf)` is class (b), OPEN,
premise side, owners Prox + Front run stack (3).** A hypothesis of `basePart_guarded`; not discharged
in this branch.

The old static-`sw` form of this theorem (`openCircuit … sw …`, `hrun : X.run = wordsBA sw`) is
**deleted**: it matched a per-proof value with a family parameter (a vacuity trap). -/

namespace FlashVerify.Lane.Prox.K12PathHalf

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Prox.K12ChunkBaseRead
open FlashVerify.Lane.Prox.K12ChunkSeqG (InputG readPartG)
open FlashVerify.Lane.Prox.K12ChunkBaseReadG (WordsObligation commit_readG)
open FlashVerify.Lane.Prox.K12OpensBridge (opens_of_open hroot_of_cut)
open VerifiableInference.Desc (fieldPrimeWord)

/-- **The base part's guarded step from the cells, at the state's context, modulo the named
obligations** (see the module docstring's table: this is not a closure of the guarded step). -/
theorem basePart_guarded (lab ft : Nat) (d1 d2 : Fmt.DeclaredRound) (k1 k2 : Fmt.Kind)
    (hk1 : KindOf d1 k1) (hk2 : KindOf d2 k2) (hlab : lab < P)
    (hw1 : itemWords d1.items = msgWords d1) (hw2 : itemWords d2.items = msgWords d2)
    (a : K12ChunkBaseRead.Input d1 d2 (F P)) (o : Saved d1 d2 (F P))
    (h : Spec lab d1 d2 k1 k2 a o)
    (b : VerifiableInference.Desc.Block VerifiableInference.Desc.K12.T12 Unit)
    (hb : b.rounds = [d1, d2]) (s : K12ChunkSeq.State)
    (hs : o.entry.Holds s.chain) (t' : VerifiableInference.Desc.K12.T12)
    -- the tree reader, start from cells (as `opens_of_open`)
    (h1 : d1.stored = [] ∧ d1.opens = [])
    (R : Nat) (slot : Fin R) (sh : Fmt.Shape) (s8 nb : Nat)
    [NeZero d2.entry.poss] (cv : Vector UInt8 32)
    (hN : d2.entry.poss < P) (han : sh.a ≤ nb) (hnb : 2 ^ nb < P)
    (hA : 2 ^ (sh.a + 1) < P) (hkey : sh.tree - ft < P)
    (h2 : d2.stored = [] ∧ d2.opens = [(sh, .own slot.val)])
    (roots : Vector (Digest32 (F P)) R)
    (tree : TIn sh.W s8 sh.a nb d2.entry.poss (F P))
    (st : Vector (FlashVerify.Narrow.Word (F P)) 4)
    (ht : TreeSpecS sh s8 (sh.tree - ft) nb d2.entry.poss cv
      ⟨K12ChunkRead.openInput slot (openSaved o roots tree), st⟩)
    -- the static context and the state's context
    (K : Arm.BCfg) (Rc : Arm.RunCtx)
    (step : blockStep ft b s.test (views lab o, colsOf tree.slots.toList) = some t')
    -- COMPOSITION OBLIGATION (module docstring)
    (x : CarryCut R (F P)) (hxc : ∀ c', o.after.Holds c' → x.Holds c')
    (hroots : x.roots = roots) (hxa : slot.val < x.nRoots.val)
    -- class (b), route (i): the run value from the state, the start from cells
    (hrun : Rc.run = FlashVerify.Transcript.Call.wordsBA (st.toList.map wordOf))
    -- INSTANTIATION OBLIGATIONS
    (hcfg : K.cfg = baOf cv) (hsalt : K.saltB = 8 * s8)
    -- Head's half, and the CIRCUIT'S obligation
    (hdrawn : ∀ r ∈ views lab o, (r.drawn.elems.all fun x =>
      x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord) = true)
    (hob : WordsObligation o tree.slots.toList) :
    ∃ (c' : ChainCarry) (leaves : List OpenedLeaf),
      readPartG (Arm.BCtx.of K Rc) lab ft b s ⟨inputOf o (colsOf tree.slots.toList), leaves⟩ =
        some (⟨t', c'⟩, (views lab o, colsOf tree.slots.toList)) ∧ o.after.Holds c' := by
  obtain ⟨c', -, hc, hcr, -⟩ := commit_read lab ft d1 d2 k1 k2 hk1 hk2 hlab hw1 hw2 a o h b hb
    s hs t' (colsOf tree.slots.toList) step
  have hroot := hroot_of_cut x c' slot s.chain.roots _ (hxc c' hc) hxa hcr
  rw [hroots] at hroot
  obtain ⟨leaves, hop, hcl⟩ := opens_of_open lab ft d1 d2 o h1 R slot sh s8 nb cv
    hN han hnb hA hkey h2 roots tree st ht (Arm.BCtx.of K Rc) s.chain.roots
    (colsOf tree.slots.toList) hcfg hrun hsalt hroot
  rw [← hb] at hop
  obtain ⟨c'', hG, hc''⟩ := commit_readG lab ft d1 d2 k1 k2 hk1 hk2 hlab hw1 hw2 a o h b hb s hs
    t' (Arm.BCtx.of K Rc) tree.slots.toList leaves step hop hcl hdrawn hob
  exact ⟨c'', leaves, hG, hc''⟩

end FlashVerify.Lane.Prox.K12PathHalf
