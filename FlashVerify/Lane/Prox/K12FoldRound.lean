import FlashVerify.Round.Psc
import Johnson.Desc.First.Close.Closing

/-!
# K12-3: one FOLD round

The guarded K12 path is `foldJ → H2K.foldE → First.Close.foldD → First.Close.rounds`.
Its round receives the constant and quadratic coefficients and one challenge, then calls
`OnBytes.foldClaimRound`. This is `PscRound 2 1` with the moments fixed to `[2, 1, 1]`.
The moments are circuit constants, not unchecked inputs.

`circuit` is sound and complete against that named arithmetic executable. `rounds_one_of_spec`
and `rounds_cons_of_spec` connect it to the actual guarded path's `Except` interpreter, retaining
`Close.heard` as the explicit entry/decoded-view premise. Transcript authentication, the epsilon
round, the surrounding fold guards and the stage's state effects belong to the enclosing rows.
-/

namespace FlashVerify.Lane.Prox.K12FoldRound

open FlashVerify.E3 FlashVerify.Round
open OnBytes (E)

open VerifiableInference.Desc.First

/-- A field element represented by canonical upstream words. -/
def word (x : Ext (F P)) : E := E.ofTriple (OnBytes.Slice.ofE (toE x))

theorem tw_word (x : Ext (F P)) : tw (word x) = toE x := by
  exact OnBytes.Slice.toE_ofE (toE x)

/-- The two prover elements are in their wire order: constant, then quadratic. -/
structure Inputs (F : Type) where
  claim : Ext F
  c0 : Ext F
  c2 : Ext F
  g : Ext F
deriving ProvableStruct

/-- Upstream's named arithmetic, with no restriction on the incoming words. -/
theorem tw_foldClaimRound (claim c0 c2 g : E) :
    tw (OnBytes.foldClaimRound claim c0 c2 g) =
      (tw c2 * tw g + (tw claim - (tw c0 + tw c0) - tw c2)) * tw g + tw c0 := by
  simp only [OnBytes.foldClaimRound, tw_add, tw_mul, tw_sub]

theorem roundM_plain (claim c0 c2 g : Cb.Gl.E) :
    roundM 1 [2, 1, 1] [c0, c2] claim g =
      (c2 * g + (claim - (c0 + c0) - c2)) * g + c0 := by
  change ((0 * g + c2) * g + (claim - (2 * c0 + (1 * 0 + (1 * c2 + 0))))) *
    g + c0 = _
  ring

/-- The precise specialization of the shared Psc arithmetic used by the guarded K12 fold. -/
theorem foldClaimRound_psc (claim c0 c2 g : E) :
    tw (OnBytes.foldClaimRound claim c0 c2 g) =
      tw (OnBytes.Psc.polyAt ((OnBytes.Psc.Weight.plain 3).complete [c0, c2] claim) g) := by
  rw [round_tie _ rfl]
  simp only [OnBytes.Psc.Weight.plain, List.map_cons, List.map_nil, List.replicate_succ,
    List.replicate_zero, tw_add, tw_one]
  rw [show (1 : Cb.Gl.E) + 1 = 2 by ring, roundM_plain, tw_foldClaimRound]

/-- The spec is the upstream executable on the canonical representatives of the input cells. -/
def Spec (i : Inputs (F P)) (o : Ext (F P)) : Prop :=
  toE o = tw (OnBytes.foldClaimRound (word i.claim) (word i.c0) (word i.c2) (word i.g))

theorem spec_iff (i : Inputs (F P)) (o : Ext (F P)) :
    Spec i o ↔ toE o =
      (toE i.c2 * toE i.g + (toE i.claim - (toE i.c0 + toE i.c0) - toE i.c2)) *
        toE i.g + toE i.c0 := by
  simp only [Spec, tw_foldClaimRound, tw_word]

def main (i : Var Inputs (F P)) : Circuit (F P) (Var Ext (F P)) :=
  PscRound 2 1 (by decide)
    ⟨i.claim, #v[i.c0, i.c2], #v[⟨2, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩], i.g⟩

instance elaborated : ElaboratedCircuit (F P) Inputs Ext main := by
  elaborate_circuit

theorem soundness : Soundness (F P) main (fun _ => True) Spec := by
  circuit_proof_start [main, PscRound, roundSpec]
  simp only [tw_foldClaimRound, tw_word]
  have htwo : toE (⟨2, 0, 0⟩ : Ext (F P)) = 2 := by
    rw [show (2 : Cb.Gl.E) = 1 + 1 by ring]
    apply Code.Cubic.ext <;>
      simp only [toE, Code.Cubic.add_c0, Code.Cubic.add_c1,
        Code.Cubic.add_c2, Code.Cubic.one_c0, Code.Cubic.one_c1, Code.Cubic.one_c2] <;>
      norm_num
  have hone : toE (⟨1, 0, 0⟩ : Ext (F P)) = 1 := by
    apply Code.Cubic.ext <;> rfl
  simpa [eval_vector, circuit_norm, explicit_provable_type, htwo, hone, roundM_plain,
    h_input.2.1.1, h_input.2.1.2.1, h_input.2.1.2.2,
    h_input.2.2.1.1, h_input.2.2.1.2.1, h_input.2.2.1.2.2] using h_holds

theorem completeness : Completeness (F P) main (fun _ => True) := by
  circuit_proof_start [main, PscRound]

/-- One fold round, with 12 witness cells and the shared Psc circuit's degree-2 constraints. -/
def circuit : FormalCircuit (F P) Inputs Ext where
  main
  Spec
  soundness
  completeness

theorem localLength (i : Var Inputs (F P)) : circuit.localLength i = 12 := by
  rfl

/-- The entry fields read by `heard`; work, logN and rows are not read here. -/
def EntryFits (e : Fmt.Entry) : Prop :=
  e.name = "FOLD round" ∧ e.count = 1 ∧ e.msg = 48 ∧ e.roots = 0 ∧ e.answers = 0 ∧
    e.drawE = 1 ∧ e.drawNZ = 0 ∧ e.poss = 0 ∧ e.trits = 0

/-- Discharge every check of the real `heard` parser from the entry and view's shapes.
The drawn digest is deliberately unrestricted: `heard` does not inspect it. -/
theorem heard_of_shape (e : Fmt.Entry) (r : Fmt.RoundView) (c0 c2 g : Fmt.Ext)
    (he : EntryFits e) (hv : r.vals = [.e c0, .e c2])
    (hg : r.drawn.elems = [g]) (hp : r.drawn.poss = []) (ht : r.drawn.trits = []) :
    Close.heard "FOLD round" 2 e r = .ok ([E.ofTriple c0, E.ofTriple c2], E.ofTriple g) := by
  rcases he with ⟨hn, hc, hm, hr, ha, hd, hz, hposs, htrits⟩
  simp [Close.heard, Close.need, Close.got, hn, hc, hm, hr, ha, hd, hz, hposs, htrits,
    hv, hg, hp, ht, bind, Except.bind, pure, Except.pure]

/-- Binding to arbitrary decoded upstream elements, not only the chosen canonical words. -/
theorem spec_tie (i : Inputs (F P)) (o : Ext (F P)) (claim c0 c2 g : E)
    (h : Spec i o) (hc : toE i.claim = tw claim) (h0 : toE i.c0 = tw c0)
    (h2 : toE i.c2 = tw c2) (hg : toE i.g = tw g) :
    toE o = tw (OnBytes.foldClaimRound claim c0 c2 g) := by
  rw [spec_iff] at h
  rw [tw_foldClaimRound, ← hc, ← h0, ← h2, ← hg]
  exact h

/-- The actual interpreter's singleton round, including its `heard` checks. -/
theorem rounds_one (e : Fmt.Entry) (r : Fmt.RoundView) (claim c0 c2 g : E)
    (heard : Close.heard "FOLD round" 2 e r = .ok ([c0, c2], g)) :
    Close.rounds [e] [r] claim = .ok ([g], OnBytes.foldClaimRound claim c0 c2 g) := by
  simp [Close.rounds, heard, bind, Except.bind, pure, Except.pure]

/-- Circuit spec ⇒ the named executable returns a state represented by the output cells.
`heard` checks the entry name, sizes, value tags and the single draw; binding that view to the
Fiat–Shamir transcript remains the enclosing round-channel obligation. -/
theorem rounds_one_of_spec (e : Fmt.Entry) (r : Fmt.RoundView)
    (i : Inputs (F P)) (o : Ext (F P)) (claim c0 c2 g : E)
    (heard : Close.heard "FOLD round" 2 e r = .ok ([c0, c2], g))
    (h : Spec i o) (hc : toE i.claim = tw claim) (h0 : toE i.c0 = tw c0)
    (h2 : toE i.c2 = tw c2) (hg : toE i.g = tw g) :
    ∃ next, Close.rounds [e] [r] claim = .ok ([g], next) ∧ toE o = tw next := by
  exact ⟨_, rounds_one e r claim c0 c2 g heard, spec_tie i o claim c0 c2 g h hc h0 h2 hg⟩

/-- The circuit's constraints imply successful execution of the actual singleton round.
The assumptions bind its four input elements to the carried claim and the decoded round. -/
theorem soundness_rounds (e : Fmt.Entry) (r : Fmt.RoundView) (claim c0 c2 g : E)
    (heard : Close.heard "FOLD round" 2 e r = .ok ([c0, c2], g)) :
    Soundness (F P) main
      (fun i => toE i.claim = tw claim ∧ toE i.c0 = tw c0 ∧
        toE i.c2 = tw c2 ∧ toE i.g = tw g)
      (fun _ o => ∃ next, Close.rounds [e] [r] claim = .ok ([g], next) ∧ toE o = tw next) := by
  intro offset env input_var input hi ha hh
  obtain ⟨hs, hr⟩ := soundness offset env input_var input hi trivial hh
  exact ⟨rounds_one_of_spec e r input _ claim c0 c2 g heard hs
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2, hr⟩

/-- The same row can precede any remaining stretch, without unrolling its length. -/
theorem rounds_cons_of_spec (e : Fmt.Entry) (r : Fmt.RoundView)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    (i : Inputs (F P)) (o : Ext (F P)) (claim c0 c2 g : E)
    (heard : Close.heard "FOLD round" 2 e r = .ok ([c0, c2], g))
    (h : Spec i o) (hc : toE i.claim = tw claim) (h0 : toE i.c0 = tw c0)
    (h2 : toE i.c2 = tw c2) (hg : toE i.g = tw g) :
    ∃ next, toE o = tw next ∧
      Close.rounds (e :: es) (r :: rs) claim =
        (Close.rounds es rs next).map (fun x => (g :: x.1, x.2)) := by
  refine ⟨_, spec_tie i o claim c0 c2 g h hc h0 h2 hg, ?_⟩
  simp only [Close.rounds, heard, bind, Except.bind]
  cases Close.rounds es rs (OnBytes.foldClaimRound claim c0 c2 g) <;> rfl

#print axioms tw_word
#print axioms tw_foldClaimRound
#print axioms roundM_plain
#print axioms foldClaimRound_psc
#print axioms spec_iff
#print axioms soundness
#print axioms completeness
#print axioms localLength
#print axioms heard_of_shape
#print axioms spec_tie
#print axioms rounds_one
#print axioms rounds_one_of_spec
#print axioms soundness_rounds
#print axioms rounds_cons_of_spec

end FlashVerify.Lane.Prox.K12FoldRound
