import FlashVerify.Field.E3
import Johnson.Desc.K14.Text

/-!
# K14-3: LIN zeta

`Desc.K14.linZeta` accepts exactly one round and replaces only `loc.zFd` with
`Desc.K14.drawn r`. There is no arithmetic test: the circuit returns the draw's
input wires as the new point. Its width is generic, including zero.

`soundness_linZeta` gives the exact upstream successor and relates its point to
the output cells. `DrawBinding` is the enclosing round channel's obligation;
this module does not authenticate a Fiat–Shamir draw or implement `Block.step`.
Field equality does not assert equality of arbitrary noncanonical word encodings.
The successor itself retains the actual upstream words, without normalization.
-/

namespace FlashVerify.Lane.Prox.K14LinZeta

open FlashVerify.E3

abbrev Point (n : Nat) := ProvableVector Ext n

/-- The drawn coordinates become the carried point, by sharing the same wires. -/
def main (n : Nat) (i : Var (Point n) (F P)) : Circuit (F P) (Var (Point n) (F P)) :=
  pure i

instance elaborated (n : Nat) : ElaboratedCircuit (F P) (Point n) (Point n) (main n) := by
  elaborate_circuit

def Spec {n : Nat} (i o : Point n (F P)) : Prop := o = i

theorem soundness (n : Nat) : Soundness (F P) (main n) (fun _ => True) Spec := by
  circuit_proof_start [main, Spec]

theorem completeness (n : Nat) : Completeness (F P) (main n) (fun _ => True) := by
  circuit_proof_start [main]

def circuit (n : Nat) : FormalCircuit (F P) (Point n) (Point n) where
  main := main n
  Spec := Spec
  soundness := soundness n
  completeness := completeness n

theorem localLength (n : Nat) (i : Var (Point n) (F P)) :
    (circuit n).localLength i = 0 := rfl

/-- The representation of an upstream point, preserving order and length. -/
def Represents {n : Nat} (i : Point n (F P)) (z : List OnBytes.E) : Prop :=
  i.toList.map toE = z.map (fun e => OnBytes.Slice.toE e.triple)

/-- These cells must be the same ordered elements authenticated by the round channel. -/
def DrawBinding {n : Nat} (i : Point n (F P)) (r : Fmt.RoundView) : Prop :=
  Represents i (Desc.K14.drawn r)

theorem represents_length {n : Nat} {i : Point n (F P)} {z : List OnBytes.E}
    (h : Represents i z) : z.length = n := by
  have hh := congrArg List.length h
  simpa using hh.symm

theorem drawBinding_length {n : Nat} {i : Point n (F P)} {r : Fmt.RoundView}
    (h : DrawBinding i r) : r.drawn.elems.length = n := by
  simpa [Desc.K14.drawn] using represents_length h

/-- The exact upstream state, including all fields outside the point. -/
def next (d : Desc.K14.St) (r : Fmt.RoundView) : Desc.K14.St :=
  { d with loc := { d.loc with zFd := Desc.K14.drawn r } }

theorem linZeta_one (d : Desc.K14.St) (r : Fmt.RoundView) :
    Desc.K14.linZeta d [r] = some (next d r) := rfl

/-- The named executable refuses every round list except a singleton. -/
theorem linZeta_eq_some_iff (d d' : Desc.K14.St) (rs : List Fmt.RoundView) :
    Desc.K14.linZeta d rs = some d' ↔ ∃ r, rs = [r] ∧ d' = next d r := by
  cases rs with
  | nil => simp [Desc.K14.linZeta]
  | cons r rs =>
    cases rs with
    | nil => simp [linZeta_one, eq_comm]
    | cons s rs => simp [Desc.K14.linZeta]

/-- Circuit acceptance gives the exact state update, not just the new point's value. -/
theorem linZeta_of_spec {n : Nat} (d : Desc.K14.St) (r : Fmt.RoundView)
    (i o : Point n (F P)) (hb : DrawBinding i r) (hs : Spec i o) :
    Desc.K14.linZeta d [r] = some (next d r) ∧ Represents o (next d r).loc.zFd := by
  exact ⟨linZeta_one d r, hs ▸ hb⟩

/-- Soundness against `Text.lean`'s named executable. The input premise is only the
draw binding; there is no assumed arithmetic result or upstream acceptance. -/
theorem soundness_linZeta (n : Nat) (d : Desc.K14.St) (r : Fmt.RoundView) :
    Soundness (F P) (main n) (fun i => DrawBinding i r)
      (fun _ o => Desc.K14.linZeta d [r] = some (next d r) ∧
        Represents o (next d r).loc.zFd) := by
  intro offset env input_var input hi ha hh
  obtain ⟨hs, hr⟩ := soundness n offset env input_var input hi trivial hh
  exact ⟨linZeta_of_spec d r input _ ha hs, hr⟩

/-- Every successful execution has the circuit's copied point as a representation,
provided the input represents that same round's draw. -/
theorem linZeta_complete {n : Nat} (d d' : Desc.K14.St) (r : Fmt.RoundView)
    (i : Point n (F P)) (hb : DrawBinding i r)
    (h : Desc.K14.linZeta d [r] = some d') :
    ∃ o, Spec i o ∧ Represents o d'.loc.zFd := by
  have hd : d' = next d r := Option.some.inj (h.symm.trans (linZeta_one d r))
  subst d'
  exact ⟨i, rfl, hb⟩

end FlashVerify.Lane.Prox.K14LinZeta
