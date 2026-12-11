-- Generate `Pilot.Ser` instances for every project type reachable from given roots (step 4.7).
-- Run: lake env lean tools/gen_ser.lean   (writes the files listed in `jobs` at the end).
-- Each record gets `Ser.ofEquiv` to the product of its fields; each inductive with several
-- constructors gets `Ser.ofEquiv` to a sum of such products. The generated file is ordinary Lean:
-- the kernel checks every left-inverse proof, so nothing here needs to be trusted.
import Lean
import Johnson.Desc.First.State
import Johnson.Desc.K14.Text
import Johnson.Desc.Third.State
import Johnson.Desc.Key.Link
import Johnson.Desc.K15.K15
open Lean Meta

/-- Types that `Pilot.Ser` (or the generated file's preamble) already serializes; not descended. -/
def libRoots : List Name :=
  [`Nat, `List, `Array, `Option, `Prod, `Bool, `UInt64, `UInt32, `UInt8, `String, `Char, `Fin,
   `BitVec, `Int, `Unit, `PUnit, `Eq, `ByteArray, `Sum, `Subtype, `Std, `Lean, `Decidable, `LT, `HEq]

def isLib (n : Name) : Bool := libRoots.contains n.getRoot

/-- Project inductive types used in `e`, looking through definitions (type aliases such as
`OnBytes.MaskForm := List (Slot × E)`). -/
partial def indsIn (env : Environment) (e : Expr) (seen : NameSet) (out : Array Name) :
    NameSet × Array Name :=
  e.getUsedConstants.foldl (fun (st : NameSet × Array Name) m =>
    if st.1.contains m then st else
    let st := (st.1.insert m, st.2)
    match env.find? m with
    | some (.inductInfo _) => if isLib m || st.2.contains m then st else (st.1, st.2.push m)
    | some (.defnInfo d) => if isLib m then st else indsIn env d.value st.1 st.2
    | _ => st) (seen, out)

/-- Project inductive types used in the constructor fields of `n`. -/
def deps (env : Environment) (n : Name) : Array Name := Id.run do
  let some (.inductInfo iv) := env.find? n | return #[]
  let mut st : NameSet × Array Name := (NameSet.empty.insert n, #[])
  for c in iv.ctors do
    if let some (.ctorInfo ci) := env.find? c then
      st := indsIn env ci.type st.1 st.2
  return st.2

/-- Dependencies first (post-order). -/
partial def order (env : Environment) (roots : Array Name) : Array Name := Id.run do
  let rec go (n : Name) (st : NameSet × Array Name) : NameSet × Array Name :=
    if st.1.contains n then st else
    let st := (st.1.insert n, st.2)
    let st := (deps env n).foldl (fun s m => go m s) st
    (st.1, st.2.push n)
  -- A root may be an alias (`abbrev St := DState Lin`): start from the inductives in its value.
  let roots := roots.foldl (fun acc r => match env.find? r with
    | some (.defnInfo d) => acc ++ (indsIn env d.value {} #[]).2
    | _ => acc.push r) #[]
  let st := roots.foldl (fun s r => if isLib r then s else go r s) ({}, #[])
  return st.2

/-- `(x0, x1, …)` / `()`; the type is the right-nested product, matching. -/
def tup (xs : List String) : String :=
  match xs with
  | [] => "()"
  | [x] => x
  | _ => "(" ++ ", ".intercalate xs ++ ")"

/-- Right-nested pattern `(x0, x1, …)` works as a pattern too; `⟨⟩` for none. -/
def pat (xs : List String) : String :=
  match xs with
  | [] => "_"
  | [x] => x
  | _ => "(" ++ ", ".intercalate xs ++ ")"

/-- `Sum.inr (Sum.inr … (Sum.inl v))` for constructor `i` of `k` (the last one has no `inl`). -/
def inj (i k : Nat) (v : String) : String :=
  if k == 1 then v else
  let core := if i + 1 == k then v else s!"(Sum.inl {v})"
  (List.range i).foldl (fun acc _ => s!"(Sum.inr {acc})") core

partial def gen (env : Environment) (n : Name) (idx : String) : MetaM String := do
  let some (.inductInfo iv) := env.find? n | throwError "not inductive {n}"
  if iv.numIndices != 0 || iv.isRec || iv.all.length != 1 then
    throwError "unsupported shape: {n} (indices, recursion or mutual)"
  -- Parameters must be types; each gets a `Ser` assumption: `{L : Type} [Ser L]`.
  let ps ← forallBoundedTelescope iv.type iv.numParams fun xs _ => xs.mapM fun x => do
    let t ← inferType x
    unless t.isType do throwError "{n}: parameter of type {t} is not a Type"
    return (← x.fvarId!.getUserName).toString
  let bs := " ".intercalate (ps.toList.map fun p => s!"\{{p} : Type} [Ser {p}]")
  let bs := if ps.isEmpty then "" else " " ++ bs
  let ty := if ps.isEmpty then s!"{n}" else s!"({n} {" ".intercalate ps.toList})"
  let k := iv.ctors.length
  let mut fs : Array String := #[]
  let mut gs : Array String := #[]
  for c in iv.ctors, i in List.range k do
    let some (.ctorInfo ci) := env.find? c | throwError "no ctor {c}"
    let xs := (List.range ci.numFields).map (s!"x{·}")
    fs := fs.push s!"    | {c} {" ".intercalate xs} => {inj i k (tup xs)}"
    gs := gs.push s!"    | {inj i k (pat xs)} => {c} {" ".intercalate xs}"
  let fsS := "\n".intercalate fs.toList
  let gsS := "\n".intercalate gs.toList
  let pf := if k == 1 then "fun a => by cases a; rfl" else "fun a => by cases a <;> rfl"
  -- The serializer is a `@[noinline]` def and the instance only points at its fields, so the
  -- compiler does not inline the whole tree of instances where one is used (docs/lean-pitfalls.md).
  let d := s!"ser{idx}"
  return s!"@[reducible, noinline] def {d}{bs} : Ser {ty} := Ser.ofEquiv\n  (fun a => match a with\n{fsS})\n  (fun p => match p with\n{gsS})\n  ({pf})\n\ninstance{bs} : Ser {ty} := ⟨{d}.enc, {d}.dec, {d}.dec_enc⟩\n"

def writeJob (path : String) (header : String) (pre : String) (roots : Array Name)
    (exclude : Array Name := #[]) : MetaM Unit := do
  let env ← getEnv
  let skip := order env exclude
  let ns := (order env roots).filter (!skip.contains ·)
  let mut body := ""
  for n in ns, i in List.range ns.size do
    body := body ++ (← gen env n s!"{pre}{i}") ++ "\n"
  IO.FS.writeFile path (header ++ body ++ "end FlashVerify.Serial\n")
  IO.println s!"{path}: {ns.size} instances"

def headerFirst : String := "-- GENERATED by tools/gen_ser.lean; do not edit by hand.
import FlashVerify.Serial.Base
import Johnson.Desc.First.State

/-!
# `Ser` for every project type reachable from upstream `First.S` (4.7)

One `Ser.ofEquiv` instance per type, dependencies first: a record goes to the product of its fields,
an inductive with several constructors to a sum of such products. The kernel checks each left
inverse (`cases a; rfl`), so the generator is not trusted. `FlashVerify.Serial.firstS_enc_inj`
(in `Serial/First.lean`) is the injectivity the whole-state cut needs.
-/

set_option autoImplicit false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2048

namespace FlashVerify.Serial
open FlashVerify.Pilot

"

def headerStates : String := "-- GENERATED by tools/gen_ser.lean; do not edit by hand.
import FlashVerify.Serial.FirstGen
import Johnson.Desc.K14.Text
import Johnson.Desc.Third.State
import Johnson.Desc.Key.Link
import Johnson.Desc.K15.K15

/-!
# `Ser` for the other chain states of the three files (4.7)

The proof file's second and third chains (`Desc.K14.St`, `Third.S₃`), the key file's first chain
(`Key.FirstState`; its second and third are the same two types) and the link file's one chain
(`Desc.K15.St`): every project type they reach that `FirstGen` has not already covered. Same
pattern as `FirstGen`; parametric records (`DState L`, `ChainState β`) get `{L : Type} [Ser L]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2048

namespace FlashVerify.Serial
open FlashVerify.Pilot

"

#eval show MetaM Unit from do
  writeJob "FlashVerify/Serial/FirstGen.lean" headerFirst "First" #[``VerifiableInference.Desc.First.S]
  writeJob "FlashVerify/Serial/StatesGen.lean" headerStates "St"
    #[``Desc.K14.St, ``VerifiableInference.Desc.Third.S₃, ``VerifiableInference.Desc.Key.FirstState,
      ``Desc.K15.St]
    (exclude := #[``VerifiableInference.Desc.First.S])
