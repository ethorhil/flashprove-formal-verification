import FlashVerify.Lane.Batch.K13Core

/-!
# K13-C opening census

The old 49-cell cut is not a 49-cell opening. `cells` counts the actual
`Ser`/base-2^32 preimage. Each opening hashes those cells plus the two-word
cut label. `compressions` includes that label and the last compression.
These are hash-call counts, not measurements of a completed K13 circuit.
-/

set_option autoImplicit false

namespace FlashVerify.Lane.Batch.K13Cost

open FlashVerify.Pilot FlashVerify.Serial FlashVerify.Contract

def cells {A : Type} [Ser A] (a : A) : Nat := (cellsOf a).length

def compressions (n : Nat) : Nat := (n + 17) / 16

def proofOpening (p : K13Seq.ProofPart) : Nat := compressions (cells p)

def keyOpening (p : K13Seq.KeyPart) : Nat := compressions (cells p)

theorem bytes {A : Type} [Ser A] (a : A) :
    ((K13Core.blob A).bytes a).size = 8 * cells a :=
  Ledger.BlobFor.bytes_size _ _

theorem natCells_nonempty (n : Nat) : 1 ≤ (natCells n).length := by
  simp [natCells]

theorem numbers_le_flatCells (ns : List Nat) : ns.length ≤ (ns.flatMap natCells).length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := natCells_nonempty n
    omega

theorem numbers_le_cells {A : Type} [Ser A] (a : A) : (Ser.enc a).length ≤ cells a := by
  simpa [cells, cellsOf] using numbers_le_flatCells (Ser.enc a)

theorem cells_prod {A B : Type} [Ser A] [Ser B] (a : A) (b : B) :
    cells (a, b) = cells a + cells b := by
  change (((Ser.enc a ++ Ser.enc b).flatMap natCells).map (fun n => (n : F P))).length = _
  simp [cells, cellsOf, List.flatMap_append]

theorem cells_list {A : Type} [Ser A] (as : List A) :
    cells as = (natCells as.length).length + (as.map cells).sum := by
  have h : ∀ xs : List A,
      ((xs.flatMap Ser.enc).flatMap natCells).length = (xs.map cells).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih => simpa [cells, cellsOf, List.flatMap_append] using ih
  change (((as.length :: as.flatMap Ser.enc).flatMap natCells).map
    (fun n => (n : F P))).length = _
  simpa using congrArg (fun k => (natCells as.length).length + k) (h as)

theorem cells_array {A : Type} [Ser A] (as : Array A) :
    cells as = (natCells as.size).length + (as.toList.map cells).sum := by
  change cells as.toList = _
  simpa only [Array.length_toList] using cells_list as.toList

theorem row_numbers (r : OnBytes.Row) : 8 ≤ (Ser.enc r).length := by
  change 8 ≤ (Ser.enc r.kind ++ (Ser.enc r.terms ++ (Ser.enc r.units ++
    (Ser.enc r.runs ++ (Ser.enc r.forms ++ Ser.enc r.target))))).length
  have ht : (Ser.enc r.target).length = 3 := rfl
  have ha {A : Type} [Ser A] (a : Array A) : 1 ≤ (Ser.enc a).length := by
    change 1 ≤ (a.toList.length :: a.toList.flatMap Ser.enc).length
    simp
  have hk : 1 ≤ (Ser.enc r.kind).length := by cases r.kind <;> decide
  have h1 := ha r.terms
  have h2 := ha r.units
  have h3 := ha r.runs
  have h4 := ha r.forms
  simp only [List.length_append] at *
  omega

theorem row_cells (r : OnBytes.Row) : 8 ≤ cells r :=
  le_trans (row_numbers r) (numbers_le_cells r)

theorem group_rows (g : OnBytes.Group) : 8 * g.rows.size ≤ cells g := by
  have hs : 8 * g.rows.toList.length ≤ (g.rows.toList.map cells).sum := by
    induction g.rows.toList with
    | nil => simp
    | cons r rs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := row_cells r
      omega
  change 8 * g.rows.size ≤ cells (g.code, g.maskCode, g.members, g.kept, g.rows, g.inRun)
  simp only [cells_prod, cells_array] at *
  simp only [Array.length_toList] at hs
  omega

theorem statement_rows (s : OnBytes.Statement) :
    8 * (s.groups.toList.map (fun g => g.rows.size)).sum ≤ cells s := by
  have hs : 8 * (s.groups.toList.map (fun g => g.rows.size)).sum ≤
      (s.groups.toList.map cells).sum := by
    induction s.groups.toList with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons]
      have := group_rows g
      omega
  change 8 * _ ≤ cells (s.codes, s.oracles, s.groups)
  simp only [cells_prod, cells_array]
  omega

theorem proof_rows (p : K13Seq.ProofPart) :
    8 * (p.1.groups.toList.map (fun g => g.rows.size)).sum ≤ cells p := by
  have := statement_rows p.1
  change 8 * _ ≤ cells (p.1, p.2)
  rw [cells_prod]
  omega

/-- Even zero-sized row contents cost eight serialized numbers per row.
This is a lower bound, not an assertion that the stored K13 state has this census. -/
theorem old_over_budget {p : K13Seq.ProofPart}
    (h : 2000 ≤ (p.1.groups.toList.map (fun g => g.rows.size)).sum) :
    1000 < proofOpening p := by
  have := proof_rows p
  unfold proofOpening compressions
  omega

/-- Exactly the capacity for at most 1000 calls, including the cut label. -/
theorem budget_iff (n : Nat) : compressions n ≤ 1000 ↔ n ≤ 15998 := by
  unfold compressions
  omega

theorem two_sides (a b : K13Seq.ProofPart) :
    proofOpening a + proofOpening b = compressions (cells a) + compressions (cells b) := rfl

end FlashVerify.Lane.Batch.K13Cost
