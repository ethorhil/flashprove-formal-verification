import FlashVerify.Contract.Statement
import FlashVerify.Lane.Head.MerkleGrid.Ensemble

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Vertex collisions give the contract's BLAKE2b collision disjunct at label `(166, 0, 0)`.
The existing 32-byte input sizes make concatenation of the input pairs injective. -/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open FlashVerify.Merkle.GridRow (posN)
open Air.Flat

/-- A collision of the Merkle vertex hash is a BLAKE2b collision at the same configuration. -/
theorem vertexCollision_blake2b {cfg : ByteArray} : VertexCollision cfg → Blake2bCollision := by
  rintro ⟨l, r, l', r', hl, _, hl', _, hne, he⟩
  refine ⟨166, 0, 0, cfg, l ++ r, l' ++ r', ?_, he⟩
  intro h
  obtain ⟨hleft, hright⟩ := RoundChannel.ba_append_inj h (hl.trans hl'.symm)
  exact hne (Prod.ext hleft hright)

/-- Join the openings with the contract's collision disjunct, with no hash-bridge premise. -/
theorem joinFB' {n a T d : ℕ} (cfg : Vector (F P) 32)
    (R : ProvableVector (fields 32) T (F P)) (f : Fin n → OMsgP 1 a T d (F P)) (hd : d ≤ a)
    (hcf : ∀ k, (f k).base.cfg = cfg) (hR : ∀ k, (f k).base.R = R)
    (hG : ∀ k, ForestGTP d (f k)) (hsort : Monotone fun k => posN (f k).base.b[0]) :
    ForestGTP d (joinVec cfg R f) ∨ Blake2bCollision :=
  joinFB (fun _ => vertexCollision_blake2b) cfg R f hd hcf hR hG hsort

/-- Every accepted reader row opens its tree or gives a BLAKE2b collision. -/
theorem ens_opened' (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N]
    (sw : Vector UInt64 4) (cv : Vector UInt8 32)
    (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)
    (hpa : 2 ^ sh.a < P) (balance : Balance (F P))
    (hN : N < P) (han : sh.a ≤ nb) (hnb : 2 ^ nb < P)
    (hA : 2 ^ (sh.a + 1) < P) (hkey : key < P)
    (witness : EnsembleWitness (ens sh s8 key nb N sw cv h4 h64 ha hpa balance).ensemble)
    (hcon : witness.Constraints) (hfit : witness.InteractionsFit balance)
    (hbal : witness.Balanced balance) (table : Table (F P)) (ht : table ∈ witness.tables)
    (hcomp : table.component = readerComp sh s8 key nb N sw cv h4 h64 ha)
    (row : Array (F P)) (hrow : row ∈ table.table) :
    Opened sh s8 key nb N sw cv Blake2bCollision
      ((readerComp sh s8 key nb N sw cv h4 h64 ha).rowInput (table.environment row)) :=
  ens_opened sh s8 key nb N sw cv h4 h64 ha hpa balance
    (fun _ => vertexCollision_blake2b) hN han hnb hA hkey witness hcon hfit hbal
    table ht hcomp row hrow

end FlashVerify.Lane.Head.MerkleGrid
