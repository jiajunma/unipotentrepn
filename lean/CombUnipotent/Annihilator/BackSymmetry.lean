import CombUnipotent.Annihilator.IsolatingWeight

/-! # Symmetry of the squared weight distance
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots) [Fintype R.weyl]

theorem distance_symm (p z : B.Weight) :
  R.pairing (p-z) (p-z) = R.pairing (z-p) (z-p) := by
  rw [R.pairing_square, R.pairing_square, R.pairing_comm z p, add_comm]

end BMSZ.Counting.Continuation.AV.Flag.Roots
