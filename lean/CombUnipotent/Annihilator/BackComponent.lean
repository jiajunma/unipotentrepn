import CombUnipotent.Annihilator.IsolatingWeight

/-! # The integral component of a reverse translation
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots) [Fintype R.weyl]

theorem back_component (p z : B.Weight) (w : R.weyl) (hm : w.val p - z - (p - z) ∈ R.rootLattice) :
  w⁻¹ ∈ R.integralGroup p := by
  apply (R.integralGroup p).inv_mem
  apply R.root_geometry.root_stabilizer
  rwa [show w.val p - z - (p - z) = w.val p - p by abel] at hm

end BMSZ.Counting.Continuation.AV.Flag.Roots
