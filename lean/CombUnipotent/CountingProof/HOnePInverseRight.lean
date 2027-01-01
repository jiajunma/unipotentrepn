import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePInverseTwice
import CombUnipotent.CountingProof.HOneRLeft

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Index inversion sends a right simple generator to the left. -/
theorem invertIndex_right (i : B) (f : Regular W) :
    invertIndex W (actRight cs i f) = actLeft cs i (invertIndex W f) := by
  apply (invertIndex W).injective
  rw [invertIndex_square, invertIndex_left cs, invertIndex_square]

end BMSZ.Counting.Hecke
