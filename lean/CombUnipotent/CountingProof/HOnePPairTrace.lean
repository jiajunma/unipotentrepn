import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePInduct
import CombUnipotent.CountingProof.HOnePCross
import CombUnipotent.CountingProof.HOnePLeftUnit
import CombUnipotent.CountingProof.HOnePPairOne
import CombUnipotent.CountingProof.HOnePLeftAdjoint
import CombUnipotent.CountingProof.HOneRLeft
import CombUnipotent.CountingProof.HOneRBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The bilinear form equals the trace after index inversion. -/
theorem pairing_trace (f g : Regular W) :
    trace W (product cs (invertIndex W f) g) = pairing W f g := by
  refine regular_induction cs
    (fun f => ∀ g, trace W (product cs (invertIndex W f) g) = pairing W f g)
    ?_ ?_ ?_ ?_ ?_ f g
  · intro g
    simp only [map_zero, LinearMap.zero_apply]
  · intro g
    rw [invertIndex_standard, inv_one, one_product cs, pairing_one]
  · intro x y hx hy g
    simp only [map_add, LinearMap.add_apply, hx, hy]
  · intro c x hx g
    simp only [map_smul, LinearMap.smul_apply, hx]
  · intro i x hx g
    rw [invertIndex_left cs, product_cross cs, hx, pairing_left cs]

end BMSZ.Counting.Hecke
