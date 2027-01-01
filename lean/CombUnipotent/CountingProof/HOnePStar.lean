import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePInduct
import CombUnipotent.CountingProof.HOnePAct
import CombUnipotent.CountingProof.HOnePInterchange
import CombUnipotent.CountingProof.HOnePUnit
import CombUnipotent.CountingProof.HOnePLeftUnit
import CombUnipotent.CountingProof.HOneRLeft
import CombUnipotent.CountingProof.HOneRBasis

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Index inversion is an anti-involution of the regular product. -/
theorem invertIndex_product (f g : Regular W) :
    invertIndex W (product cs f g) = product cs (invertIndex W g) (invertIndex W f) := by
  refine regular_induction cs
    (fun f => invertIndex W (product cs f g) =
      product cs (invertIndex W g) (invertIndex W f)) ?_ ?_ ?_ ?_ ?_ f
  · simp only [map_zero, LinearMap.zero_apply]
  · rw [one_product cs, invertIndex_standard, inv_one, product_one cs]
  · intro f₁ f₂ h₁ h₂
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
  · intro c f ih
    simp only [map_smul, LinearMap.smul_apply, ih]
  · intro i f ih
    rw [product_actLeft cs, invertIndex_left cs, ih, invertIndex_left cs,
      product_actRight cs]

end BMSZ.Counting.Hecke
