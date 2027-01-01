import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePAct

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The inverse acts on the first factor of a product. -/
theorem product_leftInv (i : B) (f g : Regular W) :
    product cs (OAI.KLInvariance.Hecke.leftInv cs parameter i f) g =
      OAI.KLInvariance.Hecke.leftInv cs parameter i (product cs f g) := by
  unfold OAI.KLInvariance.Hecke.leftInv
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [map_sub, map_smul]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  have h := product_actLeft cs i f g
  unfold actLeft at h
  rw [h]

end BMSZ.Counting.Hecke
