import CombUnipotent.CountingProof.HeckeProduct
import CombUnipotent.CountingProof.HOnePBasisUnit

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The identity basis element is a right unit. -/
theorem product_one (f : Regular W) : product cs f (standard 1) = f := by
  induction f using Finsupp.induction_linear with
  | zero =>
      simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy =>
      rw [map_add, LinearMap.add_apply, hx, hy]
  | single w c =>
      have h : (Finsupp.single w c : Regular W) = c • standard w := by
        simp [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single]
      simp only [h, map_smul, LinearMap.smul_apply, standard_product_one]

end BMSZ.Counting.Hecke
