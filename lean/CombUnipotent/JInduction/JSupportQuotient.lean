import CombUnipotent.JInduction.JSupportResidual
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- The endomorphism is constant on fibres of the sample map. -/
theorem column_sample_quotient (D : Z →ₗ[ℂ] W) (B : Module.End ℂ Z) (hk : ∀ z : Z, D z = 0 → B z = 0) (r : LinearMap.range D →ₗ[ℂ] Z) (hr : D.rangeRestrict.comp r = LinearMap.id) (z : Z) :
    B (r (D.rangeRestrict z)) = B z := by
  have h : B (r (D.rangeRestrict z) - z) = 0 :=
    hk _ (column_sample_residual D r hr z)
  rw [map_sub] at h
  exact sub_eq_zero.mp h

end BMSZ.Counting.JInduction
