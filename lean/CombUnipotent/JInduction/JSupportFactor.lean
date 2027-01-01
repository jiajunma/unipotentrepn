import CombUnipotent.JInduction.JSupportSection
import CombUnipotent.JInduction.JSupportQuotient
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- Extend the linear map from the actual image of the sample map. -/
theorem column_kernel_factor (D : Z →ₗ[ℂ] W) (B : Module.End ℂ Z) (hk : ∀ z : Z, D z = 0 → B z = 0) : ∃ F : W →ₗ[ℂ] Z, F.comp D = B := by
  obtain ⟨r, hr⟩ := column_sample_section D
  obtain ⟨F, hF⟩ := (B.comp r).exists_extend
  refine ⟨F, ?_⟩
  apply LinearMap.ext
  intro z
  calc
    F (D z) = (F.comp (LinearMap.range D).subtype) (D.rangeRestrict z) := rfl
    _ = (B.comp r) (D.rangeRestrict z) := by rw [hF]
    _ = B (r (D.rangeRestrict z)) := rfl
    _ = B z := column_sample_quotient D B hk r hr z

end BMSZ.Counting.JInduction
