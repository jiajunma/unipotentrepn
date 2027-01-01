import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- The map to the actual range admits a linear section. -/
theorem column_sample_section (D : Z →ₗ[ℂ] W) :
    ∃ r : LinearMap.range D →ₗ[ℂ] Z, D.rangeRestrict.comp r = LinearMap.id := by
  exact D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict

end BMSZ.Counting.JInduction
