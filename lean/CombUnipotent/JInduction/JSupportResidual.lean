import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- The residual of lifting a sample lies in the kernel. -/
theorem column_sample_residual (D : Z →ₗ[ℂ] W) (r : LinearMap.range D →ₗ[ℂ] Z) (hr : D.rangeRestrict.comp r = LinearMap.id) (z : Z) : D (r (D.rangeRestrict z) - z) = 0 := by
  have h : D.rangeRestrict (r (D.rangeRestrict z)) = D.rangeRestrict z := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hr (D.rangeRestrict z)
  have h' := congrArg Subtype.val h
  change D (r (D.rangeRestrict z)) = D z at h'
  rw [map_sub, h', sub_self]

end BMSZ.Counting.JInduction
