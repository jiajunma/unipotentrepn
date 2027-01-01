import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The kernel and the selected image determine both summands uniquely. -/
theorem supported_linear_unique (d : A →ₗ[ℂ] B) (s : B →ₗ[ℂ] A) (hs : ∀ y, d (s y) = y) (x z : A) (y : B) (hz : z ∈ LinearMap.ker d) (hx : x = s y + z) : y = d x ∧ z = x - s (d x) := by
  have hzd : d z = 0 := LinearMap.mem_ker.mp hz
  have hdx : d x = y := by
    rw [hx, map_add, hs y, hzd, add_zero]
  constructor
  · exact hdx.symm
  · rw [hdx, hx, add_sub_cancel_left]

end BMSZ.Counting.JInduction
