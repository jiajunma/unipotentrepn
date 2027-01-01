import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The difference from the selected representative lies in the kernel. -/
theorem supported_linear_residual (d : A →ₗ[ℂ] B) (s : B →ₗ[ℂ] A) (hs : ∀ y, d (s y) = y) (x : A) : x - s (d x) ∈ LinearMap.ker d := by
  rw [LinearMap.mem_ker, map_sub, hs, sub_self]

end BMSZ.Counting.JInduction
