import CombUnipotent.JInduction.JSupportSeparate
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- All column maps detect vanishing, including the zero domain. -/
theorem column_map_zero (b : Z →ₗ[ℂ] U) (z : Z) (ht : ∀ T : U →ₗ[ℂ] Z, T (b z) = 0) : b z = 0 := by
  by_contra hn
  obtain ⟨T, hT⟩ := column_map_separates b z hn
  exact hT (ht T)

end BMSZ.Counting.JInduction
