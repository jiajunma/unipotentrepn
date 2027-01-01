import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A normalized complex linear functional on a nonzero column. -/
theorem dual_row_normalization (v : Z) (hv : v ≠ 0) :
    ∃ l : Z →ₗ[ℂ] ℂ, l v = 1 := by
  exact Module.Projective.exists_dual_eq_one ℂ hv

end BMSZ.Counting.JInduction
