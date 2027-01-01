import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Evaluate a finite decomposition of the retraction. -/
theorem column_factor_sum [Fintype ι] (q : V →ₗ[ℂ] U) (m : ι → V →ₗ[ℂ] ℂ)
    (u : ι → U) (hq : ∀ z, q z = ∑ j : ι, m j z • u j)
    (T : U →ₗ[ℂ] Z) (z : V) :
    T (q z) = ∑ j : ι, m j z • T (u j) := by
  rw [hq z, map_sum]
  simp only [map_smul]

end BMSZ.Counting.JInduction
