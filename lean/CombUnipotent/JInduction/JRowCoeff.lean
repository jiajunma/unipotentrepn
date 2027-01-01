import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Coefficient of a lifted column with a fixed row. -/
theorem row_lift_coeff [Fintype G] [FiniteDimensional ℂ Z]
    (S : Representation ℂ G Z) (p : Z →ₗ[ℂ] ℂ) (w : Z) (x : G) :
    (rowLift S p w).coeff x =
      ((finrank ℂ Z : ℂ) / (Fintype.card G : ℂ)) * p (S x⁻¹ w) := by
  rw [rowLift, matrix_lift_coeff, matrix_lift_rank_trace (S x⁻¹) p w]

end BMSZ.Counting.JInduction
