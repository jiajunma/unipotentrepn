import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {G : Type} [Group G]

/-- The coefficient of an inverse translate is the original coefficient on the translated label. -/
theorem integral_range_move (u : G) (x : MonoidAlgebra ℂ G) (y : G) : (MonoidAlgebra.single u⁻¹ (1 : ℂ) * x).coeff y = x.coeff (u*y) := by
  rw [MonoidAlgebra.coeff_single_mul_apply x (1 : ℂ) u⁻¹ y]
  simp only [inv_inv, one_mul]

end BMSZ.Counting.JInduction
