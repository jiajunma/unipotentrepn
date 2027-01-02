import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.JInduction.JRangeRead
import CombUnipotent.JInduction.JRangeMove

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {G : Type} [Group G]

/-- The preimage coefficient is determined by translation along the inclusion. -/
theorem integral_range_formula (K : Subgroup G) (u : G) (x : MonoidAlgebra ℂ G) (a : MonoidAlgebra ℂ K) (ha : (MonoidAlgebra.single u⁻¹ (1 : ℂ) * x) = MonoidAlgebra.mapDomainAlgHom ℂ ℂ K.subtype a) (h : K) : a.coeff h = x.coeff (u * h.val) := by
  rw [← integral_range_coeff K a h, ← ha]
  exact integral_range_move u x h.val

end BMSZ.Counting.JInduction
