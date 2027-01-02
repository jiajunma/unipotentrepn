import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra
variable {G : Type} [Group G]

/-- Evaluation of a finite singleton expansion returns the actual coefficient. -/
theorem integral_range_finite [Fintype G] (α : G → ℂ) (y : G) :
    (∑ t : G, α t • MonoidAlgebra.single t (1 : ℂ)).coeff y = α y := by
  classical
  rw [MonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom (M := ℂ) y)
    (∑ t : G, (α t • MonoidAlgebra.single t (1 : ℂ)).coeff) = α y
  rw [map_sum]
  change (∑ t : G, (α t • MonoidAlgebra.single t (1 : ℂ)).coeff y) = α y
  rw [Finset.sum_eq_single y]
  · simp [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
  · intro t ht hty
    simp [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, hty, hty.symm]
  · intro hy
    exact False.elim (hy (Finset.mem_univ y))

end BMSZ.Counting.JInduction
