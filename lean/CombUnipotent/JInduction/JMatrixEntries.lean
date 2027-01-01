import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Read the coefficients of a sum of weighted group elements. -/
theorem finite_single_coefficients [Fintype H] (F : H → ℂ) (h : H) :
    (∑ k : H, F k • MonoidAlgebra.single k (1 : ℂ)).coeff h = F h := by
  classical
  rw [MonoidAlgebra.coeff_sum]
  simp [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, smul_eq_mul]

end BMSZ.Counting.JInduction
