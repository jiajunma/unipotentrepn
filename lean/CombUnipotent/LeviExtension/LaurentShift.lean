import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Field.Basic

/-! # The exponent shift on finite Laurent sums with vector coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- The exponent shift on finite Laurent sums with vector coefficients. -/
def laurentShift (Ω U : Type) [Field Ω] [AddCommGroup U] [Module Ω U] :
    End Ω (ℤ →₀ U) :=
  Finsupp.lmapDomain U Ω (fun i : ℤ ↦ i + 1)

end BMSZ.Theory.LeviExtension.Effective
