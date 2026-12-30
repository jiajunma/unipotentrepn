import CombUnipotent.LeviExtension.EffectiveEntry
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Extending the coefficient operators before imposing any equations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]

/-- The actual multiplication operators extended to the value field. -/
def actionExtension : B →ₐ[ℂ] End Ω (Ω ⊗[ℂ] M) :=
  (Module.End.baseChangeHom ℂ Ω M).comp (Algebra.lsmul ℂ ℂ M)

end BMSZ.Theory.LeviExtension.Effective
