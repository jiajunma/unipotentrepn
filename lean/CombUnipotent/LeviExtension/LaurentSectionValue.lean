import CombUnipotent.LeviExtension.LaurentShift

/-! # Geometric evaluation of finite Laurent sums with arbitrary coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- Geometric evaluation of finite Laurent sums with arbitrary coefficients. -/
def laurentSectionValue (U : Type) [AddCommGroup U] [Module Ω U] (c : Ω) :
    (ℤ →₀ U) →ₗ[Ω] U :=
  Finsupp.lsum Ω (fun i : ℤ ↦ c ^ i • (LinearMap.id : End Ω U))

end BMSZ.Theory.LeviExtension.Effective
