import CombUnipotent.LeviExtension.LaurentCoefficients

/-! # Laurent coefficient extraction with the original complex scalar actions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- Laurent coefficient extraction with the original complex scalar actions. -/
def laurentCoefficientsComplex :
    laurentValues P U ≃ₗ[ℂ] (ℤ →₀ U) :=
  letI : IsScalarTower ℂ (coeff P U) U :=
    (Module.isTorsionBySet_annihilator P U).isScalarTower
  (laurentCoefficients P U).restrictScalars ℂ

end BMSZ.Theory.LeviExtension.Effective
