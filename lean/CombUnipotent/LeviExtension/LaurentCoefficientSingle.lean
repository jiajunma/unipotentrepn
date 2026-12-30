import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # A basis monomial tensor has a single Laurent coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- A basis monomial tensor has a single Laurent coefficient. -/
theorem laurent_coefficient_single (i : ℤ) (x : U) :
    laurentCoefficientsComplex P U ((T i : punctured P U) ⊗ₜ[coeff P U] x) =
      (Finsupp.single i x : ℤ →₀ U) := by
  change laurentCoefficients P U
      ((T i : punctured P U) ⊗ₜ[coeff P U] x) = _
  rw [laurentCoefficients,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
  rw [show (T i : punctured P U) =
      AddMonoidAlgebra.basis ℤ (coeff P U) i from rfl,
    Module.Basis.repr_self]
  simp

end BMSZ.Theory.LeviExtension.Effective
