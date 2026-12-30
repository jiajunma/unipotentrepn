import CombUnipotent.LeviExtension.LaurentParameterNegative
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.StableUnitTranslate
import CombUnipotent.LeviExtension.LaurentCoefficientConstant

/-! # The Laurent parameter shifts the coefficient index pointwise -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

/-- The Laurent parameter shifts the coefficient index pointwise. -/
theorem laurent_geometric_basis
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE))
      (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G),
      (J.symm (Finsupp.single i f)).val g =
        (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
          (Finsupp.single i (f.val g))) :
    ∀ (i : ℤ) (f : ↥F),
      Function.const G
          (T (-1 : ℤ) : punctured (Poly (middle Q E)) N) •
          (J.symm (Finsupp.single i f)).val =
        (J.symm (Finsupp.single (i - 1) f)).val := by
  intro i f
  funext g
  change (T (-1 : ℤ) : punctured (Poly (middle Q E)) N) •
      (J.symm (Finsupp.single i f)).val g =
    (J.symm (Finsupp.single (i - 1) f)).val g
  rw [hJ i f g, hJ (i - 1) f g]
  exact laurent_parameter_negative (Poly (middle Q E)) N i (f.val g)

end BMSZ.Theory.LeviExtension.Effective
