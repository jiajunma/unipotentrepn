import CombUnipotent.LeviExtension.LaurentGeometricShift
import CombUnipotent.LeviExtension.LaurentCovariantSingle
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # Covariant stability follows from stability on shifted single coefficients -/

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

/-- Covariant stability follows from stability on shifted single coefficients. -/
theorem laurent_covariant_forward
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G),
      (J.symm (Finsupp.single i f)).val g =
        (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
          (Finsupp.single i (f.val g))) :
    ∀ x ∈ M,
      Function.const G (T (1 : ℤ) : punctured (Poly (middle Q E)) N) • x ∈ M := by
  have hb : ∀ (i : ℤ) (f : ↥F),
      Function.const G (T (1 : ℤ) : punctured (Poly (middle Q E)) N) •
          (J.symm (Finsupp.single i f)).val ∈ M := by
    intro i f
    rw [laurent_geometric_shift hE s F M J hJ i f]
    exact (J.symm (Finsupp.single (i + 1) f)).property
  exact laurent_covariant_single hE s F M J
    (Function.const G (T (1 : ℤ) : punctured (Poly (middle Q E)) N)) hb

end BMSZ.Theory.LeviExtension.Effective
