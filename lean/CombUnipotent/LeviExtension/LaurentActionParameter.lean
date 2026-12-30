import CombUnipotent.LeviExtension.SectionCoefficientApply
import CombUnipotent.LeviExtension.LaurentGeometricShift
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The none section coefficient shifts the Laurent parameter by one -/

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

/-- The none section coefficient shifts the Laurent parameter by one. -/
theorem laurent_action_parameter
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G), (J.symm (Finsupp.single i f)).val g = (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i (f.val g)))
    (hm : ∀ (b : laurentRing hE s N) (x : G → laurentValues (Poly (middle Q E)) N), x ∈ M → (b.val • x) ∈ M) :
    ∀ (i : ℤ) (f : ↥F),
      sectionCoefficientAction (laurentSymbol hE s N) (T 1) (T (-1)) M hm none (J.symm (Finsupp.single i f)) =
        J.symm (Finsupp.single (i + 1) f) := by
  intro i f
  apply Subtype.ext
  rw [section_coefficient_apply]
  exact laurent_geometric_shift hE s F M J hJ i f

end BMSZ.Theory.LeviExtension.Effective
