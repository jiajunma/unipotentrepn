import CombUnipotent.LeviExtension.LaurentGeometricEvaluation
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.CovariantEvaluation

/-! # Compose Laurent evaluation with covariant evaluation -/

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

/-- Compose Laurent evaluation with covariant evaluation. -/
theorem laurent_evaluation_composition
    (hl : H ≤ levi s E) (D : H → End ℂ N)
    (M : Submodule (orbitAlgebra s (grading hE))
      (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥(covariantModule hE hl D)))
    (c z : Ω) (i : ℤ) (f : ↥(covariantModule hE hl D)) :
    (((covariantEvaluation hE hl D).baseChange Ω).comp
        (laurentSectionEvaluation (M := ↥M)
          (F := ↥(covariantModule hE hl D)) Ω J c))
        (z ⊗ₜ[ℂ] J.symm (Finsupp.single i f)) =
      c ^ i • (z ⊗ₜ[ℂ] f.val 1) := by
  rw [LinearMap.comp_apply, laurent_geometric_evaluation, map_smul]
  congr 1

end BMSZ.Theory.LeviExtension.Effective
