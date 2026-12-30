import CombUnipotent.LeviExtension.LaurentSectionIdentifySingle
import CombUnipotent.LeviExtension.LaurentCoefficientIntertwine

/-! # Coefficient intertwining gives the covariant identification -/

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

/-- Coefficient intertwining gives the covariant identification. -/
theorem laurent_covariant_coefficients (hl : H ≤ levi s E) (D : H → End ℂ N) :
    ∃ J : ↥(covariantModule hE hl (fun h : H => laurentDegreeAction (Poly (middle Q E)) N (D h))) ≃ₗ[ℂ]
        (ℤ →₀ ↥(covariantModule hE hl D)),
      (∀ x : ℤ →₀ ↥(covariantModule hE hl D),
          (J.symm x).val =
            laurentSectionWrite (laurentCoefficientsComplex (Poly (middle Q E)) N)
              (covariantModule hE hl D) x) ∧
        (∀ (i : ℤ) (f : ↥(covariantModule hE hl D)) (g : G),
          (J.symm (Finsupp.single i f)).val g =
            (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
              (Finsupp.single i (f.val g))) := by
  exact laurent_section_identify_single hE (s := s) hl
    (laurentCoefficientsComplex (Poly (middle Q E)) N) D
    (fun h : H => laurentDegreeAction (Poly (middle Q E)) N (D h))
    (fun h w i =>
      laurent_coefficient_intertwine (Poly (middle Q E)) N (D h) w i)

end BMSZ.Theory.LeviExtension.Effective
