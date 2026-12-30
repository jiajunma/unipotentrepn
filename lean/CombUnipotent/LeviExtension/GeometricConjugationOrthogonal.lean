import CombUnipotent.LeviExtension.GeometricConjugationInjective
import CombUnipotent.LeviExtension.GeometricConjugationLift
import CombUnipotent.LeviExtension.WittSeparation

/-! # Injectivity and multiplicativity give orthogonality of the factors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]
    {S : Type} [CommRing S] [Algebra ℂ S]

/-- Injectivity and multiplicativity give orthogonality of the factors. -/
theorem geometric_conjugation_orthogonal (χ : CoverRing.ring s →ₐ[ℂ] Ω)
    (X T : Ω ⊗[ℂ] End ℂ V)
    (h : geometricConjugation s χ X * geometricConjugation s χ T = 0) :
    X * T = 0 := by
  apply geometric_conjugation_injective s χ
  rw [geometric_conjugation_lift s χ, h, map_zero]

end BMSZ.Theory.LeviExtension.CompactBase
