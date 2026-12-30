import CombUnipotent.LeviExtension.GeometricConjugationInjective
import CombUnipotent.LeviExtension.GeometricConjugationPower
import CombUnipotent.LeviExtension.WittSeparation

/-! # Injectivity and power preservation make geometric conjugation reflect nilpotence -/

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

/-- Injectivity and power preservation make geometric conjugation reflect nilpotence. -/
theorem geometric_conjugation_nilpotent (χ : CoverRing.ring s →ₐ[ℂ] Ω) (T : Ω ⊗[ℂ] End ℂ V) (h : IsNilpotent (geometricConjugation s χ T)) : IsNilpotent T := by
  rcases h with ⟨n, hn⟩
  refine ⟨n, geometric_conjugation_injective s χ ?_⟩
  rw [geometric_conjugation_power s χ T n, hn, map_zero]

end BMSZ.Theory.LeviExtension.CompactBase
