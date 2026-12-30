import CombUnipotent.LeviExtension.GeometricConjugationFamily
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.RegularPost

/-! # Geometric conjugation is injective -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Geometric conjugation is injective. -/
theorem geometric_conjugation_injective (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    Function.Injective (geometricConjugation s χ) := by
  obtain ⟨e, hf, hi⟩ := geometric_conjugation_family s χ
  rw [← hf]
  exact e.injective

end BMSZ.Theory.LeviExtension.CompactBase
