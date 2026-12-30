import CombUnipotent.LeviExtension.GeometricConjugationPullback
import CombUnipotent.LeviExtension.GeometricConjugationOrthogonal
import CombUnipotent.LeviExtension.GeometricConjugationNilpotent
import CombUnipotent.LeviExtension.WittSeparation

/-! # Pull back the residual through geometric conjugation and reflect its annihilation and nilpotence -/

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

/-- Pull back the residual through geometric conjugation and reflect its annihilation and nilpotence. -/
theorem geometric_residual_pullback (χ : CoverRing.ring s →ₐ[ℂ] Ω) (v : Ω ⊗[ℂ] End ℂ V)
    (hl : geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] grading hE) * v = 0)
    (hr : v * geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] grading hE) = 0)
    (hn : IsNilpotent v) :
    ∃ T : Ω ⊗[ℂ] End ℂ V, geometricConjugation s χ T = v ∧
      ((1 : Ω) ⊗ₜ[ℂ] grading hE) * T = 0 ∧
      T * ((1 : Ω) ⊗ₜ[ℂ] grading hE) = 0 ∧ IsNilpotent T := by
  obtain ⟨T, hT⟩ := geometric_conjugation_pullback s χ v
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · apply geometric_conjugation_orthogonal s χ
    rw [hT]
    exact hl
  · apply geometric_conjugation_orthogonal s χ
    rw [hT]
    exact hr
  · apply geometric_conjugation_nilpotent s χ T
    rw [hT]
    exact hn

end BMSZ.Theory.LeviExtension.CompactBase
