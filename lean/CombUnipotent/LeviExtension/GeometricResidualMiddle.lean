import CombUnipotent.LeviExtension.GeometricResidualPullback
import CombUnipotent.LeviExtension.MiddleTensorNilpotent
import CombUnipotent.LeviExtension.MiddleTensorRecovery
import CombUnipotent.LeviExtension.MiddleLiftCompression
import CombUnipotent.LeviExtension.WittSeparation

/-! # The residual is the lift of a nilpotent middle compression -/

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

/-- The residual is the lift of a nilpotent middle compression. -/
theorem geometric_residual_middle
    (χ : CoverRing.ring s →ₐ[ℂ] Ω)
    (v : Ω ⊗[ℂ] End ℂ V)
    (hl : geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] grading hE) * v = 0)
    (hr : v * geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] grading hE) = 0)
    (hn : IsNilpotent v) :
    ∃ y : Ω ⊗[ℂ] End ℂ (middle Q E),
      IsNilpotent y ∧
        geometricConjugation s χ ((middleLift hE).lTensor Ω y) = v := by
  obtain ⟨T, hT, hleft, hright, hTn⟩ :=
    geometric_residual_pullback hE s χ v hl hr hn
  refine ⟨(middleLiftCompression hE).lTensor Ω T, ?_, ?_⟩
  · exact middle_tensor_nilpotent hE T hleft hright hTn
  · rw [middle_tensor_recovery hE T hleft hright]
    exact hT

end BMSZ.Theory.LeviExtension.CompactBase
