import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.RegularPointPure

/-! # Evaluate geometric conjugation on a pure tensor -/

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

/-- Evaluate geometric conjugation on a pure tensor. -/
theorem geometric_conjugation_pure (χ : CoverRing.ring s →ₐ[ℂ] Ω) (z : Ω) (a : End ℂ V) :
    geometricConjugation s χ (z ⊗ₜ[ℂ] a) =
      z • regularPointMap χ (End ℂ V) (fun g : G ↦ (s.rep g).conj.toLinearMap a) := by
  simp only [geometricConjugation]
  apply regular_operator_apply <;>
    simpa using geometric_conjugation_regular s a

end BMSZ.Theory.LeviExtension.CompactBase
