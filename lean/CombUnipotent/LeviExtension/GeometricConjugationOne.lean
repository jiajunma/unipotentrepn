import CombUnipotent.LeviExtension.GeometricConjugationPure
import CombUnipotent.LeviExtension.RegularPointApply
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.RegularPost

/-! # Conjugation fixes the unit and regular evaluation preserves it -/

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

/-- Conjugation fixes the unit and regular evaluation preserves it. -/
theorem geometric_conjugation_one (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    geometricConjugation s χ 1 = 1 := by
  have hconj :
      (fun g : G ↦ (s.rep g).conj.toLinearMap (1 : End ℂ V)) =
        Function.const G (1 : End ℂ V) := by
    funext g
    change (s.rep g).conjAlgEquiv ℂ (1 : End ℂ V) = (1 : End ℂ V)
    exact map_one _
  calc
    geometricConjugation s χ (1 : Ω ⊗[ℂ] End ℂ V) =
        geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] (1 : End ℂ V)) := by
      rw [Algebra.TensorProduct.one_def]
    _ = (1 : Ω) • regularPointMap χ (End ℂ V)
          (fun g : G ↦ (s.rep g).conj.toLinearMap (1 : End ℂ V)) :=
      geometric_conjugation_pure s χ (1 : Ω) (1 : End ℂ V)
    _ = (1 : Ω) • regularPointMap χ (End ℂ V)
          (Function.const G (1 : End ℂ V)) := by
      rw [hconj]
    _ = (1 : Ω) • ((1 : Ω) ⊗ₜ[ℂ] (1 : End ℂ V)) := by
      exact congrArg (fun t : Ω ⊗[ℂ] End ℂ V ↦ (1 : Ω) • t)
        (regular_point_apply χ (1 : End ℂ V))
    _ = (1 : Ω) ⊗ₜ[ℂ] (1 : End ℂ V) := one_smul Ω _
    _ = (1 : Ω ⊗[ℂ] End ℂ V) := (Algebra.TensorProduct.one_def).symm

end BMSZ.Theory.LeviExtension.CompactBase
