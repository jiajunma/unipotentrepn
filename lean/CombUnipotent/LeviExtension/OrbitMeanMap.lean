import CombUnipotent.LeviExtension.MeanCovarianceTest
import CombUnipotent.LeviExtension.OrbitGradingPoint
import CombUnipotent.LeviExtension.MeanLevi
import CombUnipotent.LeviExtension.BaseInvariant

/-! # The averaged functions assemble into a linear map into the fixed orbit algebra -/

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

/-- The averaged functions assemble into a linear map into the fixed orbit algebra. -/
theorem orbit_mean_map (R : Dual ℂ (↥(levi s E) → ℂ)) (hA : ∀ f ∈ CoverRing.ring s, averaged R f ∈ orbitAlgebra s (grading hE)) :
    ∃ r : CoverRing.ring s →ₗ[ℂ] orbitAlgebra s (grading hE),
      ∀ f : CoverRing.ring s, (r f).val = averaged R f.val := by
  refine ⟨{ toFun := fun f => ⟨averaged R f.val, hA f.val f.property⟩
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro f₁ f₂
    apply Subtype.ext
    funext x
    change R (fun h : ↥(levi s E) => f₁.val (x * h.val) + f₂.val (x * h.val)) =
      R (fun h : ↥(levi s E) => f₁.val (x * h.val)) +
        R (fun h : ↥(levi s E) => f₂.val (x * h.val))
    exact map_add R
      (fun h : ↥(levi s E) => f₁.val (x * h.val))
      (fun h : ↥(levi s E) => f₂.val (x * h.val))
  · intro c f
    apply Subtype.ext
    funext x
    change R (fun h : ↥(levi s E) => c • f.val (x * h.val)) =
      c • R (fun h : ↥(levi s E) => f.val (x * h.val))
    exact map_smul R c
      (fun h : ↥(levi s E) => f.val (x * h.val))
  · intro f
    rfl

end BMSZ.Theory.LeviExtension.CompactBase
