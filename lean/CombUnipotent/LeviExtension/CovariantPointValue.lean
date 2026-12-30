import CombUnipotent.LeviExtension.GeometricPointEvaluation

/-! # The geometric point evaluation of a pure tensor uses the original section -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The geometric point evaluation of a pure tensor uses the original section. -/
theorem covariant_point_value (hl : H ≤ levi s E) (D : H → End ℂ U)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) (a : Ω) (x : covariantModule hE hl D) :
    geometricPointEvaluation hE hl D χ (a ⊗ₜ[ℂ] x) =
      a • regularPointMap χ U x.val := by
  unfold geometricPointEvaluation
  rw [LinearMap.liftBaseChange_tmul] <;> rfl

end BMSZ.Theory.LeviExtension.CompactBase
