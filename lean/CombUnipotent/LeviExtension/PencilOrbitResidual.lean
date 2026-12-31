import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # The two images subtract to the image at the zero base point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {X Y : End ℂ V}
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (N : End ℂ W)
    {J : End ℂ V} (z : ℂ) (L : ((U × U) × W) ≃ₗ[ℂ] V) (G : End ℂ ((U × U) × W))

/-- The two images subtract to the image at the zero base point. -/
theorem pencil_orbit_residual (h : ∀ a b w, X (F ((a, b), w)) = F ((a, -b), N w)) (hj : ∀ a b w, J (F ((a, b), w)) = F ((a, -b), 0)) (a b : U) (w : W) : (X - J) (F ((a, b), w)) = F ((0, 0), N w) := by
  rw [LinearMap.sub_apply, h, hj, ← map_sub]
  simp <;> rfl

end BMSZ.Theory.LeviExtension.Effective
