import CombUnipotent.LeviExtension.PencilOrbitResidual
import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # Linear expansion gives the orbit scaling formula -/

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

/-- Linear expansion gives the orbit scaling formula. -/
theorem pencil_orbit_scaling {X : End ℂ V} (F : ((U × U) × W) ≃ₗ[ℂ] V) (N : End ℂ W) {J : End ℂ V} (z : ℂ)
    (h : ∀ a b w, X (F ((a, b), w)) = F ((a, -b), N w))
    (hj : ∀ a b w, J (F ((a, b), w)) = F ((a, -b), 0)) (a b : U) (w : W) :
    (z • J + (X - J)) (F ((a, b), w)) = F ((z • a, (-z) • b), N w) := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, hj a b w,
    pencil_orbit_residual F N h hj a b w, ← map_smul F, ← map_add F]
  congr 1
  simp [smul_neg, neg_smul]

end BMSZ.Theory.LeviExtension.Effective
