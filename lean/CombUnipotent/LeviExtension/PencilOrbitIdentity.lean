import CombUnipotent.LeviExtension.PencilOrbitScaling
import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # The pencil operator matches the scaled orbit on every F-coordinate vector -/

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

/-- The pencil operator matches the scaled orbit on every F-coordinate vector. -/
theorem pencil_orbit_identity {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {X Y : End ℂ V} {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] (F : ((U × U) × W) ≃ₗ[ℂ] V) (N : End ℂ W) {J : End ℂ V} (z : ℂ) (L : ((U × U) × W) ≃ₗ[ℂ] V) (h : ∀ (a b : U) (w : W), X (F ((a, b), w)) = F ((a, -b), N w)) (hj : ∀ (a b : U) (w : W), J (F ((a, b), w)) = F ((a, -b), 0)) (hz : ∀ (a b : U) (w : W), Y (L ((a, b), w)) = L ((z • a, (-z) • b), N w)) : ∀ (v : V), Y ((F.symm.trans L) v) = (F.symm.trans L) ((z • J + (X - J)) v) := by
  intro v
  obtain ⟨x, rfl⟩ := F.surjective v
  obtain ⟨⟨a, b⟩, w⟩ := x
  have hT (y : ((U × U) × W)) : (F.symm.trans L) (F y) = L y := by
    change L (F.symm (F y)) = L y
    rw [F.symm_apply_apply]
  rw [hT, hz a b w, pencil_orbit_scaling F N z h hj a b w, hT]

end BMSZ.Theory.LeviExtension.Effective
