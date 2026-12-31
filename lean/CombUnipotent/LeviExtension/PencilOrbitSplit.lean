import CombUnipotent.LeviExtension.PencilOrbitResidual
import CombUnipotent.LeviExtension.WittMiddle

/-! # The difference X - J annihilates J on both sides -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W)
    (l : V ≃ₗ[ℂ] V) (N : End ℂ W) {X : End ℂ V}

/-- The difference X - J annihilates J on both sides. -/
theorem pencil_orbit_split {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V} (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W) (l : V ≃ₗ[ℂ] V) (N : End ℂ W) {X : End ℂ V} (h : ∀ a b w, X (F ((a, b), w)) = F ((a, -b), N w)) (hj : ∀ a b w, J (F ((a, b), w)) = F ((a, -b), 0)) : J * (X - J) = 0 ∧ (X - J) * J = 0 := by
  constructor
  · apply LinearMap.ext
    intro v
    obtain ⟨p, rfl⟩ := F.surjective v
    rcases p with ⟨⟨a, b⟩, w⟩
    rw [Module.End.mul_apply]
    rw [pencil_orbit_residual (F := F) (N := N) h hj a b w]
    rw [hj 0 0 (N w)]
    rw [neg_zero]
    exact map_zero F
  · apply LinearMap.ext
    intro v
    obtain ⟨p, rfl⟩ := F.surjective v
    rcases p with ⟨⟨a, b⟩, w⟩
    rw [Module.End.mul_apply]
    rw [hj a b w]
    rw [pencil_orbit_residual (F := F) (N := N) h hj a (-b) 0]
    rw [map_zero]
    exact map_zero F

end BMSZ.Theory.LeviExtension.Effective
