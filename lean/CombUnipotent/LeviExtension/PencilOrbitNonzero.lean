import CombUnipotent.LeviExtension.WittMiddle

/-! # Intertwining propagates nilpotence -/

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

/-- Intertwining propagates nilpotence. -/
theorem pencil_orbit_nonzero {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {E : Submodule ℂ V} {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (N : End ℂ W) (y : End ℂ (middle Q E)) (r : W ≃ₗ[ℂ] ↥(middle Q E)) (hi : ∀ w, y (r w) = r (N w)) (n : ℕ) (hn : N ^ n = 0) : y ^ n = 0 := by
  have H : ∀ m : ℕ, ∀ w : W, (y ^ m) (r w) = r ((N ^ m) w) := by
    intro m
    induction m with
    | zero =>
        intro w
        simp
    | succ m ih =>
        intro w
        rw [pow_succ' y m, pow_succ' N m, Module.End.mul_apply,
          Module.End.mul_apply, ih, hi]
  apply LinearMap.ext
  intro z
  obtain ⟨w, hw⟩ := r.surjective z
  rw [← hw]
  rw [H n w, hn]
  simp

end BMSZ.Theory.LeviExtension.Effective
