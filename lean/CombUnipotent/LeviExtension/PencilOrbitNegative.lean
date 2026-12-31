import CombUnipotent.LeviExtension.WittMiddle

/-! # The middle lift intertwines r with N -/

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

/-- The middle lift intertwines r with N. -/
theorem pencil_orbit_negative {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (l : V ≃ₗ[ℂ] V) (N : End ℂ W) {X : End ℂ V}
    (hh : ∀ (a b : U) (w : W), X (F ((a, b), w)) = F ((0, 0), N w))
    (y : End ℂ (middle Q E)) (hm : middleLift hE y = l.conj X)
    (r : W ≃ₗ[ℂ] ↥(middle Q E))
    (fr : ∀ (w : W), (r w : V) = l (F ((0, 0), w))) :
    ∀ (w : W), y (r w) = r (N w) := by
  intro w
  apply Subtype.ext
  calc
    (y (r w) : V) = middleLift hE y (r w : V) := (middle_apply hE y (r w)).symm
    _ = l.conj X (r w : V) := by rw [hm]
    _ = l.conj X (l (F ((0, 0), w))) := by rw [fr w]
    _ = l (X (F ((0, 0), w))) := by
      change l (X (l.symm (l (F ((0, 0), w))))) = _
      rw [l.symm_apply_apply]
    _ = l (F ((0, 0), N w)) := by rw [hh 0 0 w]
    _ = (r (N w) : V) := (fr (N w)).symm

end BMSZ.Theory.LeviExtension.Effective
