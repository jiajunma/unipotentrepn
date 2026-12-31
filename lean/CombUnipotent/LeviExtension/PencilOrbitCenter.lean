import CombUnipotent.LeviExtension.WittMiddle

/-! # Conjugation and the pencil relation give the grading formula -/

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

/-- Conjugation and the pencil relation give the grading formula. -/
theorem pencil_orbit_center (he : l.conj J = grading hE) (hj : ∀ a b w, J (F ((a,b),w)) = F ((a,-b),0)) : ∀ (a b : U) (w : W), grading hE (l (F ((a,b),w))) = l (F ((a,-b),0)) := by
  have hconj : ∀ v : V, l.conj J (l v) = l (J v) := by
    intro v
    change l (J (l.symm (l v))) = l (J v)
    rw [l.symm_apply_apply]
  intro a b w
  rw [← he, hconj, hj a b w]

end BMSZ.Theory.LeviExtension.Effective
