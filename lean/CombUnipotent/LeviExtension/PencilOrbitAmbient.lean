import CombUnipotent.LeviExtension.PencilOrbitCenter
import CombUnipotent.LeviExtension.PencilOrbitKernel
import CombUnipotent.LeviExtension.WittMiddle

/-! # The conjugated zero-parameter value lies in the grading kernel and hence in the middle space -/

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

/-- The conjugated zero-parameter value lies in the grading kernel and hence in the middle space. -/
theorem pencil_orbit_ambient (he : l.conj J = grading hE)
    (hj : ∀ (a b : U) (w : W), J (F ((a, b), w)) = F ((a, -b), 0)) (w : W) :
    l (F ((0, 0), w)) ∈ middle Q E := by
  have hJ : J (F ((0, 0), w)) = 0 := by
    rw [hj, neg_zero]
    exact map_zero F
  apply (pencil_orbit_kernel hE _).mp
  rw [← he]
  calc
    (l.conj J) (l (F ((0, 0), w))) = l (J (F ((0, 0), w))) := by
      change l (J (l.symm (l (F ((0, 0), w))))) = l (J (F ((0, 0), w)))
      rw [l.symm_apply_apply]
    _ = 0 := by rw [hJ, map_zero]

end BMSZ.Theory.LeviExtension.Effective
