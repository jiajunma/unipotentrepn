import CombUnipotent.LeviExtension.PencilPlaneKernel
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Skewness and the pencil kernel annihilate T x -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- Skewness and the pencil kernel annihilate T x. -/
theorem pencil_short_right (ht : T ∈ Q.p) (hu : T u = 0) (hv : T v = 0) : ∀ x : V, ((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) (T x) = 0 := by
  intro x
  have hBu : Q.B u (T x) = 0 := by
    simpa [hu] using ht.1 u x
  have hBv : Q.B v (T x) = 0 := by
    simpa [hv] using ht.1 v x
  exact pencil_plane_kernel u v (T x) hBu hBv

end BMSZ.Theory.LeviExtension.Effective
