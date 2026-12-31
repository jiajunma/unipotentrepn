import CombUnipotent.LeviExtension.PencilPlaneAction
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Skew-adjointness follows from bilinearity and symmetry -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (u v : V)

/-- Skew-adjointness follows from bilinearity and symmetry. -/
theorem pencil_plane_ambient (he : Q.ε = 1) :
    ((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) ∈ Q.g := by
  intro x y
  have hxu : Q.B x u = Q.B u x := by
    simpa [he] using Q.B_swap u x
  have hxv : Q.B x v = Q.B v x := by
    simpa [he] using Q.B_swap v x
  simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hxu, hxv]
  ring

end BMSZ.Theory.LeviExtension.Effective
