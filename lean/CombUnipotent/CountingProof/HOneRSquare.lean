import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneRLeft
import CombUnipotent.CountingProof.HOneQuadratic

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The normalized quadratic relation on the right. -/
theorem right_quadratic (i : B) :
    actRight cs i * actRight cs i = 1 + parameter • actRight cs i := by
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := (invertIndex W).surjective v
  have hquad : actLeft cs i (actLeft cs i w) =
      w + parameter • actLeft cs i w := by
    have h := congrArg (fun f : Module.End Scalars (Regular W) => f w)
      (quadratic cs i)
    simpa [parameter, Module.End.mul_apply] using h
  change actRight cs i (actRight cs i (invertIndex W w)) =
    invertIndex W w + parameter • actRight cs i (invertIndex W w)
  calc
    actRight cs i (actRight cs i (invertIndex W w))
        = actRight cs i (invertIndex W (actLeft cs i w)) := by
            rw [← invertIndex_left cs i w]
    _ = invertIndex W (actLeft cs i (actLeft cs i w)) :=
            (invertIndex_left cs i (actLeft cs i w)).symm
    _ = invertIndex W (w + parameter • actLeft cs i w) := by
            rw [hquad]
    _ = invertIndex W w + parameter • invertIndex W (actLeft cs i w) := by
            rw [map_add, map_smul]
    _ = invertIndex W w + parameter • actRight cs i (invertIndex W w) := by
            rw [invertIndex_left cs i w]

end BMSZ.Counting.Hecke
