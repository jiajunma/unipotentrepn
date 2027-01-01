import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The character factor after a change of index. -/
theorem regularProjection_rotate [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) (x g : W) :
    X.character g⁻¹ = X.character (x * (x * g)⁻¹) := by
  calc
    X.character g⁻¹ = X.character ((g⁻¹ * x⁻¹) * x) := by
      apply congrArg X.character
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = X.character (x * (g⁻¹ * x⁻¹)) := by
      first
      | exact Representation.char_mul_comm X (g⁻¹ * x⁻¹) x
      | exact (Representation.char_mul_comm X (g⁻¹ * x⁻¹) x).symm
    _ = X.character (x * (x * g)⁻¹) := by
      apply congrArg X.character
      simp only [mul_inv_rev]

end BMSZ.Counting.Hecke
