import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HOneUAverage
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- The recovered function is a scalar multiple of the character. -/
theorem regularProjection_scaled [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) [X.IsIrreducible] (u : W → ℂ) (a : W) :
    regularProjection X u a • X.character =
      X.character 1 • (fun x => mean (fun s : W => regularProjection X u (s * x * s⁻¹ * a))) := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (regularProjection X u a) (X.character x)]
  exact regularProjection_average X u x a

end BMSZ.Counting.Hecke
