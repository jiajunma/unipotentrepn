import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HOneUSum
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Move the character convolution sum through the mean. -/
theorem regularProjection_mean_sum [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) (u : W → ℂ) (x a : W) : mean (fun s : W => regularProjection X u (s * x * s⁻¹ * a)) = ∑ t : W, mean (fun s : W => X.character (s * x * s⁻¹ * a * t⁻¹) * u t) := by
  simp_rw [regularProjection_sum X u]
  exact mean_sum (fun t s : W => X.character (s * x * s⁻¹ * a * t⁻¹) * u t)

end BMSZ.Counting.Hecke
