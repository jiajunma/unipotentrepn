import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HOneUAverageTerm
import CombUnipotent.CountingProof.HOneUAverageSwap
import CombUnipotent.CountingProof.HOneUSum
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Schur averaging recovers a scalar multiple of the character. -/
theorem regularProjection_average [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) [X.IsIrreducible] (u : W → ℂ) (x a : W) : X.character x * regularProjection X u a = X.character 1 * mean (fun s : W => regularProjection X u (s * x * s⁻¹ * a)) := by
  rw [regularProjection_mean_sum X u x a, regularProjection_sum X u a]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => regularProjection_average_term X u x a t

end BMSZ.Counting.Hecke
