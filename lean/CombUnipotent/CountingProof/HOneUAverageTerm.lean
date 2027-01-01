import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Schur averaging for one summand. -/
theorem regularProjection_average_term [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) [X.IsIrreducible] (u : W → ℂ) (x a t : W) : X.character x * (X.character (a * t⁻¹) * u t) = X.character 1 * mean (fun s : W => X.character (s * x * s⁻¹ * a * t⁻¹) * u t) := by
  rw [← mul_assoc, JInduction.averaged, mul_assoc, ← mean_right]
  simp only [mul_assoc]

end BMSZ.Counting.Hecke
