import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneURight
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Expand the convolution at a point. -/
theorem regularProjection_apply [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) (u : W → ℂ) (x : W) :
    regularProjection X u x = ∑ g : W, X.character g⁻¹ * u (x * g) := by
  simp only [regularProjection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    doubleAction_right_apply]

end BMSZ.Counting.Hecke
