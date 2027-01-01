import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUApply
import CombUnipotent.CountingProof.HOneURotate
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Expand as a linear combination of translates of the character. -/
theorem regularProjection_sum [Fintype W] [FiniteDimensional ℂ V] (X : Representation ℂ W V) (u : W → ℂ) (x : W) : regularProjection X u x = ∑ t : W, X.character (x * t⁻¹) * u t := by
  rw [regularProjection_apply]
  rw [← Equiv.sum_comp (Equiv.mulLeft x)
    (fun t : W => X.character (x * t⁻¹) * u t)]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  exact congrArg (fun c : ℂ => c * u (x * g))
    (regularProjection_rotate X x g)

end BMSZ.Counting.Hecke
