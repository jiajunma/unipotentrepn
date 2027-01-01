import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneURight
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Only the identity fixes a coordinate under right multiplication. -/
theorem regularEntry_delta [Fintype W] (g i : W) : regularEntry (Pi.basisFun ℂ W) (1, g) i i = if g = 1 then 1 else 0 := by
  classical
  by_cases h : g = 1
  · subst g
    simp [regularEntry, Pi.basisFun_repr, doubleAction_right_apply,
      Pi.basisFun_apply, Pi.single_apply]
  · have h' : i * g ≠ i := by
      intro heq
      apply h
      have hc := congrArg (fun x : W => i⁻¹ * x) heq
      simpa [← mul_assoc] using hc
    simp [regularEntry, Pi.basisFun_repr, doubleAction_right_apply,
      Pi.basisFun_apply, Pi.single_apply, h, h', Ne.symm h']

end BMSZ.Counting.Hecke
