import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- Compute a diagonal entry by summing weighted right coefficients. -/
theorem regularDiagonal_sum [Fintype W] [FiniteDimensional ℂ V]
    (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) (i : W) :
    regularDiagonal d X i =
      ∑ g : W, X.character g⁻¹ * regularEntry d (1, g) i i := by
  classical
  simp only [regularDiagonal, regularProjection, regularEntry, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

end BMSZ.Counting.Hecke
