import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.CountingProof.HOneUGenerate
import CombUnipotent.CountingProof.HOneUPrincipal
import CombUnipotent.CountingProof.HOneUGenerator
import CombUnipotent.CountingProof.HOneUIn
import CombUnipotent.CountingProof.HOneUNonzero
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- One nonzero diagonal forces the full image into the principal span. -/
theorem principalSpan_contains [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (i : W) (hi : regularDiagonal d X i ≠ 0) (u : W → ℂ) : regularProjection X u ∈ principalSpan d i := by
  exact regularProjection_generates X (principalSpan d i) (principalSpan_stable d i) (d i)
    (regularProjection_mem X (principalSpan d i) (principalSpan_stable d i) (d i)
      (principalSpan_self d i))
    (regularProjection_ne_zero d X i hi) u

end BMSZ.Counting.Hecke
