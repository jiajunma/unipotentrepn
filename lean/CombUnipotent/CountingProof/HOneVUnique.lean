import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVDiff
import CombUnipotent.CountingProof.HOneVVanishing
import CombUnipotent.CountingProof.HOneVDiffStrict

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Uniqueness of a bar-fixed triangular column. -/
theorem canonical_unique {y : W} {f g : Regular W} (hf : IsColumn cs y f) (hg : IsColumn cs y g) :
    f = g := by
  apply sub_eq_zero.mp
  refine bar_strict_zero cs ?_ ?_
  · rw [bar_sub cs, hf.1, hg.1]
  · exact column_sub_strict cs hf hg

end BMSZ.Counting.Hecke
