import CombUnipotent.CountingProof.HOneRiseVertex
import CombUnipotent.CountingProof.HeckeDescents

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {L L' : Type}

/-- Pointwise complemented transport recovers the original increasing set. -/
theorem dual_increasing_set (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (x : W) : dualIndices f (increasingSet cs' (e (b * x))) = increasingSet cs x := by
  ext i
  change ¬ (f i ∈ increasingSet cs' (e (b * x))) ↔ i ∈ increasingSet cs x
  simpa only [not_not] using
    (not_congr (dual_increasing_iff cs cs' e f hs hb x i))

end BMSZ.Counting.Hecke
