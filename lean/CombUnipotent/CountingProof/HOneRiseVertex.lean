import CombUnipotent.CountingProof.HOneRiseCompare
import CombUnipotent.CountingProof.HOneRiseReverse
import CombUnipotent.CountingProof.HOneRiseDichotomy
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

/-- The increasing index set is complemented at each transported vertex. -/
theorem dual_increasing_iff (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (x : W) (i : B) : f i ∈ increasingSet cs' (e (b * x)) ↔ i ∉ increasingSet cs x := by
  rw [increasingSet_transport cs cs' e f hs (b * x) i,
    longest_increasing_iff cs hb x i,
    decreasing_iff_not_increasing cs x i]

end BMSZ.Counting.Hecke
