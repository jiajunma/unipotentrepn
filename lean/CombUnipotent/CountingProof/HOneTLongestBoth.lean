import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneWBoth
import CombUnipotent.CountingProof.HOneTBoth

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Longest translation followed by identification reverses two-sided reachability. -/
theorem transport_longest_both [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : W) : Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) i j ↔ Wall.both (Wall.lhs (doubleAction W')) (Wall.rhs (doubleAction W')) (simpleBasis cs' hb') (e (b * j)) (e (b * i)) := by
  exact (longest_both_iff cs hb i j).trans
    (transport_both_iff cs cs' e f hs hb hb' (b * j) (b * i))

end BMSZ.Counting.Hecke
