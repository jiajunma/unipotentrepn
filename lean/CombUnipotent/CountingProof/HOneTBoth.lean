import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneTReach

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

/-- Reindexing identifies two-sided reachability. -/
theorem transport_both_iff [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : W) : Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) i j ↔ Wall.both (Wall.lhs (doubleAction W')) (Wall.rhs (doubleAction W')) (simpleBasis cs' hb') (e i) (e j) := by
  rw [Wall.mixed (doubleAction W) (c := simpleBasis cs hb) i j,
    Wall.mixed (doubleAction W') (c := simpleBasis cs' hb') (e i) (e j)]
  exact transport_reach_iff cs cs' e f hs hb hb' i j

end BMSZ.Counting.Hecke
