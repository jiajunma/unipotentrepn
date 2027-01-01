import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneTPath
import CombUnipotent.CountingProof.HOneTBack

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

/-- Reindexing identifies reachability for the product action. -/
theorem transport_reach_iff [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : W) : Wall.reach (doubleAction W) (simpleBasis cs hb) i j ↔ Wall.reach (doubleAction W') (simpleBasis cs' hb') (e i) (e j) := by
  constructor
  · exact fun h => transport_path cs cs' e f hs hb hb' i j h
  · exact fun h => transport_path_back cs cs' e f hs hb hb' i j h

end BMSZ.Counting.Hecke
