import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneTEdge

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

/-- Transport all paths of the product action, including the empty path. -/
theorem transport_path [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : W) (h : Wall.reach (doubleAction W) (simpleBasis cs hb) i j) : Wall.reach (doubleAction W') (simpleBasis cs' hb') (e i) (e j) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpath hedge ih =>
      exact Relation.ReflTransGen.tail ih
        (transport_simple_edge cs cs' e f hs hb hb' _ _ hedge)

end BMSZ.Counting.Hecke
