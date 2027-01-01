import CombUnipotent.CountingProof.HeckeRightType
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

/-- Two-sided cells agree on the identified indices. -/
theorem transport_double_iff [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b)
    (hb' : cs'.IsLongest (e b)) (i j : W) :
    j ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) i ↔
      (e j) ∈ Wall.double (Wall.lhs (doubleAction W')) (Wall.rhs (doubleAction W')) (simpleBasis cs' hb') (e i) := by
  change (Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) i j ∧
      Wall.both (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) j i) ↔
    (Wall.both (Wall.lhs (doubleAction W')) (Wall.rhs (doubleAction W')) (simpleBasis cs' hb') (e i) (e j) ∧
      Wall.both (Wall.lhs (doubleAction W')) (Wall.rhs (doubleAction W')) (simpleBasis cs' hb') (e j) (e i))
  exact and_congr (transport_both_iff cs cs' e f hs hb hb' i j)
    (transport_both_iff cs cs' e f hs hb hb' j i)

end BMSZ.Counting.Hecke
