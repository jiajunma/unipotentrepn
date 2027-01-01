import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneWCell
import CombUnipotent.CountingProof.HOneTDouble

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

/-- Longest translation followed by identification relates the two double cells. -/
theorem transport_longest_double [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : W) : j ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) i ↔ (e (b * j)) ∈ Wall.double (Wall.lhs (doubleAction W')) (Wall.rhs (doubleAction W')) (simpleBasis cs' hb') (e (b * i)) := by
  exact (longest_double_iff cs hb i j).trans
    (transport_double_iff cs cs' e f hs hb hb' (b * i) (b * j))

end BMSZ.Counting.Hecke
