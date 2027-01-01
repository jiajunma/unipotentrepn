import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneQFormula
import CombUnipotent.CountingProof.HOneTDouble
import CombUnipotent.CountingProof.HOneTSimple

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

/-- The diagonal summands for the right characters match. -/
theorem transport_rightDiagonal [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o g i : W) :
    rightDiagonal (simpleBasis cs' hb') (e o) (e g) (e i) = rightDiagonal (simpleBasis cs hb) o g i := by
  rw [rightDiagonal_eq (simpleBasis cs' hb'), rightDiagonal_eq (simpleBasis cs hb)]
  by_cases h : i ∈ Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) o
  · have h' := (transport_double_iff cs cs' e f hs hb hb' o i).mp h
    rw [if_pos h', if_pos h]
    simpa using transport_simple_entry cs cs' e f hs hb hb' (1, g) i i
  · have h' : ¬ (e i ∈ Wall.double (Wall.lhs (doubleAction W')) (Wall.rhs (doubleAction W')) (simpleBasis cs' hb') (e o)) := by
      intro h'
      exact h ((transport_double_iff cs cs' e f hs hb hb' o i).mpr h')
    rw [if_neg h', if_neg h]

end BMSZ.Counting.Hecke
