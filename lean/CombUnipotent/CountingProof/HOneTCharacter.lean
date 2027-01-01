import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneQRight
import CombUnipotent.CountingProof.HOneTDiagonal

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

/-- The two right component characters agree at matched elements. -/
theorem transport_rightCell_character [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o g : W) : (rightCell (simpleBasis cs' hb') (e o)).character (e g) = (rightCell (simpleBasis cs hb) o).character g := by
  rw [rightCell_character (simpleBasis cs' hb') (e o) (e g),
    rightCell_character (simpleBasis cs hb) o g]
  rw [← Equiv.sum_comp e.toEquiv
    (rightDiagonal (simpleBasis cs' hb') (e o) (e g))]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact transport_rightDiagonal cs cs' e f hs hb hb' o g i

end BMSZ.Counting.Hecke
