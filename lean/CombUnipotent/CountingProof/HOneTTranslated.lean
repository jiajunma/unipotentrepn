import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneFLongest
import CombUnipotent.CountingProof.HOneTCharacter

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

/-- The transferred component acquires precisely the original sign. -/
theorem transport_longest_character [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (o g : W) : (rightCell (simpleBasis cs' hb') (e (b * o))).character (e g) = complexSign cs g * (rightCell (simpleBasis cs hb) o).character g := by
  exact (transport_rightCell_character cs cs' e f hs hb hb' (b * o) g).trans
    (longest_cell_character cs hb o g)

end BMSZ.Counting.Hecke
