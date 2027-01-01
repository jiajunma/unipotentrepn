import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneTAtOne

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

/-- The complex canonical columns match entrywise. -/
theorem transport_complexColumn (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (y x : W) : complexColumn cs' (e y) (e x) = complexColumn cs y x := by
  unfold complexColumn
  rw [transport_atOne cs cs' e f hs y x]

end BMSZ.Counting.Hecke
