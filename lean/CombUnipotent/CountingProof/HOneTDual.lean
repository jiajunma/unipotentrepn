import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneWDual
import CombUnipotent.CountingProof.HOneTColumn
import CombUnipotent.CountingProof.HOneTParity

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

/-- The specialized signed inverse transposes match entrywise. -/
theorem transport_complexDual (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (b i x : W) :
    complexDual cs' (e b) (e i) (e x) = complexDual cs b i x := by
  rw [complexDual_apply cs', complexDual_apply cs,
    transport_complexSign cs cs' e f hs i,
    transport_complexSign cs cs' e f hs x]
  rw [← map_mul e b i, ← map_mul e b x,
    transport_complexColumn cs cs' e f hs (b * i) (b * x)]

end BMSZ.Counting.Hecke
