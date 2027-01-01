import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFSimple
import CombUnipotent.CountingProof.HOneFLE

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Invariance of Coxeter length under a change of simple generators. -/
theorem transport_length (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (w : W) :
    cs'.length (e w) = cs.length w := by
  apply le_antisymm
  · exact transport_length_le cs cs' e f hs w
  · simpa using transport_length_le cs' cs e.symm f.symm
      (inverse_simple cs cs' e f hs) (e w)

end BMSZ.Counting.Hecke
