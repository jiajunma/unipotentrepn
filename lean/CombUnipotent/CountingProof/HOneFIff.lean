import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFSimple
import CombUnipotent.CountingProof.HOneFOrder

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The change of Coxeter system preserves and reflects strong Bruhat order. -/
theorem transport_bruhat_iff (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (x y : W) :
    OAI.KLInvariance.BruhatLE cs' (e x) (e y) ↔ OAI.KLInvariance.BruhatLE cs x y := by
  constructor
  · intro h
    have hs_inv : ∀ j, e.symm (cs'.simple j) = cs.simple (f.symm j) :=
      inverse_simple (cs := cs) (cs' := cs') e f hs
    simpa using transport_bruhat (cs := cs') (cs' := cs) e.symm f.symm hs_inv h
  · intro h
    exact transport_bruhat (cs := cs) (cs' := cs') e f hs h

end BMSZ.Counting.Hecke
