import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFStep

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Order preservation on every interval. -/
theorem transport_bruhat (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {x y : W}
    (h : OAI.KLInvariance.BruhatLE cs x y) :
    OAI.KLInvariance.BruhatLE cs' (e x) (e y) := by
  change Relation.ReflTransGen (OAI.KLInvariance.BruhatStep cs) x y at h
  change Relation.ReflTransGen (OAI.KLInvariance.BruhatStep cs') (e x) (e y)
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hchain hstep ih =>
      exact Relation.ReflTransGen.tail ih (transport_step cs cs' e f hs hstep)

end BMSZ.Counting.Hecke
