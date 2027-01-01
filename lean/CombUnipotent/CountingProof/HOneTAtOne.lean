import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneTLaurent

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The specialization at one agrees entry by entry. -/
theorem transport_atOne (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (y x : W) : atOneColumn cs' (e y) (e x) = atOneColumn cs y x := by
  unfold atOneColumn
  rw [transport_canonical_entry cs cs' e f hs y x]

end BMSZ.Counting.Hecke
