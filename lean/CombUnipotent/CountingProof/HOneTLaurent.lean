import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneTCoord
import CombUnipotent.CountingProof.HOneTCanonical

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Every Laurent coefficient function agrees at the reindexed entry. -/
theorem transport_canonical_entry (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (y x : W) : canonical cs' (e y) (e x) = canonical cs y x := by
  rw [← transport_canonical cs cs' e f hs y]
  exact transport_coord e (canonical cs y) x

end BMSZ.Counting.Hecke
