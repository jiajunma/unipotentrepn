import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneFLength

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The length identity for a longest element is preserved. -/
theorem transport_longest (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) :
    cs'.IsLongest (e b) := by
  intro u'
  obtain ⟨u, rfl⟩ := e.surjective u'
  rw [← e.map_mul u b, transport_length cs cs' e f hs (u * b),
    transport_length cs cs' e f hs u, transport_length cs cs' e f hs b]
  exact hb u

end BMSZ.Counting.Hecke
