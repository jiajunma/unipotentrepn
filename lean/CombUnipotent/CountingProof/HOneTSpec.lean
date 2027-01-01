import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneFBar
import CombUnipotent.CountingProof.HOneTCoord
import CombUnipotent.CountingProof.HOneTSupport
import CombUnipotent.CountingProof.HOneTStrict

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Transport preserves the four defining properties of a column. -/
theorem transport_isColumn (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {y : W} {v : Regular W} (h : IsColumn cs y v) : IsColumn cs' (e y) (transport e v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← transport_bar cs cs' e f hs v, h.1]
  · exact (transport_coord e v y).trans h.2.1
  · exact transport_zero_outside cs cs' e f hs h
  · exact transport_strict cs e h

end BMSZ.Counting.Hecke
