import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneFIff
import CombUnipotent.CountingProof.HOneTCoord

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The transported vector vanishes outside the image interval. -/
theorem transport_zero_outside (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {y : W} {v : Regular W}
    (h : IsColumn cs y v) :
    ∀ z, ¬ BruhatLE cs' z (e y) → transport e v z = 0 := by
  intro z hz
  obtain ⟨x, hx⟩ := e.surjective z
  subst z
  rw [transport_coord]
  apply h.2.2.1 x
  intro hxy
  apply hz
  exact (transport_bruhat_iff cs cs' e f hs x y).2 hxy

end BMSZ.Counting.Hecke
