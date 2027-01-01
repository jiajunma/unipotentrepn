import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HeckeCanonical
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

/-- Off-diagonal entries of a transported column still have positive powers. -/
theorem transport_strict (e : W ≃* W') {y : W} {v : Regular W} (h : IsColumn cs y v) :
    ∀ z, z ≠ e y → StrictPowers (transport e v z) := by
  intro z hz
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [transport_coord]
  apply h.2.2.2 x
  intro hxy
  apply hz
  rw [hxy]

end BMSZ.Counting.Hecke
