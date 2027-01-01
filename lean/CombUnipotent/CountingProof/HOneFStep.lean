import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFReflection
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

/-- An identification of the simple sets carries each strong step. -/
theorem transport_step (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i))
    {x y : W} (h : OAI.KLInvariance.BruhatStep cs x y) :
    OAI.KLInvariance.BruhatStep cs' (e x) (e y) := by
  obtain ⟨hlen, t, ht, hy⟩ := h
  refine ⟨?_, e t, transport_reflection cs cs' e f hs ht, ?_⟩
  · rw [transport_length cs cs' e f hs x, transport_length cs cs' e f hs y]
    exact hlen
  · rw [hy, map_mul]

end BMSZ.Counting.Hecke
