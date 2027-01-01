import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFVector
import CombUnipotent.CountingProof.HOneFLength
import CombUnipotent.CountingProof.HOneStandard

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The right multiplication rule transports on standard vectors. -/
theorem transport_right_standard (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (i : B) (w : W) :
    transport e (actRight cs i (standard w)) = actRight cs' (f i) (standard (e w)) := by
  have h₁ := transport_length cs cs' e f hs (w * cs.simple i)
  rw [map_mul, hs] at h₁
  have h₂ := transport_length cs cs' e f hs w
  rw [(simple_action cs i w).2,
    (simple_action cs' (f i) (e w)).2]
  by_cases h : cs.length (w * cs.simple i) < cs.length w
  · have h' : cs'.length (e w * cs'.simple (f i)) < cs'.length (e w) := by
      rw [h₁, h₂]
      exact h
    simp only [if_pos h, if_pos h', map_add, map_smul, map_mul, hs,
      transport_standard]
  · have h' : ¬ (cs'.length (e w * cs'.simple (f i)) < cs'.length (e w)) := by
      rw [h₁, h₂]
      exact h
    simp only [if_neg h, if_neg h', map_add, map_zero, add_zero, map_mul, hs,
      transport_standard]

end BMSZ.Counting.Hecke
