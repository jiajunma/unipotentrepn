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

/-- The left multiplication rule transports on standard vectors. -/
theorem transport_left_standard (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (i : B) (w : W) :
    transport e (actLeft cs i (standard w)) = actLeft cs' (f i) (standard (e w)) := by
  have hlen : cs'.length (cs'.simple (f i) * e w) = cs.length (cs.simple i * w) := by
    rw [← hs i, ← map_mul]
    exact transport_length cs cs' e f hs (cs.simple i * w)
  have hlenw : cs'.length (e w) = cs.length w := transport_length cs cs' e f hs w
  rw [(simple_action cs i w).1, (simple_action cs' (f i) (e w)).1, map_add, hlen, hlenw]
  by_cases h : cs.length (cs.simple i * w) < cs.length w
  · simp only [if_pos h, map_smul, transport_standard, map_mul, hs i]
  · simp only [if_neg h, map_zero, add_zero, transport_standard, map_mul, hs i]

end BMSZ.Counting.Hecke
