import CombUnipotent.KazhdanLusztig.CanonicalKL
import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneFLength

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance Polynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- A labelled left descent is preserved and reflected. -/
theorem transport_descent (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (i : B) (w : W) :
    cs'.length (cs'.simple (f i) * e w) < cs'.length (e w) ↔
      cs.length (cs.simple i * w) < cs.length w := by
  rw [← hs i, ← map_mul e,
    transport_length cs cs' e f hs (cs.simple i * w),
    transport_length cs cs' e f hs w]

end BMSZ.Counting.Hecke
