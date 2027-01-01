import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HeckeCanonical

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Reindexing the regular module preserves the coefficient at the image index. -/
theorem transport_coord (e : W ≃* W') (v : Regular W) (x : W) :
    transport e v (e x) = v x := by
  change v (e.symm (e x)) = v x
  rw [e.symm_apply_apply]

end BMSZ.Counting.Hecke
