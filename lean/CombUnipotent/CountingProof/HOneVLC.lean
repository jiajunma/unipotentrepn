import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Finite expansion of the column map. -/
theorem column_linearCombination (f : Regular W) : Finsupp.linearCombination Scalars (canonical cs) f = ∑ z ∈ f.support, f z • canonical cs z := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]

end BMSZ.Counting.Hecke
