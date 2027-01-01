import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- A maximal support index of a nonzero vector. -/
theorem regular_maximal (cs : CoxeterSystem M W) {f : Regular W} (hf : f ≠ 0) :
    ∃ z ∈ f.support, ∀ x ∈ f.support, cs.length x ≤ cs.length z := by
  exact Finset.exists_max_image f.support cs.length (Finsupp.support_nonempty_iff.mpr hf)

end BMSZ.Counting.Hecke
