import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVSpanStep

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Every standard vector belongs to the column span. -/
theorem canonical_standard_mem (x : W) :
    standard x ∈ Submodule.span Scalars (Set.range (canonical cs)) := by
  have haux : ∀ n : ℕ, ∀ z : W, cs.length z = n →
      standard z ∈ Submodule.span Scalars (Set.range (canonical cs)) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro m ih z hzm
    apply canonical_span_step cs _ z
    · exact Submodule.subset_span (Set.mem_range_self z)
    · intro w hw
      exact ih (cs.length w) (by rw [← hzm]; exact hw) w rfl
  exact haux (cs.length x) x rfl

end BMSZ.Counting.Hecke
