import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVExpand

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Span membership by the standard support. -/
theorem regular_mem_of_support (P : Submodule Scalars (Regular W)) (f : Regular W)
    (h : ∀ z ∈ f.support, standard z ∈ P) : f ∈ P := by
  rw [regular_expand f]
  apply P.sum_mem
  intro z hz
  apply P.smul_mem
  exact h z hz

end BMSZ.Counting.Hecke
