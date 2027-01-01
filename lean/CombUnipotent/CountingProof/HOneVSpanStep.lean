import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVSpanSum
import CombUnipotent.CountingProof.HOneVTailLow

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Raise standard membership one index at a time. -/
theorem canonical_span_step (P : Submodule Scalars (Regular W)) (x : W) (hx : canonical cs x ∈ P) (h : ∀ z, cs.length z < cs.length x → standard z ∈ P) : standard x ∈ P := by
  have hsub : standard x - canonical cs x ∈ P :=
    regular_mem_of_support P _ fun z hz =>
      h z (canonical_tail_support cs x z hz)
  simpa only [sub_add_cancel] using P.add_mem hsub hx

end BMSZ.Counting.Hecke
