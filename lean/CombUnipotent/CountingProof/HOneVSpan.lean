import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVStandardSpan
import CombUnipotent.CountingProof.HOneVSpanSum

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The canonical columns span the entire regular module. -/
theorem canonical_span : Submodule.span Scalars (Set.range (canonical cs)) = ⊤ := by
  apply top_unique
  intro f hf
  apply regular_mem_of_support
  intro z hz
  exact canonical_standard_mem cs z

end BMSZ.Counting.Hecke
