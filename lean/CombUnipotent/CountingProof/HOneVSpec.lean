import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVExists

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The selected columns satisfy all four conditions. -/
theorem canonical_spec (x : W) : IsColumn cs x (canonical cs x) := by
  unfold canonical
  exact Classical.choose_spec (canonical_exists cs x)

end BMSZ.Counting.Hecke
