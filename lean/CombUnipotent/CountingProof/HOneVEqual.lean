import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVUnique
import CombUnipotent.CountingProof.HOneVSpec

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Identification by the column conditions. -/
theorem canonical_eq_of_column {x : W} {f : Regular W} (h : IsColumn cs x f) : canonical cs x = f := by
  exact canonical_unique cs (canonical_spec cs x) h

end BMSZ.Counting.Hecke
