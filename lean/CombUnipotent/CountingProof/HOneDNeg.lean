import CombUnipotent.CountingProof.HeckeInversion
import CombUnipotent.CountingProof.HOneVSZero
import CombUnipotent.CountingProof.HOneVSpec

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Canonical entries have no negative powers. -/
theorem canonical_negative (x z : W) (n : ℤ) (hn : n < 0) : (canonical cs x z).coeff n = 0 := by
  exact column_negative cs (canonical_spec cs x) z n hn

end BMSZ.Counting.Hecke
