import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneBarColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Diagonal of the standard bar. -/
theorem bar_diagonal (x : W) : bar cs (standard x) x = 1 := by
  rw [bar_standard cs x]
  exact OAI.KLInvariance.Hecke.barBasis_diagonal cs parameter x

end BMSZ.Counting.Hecke
