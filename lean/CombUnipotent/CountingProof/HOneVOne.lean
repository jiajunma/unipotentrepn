import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The coefficient of one. -/
theorem scalar_one_coeff (n : ℤ) : (1 : Scalars).coeff n = if n = 0 then 1 else 0 := by
  change (Finsupp.single (0 : ℤ) (1 : ℤ)) n = _
  rw [Finsupp.single_apply]

end BMSZ.Counting.Hecke
