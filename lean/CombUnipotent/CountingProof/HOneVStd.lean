import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Evaluate the standard vector. -/
theorem standard_entry (x z : W) : standard x z = if x = z then 1 else 0 := by
  classical
  unfold standard OAI.KLInvariance.Hecke.basis
  rw [Finsupp.single_apply]
  by_cases h : z = x
  · subst z
    simp
  · simp [h, Ne.symm h]

end BMSZ.Counting.Hecke
