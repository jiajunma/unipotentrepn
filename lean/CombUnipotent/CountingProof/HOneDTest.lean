import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Inversion of the diagonal condition. -/
theorem inverse_longest_test (cs : CoxeterSystem M W) {b : W} (hb : cs.IsLongest b) (y t : W) : y⁻¹ = t⁻¹ * b ↔ y = b * t := by
  have hinv : t⁻¹ * b = (b * t)⁻¹ := by
    rw [mul_inv_rev, hb.inv_eq]
  rw [hinv]
  exact inv_inj

end BMSZ.Counting.Hecke
