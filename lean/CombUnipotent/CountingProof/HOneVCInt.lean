import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Coefficients of integer multiples. -/
theorem regular_zsmul_coeff (k : ℤ) (f : Regular W) (z : W) (n : ℤ) :
    ((k • f) z).coeff n = k * (f z).coeff n := by
  rw [Finsupp.smul_apply, AddMonoidAlgebra.coeff_smul_apply]
  rw [zsmul_eq_mul] <;> simp

end BMSZ.Counting.Hecke
