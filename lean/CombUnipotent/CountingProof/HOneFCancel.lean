import CombUnipotent.CountingProof.HeckeRightType

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The two signs in the character average cancel. -/
theorem twist_scalar_cancel (χ : W →* ℂ) (g : W) (a c : ℂ) : χ g * a * (χ g⁻¹ * c) = a * c := by
  rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

end BMSZ.Counting.Hecke
