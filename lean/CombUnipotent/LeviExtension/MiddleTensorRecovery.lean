import CombUnipotent.LeviExtension.MiddleTensorCorner
import CombUnipotent.LeviExtension.GradingTensorComplement
import CombUnipotent.LeviExtension.MiddleLiftCompression
import CombUnipotent.LeviExtension.WittSeparation

/-! # The lifted compression recovers every tensor killed by the grading -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The lifted compression recovers every tensor killed by the grading. -/
theorem middle_tensor_recovery (T : Ω ⊗[ℂ] End ℂ V) (hl : ((1 : Ω) ⊗ₜ[ℂ] grading hE) * T = 0) (hr : T * ((1 : Ω) ⊗ₜ[ℂ] grading hE) = 0) : (middleLift hE).lTensor Ω ((middleLiftCompression hE).lTensor Ω T) = T := by
  have hleft : ((1 : Ω) ⊗ₜ[ℂ] grading hE) ^ 2 * T = 0 := by
    rw [pow_two, mul_assoc, hl, mul_zero]
  have hright : T * (((1 : Ω) ⊗ₜ[ℂ] grading hE) ^ 2) = 0 := by
    rw [pow_two, ← mul_assoc, hr, zero_mul]
  rw [middle_tensor_corner (hE := hE) T, grading_tensor_complement (hE := hE)]
  simp only [sub_mul, mul_sub, one_mul, mul_one, hleft, hright, sub_zero]

end BMSZ.Theory.LeviExtension.CompactBase
