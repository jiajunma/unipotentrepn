import CombUnipotent.LeviExtension.GradingComplement
import CombUnipotent.LeviExtension.WittSeparation

/-! # Tensor the grading complement identity and simplify the tensor algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Tensor the grading complement identity and simplify the tensor algebra. -/
theorem grading_tensor_complement : ((1 : Ω) ⊗ₜ[ℂ] middleLift hE 1) = 1 - ((1 : Ω) ⊗ₜ[ℂ] grading hE) ^ 2 := by
  have hsq : ((1 : Ω) ⊗ₜ[ℂ] grading hE) ^ 2 =
      (1 : Ω) ⊗ₜ[ℂ] (grading hE ^ 2) := by
    rw [pow_two, pow_two, Algebra.TensorProduct.tmul_mul_tmul]
    simp
  rw [grading_complement (hE := hE), TensorProduct.tmul_sub, hsq,
    ← Algebra.TensorProduct.one_def]

end BMSZ.Theory.LeviExtension.CompactBase
