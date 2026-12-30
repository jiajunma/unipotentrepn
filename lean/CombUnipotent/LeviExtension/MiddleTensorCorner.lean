import CombUnipotent.LeviExtension.MiddleLiftCorner
import CombUnipotent.LeviExtension.MiddleLiftCompression
import CombUnipotent.LeviExtension.WittSeparation

/-! # The tensor-lifted compression agrees with the corner multiplication -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The tensor-lifted compression agrees with the corner multiplication. -/
theorem middle_tensor_corner (T : Ω ⊗[ℂ] End ℂ V) :
    (middleLift hE).lTensor Ω ((middleLiftCompression hE).lTensor Ω T) =
      ((1 : Ω) ⊗ₜ[ℂ] middleLift hE 1) * T * ((1 : Ω) ⊗ₜ[ℂ] middleLift hE 1) := by
  induction T with
  | tmul a A =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, middle_lift_corner,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      simp only [one_mul, mul_one]
  | add u v hu hv =>
      rw [map_add, map_add, hu, hv, mul_add, add_mul]

end BMSZ.Theory.LeviExtension.CompactBase
