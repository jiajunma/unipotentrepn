import CombUnipotent.LeviExtension.MiddleLiftSection
import CombUnipotent.LeviExtension.MiddleLiftCompression
import CombUnipotent.LeviExtension.WittSeparation

/-! # The tensor-extended middle lift is a section -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The tensor-extended middle lift is a section. -/
theorem middle_tensor_restriction (y : Ω ⊗[ℂ] End ℂ (middle Q E)) :
    (middleLiftCompression hE).lTensor Ω ((middleLift hE).lTensor Ω y) = y := by
  induction y with
  | tmul a T =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, middle_lift_section hE T]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂]

end BMSZ.Theory.LeviExtension.CompactBase
