import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap

/-! # The two tensor extensions agree by tensor induction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [CommRing B] [Algebra ℂ B] (j : W →ₗ[ℂ] U) (a : U) (D : B ⊗[ℂ] W) (t : B)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω)

/-- The two tensor extensions agree by tensor induction. -/
theorem pencil_evaluation_map {U W B : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] [CommRing B] [Algebra ℂ B] (j : W →ₗ[ℂ] U) (D : B ⊗[ℂ] W) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (w : B →ₐ[ℂ] Ω) :
    w.toLinearMap.rTensor U (j.lTensor B D) = j.lTensor Ω (w.toLinearMap.rTensor W D) := by
  induction D using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
      simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  | add x y hx hy =>
      simp [map_add, hx, hy]

end BMSZ.Theory.LeviExtension.CompactBase
