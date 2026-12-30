import CombUnipotent.LeviExtension.LaurentGeometricEvaluation
import CombUnipotent.LeviExtension.LaurentSectionEvaluation

/-! # Pure tensors reduce to the geometric formula and additivity gives all tensors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    {M : Type} [AddCommGroup M] [Module ℂ M]
    {F : Type} [AddCommGroup F] [Module ℂ F]

/-- Pure tensors reduce to the geometric formula and additivity gives all tensors. -/
theorem laurent_evaluation_class (J : M ≃ₗ[ℂ] (ℤ →₀ F)) (c : Ω) (i : ℤ)
    (w : Ω ⊗[ℂ] F) :
    laurentSectionEvaluation Ω J c
        ((J.symm.toLinearMap.comp (Finsupp.lsingle i) : F →ₗ[ℂ] M).baseChange Ω w) =
      c ^ i • w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
      rw [LinearMap.baseChange_tmul]
      simpa using laurent_geometric_evaluation (Ω := Ω) J c z i f
  | add w₁ w₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, smul_add]

end BMSZ.Theory.LeviExtension.CompactBase
