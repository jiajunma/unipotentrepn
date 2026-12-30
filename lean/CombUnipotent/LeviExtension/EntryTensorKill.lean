import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Pure tensors and additivity give the required compatibility -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- Pure tensors and additivity give the required compatibility. -/
theorem entry_tensor_kill (f : Ω ⊗[ℂ] M →ₗ[Ω] Ω ⊗[B] M)
    (hf : ∀ (z : Ω) (m : M), f (z ⊗ₜ[ℂ] m) = z ⊗ₜ[B] m)
    (r : B) (w : Ω ⊗[ℂ] M) :
    f (actionExtension Ω B M r w) = algebraMap B Ω r • f w := by
  induction w using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero, smul_zero]
  | tmul z m =>
      rw [action_extension_apply Ω B M r z m, hf z (r • m), hf z m]
      have hrs : r • z = algebraMap B Ω r • z := by
        rw [Algebra.smul_def, smul_eq_mul]
      calc
        z ⊗ₜ[B] (r • m) = (r • z) ⊗ₜ[B] m := by
          simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
        _ = (algebraMap B Ω r • z) ⊗ₜ[B] m := by rw [hrs]
        _ = algebraMap B Ω r • (z ⊗ₜ[B] m) := by
          simp only [TensorProduct.smul_tmul']
  | add w₁ w₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, smul_add]

end BMSZ.Theory.LeviExtension.Effective
