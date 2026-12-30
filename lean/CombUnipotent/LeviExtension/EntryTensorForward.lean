import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Base-change the unit tensor map to obtain the Ω-linear comparison map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [Algebra B Ω] [IsScalarTower ℂ B Ω]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {ι : Type}

/-- Base-change the unit tensor map to obtain the Ω-linear comparison map. -/
theorem entry_tensor_forward :
    ∃ f : (Ω ⊗[ℂ] M) →ₗ[Ω] (Ω ⊗[B] M),
      ∀ (z : Ω) (m : M), f (z ⊗ₜ[ℂ] m) = z ⊗ₜ[B] m := by
  refine ⟨TensorProduct.mapOfCompatibleSMul (R := B) (A := ℂ) (S := Ω) (M := Ω) (N := M), ?_⟩
  intro z m
  simp only [TensorProduct.mapOfCompatibleSMul_tmul]

end BMSZ.Theory.LeviExtension.Effective
