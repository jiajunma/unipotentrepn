import CombUnipotent.LeviExtension.ActionExtensionSource
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Evaluation of the extended difference on a pure tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    {Z : Type} [AddCommGroup Z] [Module ℂ Z]

/-- Evaluation of the extended difference on a pure tensor. -/
theorem fibre_relations_base_change (e : M →ₗ[ℂ] Z) (b : B) (w z : Ω) (m : M) :
    letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M;
    e.baseChange Ω (b • (z ⊗ₜ[ℂ] m) - w • (z ⊗ₜ[ℂ] m)) =
      z ⊗ₜ[ℂ] e (b • m) - (w * z) ⊗ₜ[ℂ] e m := by
  letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
  rw [map_sub, action_extension_source Ω B M b, action_extension_apply]
  simp only [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]

end BMSZ.Theory.LeviExtension.Effective
