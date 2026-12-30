import CombUnipotent.LeviExtension.ActionExtensionModule
import CombUnipotent.LeviExtension.FibreRelationsBaseChange

/-! # The residual identity holds on pure tensors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]

/-- The residual identity holds on pure tensors. -/
theorem stable_residual_operator (e : M →ₗ[ℂ] Z) (b : B) (a : ℂ) (L : End ℂ Z)
    (h : ∀ m : M, e (b • m) = a • e m + L (e m)) (w : Ω) (z : Ω) (m₀ : M) :
    letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
    e.baseChange Ω (b • (z ⊗ₜ[ℂ] m₀) - (algebraMap ℂ Ω a + w) • (z ⊗ₜ[ℂ] m₀)) =
      (L.baseChange Ω) (e.baseChange Ω (z ⊗ₜ[ℂ] m₀)) -
        w • e.baseChange Ω (z ⊗ₜ[ℂ] m₀) := by
  letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
  have hbase :
      e.baseChange Ω
          (b • (z ⊗ₜ[ℂ] m₀) -
            (algebraMap ℂ Ω a + w) • (z ⊗ₜ[ℂ] m₀)) =
        z ⊗ₜ[ℂ] e (b • m₀) -
          ((algebraMap ℂ Ω a + w) * z) ⊗ₜ[ℂ] e m₀ := by
    exact fibre_relations_base_change Ω B M e b
      (algebraMap ℂ Ω a + w) z m₀
  have h_at (c : ℂ) :
      z ⊗ₜ[ℂ] (c • e m₀) =
        (algebraMap ℂ Ω c * z) ⊗ₜ[ℂ] e m₀ := by
    calc
      z ⊗ₜ[ℂ] (c • e m₀) = (c • z) ⊗ₜ[ℂ] e m₀ :=
        (TensorProduct.smul_tmul c z (e m₀)).symm
      _ = (algebraMap ℂ Ω c * z) ⊗ₜ[ℂ] e m₀ := by
        rw [Algebra.smul_def]
  have hw :
      w • (z ⊗ₜ[ℂ] e m₀) =
        (w * z) ⊗ₜ[ℂ] e m₀ := by
    calc
      w • (z ⊗ₜ[ℂ] e m₀) = (w • z) ⊗ₜ[ℂ] e m₀ := by
        simp only [TensorProduct.smul_tmul']
      _ = (w * z) ⊗ₜ[ℂ] e m₀ := by
        rw [smul_eq_mul]
  rw [hbase]
  simp only [LinearMap.baseChange_tmul]
  rw [h m₀, TensorProduct.tmul_add, h_at a, hw, add_mul,
    TensorProduct.add_tmul]
  abel

end BMSZ.Theory.LeviExtension.Effective
