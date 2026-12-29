import CombUnipotent.Analysis.NativeRallisSourceDual

/-! # Hermitian forms on both sides of the common realization -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive OpenCell.Closure
open scoped InnerProductSpace

variable {E Q : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

theorem normA_form (j : E →L[ℂ] Q) : HasForm (normA j) := by
  refine ⟨pull (innerₛₗ ℂ) j.toLinearMap,fun x ↦ ?_⟩
  change ⟪j x,j x⟫_ℂ = ↑(‖j x‖^2)
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem normD_form (v : E →L⋆[ℂ] Q) : HasForm (normD v) := by
  let L : E →ₗ[ℂ] Q →ₗ[ℂ] ℂ := (innerₛₗ ℂ).comp v.toLinearMap
  refine ⟨L.flip.comp v.toLinearMap,fun x ↦ ?_⟩
  change ⟪v x,v x⟫_ℂ = ↑(‖v x‖^2)
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
