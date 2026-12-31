import CombUnipotent.LeviExtension.RegularOmegaConst
import CombUnipotent.LeviExtension.RegularOmegaProductEval
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Every constant Ω-valued function belongs to the regular span -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω) (u : ι → G → Ω)

/-- Every constant Ω-valued function belongs to the regular span. -/
theorem regular_path_base (z : Ω) : (fun _ : G ↦ z) ∈ regular A Ω := by
  unfold regular
  apply Submodule.subset_span
  exact ⟨z, rfl⟩

end BMSZ.Theory.LeviExtension.CompactBase
