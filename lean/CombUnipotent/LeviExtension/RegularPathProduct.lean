import CombUnipotent.LeviExtension.RegularOmegaProductEval
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Pointwise products are regular and evaluate multiplicatively -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω) (u : ι → G → Ω)

/-- Pointwise products are regular and evaluate multiplicatively. -/
theorem regular_path_product {r f : G → Ω} (hr : r ∈ regular A Ω) (hf : f ∈ regular A Ω) : (fun g ↦ r g * f g) ∈ regular A Ω ∧ regularOmegaPoint χ Ω (fun g ↦ r g * f g) = regularOmegaPoint χ Ω r * regularOmegaPoint χ Ω f := by
  have hmul : (fun g ↦ r g • f g) = (fun g ↦ r g * f g) := by
    funext g
    simp only [smul_eq_mul]
  have hmem := regular_omega_product_mem hr hf
  rw [hmul] at hmem
  have heval := regular_omega_product_eval χ hr hf
  rw [hmul] at heval
  exact ⟨hmem, heval⟩

end BMSZ.Theory.LeviExtension.CompactBase
