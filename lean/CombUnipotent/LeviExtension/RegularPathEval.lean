import CombUnipotent.LeviExtension.RegularPathVanishing
import CombUnipotent.LeviExtension.RegularOmegaProductEval
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Function extensionality transports regular path vanishing to v' -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω) (u : ι → G → Ω)

/-- Function extensionality transports regular path vanishing to v'. -/
theorem regular_path_eval (hu : ∀ i, u i ∈ regular A Ω) (v' : ι → Ω) (hv : ∀ i, regularOmegaPoint χ Ω (u i) = v' i) (F : MvPolynomial ι ℂ) (hF : ∀ g : G, MvPolynomial.aeval (fun i ↦ u i g) F = 0) : MvPolynomial.aeval v' F = 0 := by
  have h := regular_path_vanishing (χ := χ) (u := u) hu F hF
  have hfun : (fun i ↦ regularOmegaPoint χ Ω (u i)) = v' := funext hv
  rw [hfun] at h
  exact h

end BMSZ.Theory.LeviExtension.CompactBase
