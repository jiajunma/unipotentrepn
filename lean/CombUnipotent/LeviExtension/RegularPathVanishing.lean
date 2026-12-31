import CombUnipotent.LeviExtension.RegularPathPolynomial
import CombUnipotent.LeviExtension.RegularOmegaProductEval
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Vanishing along the regular path implies vanishing at the regular point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω) (u : ι → G → Ω)

/-- Vanishing along the regular path implies vanishing at the regular point. -/
theorem regular_path_vanishing (hu : ∀ i, u i ∈ regular A Ω) (F : MvPolynomial ι ℂ)
    (hF : ∀ g : G, MvPolynomial.aeval (fun i ↦ u i g) F = 0) :
    MvPolynomial.aeval (fun i ↦ regularOmegaPoint χ Ω (u i)) F = 0 := by
  have h := (regular_path_polynomial χ u hu F).2
  rw [← h]
  have hq : (fun g : G ↦ MvPolynomial.aeval (fun i ↦ u i g) F) = (0 : G → Ω) := funext hF
  rw [hq, map_zero]

end BMSZ.Theory.LeviExtension.CompactBase
