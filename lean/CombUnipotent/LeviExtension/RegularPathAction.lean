import CombUnipotent.LeviExtension.RegularPathValue
import CombUnipotent.LeviExtension.RegularOmegaConst
import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularOmegaVectorPoint
import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Evaluate a postcomposed regular vector plus a constant -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : G → End ℂ M) (x : Ω ⊗[ℂ] M)

/-- Evaluate a postcomposed regular vector plus a constant. -/
theorem regular_path_action (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M)
    (L : (Ω ⊗[ℂ] M) →ₗ[Ω] Ω) (d : Ω) :
    regularOmegaPoint χ Ω (fun g ↦ L ((T g).baseChange Ω x) + d) =
      L ((regularOperator (regularPointMap χ M) T) x) + d := by
  change regularOmegaPoint χ Ω
      ((fun g ↦ L ((T g).baseChange Ω x)) + (fun _ : G ↦ d)) =
    L ((regularOperator (regularPointMap χ M) T) x) + d
  rw [map_add, regular_path_value χ T x hT L, regular_omega_const χ d]

end BMSZ.Theory.LeviExtension.CompactBase
