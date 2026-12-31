import CombUnipotent.LeviExtension.RegularOmegaVectorPoint
import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOmegaConst
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Postcomposition and point evaluation give the linear-form value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : G → End ℂ M) (x : Ω ⊗[ℂ] M)

/-- Postcomposition and point evaluation give the linear-form value. -/
theorem regular_path_value (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M)
    (L : (Ω ⊗[ℂ] M) →ₗ[Ω] Ω) :
    regularOmegaPoint χ Ω (fun g ↦ L ((T g).baseChange Ω x)) =
      L ((regularOperator (regularPointMap χ M) T) x) := by
  have hf := regular_omega_vector_mem (A := A) T hT x
  exact (regular_omega_post χ L hf).trans
    (congrArg (fun z ↦ L z) (regular_omega_vector_point χ T hT x))

end BMSZ.Theory.LeviExtension.CompactBase
