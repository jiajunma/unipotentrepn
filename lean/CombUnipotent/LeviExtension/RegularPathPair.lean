import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularOmegaVectorPoint
import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOmegaConst
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The path-pair identity follows pointwise by linearity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : G → End ℂ M) (x : Ω ⊗[ℂ] M)
    {H U : Type} [AddCommGroup U] [Module ℂ U] {B : Subalgebra ℂ (H → ℂ)}
    (ξ : B →ₐ[ℂ] Ω) (S : H → End ℂ U) (y : Ω ⊗[ℂ] U)
    (j : (Ω ⊗[ℂ] U) →ₗ[Ω] (Ω ⊗[ℂ] M))
    (L : ι → (Ω ⊗[ℂ] M) →ₗ[Ω] Ω) (d : ι → Ω)

/-- The path-pair identity follows pointwise by linearity. -/
theorem regular_path_pair (g : G) (z : Ω ⊗[ℂ] U) :
    (fun i ↦ L i (((T g).baseChange Ω) (x + j z)) + d i) =
      (fun i ↦ ((L i).comp (((T g).baseChange Ω).comp j)) z +
        (L i (((T g).baseChange Ω) x) + d i)) := by
  funext i
  simp only [map_add, LinearMap.comp_apply]
  abel

end BMSZ.Theory.LeviExtension.CompactBase
