import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The ambient complex path is affine in a -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct
variable {Ω M U ι : Type} [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
    (T : End ℂ M) (S : End ℂ U) (j : U →ₗ[ℂ] M)
    (x : M) (y : U) (L : ι → Dual ℂ M) (d e : ι → ℂ)

/-- The ambient complex path is affine in a. -/
theorem ambient_path_base (a : ℂ) :
    (fun i : ι ↦ L i (T (a • x + j (S y))) + (d i + a * e i)) =
      (fun i : ι ↦ (L i (T (j (S y))) + d i) + a * (L i (T x) + e i)) := by
  funext i
  simp only [map_add, map_smul, smul_eq_mul]
  ring

end BMSZ.Theory.LeviExtension.CompactBase
