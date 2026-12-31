import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Base change on a pure tensor gives the mapped scalar value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct
variable {Ω M U ι : Type} [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
    (T : End ℂ M) (S : End ℂ U) (j : U →ₗ[ℂ] M)
    (x : M) (y : U) (L : ι → Dual ℂ M) (d e : ι → ℂ)

/-- Base change on a pure tensor gives the mapped scalar value. -/
theorem ambient_path_entry (l : Dual ℂ M) :
    geometricRead Ω l (T.baseChange Ω ((1 : Ω) ⊗ₜ[ℂ] x)) =
      algebraMap ℂ Ω (l (T x)) := by
  rw [geometric_read_base_change T l, read_pure, LinearMap.comp_apply,
    Algebra.smul_def, mul_one]

end BMSZ.Theory.LeviExtension.CompactBase
