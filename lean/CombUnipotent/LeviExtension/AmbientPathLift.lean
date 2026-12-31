import CombUnipotent.LeviExtension.AmbientPathEntry
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The lifted pure-tensor term satisfies the geometric-read formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct
variable {Ω M U ι : Type} [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
    (T : End ℂ M) (S : End ℂ U) (j : U →ₗ[ℂ] M)
    (x : M) (y : U) (L : ι → Dual ℂ M) (d e : ι → ℂ)

/-- The lifted pure-tensor term satisfies the geometric-read formula. -/
theorem ambient_path_lift (l : Dual ℂ M) : geometricRead Ω l (T.baseChange Ω (j.lTensor Ω ((S.baseChange Ω) ((1 : Ω) ⊗ₜ[ℂ] y)))) = algebraMap ℂ Ω (l (T (j (S y)))) := by
  rw [LinearMap.baseChange_tmul, LinearMap.lTensor_tmul]
  exact ambient_path_entry T (j (S y)) l

end BMSZ.Theory.LeviExtension.CompactBase
