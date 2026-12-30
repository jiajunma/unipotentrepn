import Mathlib.LinearAlgebra.Quotient.Basic
import CombUnipotent.LeviExtension.LaurentShiftValue

/-! # Range inclusion in the evaluation kernel -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- Range inclusion in the evaluation kernel. -/
theorem laurent_shift_range {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U] (c : Ω) (hc : c ≠ 0) :
    let v := laurentSectionValue U c
    let T := laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))
    LinearMap.range T ≤ LinearMap.ker v := by
  dsimp only
  intro y hy
  rcases LinearMap.mem_range.mp hy with ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
    map_smul, laurent_shift_value c hc]
  exact sub_self _

end BMSZ.Theory.LeviExtension.Effective
