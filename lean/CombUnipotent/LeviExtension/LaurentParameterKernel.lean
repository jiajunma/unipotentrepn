import CombUnipotent.LeviExtension.LaurentShift
import CombUnipotent.LeviExtension.LaurentSectionValue
import CombUnipotent.LeviExtension.LaurentShiftKernel
import CombUnipotent.LeviExtension.LaurentShiftRange

/-! # Exact kernel formula for evaluation at the parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- Exact kernel formula for evaluation at the parameter. -/
theorem laurent_parameter_kernel (c : Ω) (hc : c ≠ 0) :
    LinearMap.ker (laurentSectionValue U c) =
      LinearMap.range (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))) := by
  exact le_antisymm (laurent_shift_kernel (Ω := Ω) (U := U) c hc).2
    (laurent_shift_range (Ω := Ω) (U := U) c hc)

end BMSZ.Theory.LeviExtension.Effective
